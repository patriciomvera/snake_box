import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768688270) (lf 133604958691475) (lf 126454038577176)) (node (lf 783705509597364358) (lf 4353710854812276670486) (lf 127008761233574) (lf 126455514972206)) (node (lf 102814874558603) (lf 106115557187765) (lf 132506990739632) (lf 15704342618)) (node (lf 100616656707719) (lf 15638077641) (lf 974911) (lf 100616656707719))) (node (node (lf 11208351879) (lf 97318524493969) (lf 14094483606) (lf 128653330300956)) (node (lf 1812127763) (lf 66524816023605) (lf 1080992019110232232) (lf 133053121708086)) (node (lf 3468132018089646800910) (lf 4228309039) (lf 16309313747) (lf 136355548954736)) (node (lf 12416524425) (lf 7315628109) (lf 3227941) (lf 12416524425))) (node (node (lf 11476770955) (lf 63225878470707) (lf 14832771233) (lf 15704342558)) (node (lf 99516339658901) (lf 136902151184565) (lf 1941613) (lf 113262583201856)) (node (lf 88521223381137) (lf 106115489988768) (lf 134706416484532) (lf 88521223381137)) (node (lf 129205167022219) (lf 114912858267791) (lf 3211639) (lf 129205167022219))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 893029) (lf 15704342563)) (node (lf 819738705199775878) (lf 12685107379) (lf 7449960551) (lf 16107044931)) (node (lf 1400995) (lf 1745101) (lf 16712007864) (lf 1400995)) (node (lf 15906349229) (lf 114912858284177) (lf 126453501706256) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 16443416787) (lf 136349643374616)) (node (lf 927837190347636870) (lf 100617327796375) (lf 62129454243881) (lf 136351119769646)) (node (lf 102264984453258) (lf 103916399599773) (lf 65428794531891) (lf 1015898)) (node (lf 127005338427527) (lf 1663051) (lf 576525630872207422) (lf 127005338427527))) (node (node (lf 13356032135) (lf 132503030849681) (lf 423388948615282714) (lf 10469998620)) (node (lf 12013707411) (lf 66524816023577) (lf 59930564976683) (lf 12482797626)) (node (lf 3468267126078467915790) (lf 2398355985748246003744) (lf 1099011914909499570) (lf 16644014200)) (node (lf 58827831894059) (lf 14832771277) (lf 3162419) (lf 58827831894059))) (node (node (lf 13624270987) (lf 133602945179827) (lf 14765654176) (lf 1015838)) (node (lf 954862087519248530) (lf 136902151184537) (lf 68727060930605) (lf 131954281152576)) (node (lf 10805813393) (lf 680003) (lf 8121147447) (lf 10805813393)) (node (lf 8633913990596238000266) (lf 114363102445710) (lf 3219847) (lf 8633913990596238000266))) (node (node (lf 43432789811215) (lf 16443187381) (lf 4353927054535982596166) (lf 16241279011)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 7449927727) (lf 16643981379)) (node (lf 1384611) (lf 13893181639) (lf 16242262202) (lf 1384611)) (node (lf 61026184060943) (lf 16174948557) (lf 136349106503696) (lf 61026184060943)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 16443416725) (lf 95667980976156)) (node (lf 97317584773263) (lf 828762948696850582) (lf 136905372803303) (lf 12214362166)) (node (lf 121506572181645) (lf 851282596235411612) (lf 531488535422451762) (lf 133056342933606)) (node (lf 8486322021408760414342) (lf 113813212455051) (lf 8658034801) (lf 8486322021408760414342))) (node (node (lf 756688309946753158) (lf 106114751733905) (lf 68725718605853) (lf 12482723870)) (node (lf 14161207443) (lf 136901614297269) (lf 495454789460115498) (lf 12483076154)) (node (lf 35736342749213) (lf 4722659250934043246624) (lf 68727329415221) (lf 35736342749213)) (node (lf 102816082665643) (lf 14832738445) (lf 3293509) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 63229100089443) (lf 12482723875)) (node (lf 30238650343447) (lf 9150418326558640242840) (lf 132507057627309) (lf 13825065027)) (node (lf 12953329817) (lf 1728707) (lf 13798705064518622167094) (lf 12953329817)) (node (lf 7315267629) (lf 62127843434513) (lf 10939924496) (lf 7315267629))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 128108608643271) (lf 1335420)) (node (lf 828750302635278472) (lf 35738222026781) (lf 4722875450107926216752) (lf 13825163342)) (node (lf 1482921) (lf 15503843527) (lf 576529479028670524) (lf 1482921)) (node (lf 4058562945784431820814) (lf 14027399313) (lf 10939990040) (lf 4058562945784431820814)))) (node (node (node (lf 9597689991) (lf 106114751783085) (lf 14094483606) (lf 13087506460)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 136904835915945) (lf 12214640694)) (node (lf 8117414157133615939732) (lf 4362592287) (lf 16443662547) (lf 133056611369066)) (node (lf 15637749927) (lf 1053954476615417994) (lf 3326211) (lf 15637749927))) (node (node (lf 2885902347) (lf 7084346957107568115856) (lf 121510263619740) (lf 13825064990)) (node (lf 1220629) (lf 101717107875993) (lf 15772442827) (lf 133053390143546)) (node (lf 18143888220177) (lf 106115288670369) (lf 136905641320629) (lf 18143888220177)) (node (lf 129205167038635) (lf 4058707078566841466894) (lf 3195235) (lf 129205167038635))) (node (node (lf 95118293049483) (lf 3825639475) (lf 1089997568896155810) (lf 13825761358)) (node (lf 10268893319) (lf 279256166205636650) (lf 7584211051) (lf 15435874371)) (node (lf 352291) (lf 1679555) (lf 136905641238713) (lf 352291)) (node (lf 12685025453) (lf 132505178595533) (lf 105562780467216) (lf 12685025453))) (node (node (lf 113809185431687) (lf 65424633258023) (lf 127558852821190) (lf 11677491246)) (node (lf 50029859676187) (lf 68723570860061) (lf 132507057856689) (lf 133054732320846)) (node (lf 56628540203047) (lf 7047094345) (lf 1056863) (lf 56628540203047)) (node (lf 97318524477583) (lf 1728595) (lf 105563317338136) (lf 97318524477583))))) (node (node (node (node (lf 1138823) (lf 96768768655502) (lf 16309182611) (lf 128653061865496)) (node (lf 927820697673220230) (lf 101717107957927) (lf 1908841) (lf 128654538260526)) (node (lf 85772310036618) (lf 106115557187757) (lf 132506990543024) (lf 16107044954)) (node (lf 127005875314855) (lf 14027399305) (lf 909407) (lf 127005875314855))) (node (node (lf 13355835527) (lf 132503030849705) (lf 51133398278219) (lf 131951865233436)) (node (lf 3422740499) (lf 66524279119897) (lf 1117020816129196200) (lf 136351656640566)) (node (lf 3468267126628559306774) (lf 4228309023) (lf 16309313715) (lf 16107143280)) (node (lf 15637881001) (lf 14027432139) (lf 3309861) (lf 15637881001))) (node (node (lf 13624254603) (lf 92487031301390908245950482) (lf 1802448) (lf 16107044894)) (node (lf 117108525703317) (lf 136901614280857) (lf 68727060930667) (lf 12885639232)) (node (lf 106113677893785) (lf 106115221553312) (lf 136355885252788) (lf 106113677893785)) (node (lf 6862972516324592599178) (lf 114363102478534) (lf 3252619) (lf 6862972516324592599178))) (node (node (lf 918828892453732493) (lf 16443154611) (lf 958565) (lf 15704809578)) (node (lf 101715094462613) (lf 12685107371) (lf 7449960527) (lf 16107724912)) (node (lf 1466531) (lf 116561924391106) (lf 1990891) (lf 1466531)) (node (lf 15906218125) (lf 16174948559) (lf 128652524994576) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 14295916693) (lf 10201563160)) (node (lf 1187857) (lf 828762948696850582) (lf 66527500755017) (lf 11677958190)) (node (lf 1286173) (lf 106115557138589) (lf 64329148424243) (lf 16643981413)) (node (lf 127005875298439) (lf 58829979639883) (lf 8658067577) (lf 127005875298439))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 423388948615217178) (lf 1335326)) (node (lf 14161191059) (lf 94300641405253634983526424) (lf 495455339820105802) (lf 13087752250)) (node (lf 1318945) (lf 4722659250934311747632) (lf 2007157) (lf 1318945)) (node (lf 58827831861259) (lf 15906513101) (lf 3211577) (lf 58827831861259))) (node (node (lf 11476885643) (lf 102816485367955) (lf 1704096) (lf 11678277678)) (node (lf 1237015) (lf 136901614182553) (lf 110016382146554406048989228) (lf 133053792796736)) (node (lf 12953329821) (lf 811075) (lf 7986896999) (lf 12953329821)) (node (lf 8633913991695749628042) (lf 113813011087502) (lf 83572547584016) (lf 8633913991695749628042))) (node (node (lf 43433863553039) (lf 12685058197) (lf 4353927054535982596134) (lf 16241680498)) (node (lf 720660063086346376) (lf 12550758555) (lf 7449731119) (lf 16644595832)) (node (lf 1417379) (lf 127007486189767) (lf 576529479565672540) (lf 1417379)) (node (lf 4058562945784431853606) (lf 14027432081) (lf 9664692240) (lf 4058562945784431853606)))) (node (node (node (lf 1597587) (lf 35737416572945) (lf 1098999269653364884) (lf 100066027552796)) (node (lf 114909770817679) (lf 101167352037526) (lf 132506789404873) (lf 13087719478)) (node (lf 121508719730837) (lf 4362592315) (lf 531488535422320690) (lf 136354877866086)) (node (lf 7046897705) (lf 129206509461643) (lf 8658034753) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 132504104607913) (lf 68725718556701) (lf 12885426206)) (node (lf 14161240211) (lf 106115288719529) (lf 130307900334251) (lf 126456320278586)) (node (lf 18144022437905) (lf 106115557171377) (lf 68727597867093) (lf 18144022437905)) (node (lf 96218878664843) (lf 1695823) (lf 3342661) (lf 96218878664843))) (node (node (lf 86321394720907) (lf 6863008549520194945170) (lf 106994141352965631956762658) (lf 12483584058)) (node (lf 100615582834835) (lf 9150449853405433495704) (lf 131957302051020) (lf 13826023502)) (node (lf 12953329809) (lf 1859779) (lf 2039929) (lf 12953329809)) (node (lf 11879686315) (lf 62127843418129) (lf 95667175669776) (lf 11879686315))) (node (node (lf 96216999387275) (lf 1499191) (lf 128108608643239) (lf 100067235512366)) (node (lf 828750302635262088) (lf 68723839311931) (lf 4722875450107926020144) (lf 126457662455886)) (node (lf 1482925) (lf 13893165191) (lf 563013732344234044) (lf 1482925)) (node (lf 4058562945234340462606) (lf 132505178546321) (lf 95667712540696) (lf 4058562945234340462606)))) (node (node (node (lf 10134560903) (lf 97318524526737) (lf 1720470) (lf 113260167282716)) (node (lf 7674638247921714299016) (lf 66524816023607) (lf 136905372803273) (lf 126456051843126)) (node (lf 8117414157133615939724) (lf 4228341815) (lf 16443662515) (lf 136355146301546)) (node (lf 12416589993) (lf 1679437) (lf 3350935) (lf 12416589993))) (node (node (lf 5033517067) (lf 8855234388183685070992) (lf 6376087631) (lf 737310)) (node (lf 86321931657363) (lf 136901614297257) (lf 15772442795) (lf 136351925076026)) (node (lf 35736342732825) (lf 869298094524989600) (lf 134706483601589) (lf 35736342732825)) (node (lf 102816082649227) (lf 4058707078016750108686) (lf 3342691) (lf 102816082649227))) (node (node (lf 112710479093899) (lf 4094107701) (lf 1089999767919411362) (lf 1335386)) (node (lf 12282175639) (lf 279256166205636634) (lf 7584211047) (lf 15436636262)) (node (lf 417827) (lf 1745091) (lf 16712106216) (lf 417827)) (node (lf 11879686285) (lf 114912858316945) (lf 13087408144) (lf 11879686285))) (node (node (lf 113811198713999) (lf 65424633258007) (lf 127558852821158) (lf 13087653934)) (node (lf 50031738724379) (lf 68723839311917) (lf 132507057660081) (lf 136353267253326)) (node (lf 100617059377319) (lf 14027399367) (lf 1056831) (lf 100617059377319)) (node (lf 96218744414351) (lf 63228026200147) (lf 13087473688) (lf 96218744414351))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 1089987672217763986) (lf 131951596797976)) (node (lf 927837190414786698) (lf 101717107957911) (lf 66528037642343) (lf 131953073193006)) (node (lf 102265051635858) (lf 106115557187741) (lf 132506722107568) (lf 16241279066)) (node (lf 100617059360903) (lf 15638012041) (lf 909375) (lf 100617059360903))) (node (node (lf 11208417415) (lf 106114751783057) (lf 51133398278171) (lf 133051376877596)) (node (lf 5570224147) (lf 35737953443865) (lf 1117024664621220008) (lf 12214829110)) (node (lf 3468267126628559306766) (lf 4228243487) (lf 16309182643) (lf 136355683172466)) (node (lf 15637749897) (lf 14832738507) (lf 3326245) (lf 15637749897))) (node (node (lf 10403045515) (lf 102816619602099) (lf 14765654176) (lf 16241279006)) (node (lf 954848893111279762) (lf 106115288604825) (lf 68726792478765) (lf 126456722931776)) (node (lf 10805813401) (lf 581699) (lf 8121147507) (lf 10805813401)) (node (lf 8633913991695816810658) (lf 936862535504150670) (lf 3342711) (lf 8633913991695816810658))) (node (node (lf 1171471) (lf 12685090997) (lf 1892455) (lf 16107044899)) (node (lf 101715631349911) (lf 12685107355) (lf 7449960495) (lf 16241279043)) (node (lf 1859747) (lf 1630279) (lf 1990843) (lf 1859747)) (node (lf 8707709976289488486540) (lf 14027448465) (lf 131951059927056) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 16443482325) (lf 10469228572)) (node (lf 114908697059469) (lf 101167352135846) (lf 66528037642281) (lf 102266795671606)) (node (lf 3394471143134332141588) (lf 106115557073053) (lf 65428660052019) (lf 128658296356966)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 8658067569) (lf 6715398561535624495238))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 423388398255423514) (lf 11677319198)) (node (lf 10403111059) (lf 106115288719541) (lf 495455339820105770) (lf 113262180548666)) (node (lf 18144022470681) (lf 4722659250934311747616) (lf 68727597867123) (lf 18144022470681)) (node (lf 90067113590792198824411146) (lf 14027432077) (lf 3350935) (lf 90067113590792198824411146))) (node (node (lf 13624369291) (lf 102816619585683) (lf 14765654176) (lf 12214255651)) (node (lf 17044108140563) (lf 7084382990303170461848) (lf 132507057873101) (lf 136352327729216)) (node (lf 106113677861009) (lf 1630403) (lf 7986896951) (lf 106113677861009)) (node (lf 1417261) (lf 1712209) (lf 85771570872336) (lf 1417261))) (node (node (lf 25840603750411) (lf 16443220149) (lf 4353927054535982366758) (lf 16643981347)) (node (lf 828750302635278484) (lf 846779546229620890) (lf 1974385) (lf 1015875)) (node (lf 1482915) (lf 15503794375) (lf 576529479565672508) (lf 1482915)) (node (lf 4058499894839557275662) (lf 132505178579089) (lf 85772107743256) (lf 4058499894839557275662)))) (node (node (node (lf 873787397950750854) (lf 62125695639569) (lf 14161600663) (lf 102265050841116)) (node (lf 114910844559497) (lf 100617260679318) (lf 132506789404841) (lf 113261912113206)) (node (lf 6936696433977169445004) (lf 4362592311) (lf 531487984525656114) (lf 15436054630)) (node (lf 11879653543) (lf 1053955576194228418) (lf 8657969217) (lf 11879653543))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 14832803997) (lf 548894)) (node (lf 14161436819) (lf 106115288719513) (lf 15906726091) (lf 128655343566906)) (node (lf 35736342749209) (lf 106115557171361) (lf 68727597867061) (lf 35736342749209)) (node (lf 129204361732267) (lf 4058707078566841499718) (lf 3342667) (lf 129204361732267))) (node (node (lf 95117487743115) (lf 8929043885775664726162) (lf 133606435250403) (lf 12886237248)) (node (lf 10268893331) (lf 9150449853405299277976) (lf 130307833036972) (lf 737347)) (node (lf 864779649611399312) (lf 11953940565911115726914) (lf 66528440393833) (lf 864779649611399312)) (node (lf 12684992683) (lf 62127843385361) (lf 100065222246416) (lf 12684992683))) (node (node (lf 113809185431691) (lf 65424767508519) (lf 128108608413863) (lf 102266258800686)) (node (lf 1269787) (lf 68723570860085) (lf 4722875450107657584688) (lf 128656685744206)) (node (lf 98967590600866) (lf 15503777927) (lf 1056887) (lf 98967590600866)) (node (lf 97318524510375) (lf 16174948497) (lf 100065759117336) (lf 97318524510375)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 14094483606) (lf 10469720092)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 136905372803241) (lf 128655075131446)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 134706483716307) (lf 15704490090)) (node (lf 11879653513) (lf 6241755211) (lf 3178789) (lf 11879653513))) (node (node (lf 9597722763) (lf 8855301943827363070096) (lf 6376087583) (lf 827422)) (node (lf 99516071190675) (lf 136901614297241) (lf 15772246187) (lf 12483264570)) (node (lf 35736342732817) (lf 106115490054320) (lf 136905641074869) (lf 35736342732817)) (node (lf 129205167055019) (lf 114912858300615) (lf 3342697) (lf 129205167055019))) (node (node (lf 918820095555379338) (lf 12416622771) (lf 827491) (lf 15435874339)) (node (lf 12282159251) (lf 279256166205571098) (lf 7584211023) (lf 15704342595)) (node (lf 811043) (lf 1679561) (lf 136905574121656) (lf 811043)) (node (lf 15906250925) (lf 14027448521) (lf 113259361976336) (lf 15906250925))) (node (node (lf 113811198697611) (lf 4353710855362368126998) (lf 1044962122311188646) (lf 113261375242286)) (node (lf 50031738740763) (lf 68723839311901) (lf 132506789224625) (lf 13825441870)) (node (lf 96218610196615) (lf 15638012103) (lf 974959) (lf 96218610196615)) (node (lf 792729753094504590) (lf 16309199059) (lf 113259898847256) (lf 792729753094504590))))) (node (node (node (node (lf 1335431) (lf 1450033) (lf 14832804051) (lf 133051108442136)) (node (lf 927837190414786694) (lf 101717107859607) (lf 62129454243913) (lf 133052584837166)) (node (lf 102265051635850) (lf 103916399665309) (lf 1990771) (lf 16643981402)) (node (lf 127005875364007) (lf 1044949476249747592) (lf 778303) (lf 127005875364007))) (node (node (lf 13355901063) (lf 132504104607919) (lf 423388948615282762) (lf 136349911810076)) (node (lf 10134659219) (lf 66524816023593) (lf 1925227) (lf 105565599039546)) (node (lf 3468267126628559273998) (lf 1581121) (lf 133605898215603) (lf 16241361010)) (node (lf 1400875) (lf 15906480331) (lf 3244331) (lf 1400875))) (node (node (lf 11476787339) (lf 100617462112403) (lf 1802400) (lf 16643981342)) (node (lf 954862087250813074) (lf 136902151184553) (lf 68727060930637) (lf 128655746220096)) (node (lf 106113677893777) (lf 614467) (lf 8121147495) (lf 106113677893777)) (node (lf 8633859947400709554314) (lf 114363102478478) (lf 3187075) (lf 8633859947400709554314))) (node (node (lf 25840603766799) (lf 12416622741) (lf 65427989127267) (lf 16107462768)) (node (lf 101715631349897) (lf 12550824107) (lf 7449927759) (lf 16241942642)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 1925307) (lf 10773348927599370633250)) (node (lf 1433647) (lf 132505178595473) (lf 133050571571216) (lf 1433647)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 14832803989) (lf 10940022812)) (node (lf 88520417992841) (lf 101167352135830) (lf 108807751456828358694338600) (lf 105565330604086)) (node (lf 121506572230805) (lf 864795044787683500) (lf 531488535422451794) (lf 131956831289446)) (node (lf 8486285992611741450374) (lf 129206509478091) (lf 8658067521) (lf 8486285992611741450374))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 1810525) (lf 12214255646)) (node (lf 12013723795) (lf 101717107974297) (lf 495455339819909162) (lf 12482986042)) (node (lf 18144022470673) (lf 4722659250934311682080) (lf 68727329415253) (lf 18144022470673)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 3227973) (lf 90068884478223274941366282))) (node (node (lf 13624500363) (lf 133603213631667) (lf 1859683) (lf 12215148598)) (node (lf 17044108140551) (lf 9150449853405433594008) (lf 132507057873069) (lf 12885917760)) (node (lf 10805780625) (lf 1663171) (lf 7986798647) (lf 10805780625)) (node (lf 3288703019) (lf 44535523123217) (lf 9663922192) (lf 3288703019))) (node (node (lf 25840603750407) (lf 16443154581) (lf 4353927053985891008550) (lf 16644333688)) (node (lf 828746454143238280) (lf 1548349) (lf 4722875450107926216784) (lf 1597564)) (node (lf 1417385) (lf 13490512007) (lf 576529479565541436) (lf 1417385)) (node (lf 4058562945784431853582) (lf 16174948553) (lf 10200793112) (lf 4058562945784431853582)))) (node (node (node (lf 2617434119) (lf 62126769446929) (lf 1720518) (lf 105563585773596)) (node (lf 114910844690577) (lf 1515577) (lf 136904835915977) (lf 12214550582)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 16443662563) (lf 131957099724906)) (node (lf 12416524455) (lf 927853687049044106) (lf 3293443) (lf 12416524455))) (node (node (lf 1138699) (lf 132504104607889) (lf 14832738461) (lf 1597470)) (node (lf 7748434236364146507923) (lf 136902151184567) (lf 15906726059) (lf 131953878499386)) (node (lf 35736342749201) (lf 106115557105825) (lf 136905641320661) (lf 35736342749201)) (node (lf 102815948431499) (lf 4058707078566841499662) (lf 3318163) (lf 102815948431499))) (node (node (lf 112709673787531) (lf 8929061900174174208146) (lf 1053968771877191842) (lf 1597603)) (node (lf 100615582834823) (lf 1531963) (lf 131957301805228) (lf 1597530)) (node (lf 319523) (lf 1646787) (lf 4722911483303528562744) (lf 319523)) (node (lf 15906218155) (lf 14027448525) (lf 102264245534736) (lf 15906218155))) (node (node (lf 96216999387271) (lf 65424767508503) (lf 127008828350631) (lf 105564793733166)) (node (lf 32437673631771) (lf 68723570860077) (lf 132507057856721) (lf 131955220676686)) (node (lf 1368103) (lf 8486430125394151096454) (lf 1056879) (lf 1368103)) (node (lf 97318524510351) (lf 8855378520966094717072) (lf 102264782405656) (lf 97318524510351)))) (node (node (node (lf 10134610055) (lf 106114751783081) (lf 1622166) (lf 126454307012636)) (node (lf 7674638256168252833928) (lf 35737953542169) (lf 136904835670185) (lf 131953610063926)) (node (lf 8117414157133615890572) (lf 4228341791) (lf 134706483585203) (lf 133057014022256)) (node (lf 15637815465) (lf 7315497035) (lf 3195173) (lf 15637815465))) (node (node (lf 10403029131) (lf 1466419) (lf 6375989279) (lf 15435874334)) (node (lf 99516339626131) (lf 106115288703129) (lf 1062978719843958954) (lf 13087801408)) (node (lf 35736342700049) (lf 106115490054304) (lf 136355885498580) (lf 35736342700049)) (node (lf 129204361715851) (lf 114912858300559) (lf 3244397) (lf 129204361715851))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 860261) (lf 15436374118)) (node (lf 12282159239) (lf 103916399648939) (lf 7584210991) (lf 15705071722)) (node (lf 1368227) (lf 1745097) (lf 16712106168) (lf 1368227)) (node (lf 12684992653) (lf 132505178595529) (lf 9664413712) (lf 12684992653))) (node (node (lf 113811198697607) (lf 4353710855362368028694) (lf 127558852591782) (lf 11677679662)) (node (lf 102814874558611) (lf 68723570810909) (lf 132506990739664) (lf 15435874394)) (node (lf 127005338443943) (lf 13490512009) (lf 974943) (lf 127005338443943)) (node (lf 96768768688294) (lf 14295916691) (lf 10201284632) (lf 96768768688294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae10782170ced 0x1cac2e9820d0bb1 0x136c26e86f28e57 0xf2c1bd83c68e5b) (w 0x1cc639584f48e5f 0x1cce38784df0d01 0x1ccc26d84e90d09 0x1cd603381ee8e67)) (q (w 0x20239bc20b0661 0x85c1984739808e 0x1cf622a84788e77 0x13d239fc2a90661) (w 0x3f43594741842e 0xc6409347438dfe 0x1d1e0cb828e8e8b 0x151c3a4c4db0b11))) (q (q (w 0x1d3614b828e8e97 0xf223a7c1990949 0xf841b14751803e 0x6f410243db87b6) (w 0x35c0c2829287c3 0x1d5610683308ea7 0x1d5e31681bd0c61 0x1d6634783230c65)) (q (w 0x1d6e18983150d19 0x1d7626c84e10e1d 0x1a6a3afc0fd0249 0x1c4a3b0c5470a92) (w 0x1d863b086a30a9e 0x7ba398c4850e61 0xc4c33a47638352 0xdc437f4765862e)))) (q (q (q (w 0x1da61f283c88ecf 0x90c2ce85c70b51 0x11d4251424382ce 0xbcc195459d86fa) (w 0x171e10681ea8b53 0x162c29a82f50ad9 0x14141d5850085eb 0x82424684f08ed7)) (q (w 0x12361bd841e8413 0x13843b6c48508d9 0x344093476f8a8e 0x1dce12e82528ee3) (w 0x11ea3bac2f30659 0x1de62488777830e 0x1b2433b868f0d8a 0xc64197477b8d9a))) (q (q (w 0x1dfe1f1844a8efb 0xd0a3c0c313065d 0xfbc22547838466 0x1e1e18d86308f0b) (w 0x196e36b865b0029 0x1e2635780ff0202 0x1e2e33886ef0029 0x195635f86550029)) (q (w 0x194e35586530029 0xcfc1a181d90621 0xd542cd85b28f1b 0xdc41e145b38b4a) (w 0x1e460ee83408f1f 0x416083800b0209 0x18ca083c3d706c5 0x523c9c313063e))))) (q (q (q (q (w 0x8023cac6930c9e 0x8641a047978366 0x1e6e0c382948f33 0x5d23cec19902e9) (w 0x193c3398301043e 0x5d2327c1d90d1a 0x19c4345879f8432 0x1e8410f868a8f43)) (q (w 0x19c633881748f43 0x18bc3d1c5490c8d 0x190c26e86388f4b 0x59c2cd85a48f4f) (w 0x6ec03e82048b37 0x1ea602282048b4b 0x1e7a3d5c3150c5d 0x14e43ce479f843e))) (q (q (w 0x1e760af855f0ac2 0x1eb60af81630529 0x10823d7c1bd03fd 0x1b2a3d8c34d06a2) (w 0x1b323d9c6cd0a8a 0xcf23dac68f0a92 0x162c32447b7844e 0x163c2c586cc8f73)) (q (w 0x1ef61b883c88f77 0x1a223dfc2c901e5 0x16342c58721044e 0x1a0424886848f83) (w 0x1f1606a80ee8f87 0x1584136819f02e9 0xd023e3c1d90abe 0x163430247c9845a)))) (q (q (q (w 0x58c14647cb8c16 0xd0c3e387cd82be 0x1f1e15a8151067e 0x9ac20781130191) (w 0xf0c02480808f9f 0xe941b147d18792 0x1f4e22483c3069e 0x1b8a3eac25f0519)) (q (w 0x1f4a3ebc6db09b6 0x29c3e747d387ae 0xe9408280508fb3 0x18b418f8674820b) (w 0xc9418e86308fb7 0x1f543cf47dd8fb6 0x18b23cfc7cd030e 0x19023e6c67d087e))) (q (q (w 0x11fa3efc64309b2 0x61c10247e1830e 0x18fc27386388fc7 0x18e427186408fcb) (w 0xbcc17886288fcf 0x189417886b88fd3 0x18c42d280148fd7 0xbf434545a58c6e)) (q (w 0xbf438e47ed8c22 0x13ac36047ef8c42 0xc5c31647f18cee 0xc9433b47f38c66) (w 0x12023f9c7f30632 0x7fa3fac34d06a6 0xf8c10e850303ae 0x191c21e87068fef)))))) (q (q (q (q (q (w 0x18fc3b686428ff3 0x1fee31f864309b6 0x1ff63f284910f4d 0x192e325867b0029) (w 0x1eb63d887ad0029 0x196636986590029 0x1ffe32284510c81 0x1fea130c2610191)) (q (w 0x8023fdc6470a8e 0x200e03e88018376 0x1daa402c32503e1 0xffc20d476b843a) (w 0x63e0af818e900f 0x140c28083810945 0x138426d87169013 0x98c28d82569017))) (q (q (w 0x5ec10f8202901b 0x18fc07b861e901f 0x93414748118d66 0x1394342481381a6) (w 0x136434148158e2e 0x135a40ac81509be 0xbf419648178756 0xbe40d482dc9033)) (q (w 0xb4c0b882ce9037 0x5bc0b982d0859f 0x207612082da85a7 0x135240fc4c30959) (w 0x208628285010756 0x121427748238346 0x15aa413c4c3104b 0x90428848298986)))) (q (q (q (w 0x20b613283109057 0x155a417c2f90ae1 0x14b432348318906 0xcf410381f09067) (w 0x20ce4198648906b 0xcf241bc2f90add 0x72c0e3830303a6 0x20ee26185709073)) (q (w 0x13ca41ec52b0ad9 0x69c16e483f879a 0x74c0e448418402 0x2116103832e9087) (w 0x1822423c2070661 0xcf2424c2990536 0x5c4425c2330622 0x6a4344484d82de))) (q (q (w 0xf7c1b1484f8d76 0x214e17c861c90a3 0x15c222cc16508b1 0xa6c19848558982) (w 0x216610784f490af 0x80242dc2f10659 0xa6c319485d837a 0x2186120851490bf)) (q (w 0x9f2431c17903e1 0x219e14e886581a2 0x21a60ea81d90401 0xcf2435c1950401) (w 0xf8c221486d8566 0x1a1410585e490df 0x13ca438c1e7041a 0x8fc14748738e56))))) (q (q (q (q (w 0x21de14e86cc90eb 0x21e6319843d0d85 0x107a43dc369083d 0xd8c2038443077a) (w 0x13ca43ec87b0836 0x1d1c0c7487f8986 0x22061b883ca8e8f 0x185a441c36906c5)) (q (w 0x12142ab488585f2 0x22261b483c2910f 0x222e0128029083d 0x13fc281819f0945) (w 0x223e1f18502911b 0xb52448c52d0a1d 0x13042b5489382de 0x225e2038362912b))) (q (q (w 0x156c2b082690a81 0x226e29685569133 0x11aa44ec06b03dd 0xa5c13e489f82f2) (w 0x228e24284f09143 0x156c2af81a30941 0x160c2bc84f4914b 0x22a60cf8560914f)) (q (w 0x41a455c4c309dd 0x7843c8410787ba 0xf8c1e14791902e 0x1d1e3a38294915b) (w 0x17c62fd85f10029 0x22be1a182650681 0x1dcc129825f067d 0x106c20384469163)))) (q (q (q (w 0x5a60b480149167 0xa5245ac3ef06c5 0xea422348b7849e 0x16cc0b348b98896) (w 0xd0c0ec833e8b67 0x22f61e884f29177 0x15c245fc52b0add 0xbc43c048c18862)) (q (w 0x156c0d1855e9187 0xea41d8809a918b 0x232623b8458918f 0x232e18f82f305b5) (w 0x11fa466c5450b11 0x2062467c38106f6 0x164c19648198b1e 0x111c0a483f691a3))) (q (q (w 0x234e1b0835f0886 0x140246ac3af09a9 0x130c25548d78466 0xdfc01a48d989b2) (w 0xdfe0d0801d803a 0x48a46dc4910a09 0x237e07e88dd863e 0x10aa470c143067d)) (q (w 0xfa445a48e381fa 0xe2c07c842a916b 0x13fc0ee88d491cb 0xe2c25848e78a0a) (w 0x23ae2b1840491d3 0x48a476c0690249 0x17b2477c31f01ee 0xd2478c5cb025e))))))) (q (q (q (q (q (q (w 0x23ce04f809d0032 0x81247ac3710841 0x843e8486b90d6 0x1141e348f78792) (w 0x13ac2c448f9809a 0x23f60d0803291f7 0x16d247fc72b0661 0x41c685990b5a)) (q (w 0x16d62a38588871b 0x1a409349018d02 0x241603487449207 0x11ea483c58b0d15) (w 0xd0a484c183092a 0x1f742c4490b8462 0x243e0ca818e921b 0x1622488c2ef0ad9))) (q (q (w 0x19ca489c68109ce 0xc8c43249158646 0x245e27b855a90cb 0x246617c80fb05b5) (w 0x106a48dc4350c22 0x232a48ec417004e 0x8c1e1491f81fa 0x9c1e54921878e)) (q (w 0x24960a8833e9247 0x249e48e8377082d 0x13ba494c52b0ad5 0x940c7492b8906) (w 0x19ca496c28d051e 0x24be3ee8323049e 0x10a2495c92b0ac1 0xeac221493181fa)))) (q (q (q (w 0x53c2f94933875e 0x24de0cd8292926b 0xa3a49cc2b30519 0x65c2b0493b8162) (w 0x11ea49ec49908f6 0x16bc1aa493f8306 0x11e43a784808b5f 0x2506248855a8e9f)) (q (w 0x48a4a1c2b70525 0x1ccc2c4494581a2 0x25260cc84a0928f 0x16c41aa494b8ac2) (w 0xaa409d832c86ab 0x253603483b68b63 0x10aa4a7c32f0ced 0x24bc316495181f6))) (q (q (w 0x245648a862c925f 0x105a4a9c2ef0679 0x124427f495586e2 0x25660a987f292af) (w 0x10a24adc58d0b11 0x2576308843b01f2 0x157a4afc2990661 0xd4c22c4961856e)) (q (w 0x986054826088b3 0x115a464c34d1191 0x58c12b445782ca 0x6360af818c84af) (w 0x95222dc16508b5 0xd44202425582c6 0x70e0b081c2880b 0x7220e2c1610389))))) (q (q (q (q (w 0x5840e341c982c2 0xe5e1a78396838f 0xdda0c8c15f0321 0x58c1294377869a) (w 0x72e0b081ca84a7 0xe521ccc34f0731 0x58c3b94395869e 0x20360b1880c8ee7)) (q (w 0x210a3e0c7c10f75 0xd44475484382c2 0x258e19387f291d7 0x123a0d7c159035d) (w 0x1184265448f88be 0x6b60ac81ac8997 0x201a229c15d08a5 0x5443df496581aa))) (q (q (w 0x237e21e88de8f7f 0x16a2104c5910411 0x58441c45a98626 0x22c60b188b09073) (w 0x1e7a121c15b0485 0x10d446943338666 0xe361a3838c8f3f 0x412398c4db0e61)) (q (w 0x18ac2d24105886e 0x234e18d82808b4b 0x23b2433c32310cd 0x136c2774967887e) (w 0x1fee3fd863e92d3 0x16223e9c35d0fa5 0x1ec443e496b8b1e 0x25b609988de90fb)))) (q (q (q (w 0x22cbc5970001 0x167c0b340018b32 0x167e2d081668b33 0x15420b3c5a302cd) (w 0x17142a845a18b82 0x168e2e485b88aa3 0x167a2ccc5c90b31 0x170c2d7459f8b86)) (q (w 0x165e2db85968b5f 0x21aac5b706a9 0x57c00a40018b5a 0x5b60b6801482bf) (w 0x520b2c1650029 0x58c00a416182c2 0x5ae0b5801482c7 0x522d6c62b0029))) (q (q (w 0x19ac00a45b78cbe 0x170633380148b73 0x522e1c60f0029 0x198c00a45c58cde) (w 0x562e880148b93 0x5d2003c00702e9 0x440ba400d801a 0x5d632b81748023)) (q (w 0x114e22e834b08a5 0x16722e8c35308ad 0xd4c0b2459d8332 0x16b631b85ac82cb) (w 0x16e22dbc6db0b6d 0x1b8c2e045b98dce 0x170e30c85c28b83 0x17222e2c6eb0b89)))))) (q (q (q (q (q (w 0x176c00a45c98dbe 0x82626f8208802b 0x206a2d4c58f0b51 0x10f4471431d863a) (w 0x18ae2c887308c1f 0x110a082c3b10209 0x130c34543b1874a 0x1a0c270848509de)) (q (w 0x13842c446578ac6 0x198e2b186830cbf 0x7740b784a30a09 0x19ae446866789aa) (w 0xc6c33b82b70ce5 0xf3432b86848637 0x1a2448d844310de 0x1dca32bc23f0d02))) (q (q (w 0x195c2af866f850a 0x106c49380af125e 0x1a2c294867f06c6 0x19ec22b85650cea) (w 0x2bc20d46578ac6 0x157c15b87730e63 0x162c2c786890cee 0x14a42b2868b0cae)) (q (w 0x115e2b1867b08ae 0x249c43788270d09 0x1a24221858b079a 0x115c29b840d0d16) (w 0x19ec1b1868109c2 0xd8c1fe85630d06 0x15943ee44578cf6 0x3400381628caf)))) (q (q (q (w 0x198e2a386629037 0x198c413c43d0c59 0x198e34086570cfe 0x1a2248dc8270cfd) (w 0xe2c21346638cc6 0xce417c894e92df 0x15942818675040e 0xebc21b86110d16)) (q (w 0x157c09583e90886 0x198c22b88b9114a 0xebc28146578cae 0x157c22183390cc7) (w 0x163c33b83e91172 0x241c34488a50d16 0x184232bc4570cae 0x241e2178437106e))) (q (q (w 0x241c22183d7124d 0x1a2c29584570cf6 0x241e2b286750cae 0x253e00280b10e8d) (w 0x241e32b8519120d 0x18b24b8c2f30f01 0x10dc308842f11ca 0x10ac254857292e7)) (q (w 0x184407d82f905ba 0x14ac341842f086e 0x19d4345857b0af2 0x1a141f485650886) (w 0x115c2b1868b0b1a 0x12a61c5842c88af 0x19fc32b8457120d 0x15ce271858888af))))) (q (q (q (q (w 0xe6232bc8150b11 0xf241e189078092 0x25de4aa867c92eb 0x105c4bcc3650769) (w 0x14140ee84d492f7 0xf94439497d89fe 0x1fb41974873879a 0x2544308497f8e56)) (q (w 0xe2c33a842f086a 0x230617c88c09303 0x25024c1c5730d05 0xff44bd49858a6e) (w 0xd024bdc443079a 0x26044bd4987861a 0x1a0c33e84e30716 0x159433d83630ac6))) (q (q (w 0xff44aa497b8cfe 0xd8c22b897b1303 0x10ec4bb497b8cf6 0x115c33f897b07fa) (w 0x23924bbc67b06c6 0x2626308897b8862 0x262e2e9894d0c59 0x26361eb83a50f1d)) (q (w 0x263e2f9872b0e7d 0x15c24a6c3d11299 0x2624316499185fa 0x264621889909313) (w 0xcba4c9c8470a05 0x265e33a899585e6 0x192a4ccc5490b11 0x266e0068011000e)))) (q (q (q (w 0x205433e838b1315 0xf341f583e907ae 0x262e4bb85630d06 0x10ac1c5898d0cf9) (w 0x10dc30880fb085e 0x158c341897708ae 0x110a4bbc5650cea 0x239a4bbc9771316)) (q (w 0x130c460498b8922 0x1d3611f874c931b 0x19fa4cec1950519 0xdd4210497792ee) (w 0x25de48d8976933f 0xd024d0c4510a1d 0x259a4d1c20705de 0x225444649a5825e))) (q (q (w 0x269e4148682912b 0x16224d4c44f0a1d 0x266a4d5c6730a9a 0x19d24d6c2c1058e) (w 0x159c33a49af906e 0x15ac17c84c30d06 0x10bc34289b18ade 0x1a2429684350c22)) (q (w 0xd8c34589770d0e 0xf8c44a49b38cf6 0x14b4203842f124e 0x1a2c4bb86870d12) (w 0x26ce4d9867b06c6 0x18b24d7c52d135d 0x26bc2b3868312f6 0x10bc4d989550cfa)))))))) (q (q (q (q (q (q (q (w 0x19fc21a8611080e 0x1a2c4bb86870d12 0x19fc413867b06c6 0x19d43b2831a9367) (w 0x1d9607d84288637 0x17cc33b813b0245 0x19cc15e82b70c5a 0xc6c07d85890a9a)) (q (w 0x13ba4dac0cb0cea 0x262434149b789ba 0x19f426e89b50ace 0x1a1c34288a512aa) (w 0x106c2af861112ee 0xce42678502936b 0xcb433b49b9935a 0x19d418d82f91372))) (q (q (w 0x112c09582970ace 0x114427084688637 0x152c1f1831b0d06 0x26d44a08681124e) (w 0x1a2c203841706ca 0x1a1c33f84350c22 0x156c241855f12ee 0x19ec1b1840d1366)) (q (w 0x26ce17685688637 0xc6e33f88270635 0x15ba413c4c109dd 0x14b44dac43105fa) (w 0x14b44da86769377 0x5144c78676936b 0x524395498f8296 0x26fe26e8588937b)))) (q (q (q (w 0x57a4e0c0cb083d 0x3e409249c38042 0x18b430889c580d2 0x192a4e3c12b0296) (w 0xa5c19849c98092 0x26fe2a289be9397 0x26ba4dac9b50c21 0x26be2b3868b0862)) (q (w 0xed24e6c0f90241 0x274627189cf8716 0x159c341897b0d15 0x3e409289d38fba) (w 0x174c308862d00d2 0x111c09581530296 0x26d24eac67d0636 0x23b42e949b58f3e))) (q (q (w 0x19d407e89b507ea 0x19f409585670d16 0x1fcc4c187f30c5a 0x111c4ea867d0a8a) (w 0xd8c18d86890886 0x23b64bb86870cf6 0x1a2c29684311361 0x260e342814b0c22)) (q (w 0x1a2a1c6c39f0719 0x19dc0958567132e 0x15143f986570fe6 0x110c1f2872b088e) (w 0x21bc4c1886f0d0a 0x25dc343868911da 0xe7e33f831b088e 0x16ca32bc431106d))))) (q (q (q (q (w 0x8ea263c4c9098e 0x13261a1833f03b2 0xe7a2d9c13f0661 0x12144b4439f9236) (w 0xc0c1a048378986 0x143448c48ed845a 0x1e7c4c4450d92ba 0x257633d83630cfa)) (q (w 0x260e20489cb0abd 0x1a044c4c54b0b11 0x18444e9862c932f 0x258c33b49b18296) (w 0x16224b1c67d1362 0x10c42b386750a1a 0x137430886830c5a 0x1a1c342879f12ba))) (q (q (w 0x111c4b1867d12ee 0x143618d867b06c6 0xc6c22389630b11 0xce4267850092bb) (w 0x1dd433b49b1935a 0x12442b082971362 0x139c4ae47758256 0x19d43ba86810a96)) (q (w 0x19f44bb86870ace 0xc6c286844712c6 0x14ac2af4775873e 0x11ec143841a92bb) (w 0x124420485611363 0x152c33986811282 0x116c27185890a9a 0x1a1c28687750d06)))) (q (q (q (w 0x111c4b1867d12ee 0xe7c18d867b06c6 0xadc495450d8d16 0x1a2c26188730eeb) (w 0x1f7448a85670d06 0x2572495c3cd0b0a 0x25763398657056e 0x52c30885890a9a)) (q (w 0x19dc395899492c7 0x257407c8944932b 0x52c2f986110c5a 0x4ac4ca812b02a2) (w 0x1dd44d5495d8d0a 0x1a0c40a84c310e6 0xf344ae86750ace 0x1dd6342892b07ca))) (q (q (w 0x1a2a439c8ff0ced 0x1a1c286886f0eea 0xc6c221844712ee 0xc6e48d867f073e) (w 0xe7e07c84310851 0x253a286c8b90635 0x249c2028775816a 0x24ae095898e91ff)) (q (w 0x1a143a783d112f1 0x25cc221494f8716 0x116c47f894f07d2 0x25642b385d30d06) (w 0x19ec2c287dd122a 0x25dc33e831b06c2 0x24aa286c67f0a1a 0x26bc34148ff8292)))))) (q (q (q (q (q (w 0x10dc308862d12f6 0x26fc34283e90886 0x19f418d850d0d16 0x25dc34386890cfe) (w 0x238615a88e08a1b 0x1fca495c96f0d05 0x14b42b5494f8296 0x105c058840492bb)) (q (w 0x16fc2654979883e 0x16fe24984788997 0x8dc1a0498f86da 0x26ae1b68478932b) (w 0x13fa4d7c455131d 0x14024dac37d06f6 0x14124dfc5030702 0x26bc34149d3846e))) (q (q (w 0x267e06f899e93ab 0xe761d0839d0955 0x105a255c59b0b79 0x14b441445bd86da) (w 0x276613080ee93af 0x276e240837d08f5 0x107a4eec2970659 0x97c12a49df86ea)) (q (w 0x25fe4bf867693c3 0x16c630887ed0b61 0x184433b813d12fd 0x16c449a47ed8ba6) (w 0x1a0a2d8c6770fda 0x1a04279873d0986 0xe041bd862b0e56 0x18ae4bb83cd07e2)))) (q (q (q (w 0x3ca2d8c8ff0b61 0x1f6619f80f10fb2 0x110c1f783e90635 0xd7c1bd89788fdb) (w 0xd7c1b6897891ff 0xecc2868913126b 0x143634486870a8a 0x137431585b10889)) (q (w 0x1a2c34487ed0d0a 0x18ac22547ed8a1a 0x1a243c2868509ba 0x18ae28689770d16) (w 0x139c27189d50d01 0x24064d789009227 0x25fe1ae849312f9 0x25fc34085470ae5))) (q (q (w 0x1a2448989010d06 0x18ac220850d12ee 0x16c434247ed8fda 0x16c6344862b0fda) (w 0x16d2315c14b0871 0x1cf449547ed89ba 0xfe433f87ed0d02 0x1a141c0837b082e)) (q (w 0x111c3c2844b085e 0x143628689770d12 0x49a3f6c9c50cfd 0x1fb42e949018196) (w 0x52c0a986110c5a 0x14362d8850d0256 0x22622d8c24f0519 0x8dc1a147ed86be))))) (q (q (q (q (w 0x167c2d381ae9227 0x24ae15b833c835f 0x11ec23c80290319 0xa4c12e8256935f) (w 0x126c1b149c5852a 0x26ae24b89aa93ab 0x15024f1c0df13bd 0xb241a149e584c6)) (q (w 0x27a6206889893cf 0x22624f5c4911282 0x13fa4f6c35f0936 0x125c44c49ef899a) (w 0x27ce07b82dc93e3 0x266a4fac5410abd 0xb242b049f78336 0x107c23a829293f3))) (q (q (w 0xaf406d856113f7 0x27fe030809a93fb 0x28061af83811131 0x157a501c24d0529) (w 0x9b42a04a058562 0x282615d8560940f 0xd8418d4a0b8932 0x13743e14a0d86be)) (q (w 0x1447547c389ce 0x19ec248892706ee 0x259a507c37d141a 0xe8c1d84a1181fa) (w 0x18b407c82dc9427 0xf3422184370c22 0x11c0444a158cfe 0x53c221801d118e)))) (q (q (q (w 0x13d4103872b07d6 0x258c33b82f3142a 0x159c25f8675034e 0x1a1c24c837508e2) (w 0x1f0c45c84830d16 0x284c1d98a0f0d0a 0x25e41be831b1266 0x143450688990cfe)) (q (w 0x12840b88540803b 0x283c00e8089914a 0xecc44c897906fa 0x26da00eca0d0a1a) (w 0x130c4b98443079a 0xc6c24184910d0a 0x7434189f11132 0x1a2c506850d0cfe))) (q (q (w 0x1a0c2718687132e 0x22d44f7401d803a 0x1f0e29c8a048ceb 0x13fc28284cf13ed) (w 0x10e40a589bc918f 0x10e24b1c4430896 0x25ce221844b0292 0x13741ae896309e9)) (q (w 0x28344bb83810906 0x25cc2e94963803a 0xd74506896307a2 0x258e00e89770702) (w 0x269a4b9c3030679 0x156c295868b0ac6 0x258e286801d12c6 0x21ca4cbc4551355))))))) (q (q (q (q (q (q (w 0x25f2439c12b0296 0x156c2b08539118e 0x1a14463c8b50936 0xd74506867b12c6) (w 0x258e286801d12ee 0x744bb83810885 0x111c1f88872934f 0x269c2b082970886)) (q (w 0x10c4308842f0a1a 0x1a2c33f801d12ee 0x19ec463487392c6 0x231e4bb835d141a) (w 0x7446388730d09 0x11c0e1401d8a1a 0x140c2b384bf03a6 0xf1c22c8733099a))) (q (q (w 0x1a02286c38f0f1e 0x1a0c27088150922 0x231e295855c90e7 0x11a24b1c37108f1) (w 0xd9434089a788a2 0x269a4d5c3c30f1e 0x14f42af49a786ca 0x8b44d6899b137b)) (q (w 0xdcc3a8841e93df 0x27c620483628ea3 0x27de24e8491031d 0x1e3c3a889c90791) (w 0x2c420f49c986e2 0x27264aa83711392 0x28161af836912f1 0x15ba507c0dd11e9)))) (q (q (q (w 0x81c2784a158a5a 0x286615b833e942f 0xf1a50dc37d0785 0x37420d4a1d8726) (w 0xe9c27f4a1f8806 0x21461ec88509443 0xd8c1ef849b12f9 0x22261ef88889447)) (q (w 0x1dca512c4030835 0x157c2948565015e 0x66c2824a278836 0x1e3c48383c89453) (w 0xda44ba490786e2 0x199e1d386669457 0xd02129c25f04a5 0x8b42818a2d83c2))) (q (q (w 0x2886510897c945f 0x235a333c6671119 0xe9444b48d7892a 0x28ce24889629463) (w 0xdc420f80b112a9 0x2cc05688f4946b 0x12641658560946f 0x28ee0ca818c9473)) (q (w 0x28f624c82bb0ab9 0x283451fc1070895 0x52433d801d0cfa 0xda420184169483) (w 0x291608384429487 0x19ec00e867d141a 0xda43a887d0948f 0x41c52384370636))))) (q (q (q (q (w 0x19ec00e867d141a 0x152c4a34a419482 0x10e41d2878f0d02 0x283408384431482) (w 0x291e00e867d0cf6 0x152c283850d0b11 0x2834083878f0d02 0x143600e867d0cf6)) (q (w 0x143434188731355 0x291c27f888d0906 0xd743c786810a96 0x290421c83a51266) (w 0x19ec50681070886 0x15ba286c01d0cfa 0x26ae33f88738862 0x41c523c4390885))) (q (q (w 0x19ec00e867d141a 0x1a1c4bb835d1482 0xe24215401d8a1a 0x25de20683628a1b) (w 0x8dc2e989c70895 0x19dc33e867f0a06 0x742c686850b1e 0x292620389269483)) (q (w 0x2904221893306c6 0x1a1433d84910936 0x742c586890b1a 0x8b44d685609483) (w 0x16343428a410a0a 0x163c33b858b0d12 0x19da4d6c68b003a 0x271e00e858f138e)))) (q (q (q (w 0x111c203867b124d 0x19f433f8491138e 0x162c344867b116a 0x26b41f783f50ba6) (w 0x74345858d0d0a 0x10344e384469483 0x742c586890ab6 0x22d41fa85d31482)) (q (w 0x1a2c2c68685135a 0x7433e867f0cf6 0x271e07c8966935b 0x20425f88f91365) (w 0x98c49083c70e72 0x10e44cd855f074a 0xcdc4f7822d0672 0x269c4ba49218a06))) (q (q (w 0x10342af89b90d06 0x1a1c49089330872 0x1274340845708b2 0x15d424184910936) (w 0x21bc2c586890aee 0xf8c225814b02a6 0x19dc4d6858d0d0a 0x115e00e868b0b1e)) (q (w 0x115c28283390ac1 0x163c33b858b0d12 0x163434283e30896 0x7600e89ad0d16) (w 0x158222bc24111a5 0x103450348d3858e 0x269e2af833f1243 0x28524d6c3050fb9)))))) (q (q (q (q (q (w 0xad448a49b38af6 0x94058815e9373 0x29061b9841e93df 0x292e34e84e30d29) (w 0x80a526c2a90d45 0x136443f4a4f844a 0x294603e83c690ff 0xcba422c8450401)) (q (w 0x10d41b14a53841a 0x295e2218a55886e 0x1e5252cc131065d 0x28ea52dc011001a) (w 0x296a51dc02103f2 0x139c34a4a5b800e 0x297e03b820294bb 0x802530c2290401))) (q (q (w 0x1f41e54a63843a 0x21ac0c8820494cb 0x80c421820494cf 0x29a60e481fe9087) (w 0x140a535c2290405 0xe8c1cc4a6d896e 0x29c61f2844894df 0x8c4539c2c50685)) (q (w 0xc2c15f833e94eb 0x261e115898694ef 0xcfa53cc0ff0231 0xc2c52d4a7b8616) (w 0x2fc53c4a7d861a 0x6941c288f294f3 0x6640c8409f813e 0x2a060bf81fe94ff)))) (q (q (q (w 0x2a0e181830114b5 0x10aa542c0fb0639 0xb1452d4a878716 0x10f40924a89857e) (w 0x2041e34a8b81f2 0x2a3e0d484ac951b 0x156a548c17703e1 0x22444c49e993d2)) (q (w 0x105c4f7841e8113 0x2bc00f81629527 0x5bc10e8808952b 0x2a660578162952f) (w 0x25c2537ca6f0791 0x124453f4a9b842e 0x2a7e0c38292953b 0x812140c1770501))) (q (q (w 0x27fa550c16102be 0xcc443c49ff82e6 0xdc40278a669547 0x632552c3c9078e) (w 0x2a9e23c84810332 0x9fa461c13d1185 0x2182554c57f0b0e 0xdc42404aab889e)) (q (w 0x2abe1b2846e955b 0xd8a558c1791551 0xdc45534ab386da 0x65c12b828e956b) (w 0x2ade4e2818f02e2 0x13c255cc20f0bad 0x2af62b08abb8906 0xf1a55fc371083d))))) (q (q (q (q (w 0x5e42364ac18722 0x2b1611689729587 0x107a563c45108d5 0x81c4b84ac986fa) (w 0x99419a82cc9597 0x2712462c55f118a 0x1202566cab70042 0x116a567c0210046)) (q (w 0x2d420d4ad18806 0x23d4568848095a7 0x12345154ad186e2 0x15042ae4a2b86ba) (w 0x2b5e2bc878095ab 0xf7c4be837d0791 0x2b66248847a87bf 0x112c56dc435020d))) (q (q (w 0x2b7e25c839895bb 0x2682570c20b065d 0x79400649a18afe 0x2b96206855e95c7) (w 0x15e439f4ae7820e 0x272c2b0473f8b0e 0x2bae228851095d3 0x13742ca83d10e81)) (q (w 0x1ac03885ce95db 0x18e403385dc95df 0x1f3400e4aef95de 0x2bc61e884f48f9b) (w 0x2bce19283210c5d 0x186a57ac071024d 0x2bde356863901ee 0x1adc32180f70c45)))) (q (q (q (w 0x2bee2ca872295f3 0x18ca57ec58d09dd 0x1b2a57fc6c100e2 0x16e2580c5e7044a) (w 0x1a581c00d000e 0x206a582c21f0432 0x722583c21f0432 0x194a584c1ff03aa)) (q (w 0x196a585c00d000e 0x18ba586c00d000e 0x161c21547878f0e 0x2c462968656961f) (w 0x7fa589c38b161d 0x34003816102be 0x342d64b1582ea 0x2c660088b17800e))) (q (q (w 0x95258dca5b0646 0x2c76176856515a6 0x1142d68a350105 0x8040ff80210322) (w 0x270a58fc1b1163a 0x270e10081ff008a 0x2c8619186930362 0x2c84591c0b30835)) (q (w 0x3940a68b1f163a 0x2c6c18181b10682 0x2c7e16282bf056a 0x2c7c15a8af31371) (w 0xc8c18f868c9373 0x2c2e0088b0a963f 0x26e4590cb1f0f0d 0x442d649b9856a))))))))) (q (q (q (q (q (q (q (q (w 0x296c1918b05001a 0xb1415f82b50432 0x2bcc48a49b99372 0xbb42b28254922b) (w 0xad44dc891495e7 0x2c560088b149373 0x1d663ac83190f55 0x18fa3d5c4070809)) (q (w 0x15ec5678b25910e 0xf4443f4b278b02 0x2c9c2d286391653 0x173c3218283040a) (w 0x74c10d821d05da 0x81c14b857b162e 0x18dc2b3845b0c82 0x159432286490a5a))) (q (q (w 0x74c17645a58c62 0x18c42d28011049a 0xbf4218883a8b4b 0x6145938204962f) (w 0x2c5c30681010b5a 0x116c322863b0a5a 0x159c2b286490c82 0x1832593c6370af6)) (q (w 0x190431d80ff162e 0x190c2b38b270c92 0x74c0ec821d0b4a 0x191c31882970af6) (w 0x1ffc23545a59632 0x159c595c565164f 0x20ea596c5850b02 0x12145964b2f8af6)))) (q (q (q (w 0x61c31f81770c8e 0x2cc658c81b103fe 0x183441982fd0ad9 0x15944e180ff0c8a) (w 0x202426081e105da 0xa0c3248b310c86 0x15ec2d281ff030e 0x18c458c81b10c6e)) (q (w 0x2cc641985568b4b 0x15ec1278b338c8a 0x18ca59ac6470b02 0xabc3f987930b4a) (w 0x26e43ac82b9057a 0x2cde00886548b4b 0x2ce60d881bb000e 0x2cee2c0857b110d))) (q (q (w 0x2cde003800d166d 0xa5259ec21d1385 0x15aa59fc18501ae 0x40430b8b418862) (w 0x15ec1748b3f0caa 0x1594365852d0d86 0x2cfe2b386c70986 0x19525a1c57b1651)) (q (w 0x2d0c360807f00fa 0x814103821b0bb2 0x2cfc176828303fe 0x1fcc59c82bd0d9a) (w 0x1d6415782b9166e 0x1a9c2b386c70d9e 0x169418c89b90f26 0x7fc14182ec967f))))) (q (q (q (q (w 0x1b2410e8b3d168b 0x1a9c59c86bf167e 0xc6459b87f30f26 0x1d6415782b90b4a) (w 0xd942104b3f9372 0x11442c2858108de 0x1b2c0bb81870d8a 0x159405982950d8e)) (q (w 0x34c12682ed0ace 0x1e4c3538b39167e 0x1d6415782b90fe6 0x2cfe2d283191372) (w 0x1b144048b3b0d91 0x7fc36581870a5a 0x7640f086cd0aca 0x2ce459b86cf167e))) (q (q (w 0xae42d283190d4e 0x1fcc3ac82af057a 0x16964dc82970f26 0x1b224dcc2e303fd) (w 0xe2c3614b3f9686 0x26ce21889b2968f 0x2d260cd819703fd 0x210a5a5c3650901)) (q (w 0x2cea5a6c205036a 0x65c0fe4b4f8a5a 0x133c4044b518336 0x2d5656484a296a7) (w 0x114a5abc8b50a09 0xd8a2cdc59b0b76 0xeb408f45bb926a 0xa525acc4370892)))) (q (q (q (w 0xb1c0034b5b830a 0x2d45794b5d8582 0x2d7e176825d05da 0x2d862f5852d0bcd) (w 0x1a1a5b1c52d0e09 0x184434586891366 0x111c45c84389367 0x2d9e2b381c696cb)) (q (w 0x2da617680af15e5 0x161c2c283cf0771 0x2dae180833e879f 0x193e19f864f0685) (w 0x16b25b6c2e31691 0x10e25b7c7950646 0x111c5b8c35d06be 0x1a7c191864296e7))) (q (q (w 0x2dde1a0875896eb 0x1a5a5bcc2c70685 0x2db41a14b7b8862 0xc0c1808b1b122a) (w 0x15b25bbc75916ee 0x19025bec4c30af6 0x130c5a04b7f8986 0x79c16b864e9683)) (q (w 0x193e1918759122a 0x15ec224842f13ad 0x1a84261883f907e 0x15ec2b385650d3a) (w 0x81c16086a30b0a 0x24543ac822716ea 0xd0432783230d4a 0x2082327c7590602)))))) (q (q (q (q (q (w 0x2c6a5c0c1ff037a 0x193c5bb8219043e 0x20fa327c759122a 0x191426185850af6) (w 0x191c32486410aca 0x2c6c180833f0582 0x89c5ba8219043e 0x193c10389150eb2)) (q (w 0x106c48e80e0907f 0x20fe2b3883e96ef 0x2e0e56781890405 0x190441d84310c75) (w 0x1924177857b037a 0x2e045ba819703fe 0x2c6430681970346 0xd0c18183050602))) (q (q (w 0x1d64327883f0682 0x116c23d483f922a 0xd8a5c2c5670aca 0x80a5c3c3eb07e2) (w 0x2a645c4c01f004a 0x2e36149828d1717 0x2e3e111821d1631 0x2e4625f856308b1)) (q (w 0x157c2a0835f1295 0x2e4e26f84f49297 0x1e603a80790b59 0x2d2410180470391) (w 0x2e560cd819702de 0x2e5e274820d1145 0xd7c1ab88b512fd 0x2e66248850092ff)))) (q (q (q (w 0x7fa5cdc471082d 0x10ec4664b9d88e6 0x2e8645a8442973f 0x91412e87b71229) (w 0x2e961f983629747 0x19225d3c4910c7d 0x2ea626082ef0ae2 0xa4c03e807f1531)) (q (w 0x2d925d5c203051a 0x15ba5d6c447081a 0xf8c3214baf8af2 0x22fa3fec4db0ffa) (w 0x12fa5d8c2f90862 0x75422c85690a1a 0x13dc13683110a6e 0x18cc321833d116a))) (q (q (w 0x18dc5d8858f0b1a 0x10c42b0855f0216 0x41a286c0fb05ae 0x2ebc2864bb18812) (w 0x10c42af852b05f2 0x2ebe2b386408a1b 0x190c24184ef0986 0x10ec31c83e30ac2)) (q (w 0x2ece1e685790b06 0x249a5dac8b50111 0xe0431b8bb50812 0x162419e8792976f) (w 0x152c2b386310622 0x18dc5da853d0ab2 0xe04250819f02de 0x13bc26186410216))))) (q (q (q (q (w 0x191431f87fd079a 0x2ed632184830b1a 0x2ed45d9850d0c61 0xe04250819f0ab2) (w 0x2ece26189688a1b 0x19241f1850d0c75 0x143631b81070a6e 0x18340a587410c65)) (q (w 0x173c324858d0a1a 0xf9457384470c86 0x120c1e6863707c6 0x143631f87fd0ab2) (w 0xdda234c54b08d1 0x15662028979000a 0x22aa286c50d176d 0x126423d47418b1a))) (q (q (w 0x22ae26f85888ffb 0x13c2573ca170679 0x1ec1e34bb5842a 0xadc4b94bb787ca) (w 0x2eee15b828c9773 0x12925dec5a501d9 0xb5c5904bbf8702 0x2f0e0f088089783)) (q (w 0x1fec58c81770fa9 0xd0c11381d90666 0x7540ff47d5867e 0x8641a0841b050e) (w 0xd943ea82ad1632 0x10342038961082e 0x2f0418f863706c6 0x2dc23eac4471172)))) (q (q (q (w 0xd041568b19061a 0xc2c5b847fb8686 0x86458c82ad067e 0xadc2b047fb8ff6) (w 0x111c3fd87d4978b 0xd0a3eacbc1063e 0x1f5410f87fb8566 0x95a3eac7931782)) (q (w 0x147e131851f016a 0x2f1e1af836107ed 0x27a444c8bc98886 0x2f361c5871c9797) (w 0xa3a5e7c2630519 0x258420d851f8a3e 0x3742d64bd1856e 0x105c1be892697a7))) (q (q (w 0x2f5e02381fe97ab 0xc7c306857b0cad 0x2bc12b4bd98a56 0x19225edc293051a) (w 0x52c31d896117b2 0xc7c3ea87931782 0x192450a864697b3 0x17441fe852897bb)) (q (w 0xa341388187018a 0x191450f82490ac6 0x26343204bdf97ba 0x15ec5ee86450ac6) (w 0xc7c324843105f2 0x190c5d4880897bb 0x97c146818717ba 0x10c417c8bdf066e))))))) (q (q (q (q (q (q (w 0x18ec0a5860d0c92 0x2f043ea879317b2 0x22fc0b8857b063e 0x18ec32482f90862) (w 0x1f542bd814b0c1a 0x20225d4c31f0f26 0x7540f081ff030e 0x1edc1888bdf82de)) (q (w 0x2ea45ee8643044e 0x2f040a5860d17b2 0x18ec3c987d505ae 0x6cc0414ba9863e) (w 0x61c10181ff0fee 0x13044604bd993c6 0x2f743218bd9152e 0x52c30681530c92))) (q (q (w 0xacc58c83390c76 0x1e4c5d482b7055a 0x15ec18f8bc10faa 0xca3c9c2d70fba) (w 0x10e422647d58706 0xcc1ae835f0706 0x9ac5de80f301ae 0x8641128b190616)) (q (w 0x54419f8343043e 0xc4c31987dd0b4a 0x1e4c18f82d70f0e 0xc341858b1884d7) (w 0x1e1e03e8aa48627 0x2c623c9cbd70405 0x2e9a552c233045a 0x2e9e31787a50a9e)))) (q (q (q (w 0x2ea61f183f515dd 0x2ef616382c11631 0x15145e0c5630c89 0x2f6c170828c97af) (w 0x24544dc8b2097b3 0x6641014bdd97b2 0xd741ef4be1833e 0x2f8e24e882087bf)) (q (w 0x13ca5f2c58b110d 0x19025f3c595042e 0x4b44a24be98646 0x2fae1648924928b) (w 0x2d7400680110b91 0x15825f6c2c70582 0x2d125f7c41706fa 0xacc1568b150362))) (q (q (w 0x161c2544b45867a 0xbe407b82da8953 0x2fce038869497e3 0x2e411f852b04e1) (w 0xbe408682db0ade 0x43627287628173 0x27ba22dc35308b5 0x193c58f476386a2)) (q (w 0x27be05987aa8c9f 0x29da544c2b51511 0x53453a4a778286 0x28c61a88a3094eb) (w 0x21fa4b8c58f12e1 0xc1c53c487f8b1a 0x206e008881a94f3 0x20ea50ac58b1429))))) (q (q (q (q (w 0x6d4531483b8b1a 0x2d6e06f8b5a963f 0xe7a472c43b11c9 0x10ec4bd439f887a) (w 0x1d7e21e875e97eb 0x2e5a578c4dd15e1 0xd843e94b978b22 0x1e1e00187868fa7)) (q (w 0x2d4a54dc5951535 0x5bc5f14b5382de 0x2fde2c588cc97c7 0x25324ddc58b1375) (w 0x163c2b7494d887e 0x2fee2c684f497f3 0x7ba263c461098d 0x4c5684bfd862e))) (q (q (w 0x257e18a895e95a3 0x2e7a58bc595162d 0x13643a04b9f89c6 0xd9e1b383ce8e83) (w 0x16221e7c3170ea9 0x164c4c947558b16 0x2af62c68abc9327 0x2160428003010d)) (q (w 0x1d7a043c1751035 0x1394547431f863e 0x275e2c889d69037 0x23a2547c25f1745) (w 0x10ec2b948e989c6 0x253626e894c8ae7 0xf3a32fc54b0cbd 0xb4c4b943cf8b2a)))) (q (q (q (w 0x6144e24ba383ba 0x2fe2600cb2117ff 0x11d453f4c0385fa 0x2c544cd4c058052) (w 0x722603c50303c2 0x30260ff879303ae 0x2c52605c2ad0679 0x2e82606c2b3055a)) (q (w 0x2584251835f16e2 0x30461ae84d4981f 0x1952609c93309a9 0x285260ac00f0026) (w 0x97c1474c1785f2 0x303458a833d1833 0x21a449588089837 0x61c407820103ae))) (q (q (w 0xab44cd4c1d8406 0x140c74c1f8566 0xf042404c2184ae 0x75c128850308b6) (w 0x61c0ff8295036a 0x30961bb841e9847 0x309e0c3817b1011 0x20a614c01f0525)) (q (w 0x30442514c2b87c6 0x30a405785ac9823 0x5aa616c293051a 0x9241288b370366) (w 0x9b44a54c15982a 0x340ba815e985f 0x30ce25d845a9863 0x30d623d89db0949)))))) (q (q (q (q (q (w 0x80a54aca950519 0x54c2e74c2d985a 0x1ca261cc3d1186f 0xd0261dc715090a) (w 0x16043b64c3d83be 0xfdc221476d8b0a 0x30fe1af8361080e 0xcfa247c4ab091d)) (q (w 0x12442ae44ab983e 0x310e2178a149883 0x311603f807d0b59 0xa32623c39110f9) (w 0x98c1474c49848e 0xc4c19f4c4b8aba 0x1c442428724989b 0x31460088aa0989f))) (q (q (w 0x87c0ba8b05001a 0x442db4c538432 0x87c10c8b05001a 0x3400885c4960b) (w 0xab415b8c55800e 0x1b0262bc19b0432 0x158c2e844a98952 0x14a262dc52918b3)) (q (w 0x24c615453b8a76 0x18fc59684830a0a 0x840228177030e 0x6c460e8b4503fe) (w 0x18c41138c0d066a 0xb7c1454c5d84d6 0xc0458a817b03fe 0x89c62e87b712e6)))) (q (q (q (w 0x1eda62fc26b0c62 0x89c13586311372 0x6642b3882098c3 0xc0458a8c6118c7) (w 0x18c411387b712e6 0x2a740ff4c6184d6 0x2bca54ec1b105a6 0x140b981b1167a)) (q (w 0x102420d4c658012 0x25fc1a68363122e 0x14143b5845b08f2 0x2a742b281910a02) (w 0x6c41698c6503fe 0x2cca3b5c56702de 0x18c42c0857b0aca 0x2084241864704d6))) (q (q (w 0x2cce5de8567052e 0x317c2d283350ed6 0x3184113826b0c62 0xd0c4768c0c8ed7) (w 0x40a62fc227107e 0x7c0414c61815a 0x2cca633c2030f26 0x2cce1358631044e)) (q (w 0x31945b480ad01c1 0x317459981730362 0x317c3b585a5066a 0x7fa3b5c26b0c62) (w 0x2c64599c2e318c6 0x1edc11389730602 0x1dae13586310ed6 0xa3262ec15101c1))))) (q (q (q (q (w 0x317e0bd81ff05be 0x7fa631c17b0519 0xe9c26a4c69836a 0x25cc5998a8298d7) (w 0x1a8a599c2270f6e 0x1a8416086a51136 0x68c54e85651636 0x14142418b33052e)) (q (w 0xc8c11385810af6 0x226e0a88b210ed6 0x1a5403489cd0d2d 0x54c2ea889b07c6) (w 0x32c3b583230b0e 0x37409582271712 0x3743b583230c26 0xadc5ef489b8296))) (q (q (w 0xd0c1a0864f181a 0x6c4329464f844e 0x303414381ff0f26 0x2a761138b8904d6) (w 0x22d44b0840917a9 0x1404007807d030e 0x784603865303fe 0xc0c60e8bdf03aa)) (q (w 0x79c135817302de 0x2a743db82271712 0x2c6e3b5864f1136 0x105c1fc839f0d5d) (w 0x9ac1f783e306ee 0x1354475841698db 0x1674251835d06be 0x31b4282850312c2)))) (q (q (q (w 0xc2c30a826d030e 0x1e4c0bd8b0b0d7a 0x2c6c1138b890ca6 0x193c44d8a9d0f6e) (w 0xd226ac26b0ed6 0x317c58a4c6d870a 0x1edc58d84d50602 0x193c44d8227153a)) (q (w 0x2e2444d8c5d0ed6 0x13563b5864f044e 0x226e3b581510c9d 0x1a7434b80f91625) (w 0x184c5bd83230d2a 0x7fc0de83050d4a 0x1dac19182271642 0x1edc0d18b80953b))) (q (q (w 0x5f4101807f153a 0x5f6590822702de 0x80c54ec023083d 0x202258dc22709aa) (w 0x20845bdc2271822 0x8410081bd044e 0x31945ae8b1b0312 0x5f454187b7044e)) (q (w 0x5f63b583231642 0xf2258dc07b0135 0x2b4262ec2030b3a 0x14145bd8c5d03f6) (w 0x4416084d507c6 0x5f40dd8b6f044e 0x2c8454187b70362 0x2cca568c76b0646)))))))) (q (q (q (q (q (q (q (w 0x2b441f185050346 0x2c843b58323044e 0x1a945fa869695a3 0x1dac19186950646) (w 0x2cce3b583230c26 0x1dac1918ad10d3a 0x2b463b5864f0296 0x1145798a8f05d9)) (q (w 0x23d25bdcb210016 0x2dbc04180ff16be 0x1edc5a4819116f6 0x13543278305028e) (w 0x7fc0be876b1642 0x31aa5afc2270402 0x29fc24888ad1746 0xf8c2828503180a))) (q (q (w 0x6644104b7b844e 0x2d7c5bd8b329747 0x89c34e8ad103fe 0x226c590876b0646) (w 0x5f6590856702fa 0x89c0f38301180d 0xd7426789749137 0x1edc251859d181a)) (q (w 0x89c281889b1256 0x306a568c18702f6 0x1140414b339772 0x13dc44d8ad1168a) (w 0x226e0c2817b044e 0x6145a280451855 0x2ccc613889b0a0a 0x7fc10084d502f6)))) (q (q (q (w 0x2c5244dc22702fa 0x19aa568c3030602 0x133c26885051592 0x1edc44d8c0d0126) (w 0x61c5998c2715a2 0x89c0ff820102f6 0x5f426a876b0c9e 0x2b440bd828a9137)) (q (w 0x6c460687b705be 0x5f426a82271136 0x13541138c1a9137 0x2032599c17d02f6) (w 0xf8c041855f0016 0x2f7c6038093051e 0x1edc5998173183a 0x1dac327822703ce))) (q (q (w 0x6140bd889b09aa 0x16744ba4b3382fa 0x1aba5afc3e30a0a 0x18545af86ad17ea) (w 0x52c13586b50d7a 0xadc54b84cf09a2 0x89c0c38b33181a 0x226c0be876b0c9e)) (q (w 0x308c0eb8a969667 0x194c1498227181a 0x80c0ff826b00fe 0xa4a5afc2270f26) (w 0x2dee26a817d1666 0x30045efc523159d 0x20240498083000a 0xacc0eb82950a06))))) (q (q (q (q (w 0x193c5af8b7b181a 0x226c0be84d50ed6 0x2ccc3c9820303fe 0x5f45998943044e) (w 0x8b45dc417d89aa 0x193e24e8bc489ab 0x245426a8a8f010e 0x266a3b5c17d0fba)) (q (w 0xbb244dcaa5064a 0x2cce00580ad16ce 0x2f125afc56708b5 0xa3c146802513ee) (w 0x5f448a82b70ed6 0x2dee19285ac8ed7 0x14fa600c5670fb9 0x253c0624c0d941a))) (q (q (w 0xc946068271141a 0x2bbc0f64c0d8af6 0x13c4408c0d0c5a 0x5dc2c281a70e72) (w 0x63c3ee81731666 0x2454146828f004a 0x10c458741ed82e2 0x190431d860d0716)) (q (w 0x9c2587c6390c92 0xc9450680c50a7e 0x1340808881161e 0x7b417680f5008a) (w 0x2ccc0b8818f0af6 0xa3401287dd02e6 0x192a062c915051e 0x159406241ed96f6)))) (q (q (q (w 0x81c19f876b1802 0x940f6833d046e 0xab41478b33051a 0x5cc5478301122a) (w 0xa3c06d817d0fba 0x245415687dd151e 0x8cc43640c582fa 0x21b606d828e83db)) (q (w 0x5f411682331135 0x5f4600489b818a 0x2c3e2188a14951f 0x2dee31d860d0c8a) (w 0x2c62606c6490c8e 0x307660f8c1b864a 0x1f741a188ed0566 0x226c062817d122a))) (q (q (w 0x5f460e8914983f 0x13445234c1d818a 0x52c50688b50a06 0x5f4192867b0af6) (w 0x307660e8c1f1136 0x140432284831661 0x1f742c0857b0aca 0x15aa598c647052e)) (q (w 0x15ec2b286451066 0x130432484310c92 0x1f740a5860d1662 0x1dac0be8c1f1136) (w 0x266a3b5cc1d0c76 0x1f743b589731836 0x1dae44d80c502fa 0x1594410819917b9)))))) (q (q (q (q (q (w 0x1dac159833d02de 0x5f448a87dd151e 0x1a02062c89b018a 0x1a2a0bec63f064a) (w 0x19fa3b5c649064a 0x226e2b386831682 0x31434287dd0af6 0x2a3e0a586110ed6)) (q (w 0x2e12598c5650d0d 0x22e418d848d050e 0x120c24286810896 0x16042bd8a8f0aae) (w 0x19ec06286850fba 0x26cc33f4a8f922a 0xc144cd81950b62 0xcfc17781d90602))) (q (q (w 0x154c48a87dd0686 0x2d062428af09367 0x121433e89c90d01 0x21fc27883cd07a2) (w 0x15ec60086830986 0x16c45ec49c98b0a 0x5f2600c18317bb 0xc044cd8c0117ca)) (q (w 0x2724103833d12e6 0x16044d981530ba6 0x1dac06286850fba 0x15720beca8f122a) (w 0x1a0c2a084c31576 0x16140b985670aca 0xadc2bd8a0d0d0a 0x16c456a49b3840e)))) (q (q (q (w 0x27260b88195033e 0x8ec1808153067d 0x28344d989c91336 0x25824d9c2b70af6) (w 0xc042bd8a0d0a82 0x27243ce85b09393 0xadc4d9892b1772 0xbbc2bd89aa8f3b)) (q (w 0xcf44d686110ed6 0x1e74344817d052e 0x3143ee89150ed6 0x266c0ca8bdc9357) (w 0x24543ee81d90602 0x26ce1e8887e935b 0xcfc0a5889b0c21 0x1a143ee857b135a))) (q (q (w 0x5f414b89ab018a 0x1f7448a879d0d12 0x13c20bec76b018a 0x2584344479d8986) (w 0x5f4598852b0a5a 0x5f63ee89150ed6 0x17143c5852d1605 0x226e003800d0022)) (q (w 0x134e269805d03c9 0x121c0b383550736 0x1c4c228846b0912 0x7fc38d8177030e) (w 0x7342c285810ace 0x1ba433687210362 0xc0c10c8b4488d7 0x3c00589c2890f))))) (q (q (q (q (w 0x16142bd8bb48913 0xd541ea84ee9357 0x14cc26189ab02ce 0x313c2f387190a6a) (w 0x1c7c37286690e4a 0x14d623185850af6 0x14b4297853108d5 0x159c269839b0a6a)) (q (w 0x118c06281ff030e 0xd040a9814b039a 0xc0c0d884870912 0xacc2b2889b0432) (w 0xe6e0be82ad056e 0x1c542b38ac70e39 0x7fc0bb81871876 0x1c8c39385850b02))) (q (q (w 0x226c10c81b10736 0xacc15b82ad018a 0x40a1cdc17d0aca 0x2c8c0814463800a) (w 0x12240a581ff050e 0xc0c0d884870682 0x1702235c17d0432 0x442e285b71676)) (q (w 0xa5c0628007001a 0xe6c15982b7055a 0x440b2439b88d6 0x30d2243c007001a) (w 0x3141cd8489830e 0x11ac24382b702fa 0x21a0bec2ad0566 0x440af439b848a)))) (q (q (q (w 0x134e0ba800d08d7 0x1502297c21912e5 0xf4437c45318812 0x14b438f45358bce) (w 0x2fd438b489b8e46 0x1c8c38186f70c46 0x10c438349ab8c86 0x7d419e49ad8c4e)) (q (w 0x2a3e5f4869c9393 0x184a55dc58115d5 0x1d640a5860d0646 0x1a5a56acb21107e) (w 0x10c4598c63b0646 0x14b43514b3b95aa 0x20cc3224b458d42 0x18e25a2cb450646))) (q (q (w 0x22f62c2857b117a 0x2ed6163821f0679 0x21f25a2cb450ad5 0xe64001800b01c2) (w 0x5442b38a13072a 0xe56590883f0eb2 0x2f7634a83230c71 0x159459d857b1689)) (q (w 0x2c842b38a8f0986 0x2d163ac80c516ea 0x28d44408acf16dd 0x2dbe3ac80c5114a) (w 0x116c1ca857b1252 0x2c4c5ee8a050986 0x2a3c5988ad501f2 0x3145ba8b3b0ace))))))) (q (q (q (q (q (q (w 0x2c842b28b450eb2 0x1f44408a6697cb 0x24545f280030376 0x3e45898bdd072a) (w 0x159c5478b3115aa 0x22256acb3b1642 0x15ec4944b13881a 0x159c54784c31676)) (q (w 0x2c843ac80c516ea 0x2dbc03e88809663 0x24545028b31114a 0x116c1ca8759018a) (w 0x2d1459085670aca 0x245624189b6872b 0x18e41e8857b1796 0x2c8441f81530b9e))) (q (q (w 0xe543ac80c516ea 0x2a3c2618b4515aa 0x3145ba85670aca 0x286a1cac7591642) (w 0x20924dbc4a10702 0x20ea50dc5850af6 0xa41e44a8f8862 0xc041188b1895ab)) (q (w 0x2cc619f83430606 0x16b259dc2fd1075 0xbb23a9c8130ea6 0xe6a409c307048a) (w 0xbb25a2c22b0462 0xa3a5b7c30501fe 0xe6c1474b7581ba 0x18c25eec0250302)))) (q (q (q (w 0x2fa61358be58ace 0xa320d6c5a70359 0x169e58c839b0562 0x93450180ad05d9) (w 0x7fc10281d9188a 0x2d0c3244c018362 0x18e42e785670c82 0x2e3c3f94c019802)) (q (w 0x1142d64c1b818a 0x12b260ec01f015a 0x190426185850ffe 0x280a611c649183f) (w 0x2b3c2d68c2b81ba 0x1d62627c26b0c62 0x317613586311856 0x8c28a83f90841))) (q (q (w 0x6145ad8203047e 0x6ec2c085ad1712 0x1d643f9826b0c62 0x9ac2b286308a2b) (w 0x1ffc557841e98bf 0x5dc0c382870c7e 0x18c40de85850b02 0x1d6428387f304d6)) (q (w 0x1ffc62e851498cb 0x116c1018c4f0c7e 0x6f43ac81bb18ca 0x141c3f9826b0c62) (w 0xacc5a487f28a2b 0x111c0a98c3e989f 0x106c05989ef080a 0x30d4141828705da))))) (q (q (q (q (w 0x120c242863f12c6 0x159c22d88330aae 0x16042bd85650c8a 0x191c0628643052e) (w 0xab458c8303056e 0x22f262ec26b0c62 0x11e42e78371041e 0x155c31f848302a6)) (q (w 0x191429684c3183e 0x159461983410c92 0x9ac31885810af6 0x191c0628643052e) (w 0x6c43168641034e 0x18c418181d30372 0x18320dcc2b704d6 0x6e462e462d8862))) (q (q (w 0x21fa0dcc2ad1632 0x85c4d948bd9872 0x18ec2188b2e983f 0x18c417783090c1a) (w 0x120c5954b2f84d6 0x190459786430a02 0x5dc0c3863f17d2 0x6c40ec81e103fe)) (q (w 0x16142c082651632 0x6e43f9826b0c62 0x16b407f805c9657 0xf404683ad05da) (w 0x8040f281850506 0x5cc5c781ff0a06 0x23613586310362 0x183407f81010b59)))) (q (q (q (w 0x61414182ed162e 0x1fcc0d88b2b0c66 0x18ec2b386410372 0x30021d6c26b0c62) (w 0xeb40ff82070436 0x1fcc0d8808d0c86 0x9ac3188b2b0372 0x3fc4c8860c811b)) (q (w 0xa0c17680450b5a 0x7740ff8201030a 0x18cc2bd808d0982 0x2cac0dc87f30362) (w 0x23613586310c76 0x15ec0c3883108f5 0xbb21d6c2970b02 0x3742d681bb0f52))) (q (q (w 0x2d6c1358631050e 0x10840bb8aae8f53 0x143c1fc87a9052a 0x1ffc32285850b02) (w 0x9ac31885650ace 0x116c41983ad0c7e 0x191c2b385650c8a 0x2341cd8b190562)) (q (w 0x1fcc13586311656 0x1454322408d8372 0x23432441b998be 0x65c0dc81fe811b) (w 0x23415987f30336 0x6e65ad8bd2811b 0x2341d6c3950c91 0x2400785ac811b)))))) (q (q (q (q (q (w 0x1ea60108c288a2b 0x7fa4c8c3810ac1 0x1502557c561033e 0x81258bc24f048a) (w 0x2e3c0ff4b2b830a 0x204e0808812965f 0xbb460385650a19 0x1436248826b0c62)) (q (w 0x2cf42868289165d 0x79c28a8b19171e 0x2341d6855f0ac2 0x25e447c83768a1b) (w 0x14f429c82ed116a 0x9ac318824504da 0x124424d855f0a2a 0x16b41d6808d0ac2))) (q (q (w 0xa3c1278b26967b 0x2cbc2868be902ee 0x18c42c28581167a 0x124431f848304d6) (w 0x14361d6808d0ac2 0x1434593c7a91655 0x2c9a286c3ad011a 0x2d0a593c3ad011a)) (q (w 0x1e4c31c85cf040e 0x1f8c0c38c4500e6 0x15942a0835f0942 0x190c324826b0c62) (w 0x5cc2868b270b5a 0x15841d68be90c82 0x2c9e046855f011a 0x2fba59ec08d0abd)))) (q (q (q (w 0x14e45e9c089080a 0x169c0c38b3d0a7a 0x18c42868b271632 0x14361d6808d04d6) (w 0xeb40bd808d155d 0x2f64495450d8a1a 0x6640cf85b10b4f 0x234135863102e2)) (q (w 0xeb428687f3178a 0x15ec50b89728b63 0x23413586310b0a 0x2f1424180c50c86) (w 0x285e1d6850d0fe6 0x2c641cd830105d9 0xeb41358631142e 0x16c62d8850d0fe6))) (q (q (w 0x130c2d882e515cd 0x16142bd85670c82 0x1924046826b0c62 0x2f1424180c50c86) (w 0x14361d6850d0fe6 0x14342d8c24d16e9 0xeb4046826b0c62 0x9340468b748a1b)) (q (w 0x285e1358631075a 0x93417680ad051d 0x2b9e587863a955f 0x190a593cabb0c81) (w 0x14b417780c516fa 0x2df62968b7c967b 0xeb414681771659 0x2cb61358631011a))))) (q (q (q (w 0x13142d781ad0961 0x28542b6839d0846 0x14b413585850af6 0x190431e863507f6) (w 0xc5c32286490c76 0x18c42b385650ffe 0x2cb4245850f04d6 0x1fcc0c3863f0ffe)) (q (w 0x16b401b8b3d0c66 0x192432280250a5a 0xb84146828f0c82 0x160417785670aca) (w 0xeb4046826b0c62 0xde50b850d0c8e 0x814122801f0515 0x9ac3188185165e))) (q (w 0x3143f983ad011a 0x183417e8ae6835b 0x191428686471026 0x9ac31883ad0aca) (w 0x6b42d680c50c66 0x1ad942e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,95663820357678),(27,103915257847838),(60,932325396946477086),(66,113261375783055),(67,98968060395688),(68,9187568551774012473544),(70,12415655966),(79,70427603630808318149271692),(92,255922915839881866282870239558241706287130),(98,16174817343),(130,8154384220769223819403),(131,116562259992770),(134,3947882487389555646478),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(186,107214464712872),(190,7121285487299312214062),(198,819750800968704134),(199,1035923583082487942),(200,1035927981128999046),(214,8892145888527435423774),(215,2150183021712667094620374800023562),(220,6752310067928769839134),(225,837765199746654346),(226,1053944579064430763),(227,1053937981860438154),(228,1053944578930204810),(229,1053944579064422538),(246,1085473625686335657),(260,544997684566941737),(289,282280554095039643588122443794),(297,851282596369686674),(298,1089971177462849682),(299,1089973376486105234),(304,116560246309013),(309,516155),(320,6161743979463571816470),(359,1116998273120780440),(361,1116994424628682904),(378,563016481123033141),(393,869298643206905886),(397,918844286824349742),(398,4612167936026263920666),(399,409860003831472142),(409,8523265060698026549423),(426,14942313105852063088706),(435,3800385103691132313614),(443,1035941177416278150),(447,109413823348873),(454,269902967976462551764787347462),(458,12214837311),(459,113263389532298),(460,128656552321162),(461,842273747646120104),(463,562999986703556637),(470,12214329374),(472,13960323275),(487,508942495779250208),(493,954878033860771985),(495,1085496166949920910),(496,1058448728514674830),(514,133055135768722),(553,194621209362531),(555,4353949547791886106646),(556,16242229475),(557,16242262243),(561,85772309971079),(564,4243246590093725286470),(565,58639543853887556504600710),(579,124806650757288),(580,74962256293718160435437736),(582,14027399318),(583,2434149150677748454006948261855266),(596,510089328572931279883032059930),(597,58337607596431973335433262),(611,2535581007851665260734022372622370),(612,72542670448848202592682128),(613,14610325769466728251436),(617,810742502202335366),(618,9187564022332975931565),(646,136900606681118),(650,13087424542),(655,9039854957905986379926),(663,869297544769167533),(664,134706416476340),(666,8929151952371149840465),(669,8966135550450710519986),(680,15053083661530871676982),(684,8929260076152112398536),(697,4722897966455654572094),(715,14942159955973048975366),(716,14499591230488700059682),(717,282281160255261575416230772770),(718,136355079839911),(719,14647165183078376472610),(720,14462787851172166025270),(721,3219811),(722,12416393279),(723,616567286697478037365551661222),(724,562985691509096496),(726,80273610948638),(728,102816686727315),(729,38688024583651682276286481),(730,4722911478904609554494),(731,1035908187906162790),(732,1089951383434608754),(733,1089998117645418690),(734,15503868105),(735,1085494518957547718),(736,1080944184179867760),(737,702641815480746012),(738,1116972981198831736),(739,34156212980577554080808998),(740,1053922586415644778),(744,15705358563),(760,684627416971264024),(775,414381198463688735),(789,995412079573213345),(790,702630267588403230),(805,783706608773414958),(807,1121528811319910569),(809,837749804301860922),(810,864771402066083904),(811,4722929496600848326685),(812,927821796849270862),(813,80273610948698),(815,4722884455657577889854),(817,1085489020191482032),(819,74962293200719307437859016),(821,74962293200719307437867208),(823,837771247530205330),(824,98967590600828),(826,8892389116998013526210),(917,864786795631353905),(918,126457662546031),(919,113813011112078),(920,14094327955),(921,131956831797359),(922,33247747651866065744683025),(923,38688024583651682209234961),(924,783720353071489158),(925,38689795484596856347164689),(926,1094503917638443206),(927,4464539943539661078553),(928,563012083009781840),(929,1035930175721955355),(930,3468280637427441385486),(931,8486326530506415587462),(932,4722897969754994884670),(933,4722911480553876996158),(934,100615380738099),(935,9150666051479267770566),(936,13960339591),(937,56524071293057988377526302),(938,4612231018860868517950),(939,1058439924568932382),(940,12886392895),(941,102266795728959),(942,131956831281259),(943,3357586677029776121870),(944,136354878374007),(945,116009685147786),(946,3468402267056396263453),(947,113812808974426),(948,113812742217870),(949,11677958207),(950,4464621029225151324198),(951,4464621031426389229606),(952,28412044404924499361996814),(953,837771247731761298),(954,1035943925054292115),(955,1044962122311065775),(956,9187564043226314105007),(957,559606930624056423382736355374),(958,4722659249833994616863),(959,16174932128),(960,4722659249834732945440),(961,1085473625417785504),(962,16174882976),(963,936862534161784971),(964,707150362641645626),(965,80273610948732),(966,7121280983149728497820),(967,127007553347786),(968,1080994216724144288),(969,96768768655499),(970,819735405792378934),(971,792729753295634571),(972,869298093920985248),(973,1040432131183337622),(974,38690238422653799192395824),(975,131955691208861),(976,869293696008290350),(977,136347428249630),(978,136351656632350),(979,131955220668446),(980,101167351849095),(981,133055739748498),(982,824241204979908742),(983,1058448728581857446),(984,1597590),(985,1117025761380720704),(986,1116998272918937664),(987,1085473625686343855),(988,8658034718),(989,136352327803005),(990,127007553347726),(991,1121502420356202632),(992,1116990023025008686),(993,136905506611381),(994,828746454009012360),(995,136902151168153),(996,1085473625686253728),(997,131951596937240),(998,113261375111214),(999,121508719665298),(1000,7674777888649368436870),(1001,113813212414112),(1002,941344690761965702),(1003,131956831969391),(1004,8154330176473512747144),(1005,102266258841646),(1006,12483674175),(1007,131957099716638),(1008,1044962120432017583),(1009,1040432130981970062),(1010,126457662529566),(1011,128656685785118),(1012,85766269542459),(1013,8929061886975671803965),(1014,136905439903945),(1015,1053928081825734717),(1016,927847088032440384),(1017,12886327359),(1018,15503745190),(1019,1085481321395232934),(1020,16643981407),(1021,869295345208991904),(1022,1121523315976249510),(1023,1089999759597133854),(1024,842269899086741643),(1025,932347939015483531),(1026,4058499894839288782862),(1027,14295416979),(1028,9150670557827942449320),(1029,131957099716711),(1030,134702658117778),(1031,869295345141883022),(1032,1035930179346415643),(1033,6899906541816393212043),(1034,131957100232815),(1035,131957301846188),(1036,4611978786491785805853),(1037,486447590205251631),(1038,4243030393119402549274),(1039,4612194985665601749034),(1040,1085496168627437740),(1041,8892384587557446713513),(1042,38690090848701209583083600),(1043,8744333213820420685904),(1044,4722929496602325114972),(1045,4353954082180724908087),(1046,851282596570955932),(1047,4722929492202868924445),(1048,8596759265629327753272),(1049,136347294523422),(1050,477901681466575922854413778958),(1051,38690238458684245478793296),(1052,8633945522390900760714),(1053,563012083009683516),(1054,1103452285839441980),(1055,102816552321087),(1056,53199193063014718004224026),(1057,8633913992245169733770),(1058,433330398336668531378723717152),(1059,6530723898583773806624),(1060,1116976274834137143),(1061,596745436469367255078037430428),(1062,8892199940523017183388),(1063,9150422825756194070571),(1064,1085484072456282306),(1065,702630267386830907),(1066,1067423488820346940),(1067,38690090632502035633012768),(1068,38689795687281930933755921),(1069,38688024583653332080656413),(1070,1058448728581857422),(1071,864757652734271518),(1072,4353949569234174959671),(1073,33249260347934903160397838),(1074,4353683833214512390169),(1075,4464643520833666670617),(1076,103915594293390),(1077,96218677321870),(1078,101167352135833),(1079,16175038671),(1080,1080943079768596527),(1081,4722929496600848334877),(1082,101167351906355),(1083,9150449786876590481433),(1084,12885680192),(1085,13893181590),(1086,113813145346198),(1087,563012083009585200),(1088,127007486197902),(1089,954876934147858626),(1090,7084252354570109820987),(1091,38690090871222506590363704),(1092,132505044336841),(1093,1368199),(1094,9150670557827942711496),(1095,132506990534832),(1096,4612231018861204095058),(1097,9150449853405299318936),(1098,5030634338325459192597563023720540),(1099,995411529817456834),(1100,136905439903956),(1101,1090003059340124272),(1102,33248374904215516744073233),(1103,35667370430758769427669039),(1104,6825826766117115674646),(1105,38690090848701209583083568),(1106,1121530463741853896),(1107,508963938873507888),(1108,136901547139241),(1109,4722897969754390642735),(1110,132505044336838),(1111,106115020226720),(1112,7121280982050149761170),(1113,14295498902),(1114,132505379938498),(1115,1094477526070509718),(1116,1679520),(1117,106115221528736),(1118,477893519040591258949798723614),(1119,1103452285839310908),(1120,4722929492202801815581),(1121,4722659249284238778385),(1122,9187577530932499062936),(1123,136904768422005),(1124,133056142303399),(1125,4611978784842115702810),(1126,4722911481653858385982),(1127,127007620407462),(1128,4464404833902378024992),(1129,136904768495785),(1130,130307833176236),(1131,1085497268072095913),(1132,563012083009732682),(1133,1121528813870252208),(1134,3468253615829677195286),(1135,409860003831472150),(1136,869298094457725081),(1137,3468402267055859392543),(1138,3948017612972643049501),(1139,1085496168627806416),(1140,481939042305957930),(1141,129206845071506),(1142,1085473625619144864),(1143,3468253615829677219862),(1144,5756068777307792465944),(1145,515043509127709532471063355532),(1146,127007687565462),(1147,7674777888649368625296),(1148,114363102093451),(1149,4722897959308023545903),(1150,900821639964467334),(1151,16242057417),(1152,5571340082712265613326),(1153,28412671625748202878320657),(1154,28412671639259001760432145),(1155,1053969320358043852),(1156,1085494518957400233),(1157,869295894494970001),(1158,6862972492131779592286),(1159,1035925232752582790),(1160,851250706706759788),(1161,1085473625417711761),(1162,8596759261230609858639),(1163,1121530463809020113),(1164,4612095880082298912797),(1165,11677720622),(1166,1720455),(1167,4612095881731566354463),(1168,134706416558269),(1169,932356183674699911),(1170,106115490054297),(1171,1035943376842195138),(1172,1103452285839442012),(1173,1121502422705299632),(1174,8486331036855090659496),(1175,1094473127419174958),(1176,3468402267056396263455),(1177,1941709),(1178,16242237641),(1179,824256049930616982),(1180,869295345343209638),(1181,950360688727310483),(1182,136904701657257),(1183,1044962122311065769),(1184,136905574195431),(1185,1121502422369616022),(1186,28412044404923949471973401),(1187,72544035462848368702373950),(1188,1080992019110232231),(1189,75264561576132708304060583),(1190,508950193568473105),(1191,95668317429823),(1192,3468402267055859392541),(1193,106115221553213),(1194,15503868111),(1195,1121528814205984976),(1196,95668317331519),(1197,4612217505313207337022),(1198,4722929499351238410332),(1199,4722659247085215547417),(1200,136905573802167),(1201,127558852821199),(1202,14295441555),(1203,2914864804417272758289),(1204,4722875449008146145360),(1205,4612217503662865915966),(1206,3357573150837261385745),(1207,3948026620722459328591),(1208,562985691509030944),(1209,869297544769175725),(1210,1053956675907190982),(1211,1103503418432487618),(1212,16242081990),(1213,37782879889577333607358493),(1214,1085496168627699916),(1215,132506856513737),(1216,133606166667471),(1217,616558522649116351499340218400),(1218,1121529914053157077),(1219,869289846577012881),(1220,4722884457306845331518),(1221,9187564044875917402320),(1222,38690238422652148850843677),(1223,132506655146185),(1224,136903225057464),(1225,596758433233301061579059953696),(1226,1085473625686147217),(1227,1121529913650503881),(1228,4722911478904005312567),(1229,810743601982406702),(1230,828762948696940713),(1231,127007687368839),(1232,4280162597888548659282),(1233,106113609998385),(1234,2914864803867382726673),(1235,9187568541326168752288),(1236,1022381994384711762),(1237,1080992567255072880),(1238,1116978477884440669),(1239,8560329705972183711912),(1240,8560329705974062850231),(1241,4612194984014454849553),(1242,132506990485703),(1243,8855486620551492485288),(1244,851283145722814630),(1245,4612231017210325770269),(1246,136903493353653),(1247,132506990485680),(1248,1622039),(1249,7158129430352400441490),(1250,8929061901822569136274),(1251,27505977261037230997348369),(1252,7121289990348647784615),(1253,6825871803763126566944),(1254,28413114212497433196412942),(1255,33249408066022474269712454),(1256,3948026620171965292614),(1257,1085495067505336465),(1258,9187564044324886380738),(1259,4612231017211802509404),(1260,64079857647624576849592456),(1261,127008761258150),(1262,6825871803763126665248),(1263,15503376519),(1264,1089975025887764626),(1265,15503646855),(1266,134706416484531),(1267,1121502421899804825),(1268,136905439903965),(1269,1121529364297343197),(1270,136905439977673),(1271,133055739748507),(1272,1103497920874348738),(1273,2287666513556038475805),(1274,1121529362350801076),(1275,9187564044322335940742),(1276,136904768495769),(1277,1049465719119863958),(1278,136904701304985),(1279,4219246331805963177450369021198472),(1280,136905439715529),(1281,842273746773524627),(1282,16242041033),(1283,134706416484541),(1284,136904768413865),(1285,136904701305001),(1286,117109666349102),(1287,1040446976536535187),(1288,27505977261052074471448593),(1289,1679563),(1290,563016481593065532),(1291,9865519134),(1292,1121502422705299616),(1293,4464621031976145125439),(1294,1058460275534053515),(1295,16308953235),(1296,1085496168627699915),(1297,75264524655613069059784898),(1298,16308682899),(1299,9187577560622266204342),(1300,1085495067505270953),(1301,128656753631382),(1302,1067459226371465376),(1303,1085481872359006368),(1304,121510196502728),(1305,1121528813870399695),(1306,15503843475),(1307,127007485812883),(1308,136904701190297),(1309,100067437764751),(1310,1121530463137489065),(1311,116562125668512),(1312,13892763783),(1313,133604555956371),(1314,120960507830466),(1315,116562192859292),(1316,8486497686535857045698),(1317,1053955574717079606),(1318,9150404751430072582169),(1319,869290946491195534),(1320,936862535503962251),(1321,38689795484596856615723040),(1322,121509458231453),(1323,114362632650909),(1324,38688024583653881299591197),(1325,819754099772031030),(1326,927841586246377526),(1327,792729752825897095),(1328,1085463728873414798),(1329,1085463729074946190),(1330,932356186829086859),(1331,8486322025257252274310),(1332,70729023428980979902234762),(1333,1085463728604979342),(1334,1085496716772638891),(1335,8634008583232654786698),(1336,120960171901073),(1337,869291496448458905),(1338,106114214731921),(1339,106115020071065),(1340,8117409665079062012051),(1341,869295895300276381),(1342,7121294492848293650486),(1343,1049465169229701254),(1344,1040428282691272873),(1345,7121294495598012334134),(1346,4612167953619255418909),(1347,3948026620722459303962),(1348,869296444452053046),(1349,3357586662186302021646),(1350,62871780481830024744353926),(1351,4612194984015260254237),(1352,6161707950666083065870),(1353,108864671637642),(1354,58639691477378641496760458),(1355,9150670557827942441133),(1356,873796744135131270),(1357,4612194960923368357905),(1358,10067501191),(1359,1040432681274695830),(1360,7158124910807975280774),(1361,58033162135861123250257952),(1362,1085473625149415454),(1363,8523413684433464967302),(1364,427872754617073686),(1365,8375353297447588159543),(1366,127008761307302),(1367,6936818046012461760659),(1368,3800457151938784780310),(1369,1040448075846967490),(1370,8523413689381267292294),(1371,599232499111764944048062873734),(1372,6862837375892594237487),(1373,4280162597888548397106),(1374,75262421235841874451595312),(1375,15503843478),(1376,936862535705018507),(1377,35667370430758767548620847),(1378,1085473625619234989),(1379,35667554925223303713710118),(1380,15638012054),(1381,6530723931569323991072),(1382,599232499111764944048062873743),(1383,127008760782983),(1384,7121294495597609738408),(1385,12013715603),(1386,936862533154881671),(1387,3505174140969902538784),(1388,1121528813870399654),(1389,995410430507106461),(1390,995409330122784925),(1391,124808261623946),(1392,38688024583653881232490513),(1393,584364524697841970863217410187),(1394,136904030462136),(1396,75264192136757357949878304),(1397,4353954082181329248306),(1398,508963937799643153),(1399,113259361722383),(1400,4722875446807444717585),(1401,56826413423925238221193362),(1402,28412671625756449282711574),(1403,927843788289327131),(1404,1080966175620202523),(1405,131950053392449),(1406,4612194985665668907088),(1407,927847080649941007),(1408,8929021365024385925136),(1409,8929034874177625145458),(1410,8486371567602402451558),(1411,58640023505268317957251218),(1412,70729134154481968390389898),(1413,837768498281513018),(1414,810742502202163290),(1415,4612231017210325729309),(1416,38690238458685343916318749),(1417,75264672265609850461593800),(1418,810744701695393960),(1419,1103498469489172659),(1420,98967590600734),(1421,62871780364736984255660168),(1422,56826413423925238221193366),(1423,1085496714558021774),(1424,12483739711),(1425,10403102867),(1426,569491108162146148960187121694),(1427,70726440610051493560991774),(1428,38690238422652148045447185),(1429,824254950485901447),(1430,801697915189321758),(1431,8892141387679607865374),(1432,7121285486748013568030),(1433,56826413405907541311021203),(1434,614074783519930132753711300638),(1435,864790096045736000),(1436,58035339234529919429312576),(1437,4612194984015327404061),(1439,4868253711634366309781396288569361),(1440,38690090848697359345778705),(1441,37783101309046415134425105),(1442,7121285486199533084817),(1443,864749957629435968),(1444,101716571013289),(1445,127008760971335),(1446,6862977020473640075402),(1447,37783396492999085888364600),(1448,833262149740863630),(1449,9150670557278186635437),(1450,1117020816128934038),(1451,1085495067773780144),(1452,923341288442667156),(1453,100617260753031),(1454,1121502422503882887),(1455,16242204859),(1456,1089950282781990928),(1457,1089939837421527130),(1458,14228390044),(1459,842268799374024842),(1460,56826413423925238221193367),(1461,869297544769216672),(1462,851283146326794409),(1463,7121285483450149871763),(1464,14832705692),(1465,13490192540),(1466,101167352135827),(1467,115460935975058),(1468,1121502421899878560),(1469,8928926761944890179614),(1470,37783396492999086156800060),(1471,1053911039865626654),(1472,72846340763301508094984358),(1473,1040455770549117063),(1474,1044962120163614886),(1475,116562259886225),(1476,96768768532615),(1477,7158142941701373878410),(1478,58639691477384140665700490),(1479,1085466478122491934),(1480,1062978720112394410),(1481,4722875446807511826479),(1482,1053944579802652841),(1483,4464621031976145002543),(1484,1121528814205984944),(1485,128108608643282),(1486,8597223194668955984042),(1487,38690090857706758429335614),(1488,132505916833986),(1489,8892384582609375928487),(1490,8892285521561663324305),(1491,1085495615515713566),(1492,132505177284623),(1493,62569069330520607659778214),(1494,16442982556),(1495,12550225950),(1496,1103497921209950402),(1497,38690238422652149723619408),(1498,1121502422705234089),(1499,113813010899089),(1500,9187347846252058771629),(1501,1121502422369714342),(1502,1121502422503882782),(1503,1117024664621293736),(1504,15771516958),(1505,74962293182682366792278184),(1506,136904768495799),(1507,1080981022584717456),(1508,1080984871143850128),(1509,9187568551774146642064),(1510,1053910488633172043),(1511,1103483076057931942),(1512,1121502422571081878),(1513,75264561576132710183141522),(1514,1049465171109068994),(1515,129200737411102),(1516,8929075413172348158118),(1517,8929061902373466046630),(1518,6899911046515666509959),(1519,1094501715057696903),(1520,128104850071694),(1521,1121528814071316649),(1522,15771058206),(1523,4169459615996366561297),(1524,15771099166),(1525,136902151209113),(1526,9187532497135450030186),(1528,4611965274043233591325),(1529,7600878243190485016591),(1530,4612167953620597465117),(1531,4612231017211601076286),(1532,563013731270271036),(1533,4612194985665400274992),(1534,4058576456583313965070),(1535,73146875099735434166681735),(1537,563013731270271005),(1538,128106460790951),(1540,8744810635517526139046),(1541,869298094457921712),(1542,1117025758964318238),(1543,4949504700818358505366129376297116),(1544,74962145626768368505028776),(1545,15906717868),(1546,4929100957977402469016370397888576),(1547,4612231017210392829981),(1548,851281496925184150),(1549,1085466478121574430),(1550,85222285762590),(1551,4612194984014454988817),(1552,599232499111751435999570624679),(1553,73148645671874948109778974),(1554,1035941177415876742),(1555,74962293209700666021634215),(1557,102816619479187),(1558,55617340003333672558215198),(1559,616568195199875894979228795047),(1560,6641602578041531416710),(1561,16242204843),(1562,9150666051479267508390),(1563,106113676853264),(1564,7121168354119737008158),(1565,1117019159747502185),(1566,869291496716894349),(1567,1080981022718935184),(1568,1121530463808970936),(1569,995364245246730300),(1570,932341339932188702),(1571,113813077803147),(1572,828762948898177171),(1573,9187523484988258820246),(1574,7121271967153038532638),(1575,833266547787374655),(1576,480375143361745342276480090246),(1577,869293696008708238),(1578,1116991675178483832),(1579,7121276479000144109688),(1580,16309338339),(1581,1099011915177935026),(1583,16307970078),(1584,85772310077578),(1585,828762948696924329),(1587,7600851288121161212048),(1588,1058442681200779430),(1590,1049431082355728518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc1448365083d 0x2cbc4e1817705da 0x18c42c28581171e 0xdc28a83ad04d6) (w 0xa2e50b80c50fe6 0x121432181ad0c91 0xa2a0d6c50d0c8e 0x190c0d685670ffe)) (q (w 0x15942868647090a 0x2c9a0d6c26b0c62 0x18c42b286450ace 0x6b4596823f04d6) (w 0xa2e10785ce835b 0x275a1cec4c30c91 0x253c30683fb8862 0x191c04687f3067e))) (q (q (w 0xdc2b286450a1a 0x9ac31886490c76 0x67c61a40378c82 0xdc0c3877703fe) (w 0x6b431f850d09da 0x18c41d6856508b6 0x914146403784d6 0x3143f98187165e)) (q (w 0xeb4046826b0c62 0x190c2b380368847 0x18c40d6863f0846 0x1594322883304d6) (w 0xde13586310a1a 0x1ea41468be10735 0x6e414741ad830a 0x6b42d68423849a)))) (q (q (q (w 0x6ec0d883ad011a 0xdc13586310fe6 0xeb40468422835b 0xdc13586310376) (w 0x160446385108847 0xaa459a448b811a 0x190c2458647090a 0x80c11f82451836)) (q (w 0x16b40c287a9051a 0x1ddc31f87ff0846 0x2343a985ef035a 0x19140dd8633075a) (w 0x18c43f981bd08b6 0x20820d6c03704d6 0x61c14644239822 0x12c65ba85ac8917))) (q (q (w 0x9ac31885650359 0x74c0fa8b66835b 0x2341358631067a 0x12c2262c1ad006e) (w 0x7541808b190302 0x2341358631098a 0x12c60d68037075a 0xa32262c9590475)) (q (w 0x12c61d6808d0962 0xe6c0d885671071 0x12c401b81ad011a 0x14361358631075a) (w 0x6b40468b071859 0x14340c08515048a 0xeb4258824d0b5a 0x71a258c26b0c62))))) (q (q (q (q (w 0x12c401b816f17d2 0xf1c31c41c78a1a 0x6b4062864307a2 0xdc0e38047009e) (w 0x13c1e344b1879a 0xdc0e3850d808e 0x60c1cd4515879a 0x2cc22d7c28f0526)) (q (w 0x23413586311872 0x173c0d680c50c86 0x308c31f44b18962 0x145441b86488c7b) (w 0x190c2bd88810c7e 0x11c02781ad018a 0x18c40e381c10c82 0x18f228ac03704d6))) (q (q (w 0x190c0d383ad0306 0x71c0e081ad018a 0x317c01b826b0c62 0x31450d86428c7b) (w 0x145431c84b1035a 0x18fc48a847a8ea7 0xe6c1ce863d0ea6 0x6b406286430af6)) (q (w 0x12c41d68641036e 0x317c22d85150c72 0x9ac31881c70382 0x131419f41c1806e) (w 0xa34171863d067a 0x3141d6808d0382 0x71c0db81bb035a 0x7061358631006e)))) (q (q (q (w 0x24ac19f81950989 0x23417382e3051a 0x71c0db81bb018a 0xeb41358631006e) (w 0xde0d681c10c8e 0x191a046c233111d 0x158c32041ad942a 0x15820e3c6450383)) (q (w 0x1f621cec2c70932 0x5441a18447033a 0x13160a883428963 0xaec2434515858a) (w 0x102448e463d8562 0x10f42ff47538a82 0xbbc50a47ff8bde 0x20e62968c02906f))) (q (q (w 0x1c00680110be1 0x3400385c8918f 0x1a418f49158022 0x440038160929f) (w 0x340038658942f 0x9ac16e4a1b8022 0x13a4272870c85bb 0x1f6e3ed801c95cf)) (q (w 0xc7c593c0f70c39 0x9ac0864b2d824a 0x2cc624889ae965f 0x12ba59ac0671009) (w 0x2c9a257c1a909ca 0xe2c3074b2781fa 0x2444b891c967b 0x2d9e2a78710912f)))))) (q (q (q (q (q (w 0x11b60bc854f08d9 0x2fa6120854d04f9 0x2fbe34681a90d39 0x47c08c803f00bd) (w 0x840e48200823f 0x3f43064c018006 0x10f431c4c0781f6 0x3e430a4c118876)) (q (w 0x308e18f865a9837 0x52614c26b03dd 0x1c2db4c2d801a 0x1f6a61cc00d0022) (w 0x445814c5d9236 0x317e0338a8a9607 0x30a2632c0670219 0x31ae27281a900ce))) (q (q (w 0xf9c2824c6f8c8e 0x31ce21f83ba98e3 0xb6a63ac26b12b5 0x4d419642db84d6) (w 0xac40704c778532 0x31e600580030586 0x31ee27580711009 0xda63ec0670e89)) (q (w 0xc9401b4c7f8632 0x11c01e8ae29903 0x21c439586c895c7 0x1a740bc870c90e3) (w 0x1bd2086c1f1021a 0x1c82641c4eb09ca 0x206a642c5950b26 0x8941a0481b8986)))) (q (q (q (w 0x32261158340990f 0x492449c1731125 0x323607e8c8b80ce 0x13c2647c065063d) (w 0x141c5ed446788ce 0x324e1c4860e9923 0x325627885550ad9 0x31d264bc1bf0401)) (q (w 0x1cc4004c9989b2 0x327603e82009937 0x25c264fc07f1085 0x136c63a4ca1840e) (w 0x1ff60bf87fc9947 0x163c652c26b0659 0x167c2654ca785e6 0x167e03489008997))) (q (q (w 0x24065cc81d71041 0x207a654c3f50a05 0x9ac2c4481f8afa 0x32b61fa85049957) (w 0x112a2d4c2170b51 0x10d45c34caf87ca 0x2a6a658c44b088e 0x163c1964cb3826e)) (q (w 0x32de14d8ca6996b 0x210265cc9851169 0xf8c46d484184d6 0x32f60a5833e9977) (w 0x157a65fc1a705b9 0xb6a660c5390582 0xbe45474cc385f2 0x331e5c3844a998b))))) (q (q (q (q (w 0x1e02664c2770659 0x9ac5f84ccb8b1e 0x97c12e87b697e3 0x333e0108a7e999b) (w 0x2d5a668c5950661 0x9ac40e4cd38936 0x249615f8924903b 0x251266ac4dd09e5)) (q (w 0x25c266bc0f704d6 0x9e416c4cd9841a 0x9ac4ee427983d6 0x2ff266dc2f30b1e) (w 0x9ac13c4cdd80e2 0x12be1c584ae84f3 0xbcc65a4cdf8986 0x9e61798278996b))) (q (q (w 0xb624f9c26b13e5 0x338612082d984d6 0x21fa671c2c1067d 0xf8c2824ce5879a) (w 0x33a6164855e99cf 0x80a675c2ef1039 0x33b664781871942 0x140c28284d113a9)) (q (w 0x27541f68ba493ab 0x33be06588de974b 0x2a7c14687931715 0x9ac4c44b8b830e) (w 0x157c131894a9313 0x2e363c98b8c99e3 0x1e4c5344cf382f6 0x33d642381fe94d3)))) (q (q (q (w 0x141249fc1a3127d 0x2e4a1f9c49307e6 0x125c2b04b93890a 0x9941464cf7857a) (w 0xbcc16e4cf984be 0x33f6038831e99f7 0x2f6a67fc9dd0ac1 0x53c2234d0182f6)) (q (w 0x34160358bfc9a07 0x10d4683c8b50895 0x1244113892c9a13 0x14b43144d0b856e) (w 0x202c3864d0d8c4a 0xa6c196475d8eba 0x1c6427186f89017 0x31c624a8c709a1f))) (q (q (w 0x14125fec20b17f9 0x82c3be4d11893a 0x13642618be69a27 0x34562b187de97cf) (w 0x186a435c07d10d5 0x158c3f34d1785fa 0x346e2958bf89a33 0x34760f081d91731)) (q (w 0x298268fc07f0409 0x2b443db4d218126 0x138c26c86f69a47 0xeb419186a49a4b) (w 0x12741cd4395872a 0x13a437943ad89aa 0x11fa694c4eb1a4f 0x103458b44998932))))))) (q (q (q (q (q (q (w 0x2486490855e9a57 0x23ee2c488fb1a4d 0x65c693c19b0405 0x2fce5f9862e9a5b) (w 0x29364248a4d0be9 0x212642488770bf1 0x80a43bc4910ac1 0x80a697c22102f6)) (q (w 0x285a698c17b126e 0x3ba50bc175001a 0x2b9c2c44d338192 0x218e27488629a6b) (w 0x1bda682c20b1a09 0x175269bc4eb09be 0xa3269cc5e90536 0x1ac2ec4d3b82be))) (q (q (w 0x15cc3204d3d8d82 0x350617e877c9a7f 0x9826a1c0711515 0x2a2c30b4d458822) (w 0x188c17e87229a8f 0x188c07c87029a93 0x189c54587069a97 0x18bc40586469a9b)) (q (w 0x353e27586389017 0x4926a8c8ef0c35 0xc7c3824d5381ee 0x355e0c18bda9aab) (w 0x25c26acc067063d 0x7a62c4831f03d2 0x189a6adca910525 0x1b0a6aec6130a92)))) (q (q (q (w 0x18cc57f8d5f863e 0xd3423c4d618d4e 0x1945454d6386a6 0x359e1cd892c9acb) (w 0x30b2231c00308c5 0x3ca616c0070022 0x3f43464d459a8a 0x34ee0b18d3a9ad3)) (q (w 0x31ea427c84f0e35 0x151437c427584ea 0x35b617986fc9ad7 0x35be157824910d9) (w 0x7a211ac23518e1 0x157a0f4c3190b1e 0xbc0744319962e 0x3a62a68bc0805f))) (q (q (w 0x31c616185390abd 0x1a6b8c40f01d5 0xc1c58c4d738586 0x130c37b4d758612) (w 0x9b42af4d778dea 0x1a5414d86fa9af3 0x1c00885c29af7 0xc5c1974d7d801a)) (q (w 0x191c2a3863e9aff 0x1c00885c09b03 0x7844104d83801a 0x14e46204d858a02) (w 0x36263da85889b0f 0x14026c5c5390ab9 0x74c50b4d8d83c2 0x442a685b89b1f))))) (q (q (q (q (w 0x364652d8007001a 0x19146c9c54d0c5d 0x15342a5869a9b2b 0x365c5b386a09b2f) (w 0x36661c5894c96cf 0x323631c8c8d0bb9 0x1aea6cdc7610b11 0x221e35986b7110e)) (q (w 0x1a5a4f9c1a913e5 0x190a6cec7070a92 0x2a14383428b8516 0x1aec38d87290c4e) (w 0x368607b89669b3f 0x368e35b81a90e2d 0x369635e831f0c91 0x369e35285490e51))) (q (q (w 0x276606d89d910d9 0x36a60b881730475 0x36ae35680710c61 0x36b6324887f0c85) (w 0x1c3255ccab90d6d 0x83c2ee4daf8a96 0x2a2c3574db18dee 0x36d6074862e9b67)) (q (w 0x259a6d9cdb30c29 0x36de2f2864315f2 0x36e634685490d75 0x36ee3118a8b0e05) (w 0x1c7431489f30c91 0x301c18e49f38d7a 0x18ec32086310c1a 0x32261818c889b7b)))) (q (q (q (w 0x19c6dfc12f1515 0x1a7c2a487209b83 0x17d42a786009b87 0x8c41568c549b8b) (w 0x371e1a0833f0456 0x1ab2586c0111619 0x8dc6c14d519aa2 0x67c5e24dc98456)) (q (w 0x18a46a186fc9b97 0x1e0e15987829a87 0x2c0a6e6cd770df9 0x33e45ed4dcf97ee) (w 0x46c20780c69ba3 0x8ac19d4115822a 0x16226eac1471ba7 0x237c3784dd79902))) (q (q (w 0x37666408af50d5a 0x2bda6edc01f116d 0x3776093812300e2 0x37526efcda50e11) (w 0x14644b04dd5861a 0x378e23a8bc49bc3 0x37866f08bbb082e 0x37866f0851b12c1)) (q (w 0x37961168d8d0679 0x379e14384150901 0x37a635e80fd0e11 0x140a6f5c1e1111d) (w 0x37b6483878f074e 0x30c26f7c3e7046e 0x37540a3833f0616 0x261e0a389869863)))))) (q (q (q (q (q (w 0x28ac6eac5210e9d 0x28ae2b188f506e2 0x37c635985470d75 0x175a6f9c0550135) (w 0x48c03385df01fa 0x37c0b24df5824e 0xc2c6054df781ba 0x37ee2488bc49bf3)) (q (w 0x31526fec0751101 0x1c426e7c6711b9e 0x37726ffc5450a8e 0x261c6e74ddd9902) (w 0x380e2a587249c03 0x17a2702c54b1931 0x38262f38e078a8a 0x32043568c8d0de1))) (q (q (w 0x382e05a88f4991b 0x38363918bf70e3d 0x383e35e81a90e39 0x1d3e1b889350e9d) (w 0x1c4c38d8e050e41 0x381635d87290e4a 0x38464e2818b0f59 0x27145668ad5156d)) (q (w 0x2b560b88d56959b 0x355e15b84d51acd 0x359e6ff8e030e25 0x27d26ffce0d0e41) (w 0x9145e284a106be 0x1622701c2b7125a 0x60c5ec4e0d9ace 0xacc119833d02e2)))) (q (q (q (w 0x1c7c2a287209c27 0x35ae6b586fa9c2b 0x1c7c70bc54b0e1d 0x1bcc2a586f89c33) (w 0x255420489789c37 0x36bc38c4e1d86e2 0x5d4003846a9c3f 0x65419e446b801a)) (q (w 0x2082710c28d125a 0x5bc1198495892a 0x389646686449c47 0x1792713c64f1aad) (w 0x320435b871718ca 0x440af8bba98cb 0x38ae28d855c9c53 0x1c9a716c4df1199))) (q (q (w 0x37043834e2f919a 0x24aa718c5e90c4e 0x982719cda904da 0x21b420d80ed0816) (w 0xc444954e3581b6 0x2f6a71bc16f033e 0x30845ed4e399296 0x226c5754c21925a)) (q (w 0x1872575c71f0e2e 0x11ea71dc8ef11be 0x38fe0c18e3d833e 0x242a720cd671bad) (w 0xc0419e490b829a 0x374e1818dd29c87 0x34ea425c16f1095 0x38fa722c34f0726))))) (q (q (q (q (w 0x20ec3814e478a46 0x1bfc2a387069c93 0x1884257861a9c97 0x36341a044af8c3a) (w 0xe0c01a4d8d845a 0x2fda04cc099013a 0xc343e44e4d84d6 0x31b60d28c6c8f93)) (q (w 0x21c2497cc81125d 0x8c46e4487183ce 0x246613589189b93 0x312a4e8c43b13a1) (w 0x2bc5994c4b8562 0x251619189449667 0x31da258c2c50961 0x12746854c77862a))) (q (q (w 0x228e2c888a29a17 0x5f2727c3170e6d 0x99460c417d9902 0x117e22f848e9833) (w 0x132a247c26b1659 0xd7c669446188c2 0x9e62be82788997 0x218a596c1411961)) (q (w 0x13ac68243218642 0x334e09b8d1290c7 0x7ba63ec13718f9 0x9ac0864d0589d6) (w 0xcae18b832a821b 0x2bd242bc31510ad 0x151c5754af5887e 0x2e613580b895d7)))) (q (q (q (w 0x19d2405c0371015 0x9ac5f4435986b2 0x228e26d88a28ceb 0x132a21dc43b150d) (w 0x2b9c08644cb86ae 0x215e2c98856821b 0x2bd2543c22f1749 0x2bac3874ba5864a)) (q (w 0x75c50b4aeb8e42 0x344e1078b2e97d3 0x12023fdc2310ff5 0x18ea728c8f70972) (w 0x2a162b28631150a 0x2012729c20f1365 0x19c6894e55841e 0x395e26188a29a27))) (q (q (w 0x1ada72cc2ad16d5 0x393455c4e5b9956 0x397665586bc9c9b 0x2c3a72fcad50991) (w 0x3ec3144e6185f2 0x1abc21886149cc7 0x2dbe1268b6e9ccb 0x2052733c435088d)) (q (w 0x4cc2ff4e698ace 0x1732735c63b0bbe 0x37043144e6d8266 0x320432485eb0e12) (w 0x1c146e086249cdf 0x370664086450bce 0x18a2478c8f10bdd 0x188a738c649025a)))))))) (q (q (q (q (q (q (q (w 0x3152739c643025a 0x2c0a73ac3030602 0x23ba73bc3030602 0xc2c62a4e79825a) (w 0x39b273ec9871cf7 0x38a2736c8f1025a 0x5d40438007001a 0x7641808dcb1c53)) (q (w 0x9b4685855c9cff 0x1ab22aec2b704be 0x11742cd4e819366 0x130c40d820905ea) (w 0xbd6732883a8413 0x11760ca8e471271 0x1a243418b7d0d15 0x166e3438685003a))) (q (q (w 0x58a3d7c17b0f5d 0x262435d4939849a 0x1c3c27386f69c8f 0x395c3594e838e5a) (w 0x32ac35a86bd0d6e 0xc04181899a9d0b 0x1fd45c5499b8fb6 0x13843884e87830e)) (q (w 0x138438a4e898e32 0x108c4044e8b8e3a 0x3a3627386fc8847 0xf8c456859d0a09) (w 0xbb402280830732 0x309c0c2828309a2 0x6c40ff82010ace 0x7b43db8c0b162a)))) (q (q (q (w 0x3432613c22702a6 0x2d8c2b8856d0862 0xab419f4b638ada 0x122424383331a1b) (w 0x2452747c219043e 0x81c58285671cae 0x764180821f1b06 0x3a163ae8e849d23)) (q (w 0x3a4e22587d501e5 0x2c52255c99b0955 0x1e0c2558227115e 0xd561ea83548957) (w 0xcfc10f82191cf5 0xc2c6c143d58686 0xd0c19f821f0432 0x1e6618687989cf7))) (q (q (w 0x61c1a087931611 0x2f0c2114b099d1e 0x3a5611387b7109a 0x29a274bc0c50b11) (w 0x108e41084230332 0x3a6635a84e10d65 0x3a6e37f84e10e01 0x80c5c48bdf0529)) (q (w 0x108a5efc227030e 0x89c3db8e95061a 0x3a562b185650fb6 0x1a0434184850f39) (w 0x1a0634286890d16 0x181274ec2071c82 0x39c43054e739ce6 0x3a867348e409d3f))))) (q (q (q (q (w 0x1a0673482070d02 0x5f42cdc9530b35 0x1a063408ea1003a 0x2bf24a9c4331429) (w 0x159c34044c7898e 0xfec30f46818aca 0xd943b787110ece 0xfec3b6870c87f7)) (q (w 0x17821fdc3cb06ca 0x130c45186f31686 0x1bd45a085e28ecf 0xfec3b3876d8e1a) (w 0x1c5461d8ac687f7 0x359c1fd87270e3a 0xf2c4bd86f687f7 0x1c0c228846f06ca))) (q (q (w 0x1c8c38b870f0c46 0x40c02683fb0e3e 0x5dc0fc81f505da 0x359c1cd8b75051a) (w 0xfee10380370eba 0x1bea237cce5078d 0xbb4026846f1686 0xa342e281f903ea)) (q (w 0x17a41cd8b5b16ea 0xfec39487210e36 0x14bc103821f066e 0xfee0a581530d02) (w 0x2dd42e48b7d0b71 0xbbc40182e116b6 0x1dbe2618b628ecf 0x2c0a3b6c2ef0eda)))) (q (q (q (w 0x25ee0bd891516fa 0xa8c2ab4ac7851a 0x254c1e88215098e 0x178c296848506ce) (w 0x1c3430186f50c42 0x1dbc38c86610dba 0x1db44bd81fd00ca 0x359c3b38ac705be)) (q (w 0x2f62151c2ef0eba 0xa8c338836782f6 0xa3411f8aea8547 0xa8e1518d8302f6) (w 0xc0415183671ce9 0x54c0a583fb067a 0x39d2151c6810a5e 0xc0410f87a11d22))) (q (q (w 0x79c151833f0686 0x360a151c17d0d02 0x81c58289151cae 0x27021b3c219043e) (w 0xa8c2c443fb86ca 0x159c2b28d670eba 0x1d74720859a8547 0xad4436824f1d3a)) (q (w 0xe6a263c75d0546 0x131c2cdc52f02f6 0xad443680db0526 0x3082151c5670546) (w 0x1e82263cbdb032a 0x3a121b3c1e706ce 0x198615182071ace 0x1a063928e470e25)))))) (q (q (q (q (q (w 0x1986151875d0cc2 0x1ae435b8b7d0d69 0x359c3ae858904d6 0x1d7472e476785de) (w 0x1d9c340476d9ace 0xa8c3ae833d0eda 0x2d3c35946618cc2 0x9ac35e86b90d6e)) (q (w 0x359c151875d0b12 0xa8c7028661052e 0x1a063558cf28cc3 0xc343b3ce650ae1) (w 0xbbc3408b0b0edb 0x1ad42618367067a 0xa8c3ee826b0d7a 0x1dbe1858cbc8d03))) (q (q (w 0x228e26182071145 0xcf4177830b0ecd 0x1ad426186811146 0x1624151826b0d7a) (w 0x31d435946818eba 0xa8c3ae86810e2a 0x228e0a5861e8d03 0x15b417782f9067e)) (q (w 0x1bfa2aac5470aaa 0x13c24a9c82f0862 0x130c2a386b30aaa 0x15562a3870d040e) (w 0x130c451c9531145 0x1acc38685550686 0x1d7434085470e2a 0x151c72d45558546)))) (q (q (q (w 0x1d742aa86818e1e 0xd9c48645558546 0x155415682a30eba 0x141c17b820886cf) (w 0x130c2a38c950cba 0x1acc3868b050fb6 0x81c1b385470e2a 0xab433082a30eba)) (q (w 0x10cc2b542098aaa 0xf4c1aa42f78a66 0x130c17f816709de 0x85432886a90d62) (w 0x185417b87671cae 0x12140a9814b0bae 0xab458581cd0986 0xbbc3b641cd8566))) (q (q (w 0x8243ae81cd0682 0xacc1568b0b0986 0x1d7463a82a30aaa 0x73465586b4839b) (w 0x1d7472e82a30eba 0x32ac35941cd8546 0x736151875d039a 0x187a10ac5471145)) (q (w 0x85435942f792a6 0xbda10ac4c30a8e 0x8541a08c39061a 0x1c54359870d0986) (w 0xa8c10481cd0a8e 0x7362aa82b3055a 0x1a02104c5471955 0x736151875d039a))))) (q (q (q (q (w 0x85631389ad105d 0x1ca43908c750d75 0x130c10a86ba85ef 0x85639487210e36) (w 0x81c3ed84671035 0x1aec0a5834307aa 0xbfe39487210986 0x1f6a1aac0670c8d)) (q (w 0xd041038c5718de 0xc344c385e90296 0xbfc15682b318aa 0x1aec38d82f7042a) (w 0xa8c3ae81cd0e26 0x85641b833c839b 0xbde5c881f7078d 0x21f43a880dd1c89))) (q (q (w 0xf3435682f7071e 0x1acc26d84f515e2 0x1acc24284c1040e 0xbfe296856b0d6e) (w 0x175c4868e65042a 0x1ae46b381cd02a6 0xa8c35986b709b6 0x175c73282fe842b)) (q (w 0xc4412f892d044a 0xd0c6e881d9032a 0x73435c8215067e 0x9ac70642158546) (w 0x2c4437f42ff842a 0x136c38883678c3e 0x112a17fc21505fe 0x21cc38143d387ee)))) (q (q (q (w 0x226c1eac62305f2 0x7342b1821505fe 0x1c8c3a58714842b 0xa8c10a86bd04d6) (w 0x1ae42968886842b 0x8541518d67052e 0x359c72d8d6718ea 0xd9c35942158546)) (q (w 0xf5435b42ff8e22 0x85417f84db1136 0x136c4c442158546 0x1c8c38a86bd0e4e) (w 0x158c151821505ff 0x54c6db4215839a 0x5c468043678256 0xc3410c833c87ab))) (q (q (w 0x2c2c6518c388867 0xc3418584c7043e 0x52c6b3833f0686 0x1d2a233c2a3042a) (w 0x1acc58587990fba 0x8540a58d671956 0x119c15982ad0546 0x136c3cc8c3889df)) (q (w 0xab415984ef0e66 0x119e10a814b08ce 0xd0c73d830b098d 0x131e151814b067e) (w 0x360c0a58799128d 0x9ac26382ad0566 0x359c10a84670d6e 0x158c15182ff0546))))))) (q (q (q (q (q (q (w 0x136c7064215839a 0x1aec13587210e26 0x7342b182150546 0x173c4d98638839b) (w 0x2bbc09386410516 0xa8e4668b02842b 0xa4c0bb82e11069 0x2bbc10a80cb051e)) (q (w 0x1d3c0958c8102a6 0x39a40e6856708b6 0x81c488833c842b 0x174c29684c31686) (w 0x74343867d02a6 0x116c3a782150d06 0x375a10ac1cd0ace 0x854393868b0a8a))) (q (q (w 0x394c38c42159cd2 0x16242a28e091ad6 0x116c3a78c8102a6 0x5f60be801c85ff) (w 0x5f464082ff1c5d 0x39a40e68567042a 0x38546eb8684842b 0x2e2a10ace69042a)) (q (w 0x12243fa82b31c7e 0x159c22d8215030e 0x15146e04215839a 0x1f6c26f890d05ff) (w 0x22aa233c21502a6 0xacc56a44c785fe 0x1ae4296851089df 0x14ce13585810d7a)))) (q (q (q (w 0x2f5c35c88ef0c49 0x155622d85890a8a 0x155426e8d510f4d 0x2a6411f807d0a66) (w 0x2a7c14687a90196 0x12ec3f181ff0672 0x1fd4244844f08b6 0x13bc0958467030e)) (q (w 0x1792233c1cd042a 0x54c57c86431916 0x1adc135812b0fb6 0x3ec05c8bda8a67) (w 0x1c0c19983390862 0x122422d84bb03fe 0x1adc3118533030e 0x85427784670e46))) (q (q (w 0x36b205cc12b039a 0xa2c2e7863907a2 0x3a042eb42158c82 0x175c62f86ae8667) (w 0x37544aa44678c2a 0x28ac06f87d107ba 0x2bbc247453386e2 0x36f423385330aab)) (q (w 0x1f6c3ee812b02a6 0x73405c85630aca 0x17ac10787348a67 0x1c8c707864902a6) (w 0x158c40a87dd0a66 0x14ce05c85650fb6 0x2e2c291821f1869 0x174e0c387f5051a))))) (q (q (q (q (w 0x1e4c2918df70529 0x174c15983390912 0x73405c8533030e 0xdb445c83d28173) (w 0x13240c1819f08fa 0x1fec15143d38686 0xd0c0ec8c8107a6 0x2e419f83011cd2)) (q (w 0x7342b3845b0e9e 0x266c11883d28547 0x1d3c1518343067e 0x2e40e6856708b6) (w 0x375c63d8d6a8547 0x181c096862487a7 0x1d3c1e98e2488fb 0x14ce3ed845b102a))) (q (q (w 0x1d3c7228dfd1bed 0x19765bd86488ca3 0x14cc3288d3707a6 0x62c12f8c1916ea) (w 0x1f746e8831102ee 0x7641518e5f0fb6 0xcfc1a182ef040e 0x190a151c0b9039a)) (q (w 0x26cc38c4215842a 0x16242a28e091ad6 0xc0c6e743d3840e 0x1c221e9c3d30682) (w 0x14ce37e85eb1b32 0x8546ff83d30e3a 0x320473482b3055a 0x116c3a782a302fa)))) (q (q (q (w 0xf4e0e680b90ace 0x32041e98c891b9d 0xab405c8e6902fa 0x2cba1e9c2a30566) (w 0x286c585865180e2 0x81c1158661922a 0x1ec44598b868d03 0x1ac6143841e8d17)) (q (w 0x19723a5c37108fe 0x1924318860d05f2 0x131e2638dfe8cbb 0x34dc3a58b730949) (w 0x2c2c7308b0c8ecf 0x1ae23b6cd7d1606 0x285430386251cf2 0x1a2c0658447085e))) (q (q (w 0x8ac1a082ef0896 0xacc15a82ad0eda 0x1d9c32e84c71c5e 0xacc1e987db0fba) (w 0xa8e05c81cd0546 0x17f21e9cc7b0d59 0x377409686030ca2 0x130c31143d387a6)) (q (w 0xf4c30a8621095e 0x32c65789f31b7a 0x33e46d4828f02ee 0x76418882491ade) (w 0xcfc1a182ef040e 0x28aa1e9c7db0ac6 0x12be1b8847f050e 0x123c199c3330d69)))))) (q (q (q (q (q (w 0x131e6de8aef18ca 0x39b4263848f1571 0x1922263caef1b7a 0x14ce391871d0a66) (w 0x4b44e644c7898e 0x194630a85f70d5e 0x1943288b270251 0x1a2c06580df0132)) (q (w 0xd0441681df0896 0xad41568dbd0d02 0x19463ed87dd0566 0x182c3848e711a85) (w 0x12bc26386510c92 0xacc3ee8b73094a 0x15943ed83d3056a 0x2e40e682a30ac6))) (q (q (w 0xb8c0ea882c8547 0x3a3c1a1834103fe 0x73405c82a3030e 0x17244d985c08173) (w 0x10144cf80150cb2 0x4cc4b342a39cce 0xa8c37e860b0bd6 0x2dbc08a80f50202)) (q (w 0x8ec10a81db03a6 0x81c15982ad11c2 0xcfc0be8c810682 0x380418285670296) (w 0xab4159817d1902 0x116c3a7814b067e 0x159c2b28e69060a 0x2e208ac0b9039a)))) (q (q (q (w 0x38b438c417d8296 0x2bbc6408333165e 0x393410785e68547 0x1f6c40a82a30667) (w 0x20543a78dff1c5e 0x4543ed8c8108b6 0x2efc3a542a3839a 0xdc43a784b90786)) (q (w 0x399c45c85ba898f 0x7c232ec7f50b77 0x320432e81770666 0x34dc6408dff0fb6) (w 0x397c15184c715de 0x4540be87db09de 0x2842199c1cd0172 0x182c2f587090266))) (q (q (w 0xccc35e86490dfa 0x397c15a82a3098e 0x7340be8c8109de 0x2c62151c1150fb6) (w 0x2c0a199c3131a1a 0xd0c1858dc91c5a 0x131e4c384ef067e 0xab45818e2d1b05)) (q (w 0x32041518987098e 0x1f6c05c81cd09de 0x30a2151c17d022a 0x1322263c6bd1c1e) (w 0x241a22ec34308ba 0x12bc2528bbf06ba 0x2ca435644af8ac6 0x245232ec6b50bae))))) (q (q (q (q (w 0xd8a340c30d165e 0x31c2908b590b7a 0xa1c06e8c350fea 0x107c45c8ab2818f) (w 0x399c06385bd8f62 0xad4156865d0d02 0x117415984af15de 0x31e3ed81cd0ac6)) (q (w 0x83c2f18cdf0bbd 0x12bc0638ab91b62 0x7342b1845d0566 0x83c26340c78fb6) (w 0x2bbc40a80c70bd6 0x158c22e82b3095e 0x31aa063c7db039a 0x17941868341040e))) (q (q (w 0x31c35b87171b06 0xab415984af042a 0x7342b187db08ba 0x30c4043828c818f) (w 0xcfc06f80dd0616 0x261c3fd84af1456 0xc2c103866088bb 0x131e4c3833f0686)) (q (w 0x2c3232ec9a3165d 0x19c448a8a1b19be 0x131c1568b0b1b06 0x1fec4c3833308ba) (w 0x5f41518563018e 0x2e40e681150fb6 0xacc10f8b8a818f 0x7fc0a58e8e822b)))) (q (q (q (w 0x122405c845b0976 0x7340c387f5022a 0x1e4c6fb40b9818e 0x174c14a8b090672) (w 0x5f622a85230aca 0x1fd408a84890172 0x2e60e680c7030e 0x54c063ce530bd1)) (q (w 0x31c38d42a38df6 0x1bec34487210ace 0x371c3fd8e74818f 0x1c6c3a782a3018e) (w 0x1a24390856708b6 0x3dc1aa8124818f 0x54c31386470bd2 0x1aec135812b0296))) (q (q (w 0x7343948689018e 0x4cc09242a38172 0xd54304864701fa 0x9ac72f85e9056a) (w 0x1c1c39480c70d76 0x2e40e686890546 0x3f4135812486ab 0xad615a8e3488bb)) (q (w 0x1c422e812d0c12 0x1aec3138caf0df6 0x39f405c86470e0e 0x13bc15183551b8e) (w 0x1a2439481cd018e 0x83c63740c78172 0xf4c25786508547 0xa8c2f481530ff6))))))))) (q (q (q (q (q (q (q (q (w 0x1c842b1871b0d76 0x159405c86890e52 0x1fec73e81cd018e 0xa8c2f481531b8e) (w 0x158c2b2871b0d76 0x2e43908689018e 0x4ac18f8646818f 0x1aec38380651d1e)) (q (w 0x30cc2b387e303fe 0x4540c38c3508b6 0x73406380b90dd6 0x61c08a8c3502fa) (w 0x73405c86eb018e 0x31469a801c8173 0x31e05c85671ace 0x5f605c8d671d2d))) (q (q (w 0x18fc37f8d590d65 0x4ac0be84e90bc2 0x73606387db02a6 0x111a151c2ad14f5) (w 0x191432482f91886 0x1bca1aac6310c1a 0x5f427484eb0efe 0x31c3ed81cd0172)) (q (w 0x39d46868c54818f 0x2bba0bec78311da 0x7360328ba90f7a 0x3140a982ff0b11) (w 0xf8c47b42ff8172 0x37bc1e9c371155a 0x116c06382ff1906 0x740a580b90ace)))) (q (q (q (w 0x191217fc0b9018a 0x117631286b91aa6 0xf4e22d83d31905 0xdc41f18e511159) (w 0x13ac1e98c8d095f 0x73422e85451d2e 0x2e406380c502a6 0x52c17f87db0256)) (q (w 0x191c0e68d4c85ff 0x1a240a58153018a 0x2e4063812b05fe 0x131e2a28e9685ff) (w 0x384c4768e591606 0x23b472c891509ca 0x1172277ce130ace 0xad40e68e6d119a))) (q (q (w 0xd5606284ef06aa 0x23cc28181e31059 0x8dc1f983f50686 0x39b409241e3932a) (w 0xf4c257863915ee 0x78c0e6835509d6 0x31470984ef056a 0xd5605c80c705fe)) (q (w 0x286a1e9cba90895 0x2c0c26384eb0efe 0x384c1aa87c90546 0xd5605c80c705fe) (w 0x5f415a81e31c61 0xa8c62a417d8172 0xd54323817d0f92 0x384c17f80c5003a))))) (q (q (q (q (w 0x212a063c0b9018e 0x34d20bec1710566 0xc7217fc0b9018a 0x1c34359861f1022) (w 0x158c17f85470e2a 0xbfe06385650fb6 0x52c6cf43558296 0x15943ed856306aa)) (q (w 0x7844164355818e 0x8dc1fa83430a06 0xbfc3238e31132a 0x31c2b287db018a) (w 0x30e217fc0b906aa 0xa8c5858c550412 0xd543c182ff0f92 0x158c2b287db15ce))) (q (q (w 0x1902104c0b9018e 0xbfe3068649150a 0xbfc1aac48f08cd 0x4ac3ed8153039a) (w 0x11760a58563018a 0x73417f8e6d06a9 0x158c71182b503c6 0x78e062845d0fb6)) (q (w 0x3f40d4865d05b9 0xccc48a8b0d07a6 0x78c3e482a31616 0x159471187db08ba) (w 0x2e406385630412 0x78e27186f2818f 0xcd456882e118c5 0x2e40638227184e)))) (q (q (q (w 0x82447684aa8413 0x82606381e70172 0x303215ace8d0e29 0xa3c17780cb024e) (w 0x33341568c0b00ca 0x2d4c25b8b150402 0x5f440480c50ad2 0x82405c80c7044e)) (q (w 0xacc1ea43338256 0x133c6fc8b1486ab 0xd5440483330ad2 0x2e406382270412) (w 0xccc51684aa8667 0x79c10483551012 0x82605c80c7044e 0xd8c199c3fd0835))) (q (q (w 0x1ec45aa8505091a 0x2a5c2688c09050e 0x159474a84230566 0x89c0f382090ac6) (w 0x20a104c0b9018e 0xd566198aad159e 0x5840418403141d 0xd04049835517be)) (q (w 0x2c545f481d50a06 0x1e4c08a8b8b055a 0x61c0ff87f50406 0x2e406382270412) (w 0xd3c04083ca8173 0x31e004834d001e 0x191a08ac99d1259 0xd563218209964a)))))) (q (q (q (q (q (w 0x23c430681390b9d 0x136c35943d39cda 0x9ac4b344238d6e 0x12be10f834288bb) (w 0x131e6038b270c75 0xd9a277c0fb0875 0xd9e35b826b0296 0x174e31f88ef0c3d)) (q (w 0x38ea233c4670c61 0x6c450b46518196 0x1c8426d87128cbb 0x1a060bd87928cc3) (w 0xbb23a5c073192d 0x3743a347678612 0x31fc353476d849a 0x77440b47f584d6))) (q (q (w 0x1f41008b91078e 0x16da408c1bf0726 0x3ba40bc5c109b6 0x2d44e2481b817a) (w 0x1d450e4835852a 0x21ce2b28d669097 0x3092443c4110239 0x18a44dc40506be)) (q (w 0x1384363406387b2 0x1cc53048a38d8a 0x16dc27085c89157 0x226e44d841a9167) (w 0x2232340c2230d01 0x25d41e1835d074e 0x23c61798bf891c3 0x2436111817b03fd)))) (q (q (q (w 0x244635984e70d59 0x1c3249dc0b51275 0x21441e141e383c6 0x138427386f4928f) (w 0x138432041e383c6 0xefc1cb49538c7e 0x212e1f3884a92f7 0x1d36196874d05b5)) (q (w 0x26763218a9b0b9d 0x304431d843f0de1 0x37c20f8373087f 0x26b63f48ad69347) (w 0x327a4e0c4c3172d 0x66c32e49f3830a 0x18fa32ec203040a 0x1922507c6ff087a))) (q (q (w 0x2902508c709087a 0x135c5c84a1d81be 0x16b421e865a89af 0x28b65b889489457) (w 0x29860a58bc51776 0x29ee381843d0c85 0x19fc3578d130bbd 0xf0a33fc43d0e02)) (q (w 0x1241e44a85820e 0x10f44d686ae9567 0x26b61068a111b7a 0x2a161fe84151509) (w 0x52c0a9867f1b79 0x2acc542467f9236 0x21e2542c415001e 0x2a124d6c67f135a))))) (q (q (q (q (w 0x2a1600783fd020e 0x1f403a867f02a9 0x26b448d4ab9887e 0x10342948289040a) (w 0x295c55c81050872 0x110c22583690256 0x3c06d850d082e 0x2a1450885630aca)) (q (w 0x10fc4d180dd1456 0x314c3cb800c935b 0x14ee124853a8f2f 0x1e5e33f880f0f2d) (w 0x285a55cc5371149 0x1e4c100817b0366 0x21e439f82070e56 0x1caa3cbc12b0f2e))) (q (q (w 0x21e439f82070f26 0x14a414482850f1a 0x111c21a840d07a6 0x14ec55c87f90f2e) (w 0xf7408384170782 0x174454289ad07ca 0x1ffc2b285631422 0x10fc515800f14f6)) (q (w 0x14ee4d180dd01b6 0x2942395c333020d 0x14941b187470722 0x28ac20d87b107fa) (w 0x1ec44d1872b143e 0x14ee21f853b10f6 0x19fe33f89c110f1 0x1cfe380843d0c81)))) (q (q (q (w 0x11a23cbc43d0bbd 0x15e42b54469890a 0x1c1421e8644935b 0xd341a783c29383) (w 0xd441a6841694a3 0x3c0098a2a950b 0x1ce44138b90958f 0x15a41c988110796)) (q (w 0x12144d185830af2 0x110c1f283cd141e 0x209e29d843f14f6 0x20444138415156d) (w 0x28ac4d0873f0ace 0x41c50783f907fe 0x268c563843f0886 0x14ec4e08a110a5a))) (q (q (w 0x83c3cb828a904f 0x246c27a828b94f6 0x15e42b487979022 0xf3450784850b06) (w 0x28ac21f844307ca 0x209c20d89a301ba 0x1cfa413c53b14f6 0x284441385671766)) (q (w 0x12142bc8443079a 0x2e42413ca0f14f6 0x1dd4499883503f6 0x23ac1e3836301ba) (w 0x1dd62b38a31080e 0xe4c5c884c11359 0x106c06e8a2b0a1a 0x275c39f852d0eea))))))) (q (q (q (q (q (q (w 0x2b1c4138a11085e 0x29ec4e08a051346 0x28aa475c53b087e 0x101c20d80dd0f2e) (w 0x23ac1e683e5020e 0x10bc50889d70e7e 0x160c2bc8485104e 0x10fc4e08a7b141e)) (q (w 0x1e5e4d18ac70a76 0xadc48d83cf10f1 0x15a471c8811052e 0x111c095853d14f6) (w 0x106c06e8a2b081a 0x281445280890812 0x1e5c3fc853b087e 0x40402848279346))) (q (q (w 0x340aa81b700b2 0x25a42418a09178a 0x209c2b3873f0986 0x36c1de83c11456) (w 0x105c1e683e501ba 0x14f422184470836 0x2844044840d0812 0x28143cb87f9114a)) (q (w 0x15e4507843f14f6 0xfda29dc53b1346 0xebc33547979402 0x209e4708369111a) (w 0x1ce628180910e71 0x37ca475c11d02a9 0x1d400689a1845e 0xac40aa8a2b135b)))) (q (q (q (w 0x258406e80db06fe 0x101c206841b0abe 0x12743bf89750872 0x21bc473849b14ae) (w 0x2ade1f189a3158e 0x27924ecc2bd13b1 0x5544b08d0b0a36 0x140c048803313b2)) (q (w 0xd845098933078e 0x127424d8a57156e 0x2b1c1f1882711ce 0x14ec437877f1346) (w 0x25844ae87f893b3 0x13042668439081a 0x14341c98155097e 0x37406d8a2b1096))) (q (q (w 0x270452b87750836 0x27642b18459140a 0x28443bf886f085e 0xf8c4d18579158e) (w 0x984148453b8a76 0xa4629d843e84c3 0x1bc430d88c10d59 0x2a4c0b28aac8a77)) (q (w 0x1243bac371146a 0xdc41e4834f1097 0x276614889a30f1e 0x1aba29dcd770a75) (w 0x276421f49e59536 0x27641f1843e93b3 0x2b5e0958970956f 0x25543a78de70abd))))) (q (q (q (q (w 0x258414b8aa2960b 0x143c29687f90abe 0x12e4532891b0516 0x4ac582844f08b6) (w 0x1dd4223841f07f2 0x270450889551c3a 0x161c2bc8371158e 0xa4455b89a30afe)) (q (w 0x143e4ec843f07ca 0x25522c3c3f91351 0x10fc1488a350f56 0x2604083450f8a1e) (w 0x10fc14889a3158e 0x2b52148c50f13b2 0x54443c450f927e 0x19d606886748f57))) (q (q (w 0xa44317843d0d2d 0x130c4128a0e887b 0xe4c3a887749347 0x26a63a7878f06a6) (w 0x15fc3a7858712a9 0x1ffa2c3c43f1382 0x10f414e829b0f56 0x111c4ecc5570f57)) (q (w 0x283c242857f0af2 0x2704508852d0b0e 0x110c1f18a7b0ff2 0x3940704587887e) (w 0x107c2af80251547 0xdc470e8a35155a 0x246a55bc43f0522 0x10f40bb81790cba)))) (q (q (q (w 0x158414b8aa90ad2 0x32c1e089690906 0x102429e841b082e 0x130c55b8a0f114a) (w 0x10f42bc873f08b6 0x29ec1e68a011422 0x25a621f8a85020e 0x38400f84b91101)) (q (w 0x2adc20f855f01ca 0xa441b88e1d146a 0xa2c45344b9887e 0x120c4db8be11236) (w 0x10f2145ca7b087e 0x285a453ca0f1562 0x246c53381b51a5a 0xa2c2b08297114e))) (q (q (w 0x32c1e083bd0522 0x14f420d8417123a 0x25a425c88a50812 0xf341f28a85020e) (w 0x110c500844710de 0x2b1a145c43f0b0e 0xe443ba44b98012 0x1fe22c3c78f120e)) (q (w 0x283c55c84c3104a 0x29ec1fe89551422 0xf341f183dd020e 0x160c2bc873f0886) (w 0x209614584b9087e 0x1d443c783930ee9 0xa2c2b18824914f 0x1e3c1d289068517)))))) (q (q (q (q (q (w 0x10fc14583e3104e 0x20944eb8a7a904b 0x27043fc842f0e7e 0x2252413c28b1422) (w 0x10bc2bc83e3114e 0xa2c25c8a110a5a 0x112a44ac43f0ff2 0x14b42bf857913b2)) (q (w 0x29ec50784851422 0x209c44a87f91352 0x241e4e0843f140a 0x1ffc43c84b11d25) (w 0x10f414b829d0536 0x255450784850aae 0x41c44b8407081e 0x241c1eb844107ca))) (q (q (w 0x14b4413889514f6 0x15fc2bc8a051422 0x1fe425c843f0516 0x15e42ab47ff9382) (w 0x19fc48d48278afe 0x2a64294467f8e7e 0x1e1c51584030836 0x174414885650cfe)) (q (w 0x12143d588270a56 0x10fc3ff8587141e 0x12e4508882514f6 0x112c21f87510ff2) (w 0x28444aa89a28cff 0xf8c0838a7b07fa 0x15e439f867f079a 0x1fe425c843f0b06)))) (q (q (q (w 0x160c44f467f8ffe 0x1ffa3d5c43d0afe 0x206a33fc67f0ac6 0xcc0aa80d50586) (w 0x140c0088229044e 0x1fdc3c388d51456 0x295c145844b0522 0x19fc21f87510972)) (q (w 0x12743d587879236 0x1cfc50789c108a2 0xa2c4f48a7f0906 0x12e433f87510b0e) (w 0x22923d5c291087e 0xa2c3d587f99626 0x12e433f87510b0e 0x160c56147ab887e))) (q (q (w 0x22b41b287870afe 0x1274507843d074a 0xa2c4738a7f0906 0x12e433f87510b0e) (w 0x289a2bfc291087e 0xa2c14883fd081a 0x130c49447878cfe 0xd8c2bf8a7b114a)) (q (w 0x161c2e887ab0f0e 0x10fc21785790ea2 0xa2c25c8a110cfe 0x14340e145798e7e) (w 0xe941d78567097e 0x10342a0836302e6 0xf1c39c84be8387 0x11b22bfc3a5075e))))) (q (q (q (q (w 0xd8c203841706ca 0x10f42c1891b0afe 0x116450787510896 0x120c21f8579114e) (w 0xa2c25c867f13d2 0xebc17b8502887b 0x29b40ff457f874a 0x8a44ff4583844e)) (q (w 0x160c0aa82cd00f6 0x3940708c6d0016 0x101c206841b0abe 0x127421e857f06c6) (w 0x112c14889e914fe 0x12e44538a570516 0x19fc21f85790ea2 0x22221ec5790ac6))) (q (q (w 0x10f4452840d0ac6 0x10fc1458579114e 0x2dc221ec67f0972 0x1d440704579828a) (w 0x2814521887b0af2 0xa2c148844b087a 0x25544524291887e 0x41c21ec407081a)) (q (w 0x15fe1f1857987ba 0x10fc25c867f0522 0x2a6c346428b8516 0xa4634f86a50baa) (w 0x17a43448e530e41 0x10fe37d87290e36 0x30d225cc065165d 0x10622c1c15f02d2)))) (q (q (q (w 0x674018436f86de 0xcc20cec505070e 0x346c2ad4419949a 0x157c3b985288b0f) (w 0x231233fc53707fa 0x29445114689940e 0x1cfe0ca8be28e73 0x1dce598849108f6)) (q (w 0x1e1e4c283fd124d 0x124429e82cd0ac1 0x14a23d5c941127a 0x111a3ffc407081a) (w 0x257c305481b94aa 0x209e0dd8a66904b 0x105a43cc3990795 0xb4c416489586f6))) (q (q (w 0x1af244fc3430682 0xca419887e90f82 0x8346e18e5a8f83 0x81c1008815003a) (w 0x1d6e1458c850eb6 0x1622453c5490d39 0x212434745898516 0x1ca418e86269093)) (q (w 0xc7430948c58e36 0x1c8a483c6a50d3a 0x1c2248dc5910b16 0x24a638e86fd0876) (w 0xdec2ad8519082d 0x81c3e0493d8702 0x4ac49985030f83 0x1f043c9495f8882)))))))) (q (q (q (q (q (q (q (w 0x10e420384170b3a 0x4ac2b281e712be 0x1f06220856311ce 0x1b024afce630e11) (w 0x1b0c30b86c709de 0x137438b49698d4e 0x1fa419449a39a4a 0x26a672487008653)) (q (w 0x26a24e0c1a91a09 0x26a614589290852 0xbfa4ebcc051525 0xa2c06585631c76) (w 0x1204499888c85ff 0x105c20385210872 0x4ac17f49d996e2 0xbfe2b28b210f9a))) (q (q (w 0x1af435d85490ea9 0x1f3464182ff0d1a 0xa2c2b185651642 0x15242c5857285ff) (w 0x1e542e4878b0b8a 0x22344ef86590cb6 0x100c20384391266 0x1d565b885630836)) (q (w 0x2444ffcc090a05 0x9c17f88430106 0x159459089d90eaa 0x11042b188e713ae) (w 0x4341948afe85ff 0xc84359410d9642 0x4360868dab0d1a 0x8a40aa8d730105)))) (q (q (q (w 0x4343ed8843043a 0x157c10382970672 0x249c49985190a06 0x1e1c4c5849d0872) (w 0x158c47389d705fe 0x11040958b710aca 0x2094352410d8516 0xbfe3f48c8517f2)) (q (w 0x18e432088bd0c85 0xa2c103812b1c76 0xbfc4b481530a66 0x5cc0e48201040e) (w 0x14a43ff852b0a86 0x106c0658a9901aa 0x57c1bb840308ee 0x10bc4218a931116))) (q (q (w 0x15940958b710ac6 0x1d6c42b42ff821a 0x202c5938907118a 0x241a194c7e9190a) (w 0x10fc593891b1332 0xca44b48153042a 0xbfc3e681cb102a 0x2c840958563085e)) (q (w 0x72e145810d0aca 0x1ad435e8bf50c29 0x85631886af0d5a 0x321417fc48f1015) (w 0x158c2b282150fd2 0x7c20f43298516 0x54c041843f8046 0x72c032832912d2))))) (q (q (q (q (w 0x15942b1842f042a 0xb720e5c10d0256 0x2c9c665820d1b46 0x275c42187cd1b7a) (w 0x1fa4590812b0b0e 0x150e4af89288653 0x331436743298652 0x1b2430b86c30d8e)) (q (w 0x1d6e1458e3a8eab 0x19043068cc50c85 0x32c3ad48258c76 0x222c0af84030836) (w 0x4ac2b285631086 0x22f42aa87cc917b 0x2c840958563104a 0x54c299828b0aca))) (q (q (w 0x15942b183290eaa 0xa2c24788248653 0xca403285430a67 0x1852194c12b0ac6) (w 0x1abc35686b511ca 0x72c19485558c62 0x15942b1842f021a 0x35ec4b38d38821b)) (q (w 0x123c57787db0f82 0x202c59385651642 0xa2c09587e90b1e 0x69c08284388397) (w 0x2ddc194c2dd080e 0x202c59381cb029e 0x159409587e90b1e 0x89c0e241cb8016)))) (q (q (q (w 0x24cc082850303a6 0x5445bb84070872 0x150a0e2c00b0882 0x10bc0e289690396) (w 0xbfa0e2c5650ac6 0x72e14587e90b1e 0x107c1138c050f25 0x5440a980e1010a)) (q (w 0x150a17fc00b0006 0x19417f89690396 0x4ac2b2842f038a 0x716220856311ce) (w 0x146420f8aa30abd 0x158c4c5892706ee 0x72c0e282148397 0x15942208b710ac6))) (q (q (w 0x716086800b0006 0x32c20d83f91351 0xa2c3f48b271c76 0x72e2b188250256) (w 0xa2c4d4842910a5 0x25a40a88b7707f2 0x2c2b2842f0396 0x150c2b18825164e)) (q (w 0x1c220e5c563085e 0x192438e86fd167a 0x7140e5821485ff 0x4362b28563021a) (w 0x107c292859d0529 0x2cf432d41c58836 0x37c2d685c90cb2 0x149444582948397)))))) (q (q (q (q (q (w 0x158c0e5841b0f5a 0x301c21d41cb943e 0x158c31d86390c82 0x71406582159c76) (w 0x5520e2c28b0256 0x107c543896101b6 0x249c1bb800d0a32 0x1e1c4c587c3093a)) (q (w 0x11042b188e70006 0x2dc42b188e7038a 0x10bc08681cb0882 0x162c2c68720838b) (w 0x32c194841a8a4b 0x1fa429980651c76 0x158c4128b270aca 0x149405c43298516))) (q (q (w 0x146c53045338516 0x1d542998de112c2 0x4ac0e585630652 0x10bc0e28543085e) (w 0x10bc2aa810d0ac6 0x1902086c5650ac6 0x158c31d863913a2 0x714328841a838b)) (q (w 0x2d94203841706ca 0xa2c086844b079a 0x4dc09885cc8397 0xafc6c684868653) (w 0x12c43ff8e9308e2 0x35419489691162 0x10bc0e281cb07a6 0x103c1e685650ac6)))) (q (q (q (w 0x106c49388b9112e 0xfd4203841706ca 0x4345b28b710896 0x14ec2c686f6838b) (w 0xa2c71d88248397 0x268c4e7453b85fe 0xa2c30d861d0c42 0x180c4c685fe8ca3)) (q (w 0x1eb6412812d1ce6 0x1940388a4f0fb5 0x11dc0e581290516 0x1eb406a88b10ffe) (w 0x149432881310eaa 0xd94065853b1642 0x2094593842f0aca 0x1ffa0e5c28b0ac6))) (q (q (w 0x156c238867f015e 0x101c20d84170aca 0xfdc0e5854288ef 0x22e42b1842f038a) (w 0x105c20d844b079a 0x2dc4203892708ee 0x7160868b65175a 0x158c2b282150aa9)) (q (w 0x72e1fa83d30516 0x186c30e843b0c41 0x20942c68b270f5a 0x72c29d8e9f1ce6) (w 0x32c2aa81c501b6 0x112c5b284070836 0x15942b1842f021a 0x7160f18d9a821b))))) (q (q (q (q (w 0x295424d897f0f76 0x158c220814b11ce 0xa2c2b28b21021a 0xbfc08684351a0e) (w 0x18ca0e5c563085e 0x85632185cf1536 0x17743608d7b0b51 0x152438d443b8dee)) (q (w 0x1ed430782910716 0x10ec4d185891b3a 0x37d43e642918a4a 0x14e41668b950877) (w 0x158c1be85610ab6 0x11de14585651642 0x222c00f88430875 0x105c20180e10006))) (q (q (w 0x32c52a829108ee 0x5142b28b21085e 0x4340a58149042a 0xa2c2b181cb0256) (w 0xa4621782908877 0xa442ad837d14a9 0x10ec20d841f0a32 0x4ac0a58149042a)) (q (w 0x1594590810d0ac6 0x34fc31c42918396 0xa2c498443b8c76 0x148423c81c488ef) (w 0xdec49e84170a4a 0x159459085630702 0xa442258a550516 0x17aa0e2c1cb021a)))) (q (q (q (w 0xe2c47141cb80d2 0x192438e86fd0e12 0xa2c2b1842f038a 0x153c3dd8572838b) (w 0x239c359814b0936 0x10d445a897f0f0a 0x295435e86b50d5a 0x175c06889048523)) (q (w 0x5140a486a70bee 0x14ee145812b0296 0x24f435d85490ae5 0x1adc2c6853b0896) (w 0x1ad435e8a550522 0x18c434686af0d5a 0x15942b18b21038a 0x360421d41c5821a))) (q (q (w 0x162446f8e4a8523 0x32c3dd81e30522 0x2954564849b0926 0x4ac220814b11ce) (w 0x33bc384429184d6 0xa4452a8ac90c92 0x22d422588e70256 0xfe423b4291886a)) (q (w 0x10ee46f80cb0836 0x177c3818a9b0d85 0x52410a843b8876 0xa44217812b0296) (w 0x17ba2a1c563021a 0x36c10a8633027e 0x123449e85cf0172 0x190c52a8b870b1a))))))) (q (q (q (q (w 0x39aa10ac28b086a 0x14cc1fc843b08ee 0x123449e841701b6 0x8545c383f706f6) (w 0x10d421785430896 0x43414881c5086e 0x158c21782ff0ac6 0x1fd42cf85d6842b)) (q (w 0x4ac0a581491592 0x10d445a878511ce 0xa461458a550c62 0x5243538c1f0bad) (w 0x11e46f842ff8296 0x14cc29087f50ae6 0xe041bd893d082e 0x1adc2c682ff0896))) (q (q (w 0x1ad435e8a550522 0x71410a86af0d5a 0x4362b28563021a 0x338a0e2c28b1b11) (w 0x4c430e42158616 0x4b431942918c76 0x17b217fc6170bf2 0xa2c4a8443b826a)) (q (w 0x150e453871a8a43 0x4322aac1350d7d 0xa2c655410d950a 0x167e1fc839e8ae7) (w 0x25022d4c0d111bd 0x3284281460f8a72 0x19fe1198b788ca3 0x1eb636084e30d8d)))) (q (q (q (w 0x1ed638084e30de1 0x1f06114818713fd 0x198a3e6c1a919b9 0x139c36246638752) (w 0x139c37f47f58d82 0x153c34b480b8de2 0x214e24e8a08904b 0x229e36685470d89)) (q (w 0x22f669289a30de9 0x17a2462c3f10895 0x153c34e48e392ce 0x2bc337470d8e1a) (w 0x239610b85e08cdf 0x1b22436c2bd10d9 0x190a483c58d0b1e 0x52c225492996fe))) (w 0x24ce06886129263 0x24f6387854f0d3d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,95663820357678),(23,55616823422429918951276689),(27,516126),(49,72845492303143909704466573),(60,932325396946477086),(66,113261375783055),(67,98968060395688),(68,9187568551774012473544),(70,1085497266461483177),(76,435805674616520401644369838214),(79,70427603630808318149271692),(92,1116998822741934174),(98,16174817343),(99,113812541128848),(116,129200602669086),(130,8154384220769223819403),(131,116562259992770),(134,16309264590),(138,8486331036855090684078),(143,544755279439118145865691332752),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(186,107214464712872),(190,8892199940522950074524),(198,819750800968704134),(199,1035923583082487942),(200,1035927981128999046),(206,596757224307841808043638653062),(214,9150148073741452017694),(215,2150183021712667094620374800023562),(220,6752310067928769839134),(224,16308322334),(225,40712516295937263239256385321847767214),(226,74960485185556821607710782),(227,7651278878),(228,1053944578930204810),(229,648586521364127759),(230,1085494513453359119),(241,128658297176175),(244,2535593382718844513869897874538527),(246,1085473625686335657),(260,614087777443074428932444323870),(266,1121502422235349149),(282,1085494517682217105),(289,282280554095039643588122443794),(297,851282596369686674),(298,1089971177462849682),(299,1089973376486105234),(304,64079857665644473118539925),(309,516155),(314,35968457975834282608156703),(316,309520977762821076142776508458),(320,6161743979463571816470),(325,95),(328,85767947296801),(337,869295345544462493),(346,126457662636143),(359,1116998273120780440),(361,1116994424628682904),(364,32989308665898),(365,32989308665882),(366,32989308600346),(378,56220806559243337013362746),(379,584378731421040985658298343599),(383,864776900563173409),(393,869298643206905886),(396,9187433414645045977267),(397,918844286824349742),(398,4612167936026263920666),(399,409860003831472142),(400,463901001410535438),(404,702640711069343775),(405,4722659249834531618863),(409,16309198998),(426,614090803520804293638116278302),(428,1085496718383546573),(435,8855306452374054109263),(439,115462211027079),(443,1035941177416278150),(447,109413823348873),(454,269902967976462551764787347462),(458,1491007),(459,113263389532298),(460,128656552321162),(461,842273747646120104),(462,136904701386921),(463,562999986703556637),(470,75264524651099022729601203),(472,13960323275),(487,508942495779250208),(489,85772108693537),(490,8929061902373466005673),(493,954878033860771985),(495,1085496166949920910),(496,1058448728514674830),(505,1085494517279621265),(509,581655),(514,133055135768722),(524,614073271218727776875710906400),(529,1080990366889271354),(537,869295894897729693),(541,5756068733877083168796),(542,9187559534128256377032),(543,1171591),(553,194621209362531),(555,4353949547791886106646),(556,16242229475),(557,16242262243),(558,2914851293618390646801),(559,297137347494716228791800496162),(560,277331515939561726010775109666),(561,10470252679),(563,56220806644783689098453024),(564,36574249303446723677143110),(565,98967590600871),(566,4058752127206894788655),(567,62569364289242712597422128),(571,414381199000559647),(574,8928926776787827171359),(579,124806650757288),(580,74962256293718160435437736),(581,1040432681274720431),(582,14027399318),(583,5755807521800093687822),(586,8892384612846214152361),(588,1121523314097201318),(596,510089328572931279883032059930),(597,72844901899247160209948718),(599,869295894897696928),(600,12953395353),(604,644073574545883183),(610,106115221553305),(611,10469466139),(612,72542670448848202592682128),(613,136905372541104),(617,810742502202335366),(618,9187564022332975931565),(619,72544220182532472010277034),(631,3948017612972643278877),(646,114363102224523),(647,8929264587446643253417),(650,106114684625049),(655,9039854957905986379926),(656,414381198463688733),(658,136355549028477),(663,869297544769167533),(664,134706416476340),(665,1117024661936726141),(666,8929151952371149840465),(669,56220991170780567198687263),(673,1117021362663121002),(680,15053083661530871676982),(682,878307482668359705),(684,8929260076152112398536),(686,75264524470952838343073969),(697,70376663924795),(700,9187559534127987941570),(703,1121517817277571266),(705,614090803558139176332473483398),(707,9187523452546557943868),(708,70376663924798),(715,14942159955973048975366),(716,14499591230488700059682),(717,58337570707452373815910567),(718,136355079839911),(719,950328246959071261),(720,14462787851172166025270),(721,3219811),(722,12416393279),(723,616567286697478037365551661222),(724,3357573164031870754841),(726,80273610948638),(727,8523238036351483216022),(728,102816686727315),(729,38688024583651682276286481),(730,4722911478904609554494),(731,1035908187906162790),(732,1089951383434608754),(733,1089998116437098653),(734,127007821398166),(735,1085494518957547718),(736,1080944184179867760),(737,702641815480746012),(738,1116972981198831736),(739,34156212980577554080808998),(740,1053922586415644778),(744,15705358563),(745,69518990471411017923690518),(760,684627416971264024),(775,1121529914053157045),(789,995412079573213345),(790,702630267588403230),(798,1121521114201645228),(805,783706608773414958),(807,1121528811319910569),(808,72846488431801645016768544),(809,837749804301860922),(810,864771402066083904),(811,4722929496600848326685),(812,927821796849270862),(813,80273610948698),(814,6899915548466227757198),(815,4722884455657577889854),(816,1117024664419237999),(817,132505983885488),(819,74962293200719307437859016),(821,74962293200719307437867208),(823,102266997989527),(824,98967590600828),(826,4243016880121228550169),(831,1121528811319795872),(832,1085468127255666827),(836,75264561450009378614943896),(837,114909703749777),(856,108864067788967),(902,1053968768856678506),(917,1094489622309257366),(918,126457662546031),(919,113813011112078),(920,14094327955),(921,131956831797359),(922,33247747651866065744683025),(923,38688024583651682209234961),(924,75264524655613069126918348),(925,38689795484596856347164689),(926,1094503917638443206),(927,1121528814071259303),(928,563012083009781840),(929,1035930175721955355),(930,3468280637427441385486),(931,8486326530506415587462),(932,4722897969754994884670),(933,1058442681200550027),(934,3712052378168065885318698760405018),(935,9150675063626660593871),(936,13960339591),(937,134706416222343),(938,8855491103256975245371),(939,1058439924568932382),(940,12886392895),(941,702593979610554390),(942,131957100691567),(943,3357586677029776121870),(944,136354878374007),(945,116009685147786),(946,3468402267056396263453),(947,6899884019420209848474),(948,113812742217870),(949,11677958207),(950,8486344547653704114310),(951,106115221594269),(952,28412044404924499361996814),(953,75264524655623515695136942),(954,1040445326396309638),(955,1044962122311065775),(956,9187564043226314105007),(957,559606930624056423382736355374),(958,4722659249833994616863),(959,16174932128),(960,4722659249834732945440),(961,1085473625350676640),(962,16174882976),(963,75264598474115110978257090),(964,707150362641645626),(965,80273610948732),(966,7121280983149728497820),(967,127007553347786),(968,1080994216724144288),(969,96768768655499),(970,819735405792378934),(971,75264561576121164908560528),(972,869290946961080477),(973,1040432131183337622),(974,38690238422653799192395824),(975,131955691208861),(976,869293696008290350),(977,136347428249630),(978,136351656632350),(979,131955220668446),(980,101167351849095),(981,616566985868164850988013240472),(982,1053955575388168256),(983,8670811988390934077609),(984,1597590),(985,1117025761380720704),(986,128656685785178),(987,1085473625686343855),(988,8658034718),(989,136352327803005),(990,127007553347726),(991,1121502420356202632),(992,596757829619333361351267836049),(993,136905506611381),(994,828746454009012360),(995,136902151168153),(996,1085473624679514269),(997,131951596937240),(998,272379150323336681868933586975),(999,121508719665298),(1000,7674777888649368436870),(1001,113813212414112),(1002,941344690761965702),(1003,131956831969391),(1004,8154330176473512747144),(1005,102266259095598),(1006,12483674175),(1007,131957099716638),(1008,1044962120432017583),(1009,1040432130981970062),(1010,126457662529566),(1011,128656685785118),(1012,85766269542459),(1013,8929061886975671803965),(1014,136905439903945),(1015,1053928081825734717),(1016,927847088032440384),(1017,12886327359),(1018,1035941176878686272),(1019,1085481321395232934),(1020,9187568551774012547272),(1021,869295344739156113),(1022,1121523315976298665),(1023,1094498969097773234),(1024,842269899086741643),(1025,932347939015483531),(1026,4058499894839288782862),(1027,14295416979),(1028,9150670557827942449320),(1029,126457662529626),(1030,134702658117778),(1031,869295345141883022),(1032,8855495627750747005067),(1033,6899906541816393212043),(1034,131957100232815),(1035,8855473063568490938479),(1036,4611978786491785805853),(1037,109964183208093),(1038,517946946456313882),(1039,4612222008912633413674),(1040,1085496168627437740),(1041,8892384587557446713513),(1042,100063544926298),(1043,69520134529876093897367686),(1044,4722929496602325114972),(1045,4353954082180724908087),(1046,851282596570955932),(1047,4722929492202868924445),(1048,8596759265629327753272),(1049,136347294523422),(1050,8929174493463661822102),(1051,851249057170874460),(1052,4612231017210392879133),(1053,563012083009683516),(1054,1103452285839441980),(1055,102816552321087),(1056,6494042121949904592922),(1057,8633913992245169733770),(1058,433330398336668531378723717152),(1059,6530723898583773806624),(1060,9150449851754151936057),(1061,8523328118790129049734),(1062,8892199940523017183388),(1063,9150639005139001606187),(1064,1085484072456282306),(1065,136905372393641),(1066,1067423488820346940),(1067,544971292731113504),(1068,38689795687281930933755921),(1069,38688024583653332080656413),(1070,1058448728581857422),(1071,864757652734271518),(1072,4353949569234174959671),(1073,355820107844632593),(1074,4353683833214512390169),(1075,4464643520833666670617),(1076,103915594293390),(1077,932341341543014539),(1078,136901480038553),(1079,16175038671),(1080,1080969473349263407),(1081,136354878414967),(1082,101167351906355),(1083,136905372786872),(1084,8634008583782410600586),(1085,13893181590),(1086,113813145346198),(1087,563012083009585200),(1088,127007486197902),(1089,954876934147858626),(1090,7084252354570109820987),(1091,74054823978158554413744268),(1092,132505044336841),(1093,1368199),(1094,9150670557827942711496),(1095,132506990534832),(1096,4612231018861204095058),(1097,1116998273120706712),(1098,14094573769),(1099,121509726716039),(1100,136905439903956),(1101,8929260072849483382918),(1102,33248374904215516744073233),(1103,614076597019353569527541760152),(1104,6825826766117115674646),(1105,1053968769527701568),(1106,1121530463741853896),(1107,1117019164310954048),(1108,136901547139241),(1109,1085463728873414795),(1110,132505044336838),(1111,106115020226720),(1112,7121280982050149761170),(1113,8634112134683976319087),(1114,132505379938498),(1115,1094477526070509718),(1116,1679520),(1117,106115221528736),(1118,131957100494959),(1119,1103452285839310908),(1120,4722929492202801815581),(1121,4722659249284238778385),(1122,13490192529),(1123,810742502202212376),(1124,133056142303399),(1125,4611978784842115702810),(1126,4722911481653858385982),(1127,127007620407462),(1128,4464404833902378024992),(1129,136904768495785),(1130,130307833176236),(1131,1085497268072095913),(1132,563012083009732682),(1133,1121528813870252208),(1134,3468253615829677195286),(1135,409860003831472150),(1136,74962293200719307437891782),(1137,614061785242629139148117893146),(1138,8486150854381987700785),(1139,1085496168627806416),(1140,481939042305957930),(1141,4462605538603907146411177665495180),(1142,1085473625619144864),(1143,3468253615829677219862),(1144,563013731270271035),(1145,515043509127709532471063355532),(1146,127007687565462),(1147,7674777888649368625296),(1148,114363102093451),(1149,69520835262925175679074351),(1150,900821639964467334),(1151,16242057417),(1152,75264524655624065786445995),(1153,28412671625748202878320657),(1154,28412671639259001760432145),(1155,131954281291901),(1156,1085494518957400233),(1157,869295894494912657),(1158,1085468127255675049),(1159,1035925232752582790),(1160,1035941176476033082),(1161,1085473625417711761),(1162,1053941280395296874),(1163,1121530463809020113),(1164,562999985160208413),(1165,16107184249),(1166,1720455),(1167,4612095881731566354463),(1168,1121529362954821816),(1169,932356183674699911),(1170,106115490029721),(1171,1035943376842195138),(1172,1080992561818869790),(1173,1121502422705299632),(1174,8486331036855090659496),(1175,133602676686911),(1176,13960224925),(1177,6715317421416456069143),(1178,16242237641),(1179,824256049930616982),(1180,7158178974346951868550),(1181,116010826260627),(1182,1080990366620901488),(1183,1040455771153162409),(1184,136905574195431),(1185,1121502422369616022),(1186,3468235600881277681689),(1187,8892285520462017511618),(1188,1080992019110232231),(1189,75264561576132708304060583),(1190,508950193568473105),(1191,3357663238223441420305),(1193,128658296397854),(1194,15503868111),(1195,1121528814205984976),(1196,95668317331519),(1197,4612217505313207337022),(1198,4722929499351238410332),(1199,85770228949019),(1200,136905573802167),(1201,127558852821199),(1202,14295441555),(1203,2914864804417272758289),(1205,4612217503662865915966),(1206,3357573150837261385745),(1207,3948026620722459328591),(1208,562985691509030944),(1209,869297544769175725),(1210,1053956675907190982),(1211,1103503418432487618),(1212,16242081990),(1213,941364485930737802),(1214,1085496168627699916),(1215,132506856513737),(1216,133606166667471),(1217,616558522649116351499340218400),(1218,1121529914053157077),(1219,106114483200145),(1220,4722884457306845331515),(1221,9187564044875917402320),(1223,132506655146185),(1224,136903225057464),(1225,596758433233301061579059953696),(1226,1085473625686147217),(1227,1121529913650503881),(1229,7121294488450246623278),(1230,72540862402156670342135838),(1231,127007687368839),(1232,72845455256518530608226440),(1234,2914864803867382726673),(1235,9187568541326168752288),(1237,1080992567255072880),(1238,596749970715936040035852312712),(1239,8560329705972183711912),(1240,8560329705974062850231),(1241,4612194984014454849553),(1242,132506990485703),(1243,8855486620551492485288),(1244,851283145722814630),(1245,4612231017210325770269),(1246,136903493353653),(1247,132506990485680),(1248,32341680539510592244146190),(1249,7158129430352400441490),(1250,8929061901822569136274),(1251,27505977261037230997348369),(1252,7121289990348647784615),(1253,6825871803763126566944),(1254,28413114212497433196412942),(1256,481935193277063238),(1257,1085495067505336465),(1258,75264524556531677361733805),(1261,127008761258150),(1262,6825871803763126665248),(1263,15503376519),(1264,1089975025887764626),(1265,15503646855),(1266,56219662807054924290195473),(1267,1121502421899804825),(1268,136905439903965),(1269,1121529364297343197),(1270,136905439977673),(1271,133055739748507),(1272,1103497920874348738),(1273,70729798237272470224715911),(1274,1121529362350801076),(1275,9187564044322335940742),(1276,136904768495769),(1277,1049465719119863958),(1278,136904701304985),(1279,72846414644858892733243558),(1280,136905439715529),(1281,842273746773524627),(1282,16242041033),(1283,134706416484541),(1284,136904768413865),(1285,136904701305001),(1286,117109666349102),(1289,1679563),(1290,563016481593065532),(1291,98967590625448),(1292,1121502422705299616),(1293,927840490828922958),(1294,13893034119),(1295,16308953235),(1296,1085496168627699915),(1297,75264524655613069059784898),(1298,16308682899),(1300,1085495067505270953),(1302,8855486620552431722652),(1303,1085481872359006368),(1304,121510196502728),(1305,1121528813870399695),(1306,15503843475),(1307,127007485812883),(1308,136904701190297),(1309,100067437764751),(1310,1121530463137489065),(1311,116562125668512),(1312,13892763783),(1313,133604555956371),(1314,120960507830466),(1315,116562192859292),(1316,8486497686535857045698),(1317,1053955574717079606),(1318,1116992773347090489),(1320,13960339651),(1321,38689795484596856615723040),(1322,121509458231453),(1323,114362632650909),(1324,38688024583653881299591197),(1325,819754099772031030),(1326,927841586246377526),(1327,792729752825897095),(1329,1085463729074946190),(1330,932356186829086859),(1331,8486322025257252274310),(1332,8633913992795529773222),(1333,1085463728604979342),(1334,1085496716772638891),(1335,8634008583232654786698),(1336,120960171901073),(1337,869291496448458905),(1338,106114214731921),(1339,106115020071065),(1340,8117409665079062012051),(1342,7121294492848293650486),(1344,1040428282691272873),(1345,7121294495598012334134),(1346,195),(1348,869296444452053046),(1349,3357586662186302021646),(1350,62871780481830024744353926),(1351,4612194984015260254237),(1352,6161707950666083065870),(1353,108864671637642),(1354,58639691477378641496760458),(1355,9150670557827942441133),(1356,873796744135131270),(1357,4612194960923368357905),(1358,10067501191),(1359,1040432681274695830),(1360,7158124910807975280774),(1362,1085473625149415454),(1363,8523413684433464967302),(1365,8375353297447588159543),(1366,127008761307302),(1367,6936818046012461760659),(1369,936862535571259531),(1370,8523413689381267292294),(1372,9187573055373639852232),(1373,4280162597888548397106),(1374,75262421235841874451595312),(1375,15503843478),(1376,936862535705018507),(1378,1085473625619234989),(1380,15638012054),(1381,6530723931569323991072),(1382,4908912639373555927299068930474130),(1383,127008760782983),(1384,7121294495597609738408),(1385,12013715603),(1387,725148263845945392),(1388,1121528813870399654),(1389,995410430507106461),(1390,995409330122784925),(1391,124808261623946),(1392,38688024583653881232490513),(1393,71333560143779537324466315),(1394,136904030462136),(1395,128658296397871),(1396,75264192136757357949878304),(1397,74962330121231253120090162),(1398,508963937799643153),(1399,113259361722383),(1400,4722875446807444717585),(1401,56826413423925238221193362),(1402,2914864812663677116438),(1403,927843788289327131),(1404,1080966175620202523),(1405,131950053392449),(1406,4612194985665668907088),(1407,927847080649941007),(1408,8929021365024385925136),(1409,1089970077414260850),(1411,58640023505268317957251218),(1413,837768498281513018),(1414,98967590600794),(1415,4612231017210325729309),(1418,810744701695393960),(1419,1103498469489172659),(1420,98967590600734),(1421,62871780364736984255660168),(1422,56826413423925238221193366),(1423,1085496714558021774),(1424,12483739711),(1425,10403102867),(1427,85765866643483),(1429,824254950485901447),(1430,106663165239441),(1431,481917598943272974),(1432,75264524642109965081100456),(1433,6936818040514165268627),(1434,4058499894839288782865),(1435,864790096045736000),(1436,58035339234529919429312576),(1437,4612194984015327404061),(1439,4868253711634366309781396288569361),(1441,37783101309046415134425105),(1442,7121285486199533084817),(1443,864749957629435968),(1444,101716571013289),(1445,127008760971335),(1446,6862977020473640075402),(1448,833262149740863630),(1450,1117020816128934038),(1451,1085495067773780144),(1452,923341288442667156),(1453,100617260753031),(1454,1121502422503882887),(1455,16242204859),(1456,1089950282781990928),(1457,73145768047365542351044668),(1458,14228390044),(1459,133056343490679),(1460,56826413423925238221193367),(1461,869297544769216672),(1462,851283146326794409),(1464,14832705692),(1465,13490192540),(1466,101167352135827),(1467,115460935975058),(1468,1121502421899878560),(1470,37783396492999086156800060),(1472,72846340763301508094984358),(1473,1040455770549117063),(1474,1044962120163614886),(1475,116562259886225),(1476,96768768532615),(1477,8523269561548874842287),(1478,7158165463547868733606),(1479,1085466478122491934),(1480,1062978720112394410),(1481,38690090848697359412887599),(1482,1053944579802652841),(1484,1121528814205984944),(1485,128108608643282),(1486,8597223194668955984042),(1487,38690090857706758429335614),(1488,132505916833986),(1489,8892384582609375928487),(1490,355810211233259542),(1491,1085495615515713566),(1492,132505177284623),(1493,62569069330520607659778214),(1495,12550225950),(1496,1103497921209950402),(1498,1121502422705234089),(1499,113813010899089),(1500,9187347846252058771629),(1501,1121502422369714342),(1502,1121502422503882782),(1503,1117024664621293736),(1504,15771516958),(1505,74962293182682366792278184),(1506,136904768495799),(1507,1080981022584717456),(1508,1080984871143850128),(1509,9187568551774146642064),(1510,1053910488633172043),(1511,1103483076057931942),(1512,1121502422571081878),(1513,75264561576132710183141522),(1514,1049465171109068994),(1516,8929075413172348158118),(1517,8929061902373466046630),(1518,6899911046515666509959),(1521,1121528814071316649),(1522,15771058206),(1523,4612194984014522097681),(1524,130304208887976),(1525,136902151209113),(1526,9187532497135450030186),(1527,8633913996085943459883),(1528,562982392370028573),(1529,927841582420713487),(1530,4612167953620597465117),(1531,4612231017211601076286),(1532,563013731270271036),(1533,4612194985665400274992),(1534,4058576456033222402062),(1535,73146875099735434166681735),(1536,70729023428980979902242951),(1537,563013731270271005),(1538,128106460790951),(1539,85768014356507),(1540,8744810635517526139046),(1541,869298094457921712),(1543,4949504700818358505366129376297116),(1545,15906717868),(1546,4929100957977402469016370397888576),(1547,4612231017210392829981),(1549,6862891406993494630427),(1550,85222285762590),(1552,599232499111769452597506064552),(1553,44130884320813096521424910),(1557,102816619479187),(1558,810742502202146832),(1559,616568195199875894979228795047),(1561,16242204843),(1562,9150666051479267508390),(1563,106113676853264),(1564,1035926881885814886),(1566,869291496716894349),(1567,1080981022718935184),(1568,1121530463808970936),(1570,932341339932188702),(1571,113813077803147),(1572,828762948898177171),(1573,1121523862846480534),(1574,7121271967153038532638),(1575,833266547787374655),(1576,480375143361745342276480090246),(1577,869293696008708238),(1578,1116991675178483832),(1580,16309338339),(1581,1099011915177935026),(1582,12483674158),(1584,85772310077578),(1587,7600851288121161212048),(1588,1058442681200779430),(1592,136905506594969),(1593,4058639521273291726862),(1595,4722659249834464370713),(1596,1121498024188764299),(1597,355810761995763743),(1598,3468280645673778593809),(1599,532543),(1600,516143),(1601,128656685785135),(1603,869298093920878737),(1604,869297544030847121),(1606,62266542547518851073302560),(1607,644064778452729887),(1608,6863017558368784269427),(1609,914281307998478367),(1612,4612217505313006010427),(1613,842269899086766219),(1614,932341891634380939),(1616,797205857883873312),(1618,4722659249834733010976),(1619,562985691509096480),(1620,132506990280849),(1622,132506721845393),(1623,13892845713),(1624,106663366598801),(1625,4612194960923368349713),(1626,4611978786491987329056),(1627,4612230989720387510304),(1628,9187573055923462742210),(1629,1121528813870244016),(1631,94012271190042),(1632,136905506693301),(1633,562982392370012186),(1634,4612194984015260246045),(1635,116561252974737),(1636,316948617998546871340302073879),(1638,1085473625216540847),(1639,1049465169229701263),(1640,4169256928722756698144),(1641,4722659249833927499793),(1642,4722875449006535335984),(1643,3468253628474060939289),(1644,4612194960923368480800),(1645,833234654902837280),(1648,517946946456313898),(1649,1121502422705283232),(1651,132506722099376),(1652,136905573802137),(1653,851243555451494426),(1654,4685689757393031021134186086137887),(1655,680093575471693855),(1656,75264561576132708304052391),(1658,433330399222112246916782161952),(1659,1121523314298642585),(1660,103916131229862),(1661,562985691508981786),(1662,3357663238224448061471),(1663,75264192136757357949976608),(1665,14765203601),(1667,132505379815584),(1668,1085489019251589277),(1669,75264524651099022461124785),(1670,869298094457921696),(1671,1089999766509469807),(1672,1121528812326486185),(1674,133606769811486),(1675,7600761188634916823101),(1676,133604488110110),(1678,1121528813870096557),(1679,932341341542989959),(1680,8892271992068801568913),(1681,72844901917268156863602856),(1683,833262149673730190),(1684,126457662529583),(1685,1103503417291497651),(1687,824254950418817166),(1688,824254950418858126),(1689,524942193886234021699280584840),(1691,131955220668463),(1693,7158165463545855164550),(1694,7600923328665922953231),(1696,38690238206446927184388125),(1698,74053495659447466765525128),(1699,475416126550146681977375547406),(1700,1080949679992610877),(1701,1080949679992332315),(1703,113257147129886),(1706,8928737574470683975694),(1707,616566985831122729758635704488),(1708,3357573159633824243729),(1709,455617248347785962607578832910),(1710,1116992773615968284),(1711,7083837987118360289294),(1712,7600923351755667136544),(1713,15571148995),(1714,5276178666734030675997),(1715,136355684073591),(1716,6863008500583537827867),(1717,1117025762320244814),(1718,927784408554381371),(1720,8154420235271450837128),(1722,851283145185796126),(1723,8855491110951476633678),(1724,136901882740917),(1726,810742502202245148),(1727,4722659249833994739744),(1728,136354877857822),(1729,1080962878159519856),(1730,1085496168627544240),(1731,9187573055923462537397),(1733,1121529913448792245),(1734,1085495066498539680),(1735,98967926169768),(1736,8929043885775195013239),(1737,100063545024542),(1738,133053121749022),(1739,126456051982451),(1740,4169446095851568226321),(1742,136351656632410),(1744,23878572599384038466363409),(1745,8855491099955487432747),(1746,837737706519003150),(1747,136351656673399),(1748,1080963428250927248),(1749,927843781712404495),(1751,1053968764628787306),(1753,56220806275486318885855246),(1754,129204831051806),(1756,1116994974384054330),(1757,72541305065465993136168974),(1759,3357586661636411891726),(1760,1089956881395236911),(1761,1117024661198004336),(1762,1035927980054863896),(1765,1121502422369706153),(1766,1080992567254687822),(1768,8929075414271926919334),(1769,7121285486748886106257),(1772,62266542322313028094386198),(1773,8965959893569615552647),(1775,102262903144462),(1777,9187518989635639763111),(1778,1085495066498629805),(1780,102262903136283),(1781,1085481322334781613),(1782,8892384612848361922736),(1784,1117019163908300858),(1786,460557219411934723787727298582),(1787,124806851911818),(1789,1121528813870129335),(1791,74962330121164174857584702),(1793,5050919226832315608065118324506792),(1795,1116971880411979792),(1796,1117025758159495184),(1797,1040445325389774995),(1799,1053944575707963435),(1800,73148535320217264954949770),(1802,1117025764601946224),(1803,1080990362393010288),(1804,1090003066655006832),(1805,1089997567486255182),(1806,134706416640207),(1807,1089999768120123498),(1808,69520355917831526730317998),(1809,1085496168560468137),(1811,75264524637588223847489710),(1812,9187347844052834156712),(1813,1121529913448792243),(1817,616568195125877223662843969680),(1819,616564566614392911649163255964),(1820,616567288431679147526644490420),(1822,1040455770616176806),(1823,1040455771018895529),(1825,869297544769216688),(1831,4722659247634904252433),(1833,4612194984014454841361),(1834,34156212899499565574660110),(1840,4612231017210325721117),(1842,837755300987248698),(1845,83572548124705),(1847,85771571658799),(1849,1080949682677350433),(1850,9150454359204419666040),(1851,8929093430319905046642),(1852,3468253615279787155478),(1855,9187347847351838892209),(1857,131956832059503),(1859,1040432681274704047),(1860,1089999768120082543),(1861,128658296504431),(1865,55616786528941771397922950),(1868,1053968769125048378),(1869,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a616388a916f1 0x1ca24a8c94f0bd5 0x4c421d49699236 0x263610f8b788877) (w 0x12ba4ccc54f0b11 0x209437f44af858a 0x268e2a786a4904b 0x112a214c28b0851)) (q (w 0x273e1f889a9829e 0xa2c16b8cfd0fb5 0x275e4ee8a9e8fb7 0x3aa091c28b0245) (w 0x107a4ecc0bb01aa 0x32c0914a0f99de 0x289e1788ca49423 0x23a246ec28b11b9))) (q (q (w 0x4bc00a4a2b8352 0x23160a988c4949f 0x1b3a499c9330bd9 0x164e3dd87290b26) (w 0x1eee43889b30bb1 0x10ec2f7813b0c19 0x345c37e413b85fe 0x10ee59d864285ff)) (q (w 0x21c631481310d9d 0x25a24d9c31714a5 0x2a2c49945258a4a 0x1c242c786c29267) (w 0x294e6cc85d892d3 0x15aa530cbf50c65 0x35dc37b856b8b1a 0x15ae261856a94f7)))) (q (q (q (w 0x29fe2f081790ba9 0x1252398c73116ed 0x2e244ef449582de 0x297e0c48a5e950f) (w 0x40407f81611385 0x49614581249547 0x341a213c28b084d 0x35dc2564aa98296)) (q (w 0x12b645e86fd0dea 0x120224cc17f0931 0x19621bac3750312 0x1b3a558c10101fe) (w 0x582483c90715f6 0xa2c47d4ab78376 0x2b0e03485d691f7 0x24124a2c28b1289))) (q (q (w 0xa2c3b849058516 0x183409e85ce8ee3 0xa2c4b7413d8652 0x112c1fa813c92df) (w 0x29242ac4ac78256 0x1c9256ac10d124e 0x1a8a57dc5490a9a 0x2c1657d86a10a8a)) (q (w 0x2c2637d84e30e35 0x2c4637e84e30e39 0x582589c93514a9 0x2c9614a8b5b01ba) (w 0x482093c28b024d 0xa2c09441218516 0x10ae145842a8253 0xeda216c28b0859))))) (q (q (q (q (w 0xa2c1dc43b78516 0xed614583b48773 0x1d121ddc28b0775 0xa2c4b547458516) (w 0x2ca61458bf692d7 0x2332477c28b11dd 0xa2c4c448cd8516 0x76145801c9313)) (q (w 0x197a3b2c28b0ec9 0xa2c247465f8516 0x2cee1458cd6891f 0x256a59ec28b1931) (w 0xa2c63e495b8516 0x240e14589029683 0x16d20f4c28b03d1 0xa2c3a445b58516))) (q (q (w 0x2d3e1458dfe8e93 0x27325a9c28b1919 0xa2c6fa49cd8516 0x2dee1458e7896df) (w 0x266a255c28b0955 0xa2c6ec499b8516 0x2e614580b896ff 0x2caa145c28b0ba5)) (q (w 0x13842c445d3803e 0x2e5e1c4842a9657 0xf1a5d6c7f70039 0x191407c8b971aca) (w 0xf8c2bd877f0256 0x1c1452a8625085e 0x2ece1f184430dce 0x2f5e365858f0e4d)))) (q (q (q (w 0x2b525d9c9ed1765 0x1b9c22189ed13d6 0x11f43224bdf9766 0x1f2410a8b0288fb) (w 0x2f5a10acbd70cfe 0x7210ac2150296 0x2f5e032806b0402 0x26f2469c49d11a5)) (q (w 0x36fc3224be18582 0xfd42f3857b0e0a 0x8565ef82150c4a 0x19125fbc0f70249) (w 0xfd42f3821500d2 0x8565d986f917be 0x54416489a7088d 0x1a942c7868e9767))) (q (q (w 0x1c542c786c497bf 0x30461248086981b 0x3066377858f0d7d 0xe2c290c4310a41) (w 0x1bf403585ea983f 0x18da612cd3d0b1e 0x52c603801512ce 0x1b5c355812b02a6)) (q (w 0x4c3698565088e 0x15ec5d08009001e 0x306445a4c2790de 0x163c3604c27984e) (w 0x309c2214c298dfa 0x19242c78632984f 0x30ee09985d89863 0xd7c1ad886f0f0d)))))) (q (q (q (q (q (w 0x1c72613c215184e 0x3ec16e4c438b1e 0x159435e8e0f0fd2 0x25a410a810b0ac6) (w 0xda40ce4c578b1e 0x29540a481450936 0x22b45188416833b 0x30c407c8b9698bf)) (q (w 0x674314842f18c7 0x854086844b0ea2 0x163c6138c1912d2 0x1e2c06a8a2498cb) (w 0xf1c5db807d02aa 0x18a462b801d18ca 0x1d440ce857b0b1e 0x306410a810d0896))) (q (q (w 0x2a2c6184c57984e 0x19430b812b0af6 0x185c631844b078e 0x112c3a8819d18ae) (w 0x309c2178215021a 0x22d20cec9691832 0x6741f783e30f0e 0x49a0cecc19042a)) (q (w 0x163c2f547878196 0xd5c5548a469517 0x291e1f7835f06ba 0x1f22554c57b024d) (w 0x291c0ce4c578296 0x22e40a88b76948f 0x340ba83631a76 0x291c46980070022)))) (q (q (q (w 0x146429b819d1982 0xd0a28cc2150abe 0x146411686630c56 0x309c0ce855f0a6e) (w 0x1cc42944519842a 0x262c29b84070ba2 0x158c0a584410872 0x198c28c82b70592)) (q (w 0x309c10a819d045a 0x18ac3bf810c8c57 0x198a315c215184e 0x29541b18b650672) (w 0x121c04381750ffe 0x291c46985190c56 0x854613819d1982 0x14662478db2842b))) (q (q (w 0x355c496825f1841 0x1cc601081908c57 0x258449682631841 0x2dda523c2b71bf6) (w 0x6240418b658016 0x2fa420481ff0402 0xfd45f0894113f2 0x32ec6b1850516ae)) (q (w 0x309e248839d1732 0x348a631c1b10ad1 0x8046318c0116ba 0x2f8c61381910042) (w 0x7241608d2296bb 0x1e4c0ff8c63162a 0xb725aecbe316ba 0x301c16e4c01964e))))) (q (q (q (q (w 0xc42600cc010c76 0x1edc1a1814b1af2 0x8542838b5d037a 0xb1c1608b1498c7) (w 0x84469819098cb 0x319463181ff0402 0x333c1004c63984e 0x6d42808c6b83fe)) (q (w 0x309c5ae8c63099e 0x226a613c2150a0e 0xc0058bb301c2 0x2e441f183e9072e) (w 0x141c26785031732 0xfc5794397842a 0xc0c0f2805d0016 0xfd41f4856902e6))) (q (q (w 0x141c1cb8c570a06 0xd6c493403f842a 0x13dc48b88990812 0x17610a850707c6) (w 0x29220f2c38b0d39 0xddc2218979150a 0x2d941cc435b8a0e 0x1145b44917878e)) (q (w 0x101c48b841b0102 0xd6c43787390ad2 0xd6e5f582150a0e 0x142318af30ad1) (w 0xd040a9805d06b6 0x2cc401f84d103c2 0x5bc62b839708b6 0x132c10a850702e6)))) (q (q (q (w 0x2484221403f984e 0xe5e316842880bb 0x306a214c4310ec9 0x2582231c12311be) (w 0x2a3228fc2b70a3e 0x2c56a8a310f6e 0x22d45d08689000a 0x157c2488409080a)) (q (w 0x2a140a981510ac2 0x198c21c462d93da 0xe5a344ca851742 0x39bc2338c07063e) (w 0x21bc613801d15de 0x18b419c8689080e 0x15ec20d83f90a3e 0x141c0a9814b0256))) (q (q (w 0x5e422b4397842a 0x15d4091828b0c5e 0x742338c070af6 0x25042ad84fd184e) (w 0x101c204844312c2 0x4ac2bd80b1080a 0x85428381530296 0xfa145c3970196)) (q (w 0x116c24383390976 0x2504598856104d2 0x27b41bb84911bf6 0x141c48e841711a6) (w 0x105a22bc1e7042a 0x24ac6e8818706ee 0x2e242658c27056e 0x15ec22b801d044e))))))) (q (q (q (q (q (q (w 0xa2c1cb82150a0e 0x1a24206896088af 0x119e4378227184e 0x4419c8a6d007d) (w 0xd8c0e18be10abe 0x2041e38a130732 0x119c52380e10016 0x54c0a8891d11a6)) (q (w 0x2dc4528828b072e 0x21bc4f584590296 0x854283845707c6 0x119c2988926807f) (w 0x258452387b704da 0x27b446982b71bf6 0x1a5a0e1c2150a0e 0x18ec35781c31676))) (q (q (w 0xfc36b861d0bfe 0x7201fc1510296 0xce413f8179184e 0x1bfc493862d052e) (w 0x27b4542857b0aea 0x1a5c06882150a0e 0x70e0a885ff0c76 0xce422d8b5d0ee5)) (q (w 0x9fe24885610ace 0x854283803f0386 0xa2e03381268387 0x3440e18467003a) (w 0x17fc2ef863b0d2e 0x5440a5812b0af6 0x2ccc5bb41c382a6 0x18b4562805d0836)))) (q (q (q (w 0x2fa41ad405d82a2 0xce419a888f0cc6 0x21bc2b3805d0582 0x52c1f1875108ce) (w 0x9fc4f688d302a6 0x17610a8507007e 0x18e4320843112dd 0x2aa219ac60d0c92)) (q (w 0x7457783351266 0x18b419c8c270ace 0x70c02e892707f2 0x52c095857b04fe) (w 0x2a1401f815302a2 0x17610a850713da 0xeb47138d0b1a45 0x17415b8dfb178a))) (q (q (w 0x19c202ec03f11a6 0xb040e1cd830b1a 0x1634393427f858e 0xd6e48186f6866b) (w 0x1dd21cbc0f90e09 0x1c7a1d6c88100ea 0x11fc241849110b2 0x15f42ba8687031a)) (q (w 0x179c3c783cd06e2 0x2bec1398b67075a 0x29943ba418d8dce 0x2bec1ce86e7031a) (w 0x10fc1398b6706e2 0x6361398b671102 0xf2424083a315bd 0xdc4520801f004a))))) (q (q (q (q (w 0xeb6001827316ce 0x15d427a82070401 0x2a9c024804f0afa 0x1c7c22d89630906) (w 0xf3457d8e1d1282 0x1b9c3ba839312ea 0xdc44bc8361075a 0x6341d6c27316ce)) (q (w 0x107c0658b40831b 0x36542f3818d0d96 0xdc453280750d0e 0x9cc5b383ad1102) (w 0x115e21f8774831b 0x1b9c1d68881031a 0x1b2a0c6c27316ce 0xeb6103820d13ce))) (q (q (w 0x189222cc26d1b21 0x9d41e74467965a 0x14d442c4275841a 0x6342be85750bce) (w 0x14d61e6844a8a3f 0x18b62be857509e9 0x147c0a68535075a 0x21dc38f89f90906)) (q (w 0x2bec1398b670592 0xcfc10c8458875b 0x9cc5b3839d13ce 0x54457d82c90abe) (w 0xeb62c083ad003a 0x63437c8aed0bcd 0x21dc38f83ad0d96 0x53c57d827316ce)))) (q (q (q (w 0x116657d85610906 0x18943f58cc911dd 0x147e35c85810aea 0x1ae418481b11639) (w 0x16044b380f51aaa 0x63437c806904e6 0x9cc0a085e71b2a 0x206439341418256)) (q (w 0xeb436587398b02 0x3946c881410c4a 0x4ac22c82970586 0x2bec1398b671472) (w 0x133c4238b988283 0x9a414b845b1b22 0x1c7c4a088771662 0x5043438d9504ea))) (q (q (w 0x2d9c2c085751472 0x2bec0c686f904e6 0x50609583ad0d96 0x16f21fdc3fb0771) (w 0x9a42984459880e 0x8122dec94110ee 0x16e40dd8c0500e6 0x259428f801d082e)) (q (w 0xd8c52a8275080e 0x280444b87970e3e 0x112c45c89e913d6 0x16043738d95088e) (w 0x63437c827316ce 0x5041d686cb15f6 0x4c423385e68283 0x1b2c0a08d95026e)))))) (q (q (q (q (q (w 0x50613986e7075a 0x179a13ac6e71625 0x9d422381491206 0x1be41398b670b02) (w 0x181c09a80d1031a 0xbf463b43ad8282 0xeb431285750e4e 0x1d121d6c1410c0e)) (q (w 0x15d4198451f80e2 0xeb46ca47658b02 0x9a416643ad84e6 0x211e09981268fd7) (w 0x1be42c0885980d2 0x50430380d1031a 0x2cc46908c86922f 0x2fa468e84cf08b6))) (q (q (w 0xfb41b18be11b22 0x8dc4e983f31732 0x124446989170bce 0x9cc5b38afb0dce) (w 0x1c1407c894487db 0xd8c3cf862507e7 0x504303818d0dce 0x36541d686cb07da)) (q (w 0x179c50083eb04e6 0x27c3f643eb95f6 0x281c19d409f91e6 0x36441608be10abe) (w 0xe740a0809f187a 0x27e1398b6715f6 0xb042b084830c59 0x27c103822b1b22)))) (q (q (q (w 0x9cc5b38afb073a 0x179c1f6871f0a6a 0x1b2c1f581530d96 0x179c1398d95075a) (w 0x63437c858110b2 0x181c1398d9501a2 0x1cfc5c2409f8282 0x179a0a0c4910ace)) (q (w 0x2e64103822f0b66 0x181c4d8845b099e 0xa5c13482bd1606 0x250442985bd0d96) (w 0x16042ba8dfb0ac2 0x636248809f0d42 0x1a42be838b076d 0xcec2b387188677))) (q (q (w 0x1914034831f0d72 0x292422387050256 0xfd445a86f90bce 0x27b437383cd07c6) (w 0x284420d418d831a 0x1c1432280f90b3e 0x112c52b812b0c4a 0x1b9c39389ed031a)) (q (w 0x694699418d8b02 0x1584250840902e2 0x2c43d841b0abe 0x55404080db057a) (w 0x2814044433b887e 0x16e406e8807075b 0x27c350807507d7 0x169a1f6c43f031a))))) (q (q (q (q (w 0x12844a48535833e 0x38cc5028bc5056e 0xfaa19dc33b12c2 0x1a841f6833b00fa) (w 0xcee21f818d013e 0x554083840912c1 0x12403a80db0f1e 0xdc44aa8457083e)) (q (w 0x27c35086e70676 0x38744b081548677 0x2afc1e480db07ca 0xcec04f86a106e2) (w 0x252c29a89b68677 0xef40aa82b7178a 0x102420d841701b6 0xf7408388a50a7a))) (q (q (w 0x63404f86a10dce 0x28143fc43eb8676 0xf941f543ed8886 0xcee0c6833b07da) (w 0x2c0a1f5c0f50245 0x6ec028886b03b6 0x1ae4033801d1006 0x1c141f5896d024e)) (q (w 0x3741e083bd0b72 0x1d4c20d84170196 0x41c452853d0812 0x1a842c086e707ba) (w 0x514303812b013e 0x76e0c681490bce 0xef63738a0514ad 0x41c0ed898312a9)))) (q (q (q (w 0x1b2c2f38217077a 0x4ac19d814b0292 0x1c7c2c085750dce 0x112a0edc645031a) (w 0x1b9c0ed84470af2 0x2e2c00e41db831a 0xef614b82070677 0xcee103820f0675)) (q (w 0x39dc6e88a910d0d 0x1604373892b1716 0x27c35082b70afa 0xfb6032812687d7) (w 0x14d631282fd0e4d 0xcbc4d983bd0659 0x167e0328744877b 0x120c57645a78fc6))) (q (q (w 0x111c13a86248b67 0x1892316c12b0262 0x111c39382751a82 0x63438f820d0aea) (w 0x7ba39fc6450c5a 0x41b28c730076 0x32c06780cd083e 0x1c42be85810e8a)) (q (w 0x181c0a78dc0819b 0x19a43728275019a 0x1c7c10681db0df2 0x27c2a98551031a) (w 0x1cfc322862d08ca 0x11d413080ee8ea7 0x158420f8033178e 0x33dc06d82bd029e)))))))) (q (q (q (q (q (q (q (w 0x19a437280cd0c0e 0x1c7c10681db0df2 0x11942a98551031a 0x27c3508a0b13c6) (w 0x110c39f86450c5a 0x120c57440cd8ea6 0x3340a485e715da 0x15d4106862d0e7e)) (q (w 0x19140c6871f0b02 0x2f2a066c1db0df2 0x63438f85e70b66 0x2032130c1db0df2) (w 0xa3406e821b0736 0x61c54f8b8b0abe 0x37456945b39416 0x7fc2dc8b250c5b))) (q (q (w 0x27c35086e70f26 0x86c1588b028cd3 0x282c33482610b66 0x740c386e713c6) (w 0x27c3508581019a 0xac45e7855e819b 0x32c42c8b0084c3 0x16043738a9f1716)) (q (w 0x27c35086cb056e 0xcec6d483ea8b67 0x1c7c2c086e70116 0x5c404f86a1056e) (w 0x81c0bb8c7a87d7 0x54c50c834319f2 0x1c415b83eb0bce 0x1f1c30385b30d0e)))) (q (q (q (w 0x33404f86a10d96 0x19140ed86f9031a 0xd0c0ec8b0287d7 0xadc0a987fb1432) (w 0x2bc42418bc48b67 0xfac2d985e70676 0x1b9c06686cb056e 0x27c35085810aea)) (q (w 0x76c37c818d0e3e 0xadc49d8404819b 0x27c35089610812 0x1a843738bc517aa) (w 0xfae06681db013e 0x2222d9c4090809 0xdf44bc46e59322 0x1b9422187f90e7f))) (q (q (w 0x157c2b08bd50812 0x3340ed818d0dce 0x1fe41af873e8dcb 0x1cfe4f4818d019a) (w 0x179c3a9c0cb1209 0x179a1f8c3f1091a 0x22942048b870e76 0x1cfc22183f1124e)) (q (w 0xa5c15e8607026a 0x3341f586cb0dca 0x1b9c32281db0df2 0x27c35085810aea) (w 0x393a066c18d0e3e 0x14d4365418d827e 0x1a842ba80cd0172 0x4dc39b41db813e))))) (q (q (q (q (w 0x24fc3d7845a87d7 0xa54449839b0336 0x169a1f8c187153e 0x37c06e85b90376) (w 0xfac00e83f10196 0x1c942c086070552 0x2e436581371ace 0x27c3508575019a)) (q (w 0x12945c243eb8c8a 0xabc15c8b03043a 0x1b9c0c38a9f0cd2 0x36c20f836d13be) (w 0x3346b3809f0d42 0x12345708686891b 0x16041f5814503b6 0x2e43658e09026e))) (q (q (w 0x27c3508575019a 0x259c37c41db8c8a 0x107c312837101ee 0x359c2c0814501b6) (w 0x33405c86cb026e 0x191404f86a10aea 0x20c693448d8d72 0x1400588f505aa)) (q (w 0xa544e2883504ba 0x1a1a29ac187153e 0x4dc6b385351c9e 0x1b2c30382a90c8a) (w 0x27c35085750172 0x14d60668e090e4a 0x169e06588df0e09 0x76c35c848d0a6a)))) (q (q (q (w 0x2e43658e09026e 0x27c3508575019a 0x116420d41db8c8a 0x1ae222cc0db088e) (w 0x4dc1f585350b4e 0x33405c86cb1c12 0x191404f86a10aea 0x3346b381db08b2)) (q (w 0x11620edc09f0d42 0x3346b383eb829e 0x11660ed809f0d42 0x81c1068cad0e3d) (w 0x76c2c0859d0662 0x1b2c1548645026a 0x1a1c39285750172 0x1a840668d67030e))) (q (q (w 0x181c20f848d813e 0x1da437c453588b2 0xf222d3c06500e2 0x169c09345b980ea) (w 0x1a1c24685350196 0x76c6b38581030e 0x11643038645026a 0x1a842ba80b90d96)) (q (w 0x1892246c0cd013e 0xaa432281350e72 0x1a842ba80b90d96 0x14d60668725013e) (w 0x359c0a482750889 0x181c29a80cd03b6 0xfec093427588b2 0xf9437c857d0b02)))))) (q (q (q (q (q (w 0x19413ac275079a 0x181c322813503b6 0x15d405c86cb08b2 0x1116066809f0d42) (w 0x191409a827503b5 0x2e436584590c0e 0x33404f86a10aea 0x169c1b886f884eb)) (q (w 0x91c592445980e2 0xf840df8df71c22 0x86c61a8b0308b6 0x34bc3f182030452) (w 0x111413a8459003a 0x1a842c086e7091a 0x19140668d67013e 0x91c5ba40cd83b6))) (q (q (w 0x9d606e880683b7 0x15842af849b13e1 0x16042ba89ca888b 0x1236065874488b3) (w 0x2a7c29accf1051d 0xf044ea45a78526 0x1b9602788808cd3 0xf5239bcac90941)) (q (w 0x2f3c62047398336 0xe4000473b8562 0x7c40f780a1002e 0x60388af5024a) (w 0x236a00bc49b0a09 0x2e62050c95703ba 0x64c22f41dd899e 0x7be26f85888327)))) (q (q (q (w 0x162222fc0cd0b11 0x1fb637c873f89d6 0x2c0a118c2311605 0x4a2403c2c5057e) (w 0xbc581483581fa 0x8c61188342805f 0x2952469c5910b11 0x1a1a479c447118a)) (q (w 0x1b9c479491783de 0x9ac48b48f38256 0x24ce5e280b89243 0x23cc2f381330c89) (w 0x191223ec47d0c0e 0x4ac22548f3825e 0x29544798624928b 0x25141fa85e7088e))) (q (q (w 0x23ce09586e70f0a 0x1be44a4c4dd0b11 0x16224b7c0cd12db 0x3f4382498389b2) (w 0x26c6258847c9323 0x4bc2c68b011241 0xc2c35c86250e4e 0x7644d88b031cee)) (q (w 0x4ac0668343067e 0x1914479871f064e 0x179c657896c9243 0x3341868625025e) (w 0x245a4b6c6450256 0x16444b683410432 0x169416488070e4a 0x11f409580cd1242))))) (q (q (q (q (w 0x191223ec8f30e3e 0x179c23e86cb026e 0x1914098846691e7 0x23cc373847d0d96) (w 0x23ce09a864488cf 0x11f436584670c0e 0x11f60388c7288cf 0x191248bc3a312f5)) (q (w 0xf341da477d8efa 0x24860348632876b 0x2a4c04186690e6d 0xbb443481d91132) (w 0x106c20180b307fe 0x2ce459b824d030e 0x6140af85b10562 0x5ec13586a70d7e))) (q (q (w 0x12a2201c7590fe6 0x185c03d83f901f2 0x21a420d86c30d8e 0x18cc17685670612) (w 0xac459c8b37049a 0x1afc0c2815f0b62 0x1fcc0bd826b0d4e 0x57c59184030eb2)) (q (w 0x1d6435f87f3030a 0x114423486c88807 0x6f40fa86c71042 0x2d541b280b305da) (w 0x15943658a930836 0x1b3444982d504ca 0x1b140bd85850806 0x16c42d2824d030e)))) (q (q (q (w 0x1afc3f9818502be 0x100e13586a70eb2 0x114668f807d02c5 0xf2a234c1330bf1) (w 0xf441dc44a994de 0x9ac2b386a68cd3 0x25b65a383b68e6f 0x26c62ec897b87a2)) (q (w 0x8842ec806912f5 0x21ac36086330b0a 0x1a9c0dd890d0d92 0x25ee3f9875904d6) (w 0x7f403280731361 0x1b2439b86c712f6 0x6ec435890d0d82 0x16c414980df0caa))) (q (q (w 0x9ac353858502f6 0x1b3a4bdc7590fe6 0x1a44e649b194c2 0x26c64d88616936f) (w 0x4044e5cbf50c2d 0x277e13586a70c66 0x21a459b88131361 0x1d64102828905da)) (q (w 0x1fcc13586a70376 0x81c10e8b3e9363 0xbb414481ff13e3 0x185c4098b370612) (w 0x26c403985d917ea 0x18cc36786c313be 0x1a9c0dd897b0eb2 0x2cda4d8c7f304d6))))))) (q (q (q (q (q (q (w 0x1a9c40981010ece 0x159c363476784d6 0x9ac35389b113bf 0x26c454f889a9363) (w 0x2c00183b30eb2 0x9ac35385650fe6 0x6142d886549363 0x1d643f9826b0d4e)) (q (w 0x37c32a4a079362 0x9ac35385b11417 0x26c64d88a478eb2 0x1d644d88a070525) (w 0x281e0fd84a89363 0x2df43668c2f0abd 0xbbc36786cb0d92 0x11bc02682ec94c3))) (q (q (w 0x9ac35386c914c2 0xf8c47c4a618d9e 0x159c363856514c2 0x8143ac87e30512) (w 0x6ec03e8803040e 0x291c3f9826b0d4e 0x142537c9b10d82 0x29bc5cb83c700c6)) (q (w 0x10c453088ab043a 0x1b1c2b286c301f2 0x1d9c36786170ace 0x81c10287e30512) (w 0x291c0dd880300fa 0x1fcc319826b0d4e 0x26c4360897b0eb2 0x1b342968aba80c7)))) (q (q (q (w 0x159c36386cf19e2 0xa3c11f839b14c6 0x1b144bd85650d96 0x8143ac8063153e) (w 0x1a9c0dd86c100fa 0x200e4d887f304d6 0xa3c0c2824d02bd 0x2c3c30b48ab8526)) (q (w 0x200c455497b8d86 0x9ac35386bf00c6 0xa52031c7590fe6 0x1972201c7590806) (w 0x18c20182450506 0x9ac35387f30eb2 0x100c1268163153a 0x1d6413586a70d7e))) (q (q (w 0x1a9c1f8889a8807 0x2c001875904d6 0x169420187f300fa 0x2fd436143f180c6) (w 0x1e4c0c3889a8b4b 0x1b3c2b386c713e2 0xfc415882bb166e 0x1cc36085d90aca)) (q (w 0xc031875900fa 0x9ac35384030016 0x11bc36043f18fe6 0x1b24176804d17ea) (w 0x81c3198a6310d2 0x1b3c3b386170402 0x2d443ac82050506 0x100c0dd806307e2))))) (q (q (q (q (w 0x200e3f9826b0d4e 0x11bc47c83e30d91 0x1594176804d1136 0x1b0c401800d04ca) (w 0x81c3f1800b0006 0x81414186cf0402 0x18c1f88b510eb2 0x9ac35384030376)) (q (w 0x9ac35389df0fe6 0x100e0ec8b3687e3 0x1f430b8bf50d81 0x1b3c3f986330ece) (w 0x18c3ac83f1050a 0xbb4132840288df 0x1b0c2378655015a 0x174c627820503fe))) (q (q (w 0xa1c3f9826b0d4e 0x18c3ac83f1050a 0x2c92201c7370d8e 0x1afc201846f8376) (w 0xa1c3f9826b0d4e 0x18c3ac83f1050a 0xfc622788e880c7 0x12a2201c1870901)) (q (w 0xf8c05047378052 0x1d9e1c5842c8eb3 0x1fce353858f0d79 0x1762401cc430d8d) (w 0x1c628489b9516 0x26c658f8007801a 0x222c2b481bb02bd 0x309400e820317ae)))) (q (q (q (w 0x674283857b00ca 0xf8c61483f51136 0x10242ad84fd07fe 0x241c2c98c19116a) (w 0x15dc253838b076e 0x249c4b48c29079a 0xf8c0ce850713da 0x222e2c98c19120e)) (q (w 0xfd444d80691861 0x277e48383e31852 0x1fcc4ef831f1861 0x25a444588030ace) (w 0x15ec48147f38256 0x16f420d80cb1862 0x674283812b0fe6 0x30a41fa889b0b26))) (q (q (w 0x29223f9c90707c6 0x22d43f9844713d6 0x141c4f68c1907c6 0x1fce4838593033a) (w 0x1d4432a858f0f15 0x27b422189eb15aa 0x241c60c819d0a0e 0x26b43c5c7f30b26)) (q (w 0x27a424e82750562 0x27ac56a8c5f06fe 0x101c20d80e502aa 0x110c206855f0896) (w 0x141c4f687f314ae 0x30644838593033a 0x1841148b1a9007 0x11b40b98c79003a)))))) (q (q (q (q (q (w 0x5544018bdf059a 0x106c2af80e506fe 0x15dc1b08407081a 0x303452b844b0af6) (w 0xd944f4849d0906 0x30644f58ad518be 0x164c0ce850713da 0x1863f98443120e)) (q (w 0xb3604882c302a9 0xb34008821d0101 0x1f140aa42cd8122 0x2442af854104de) (w 0x244019878b059a 0x1a241b18a13078e 0x1d442258a5700c2 0x127460c89eb15aa))) (q (q (w 0x27b43f9844313d2 0x241c2c9819d0a0e 0x5cc07289f484df 0x10140aa82390836) (w 0x244137800b00fa 0xd8c3448a13078e 0x27a456a849d00c2 0x112c2218a5713d6)) (q (w 0x67428389ed0fe6 0x18648385931832 0x67616582c3142d 0x9be2b0849d1451) (w 0x2122165c4911ac5 0x1a41db42cd949a 0x164e63f806286ff 0x16223c5c0670249)))) (q (q (q (w 0x118c35747c580c2 0xc43c44638eb6 0x2a7a3f9c9f70052 0x163437e480381b6) (w 0x4c430d48498dee 0x1842c9858890f3 0x226e64087c49117 0x140a151c14b0545)) (q (w 0x13f45ce490787ce 0x26b65398ad092d3 0x206a4efc42f1051 0x19409249f18f0a) (w 0x241e114890693eb 0x362a064c40f0191 0x1fac2b04a298582 0xb0419e47eb8ab6))) (q (q (w 0x5fc71e8a80948f 0x80439881fe9493 0x293605a82548e63 0x2e1422d8197135d) (w 0x62468f4a618ace 0x29ce26c895a94df 0x2342545c14513e1 0x28ec1e44a8d8536)) (q (w 0x2a7627285889477 0x191a554c4e90b11 0xc1c58a47b98f72 0x20fc3464abb8612) (w 0x66c6c7483f84d6 0x2b861a0833f1593 0x1622574c3270f89 0x138c1db4aed89ce))))) (q (q (q (q (w 0x22ec0304afb8716 0x29862b28a609177 0x110a580c1250c85 0x39c0184b0f95aa) (w 0xf240cb808f0032 0x112c2b0838708fe 0x216a00cc49706d6 0x1622018cc7f0262)) (q (w 0x197c38b408f8eba 0x360c132828e81cf 0x23a1b5c17b0736 0x15942b385931c32) (w 0x61c1b5830300c2 0xa0c297859286d7 0xe1e1b581b105da 0x360c14782ad0b25))) (q (q (w 0xe1e0bd83870736 0x360c14782b1169d 0x33c4575447f8736 0x6c4176823f0506) (w 0x159c3ae838708fe 0xdac0c3817b0aca 0x18415b8524870f 0x3fc08085c088ff)) (q (w 0x39e23f80e690b7 0x1c7c3878aaf0ace 0xdac0d88565030e 0x1b243ae896a86d7) (w 0x386410082190ace 0x1140c381b10aca 0xe1c391836b0b82 0x39c147436b830a)))) (q (q (q (w 0x1c3c2b2871f0ace 0x5ec0c3836b0736 0xdae4e48aae81cf 0x2e21c3c2b70a65) (w 0x164c2b283870a6a 0x61c39180e70af6 0x360a1c3c29301cf 0x9940ff8b4903b2)) (q (w 0x272615b80b88a6b 0x179436481370661 0x7fc0398207160e 0xa5c00586e3040a) (w 0xe1c14a82450c86 0xe1c23f80e70376 0x15ec4e4859288ff 0x360a23fc38708fe))) (q (q (w 0x164c13282b30606 0x22ae23f86e31156 0x914583892b0171 0x22ac2c98295049a) (w 0x22ae07386e30af6 0x250c4e4c5250171 0x22ac67a494381ce 0x190c09b829700c2)) (q (w 0x39c32e80770bca 0x9342e08387048a 0x2bae4a186c908fe 0x2bac0de88bd0b11) (w 0x914455865d00fe 0x18423f824d0b82 0x22dc70a83871286 0x2b3c3f14aeb81ce))))))))) (q (q (q (q (q (q (q (q (w 0x2c6c70c85889637 0x22ac45b845b117a 0x6c468f894300c2 0xe1c57582bb1b06) (w 0x11fc12685c1048a 0x360a1c3c56701ce 0xa5223fc2af0572 0x1972073c0e7070e)) (q (w 0x4d42c980cb07da 0xacc36486050c86 0x11fc6c180e7050e 0x814039823c870f) (w 0x812455c1bb0f26 0xa1414386e3164a 0x30ac2e048b781ce 0xa1c45588b7003e))) (q (q (w 0xe1c156817101ce 0x22ae09a8126870f 0xbb442d804518c1 0xa1c32e85350ba6) (w 0x6c40b980e7050a 0x1d744454387870e 0x240a32ec7e30a6b 0x17943218593026e)) (q (w 0x197403e80730dee 0xe1c0658aaf0b82 0x174e36480e70ba6 0xb8414681870a69) (w 0x149405c8e150ba6 0x19761c385650ace 0x6f41c3848b011d 0x19742c9806105be)))) (q (q (q (w 0xc044078006811f 0x38540d886e3011e 0x2e32047c65d0aca 0x1b8c04781fb03ee) (w 0x2a52047c65d070e 0x1b8c0dd838703f6 0x38fc29a42df81ce 0x934122839b160e)) (q (w 0x1b8c0d88203051a 0xe1c2b2845b1c2a 0xb7e32e82df037a 0x1d742e0836b1115) (w 0x23c16f8187030a 0xe1c2b28e150376 0x1702047c65d037a 0x39c16fc0dd01be))) (q (q (w 0x164c09b812686d7 0x2c1c2f286430d92 0x8140ff806500e6 0x32c0dd800b0dc6) (w 0xa34122836b01ce 0xca44814535870e 0xbb455d86f70bca 0x1140fc807d00e6)) (q (w 0x190c1b581bb0196 0x14d40bd80e70512 0xdaa194c5930d92 0x188a194c3291002) (w 0x7646c1881314b2 0x6ec1778329040e 0x14d40bd864306d6 0xca62c986c900c2))))) (q (q (q (q (w 0x159470c85670ba5 0x61c1b581bb0652 0x1cbc04443298a6a 0x179409080690dee) (w 0x89407a804d0256 0x302c1768a1903f2 0x360c180853d0a72 0x5ec194852f0abe)) (q (w 0x190c29a8289030e 0xe1c047836b0376 0x14ca047c0e70196 0x15a2073c2ad0abe) (w 0xa443614121811e 0x1843ef85888523 0x3f435b43298b26 0x15342b9436b8e06))) (q (q (w 0x286473f8342870f 0x16343a44533856e 0x17061118a808a6b 0x10b22e9c54b0199) (w 0x33439f465d87f2 0x20060658abe8e5f 0x1c92407cd0f0b11 0x16342c5871f042a)) (q (w 0xc8e19180369027 0x216e11682331605 0x1c4245bc1530bcd 0x12448b49439002) (w 0xae41578b0c922f 0x296619281268573 0xa140cf82e10679 0x25547014a95978a)))) (q (q (q (w 0x2b145a280850a62 0x2a5404389730a5e 0xa14122824f12c2 0x2bae2e98588952b) (w 0x1584250835f0631 0x2c3610e80868633 0x2c76122890d03fe 0x157c6958bc9162d)) (q (w 0xa240dd8285163a 0x58a58fc07300fa 0x2c8e06f824d150a 0x21fa59cc7330b11) (w 0x24a457e487f841a 0x7257ec6430c92 0x2b1458e80611552 0x18fc04385d3036e))) (q (q (w 0x9142b08877093a 0xdc1428b230512 0x6ec58e4aa9849e 0x178417e8cd2967f) (w 0x18436287150c3e 0x1841178aeb169f 0xf9c04d422f8b26 0x2f5402a803500ea)) (q (w 0x222c2e98b4f01b6 0xc2af8531045e 0x2b9c24d8aa9001e 0x158424e80870ace) (w 0x21dc7138593003a 0xa1459f824f048a 0x2c5a02ac2891646 0x26e2af8d2b110e)))))) (q (q (q (q (q (w 0xba45ec805500b2 0x93c2b0849d010e 0xa245918285048a 0x6ec144820480ab) (w 0x8be5918b1f1646 0x742bd8a0d162d 0xba611782850abe 0x16c02987970899)) (q (w 0x3c0808a550236 0x4ec6a2855e80a7 0x4ac24f81a500a6 0x14c06d813a80b7) (w 0x158402d8319092e 0xcfc02a8b23049e 0xcba029c2850256 0x1bc202dc6c91a92))) (q (q (w 0x48c57a861b01f2 0x110a08dcc810196 0x15419e8b450f2e 0x157c58b83611a56) (w 0x24a224fc285049e 0x19241068abd0ace 0x34dc08d86430c66 0xa14029805505d2)) (q (w 0x157c58b879f093e 0x157a029c055050a 0xb84029411b8b66 0x22041c9845a80a7) (w 0x67c18c82e9955a 0x93c2b082e1067a 0x2c8c54a805300aa 0x2d3a24fc2850512)))) (q (q (q (w 0x174c556863f0136 0xf403a82e10b12 0x1845918289008a 0x127c2c9801d050a) (w 0x159c40a824f08b6 0x26e02a822f00a6 0x1b1438a820d0f39 0x1842e98e191c3e)) (q (w 0x158424180610b12 0x127c2c9801d050a 0x8bc2b38815049e 0xa2404d82e900aa) (w 0x14e12780531646 0x214c14985af19e1 0x91412780870576 0x48c323405580a6))) (q (q (w 0x18a45fb86488137 0x151c3a4422f8d7a 0x16be1f68200893f 0x25323ceca510da5) (w 0x32e405041e583ca 0x64e1bc819290a7 0xd0a1bcc2b11b0d 0x1b8a443c153044a)) (q (w 0xc8c094494d8596 0xc6c0838ac08253 0x29ea18dc67b141a 0x1bc4558861b0862) (w 0xc0407382ed0a56 0x5ec2978a1b0ace 0x314192867d0dfa 0xeb2073c0370b26))))) (q (q (q (q (w 0x36a21d6c0b9030e 0x14f41d64a7b92b2 0x2e453d855f152b 0xc042b2833f067a) (w 0x164c14380c50af6 0x192c022831a94f7 0x2f144a58497030e 0x2b453d85650172)) (q (w 0x164c06283250af6 0xa2414380e7006e 0x61c4cd40e7804a 0x2e45e2894b0332) (w 0x39c2b282ed0602 0x164c06283250af6 0x39e1438289006e 0x25c286431b85c6))) (q (q (w 0x19ec599823b1a76 0x6540fa81d30cfa 0x39c18d833f067a 0x3141928025050e) (w 0x2e204bc0370b26 0x39e2c9857b1776 0x164c2bd80530171 0x8ec04b80e68477)) (q (w 0x8ee1308b06812f 0x1aac0738bab015e 0x25c3ee826b0d5a 0x164c2bd80b9056e) (w 0x14f429c83ac81cf 0x2e406282b70abe 0xc6e3ee857b0b26 0x158c35a8e651051)))) (q (q (q (w 0x2c2c21986bd1c72 0x5ec2af852b0636 0x2e415b80e7030e 0x9ac35680c50d6e) (w 0x15ec2c980970fba 0xadc2d34097872a 0xa3a073c5650172 0x39a18dc2930b36)) (q (w 0x164c1ca8097018a 0x15ec05c40e78af6 0x380a1d6c593072a 0x1540b788f71bc6) (w 0x24bc5068959020e 0xadc2998293051e 0x39c33e867b075a 0xe5404b80c5064a))) (q (q (w 0x39e2bd80370b26 0xa3c131851b1c71 0x2e415b855f153e 0x25c1ca80e70fba) (w 0x25e2bd8593018a 0x157c54f851b19e1 0x2e415b8293051e 0x35dc41e855e81cf)) (q (w 0x38e437e82ef0ac6 0x5cc10c8e87067a 0x16221d6c0b9056e 0x14e42e9851b812e) (w 0x157c39686f31436 0x2e415b818702f6 0x8ea2cdc3ad0dee 0x2e45dd80af0da6))))))) (q (q (q (q (q (q (w 0x169e0a583108477 0x8ec1a1833d19f2 0x2e415b83ad0b36 0x5ec534423b81ce) (w 0x1d6c0dc43ad962a 0x6e6144812b0196 0x1f40dc80dd0ca5 0x10cc0ea886903fe)) (q (w 0x2e242b187c3075a 0x2e415b833d0686 0x157c1368e388373 0xadc743833d0372) (w 0x2a5471c41b98172 0x2e415b81870abe 0x10cc1308bda8867 0x314a219c0b9056e))) (q (q (w 0x2eec2af81f90a72 0x87c10c84331822 0xadc073823b0372 0xd3c1e540e78172) (w 0xe8c1e441b9869a 0x258405c41f98796 0xd8c20489548477 0x24cc24b847503f2)) (q (w 0xadc08a83a38476 0x10ce0dc82890172 0xe8e05c81b90745 0x24b42cdc16f0b4d) (w 0x10cc1a1833d0746 0xe8e14480b9056e 0x8ee05c8e330475 0x258429e83db0f79)))) (q (q (q (w 0x63c11d81b90172 0x8ee01283a302e2 0x243c496859b0685 0xa2401282b71c42) (w 0x1e3c5d889548747 0x20400780490abe 0xe8a219c025056e 0x10cc710855f04da)) (q (w 0x28621d1c289056e 0x2582219c92b0122 0xe8c219859b84da 0x134a325c0b90476) (w 0x54c3fd834303b2 0x8ec1d184330c96 0x8ee05c82b7004a 0xadc1d1c80d0abd))) (q (q (w 0x192e05780b90867 0x8ee11d80b91776 0x2e233dc19f1c55 0x654264467d97a2) (w 0x8ec33e472d8686 0x18e45778bf68477 0x4ac3adc14b0c36 0x39c00e823b0d5a)) (q (w 0x22a426447bd812e 0x2e407382b70f7a 0x7642cd8a1a8f7b 0x54c50c83430ff6) (w 0xadc073823b0f7a 0x54c65740e78172 0xcf211dc0e71092 0x5ec0ca872d0b4e))))) (q (q (q (q (w 0x169e159816f02e2 0x52c188867b1255 0x2eec0b88bdb02de 0x22a4159823b0b4e) (w 0x39a2d3c0e70a4a 0x1e2c00e467b8a4a 0x27d4434472d8bca 0x2be43968219067a)) (q (w 0x22ec095814b0c86 0x204416f472d856e 0x98c29c828f0242 0x48615b855f030e) (w 0xadc14980cb11dd 0x48471989608f7b 0x188c09c86430f7a 0x1f1c30285e50546))) (q (q (w 0x1bdc35b872d1b06 0x169c11d80e7012e 0x1946d241218cf6 0xcf4095870910d2) (w 0xadc33887a11176 0x23bc324472d83ce 0xadc678828f0196 0x98466082a30c52)) (q (w 0x1cb415186290272 0x1cb63e3860b0d7a 0x61c74382610f41 0x1cb615b81e70e5a) (w 0x19243d0c067045d 0x74264812b0296 0x4842c685eb0e5a 0x8ec2d3867b056e)))) (q (q (q (w 0x2862073c09701ce 0x4860738cf9007e 0x21c1168deb0679 0x39c15b8bbb0242) (w 0x189c0338bf68243 0x4ac2c586bb0bd2 0x8ee3dc814b02a6 0x1ee411d87a10bd5)) (q (w 0x8ee09581530296 0x13261568cf9067d 0x31542d3c58b0ce1 0x48411d877e8ce3) (w 0xa4a090c0e7012e 0x2e415b8bbb0c96 0x13f456641218242 0x9241318c4b1882))) (q (q (w 0x8ee15b8289048e 0x192e1e384b51441 0x8ec08acdfb0229 0x3104496423b856e) (w 0x8ec495825f04da 0x3474269423b856e 0x19ee147892d004a 0x1ea42b183d90fe5)) (q (w 0x7844fb862b0a06 0x19ec0438de51a3a 0x11aa315c2b71256 0x8ee11d862b045a) (w 0x13fc0f880650c95 0x81c11b88f70b3a 0xf8c2bb8177003a 0x25d20f8c23b0172)))))) (q (q (q (q (q (w 0x16741e183a7096a 0xf8c0f88ce70a06 0x25c00e81210476 0x204c393412181ce) (w 0x5f40a5878283e3 0x1d6a090c0e70242 0x1bea11dc12b02a6 0xf0e05c83a78b16)) (q (w 0xd0c2ae822d1435 0x12d615b87831432 0x39c37e83c30476 0x4843568097003a) (w 0x3334508828e8243 0x48415b812b012e 0x12d431c814b15ee 0x15a211dc0e70172))) (q (q (w 0x1244b08b910a6e 0x21a42818083116a 0x8ec58a81e103aa 0x5f431c87bd030a) (w 0x221c095814b0c36 0xadc25a892b1d0e 0x39c09082270172 0x1bf211dc6ad0da6)) (q (w 0xd0c01f83c38786 0x8ec0738121044e 0xfc15b83c2807f 0x61c26788e0807f) (w 0x339c3fb85030b3a 0xacc58a82b707c6 0x339a11dc227055a 0x5f458a826d181e)))) (q (q (q (w 0x52c3ce850303c2 0x1edc1a18e8707c6 0x484113803f0476 0x372c18c403f81ce) (w 0x39e15b892b1c42 0x14f40fa8aaf17a5 0x134c1808c0b1982 0x5ec2af8185030e)) (q (w 0x14bc18d8053051a 0xfc4e48121856e 0x17ac3a085e282fb 0x2bf440280670bca) (w 0x134c1e68973040e 0x120c0cc818b0886 0x15045e2894b081a 0x54c15b801d1c66))) (q (q (w 0x157c0bb88150a66 0x5f42b382b7012e 0xa4a0bec03f1392 0xadc5dd818b80a6) (w 0xfc4e4817d0333 0x4520bec03f0aca 0x134c1808c0b0f6e 0x135402a8bdd0c9e)) (q (w 0x5f401f82b70332 0xc042d38e748333 0x5dc0e688048477 0x914103828d1c42) (w 0x15dc11d8671067a 0x73605c87b9158a 0x7b41198ba317b1 0x742b381cd02e2))))) (q (q (q (q (w 0x2b140a98199012e 0x24320e6c17d007e 0x7343db823b05c6 0x2e40be803f158a) (w 0x37b425141cd8332 0x1344267897506fa 0xce41f18ce7111e 0x2e415982ad0ce2)) (q (w 0x6640be81cd0786 0x19c411d8d0c839b 0x2e40e6878311da 0x15940cc817d007e) (w 0x846ed403f807e 0x5f614585d88043 0xaec0c5c18b0519 0x16e43e841818302))) (q (q (w 0x7362cf82048333 0x185c319812f0bb1 0x3142c9413d827a 0x27e2a6809e818b) (w 0x1820f6c36106b1 0xf7400c405d80ba 0x9b6002876c8033 0x182146c5951365)) (q (w 0x13ac23e427f84fe 0xace1358bf68527 0x19a218cc2cb10a5 0x2a14549431b89ba) (w 0xd66274846c8673 0x32ba1e1c35f0879 0xc5c2e3443d829e 0x11b65428926862f)))) (q (q (q (w 0x2dba23ecb43012d 0xd7c55c44b5864a 0x13fe13589c089a7 0x1a297c3250515) (w 0x5640d7400782ea 0x11161a88444835f 0x2e4a0ccc0030331 0x2a1456a45418b22)) (q (w 0xef62ca83bc8abb 0x2d8a02dc06100b5 0x1840e245958b16 0x16760318d46838b) (w 0x1622000c4eb0001 0x9ac3a645a79236 0x171e13589d68b73 0x2e442808473097d))) (q (q (w 0x7fc2678a630092 0x1492239c21d036a 0xb2c0a0427f84fe 0xc5e26f83168283) (w 0x127a11dc23b00c1 0x4dc482449f8b22 0x18ae0578ad28a03 0x712325c58b12b9)) (q (w 0xc9400041c580c6 0xc96038801c8003 0x2b82327c85f0c5d 0x105a334ca770286) (w 0x14744aa467b8a3a 0x1cb60a584468a3b 0x19c20f9c06b03e5 0xcfc1a082ad045a)))))))) (q (q (q (q (q (q (w 0x1a415942ad8a4a 0x4ac0a5822e8e83 0x1d6e3dc80b88e9b 0x189c38d8bf50e0d) (w 0x271c383476d8e52 0x17aa3cec6270bd2 0x162c3848629138e 0x52c095803f0f3a)) (q (w 0x2e42bd875b02a6 0x1c1c2c587088eb7 0x17ac2c585e88f3b 0x1f1e72a801c8f43) (w 0x321c29288690955 0x1c4034801d0f42 0x15ec032875b007e 0x22bc0ef8b188fa3))) (q (q (w 0xfd411b8995013a 0x2763ad85250ff6 0xfc255806b0f41 0x1d6c03287d1013a) (w 0x754531801c8fe7 0x1fcc3d082ad00d6 0x15ec3ad803f0f06 0x149403287d1013a)) (q (w 0x21a41a0406b8172 0x13bc38e409d8432 0x307c38d42ad8c52 0xab6156858b0c4e) (w 0x13be35d858b0d79 0x10ac1c48b9b097d 0x1fce31380fb0fa3 0x1fcc2c5895f0fa1)))) (q (q (q (w 0x10bc277879d03aa 0x10e44048d8d080e 0x23b451780b907d2 0x8b41a081e10f92) (w 0x10bc156875b0f06 0x13bc3ce87c9007e 0xab63ad88ed0172 0x3ec4af858b0c4d)) (q (w 0xab422347c98f3a 0x81c54842ad8eb6 0x15ec33888af0992 0x13ac3c1806b0172) (w 0xfc3ad82ad0956 0x2e6714806b9392 0x15ec2bb81210f8d 0x1ac15b818b02ee))) (q (q (w 0x17aa156c58d0c92 0x1d342c682ad02a6 0x1e32156c58d0af6 0x286429982b70b36) (w 0xab608582ad00d6 0x54c0e5c1cb0c91 0x1e32264c03f0957 0x13243a6ca191af2)) (q (w 0x13262c6806b056e 0xab426484ab0a65 0x42c035803f0b1a 0x1a40958dba855b) (w 0x190c01f81530bca 0xab6156810b0af6 0x42c15685330e99 0x188a085c06b056e))))) (q (q (q (q (w 0x22a2156c6290b1a 0x1ac08582ad0296 0x12ac45d80b88957 0x42c156814b0546) (w 0x2e2085c06b056e 0xadc1a181d90b36 0x1ac454806b1432 0x12846608e3683b3)) (q (w 0xecc5e383810112 0x1ac15b8561007e 0x12ae3c3867c8547 0x132601f80690256) (w 0x17343de8a2d0885 0xa8c15b85610992 0x76409581530296 0x2c3a264c06b0216))) (q (q (w 0x18dc299c44316e2 0x52c15183b30992 0x132601f81d902a6 0x764095810b0955) (w 0x13242eb863100d2 0x12ae0ec8153007e 0x9ac35582a30a65 0x7640a581530956)) (q (w 0xfa151c03f0766 0x2bc21b3c1d906ce 0x158419d84ab8906 0x1ac15b803f150a) (w 0x42e1b382a30216 0x122c54f80af0745 0xcee03582b70fba 0x61c62e8aef0565)))) (q (q (q (w 0x17342eb8c370f7a 0xecc151833b0216 0x54c095806b007e 0x159c085c1d90296) (w 0x178c5fa85de8547 0x30dc15185eb007e 0x7640a581530b9a 0x2bbc2758a908677)) (q (w 0x42c0c58187003a 0x7640a9806b056e 0x2e21b3c03f0766 0x1ac5dc892b0602) (w 0x1a1423e86828747 0x81c1b38c810ed6 0x61c19d82a30746 0xadc085818b0306))) (q (q (w 0x48407342a380d6 0x39e151810b00d6 0x39c18085651295 0xadc085818b0546) (w 0xadc08a40e780d6 0x1112085c0e700d6 0x3c587892707d2 0x221c2658e870106)) (q (w 0x39c01f83b3044e 0x45603582b70f52 0x42a090c1531225 0x982085c0e7044e) (w 0x8b405c806b0512 0x356c08580e70466 0x89c00e84eb15de 0x48401f83b3040e)))))) (q (q (q (q (q (w 0x39c062806b056e 0x39c08a8a62807f 0x1ac01f892b03aa 0x39c26a8054818b) (w 0x1574221405580d6 0x308412884328217 0xc4406282b7109a 0x24ac12f814b00aa)) (q (w 0x39c0ec803f00d6 0x97c02a83111a3a 0x24ac0ec814b01ce 0x1aa02ac06b007e) (w 0x35e405c4115978a 0x24ac0738115093a 0xfe03582b7007e 0xfc0b780c51259))) (q (q (w 0xadc073805510ee 0x3740b5403f80d6 0x1674361405581be 0x164c01f839480d7) (w 0x1af4038875e8173 0x31637e86490e12 0x39e2fb82a90d75 0x1ab208ac1430f31)) (q (w 0x48631c86f101fa 0x1cc20a1c0fd0ecd 0x65449b41d9836a 0x1bfc67e86b2832b) (w 0x426022810884bf 0xa8e002800b0105 0x2e9215bcbcd0e11 0x268c38a433b81a2)))) (q (q (q (w 0xe5610687cc86cf 0x2c821d1c64f0c8d 0x118a219c593007e 0x153c359447d8196) (w 0x10cc28c44c98d1a 0x14661798c7689ab 0x17d4304854915d1 0x28ac0e045338bf2)) (q (w 0x166e31c863b0c62 0x18cc32182170b9d 0x190c03886f68b3b 0x2de06a80b68b9b) (w 0x157a33ec2c30abd 0xbf435e468393ba 0x472342c7e90c2a 0x2c32084c03d0212))) (q (q (w 0x139c389474d8446 0x1144102475b8df6 0x644bb844288a3 0x12441f181ed1282) (w 0x1b2426d86c48ebf 0x1c8c26d87148ecf 0x1e0e1118d108ed7 0xb6401c81cf035d)) (q (w 0xaa4323403985b6 0x2acc44441cf8bde 0x2c6216cc36910a2 0x19023c6c21b0442) (w 0x1e94324803714e6 0x2d223dec643007e 0x68c5c087bd0eae 0x221c58c82c7032e))))) (q (w 0x79c1808303044a 0x1f942c447bd85ae 0x36d403d8a810f8f 0x79c42e87570f5e) (w 0x3abc2d7006e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1012658830855564870146263875615),(3,810744151738220686),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1121528812326690992),(12,136904701501641),(14,11677450286),(16,1094477526070321287),(23,40212879281571180919325734689263722610),(24,4722659249284775665693),(27,516126),(28,2150183024130998385228195511517224),(31,1581239),(41,1121499123834839191),(42,873798944634888330),(45,72542633429225173632286752),(46,136905372213377),(48,1572993),(49,12885426239),(53,7084252321032857444366),(60,932325396946477086),(66,113261375783055),(67,98968060395688),(68,9187568551774012473544),(70,1085497266461483177),(71,1080966727188471920),(75,639039),(76,435805674616520401644369838214),(77,9150125526602230218774),(78,869290946961080462),(79,16241319991),(80,1121528813870252205),(91,7748434236364347834515),(92,63),(98,7600896296072908234784),(99,113812541128848),(100,995394484165582994),(102,16241320050),(115,9150422813657874776121),(116,129200602669086),(130,8154384220769223819403),(131,116562259992770),(132,544750443661985150461935739019),(133,126457797525704),(134,16309264590),(138,869290946961055897),(141,1121529362283692178),(143,544755279439118145865691332752),(144,113262180548635),(145,279240771163602966),(146,279240771163602958),(147,279240771163570190),(148,247715023680618510),(157,105563586494497),(158,105563586428961),(160,1121528813870080169),(161,3948013104425213583391),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(186,107214464712872),(190,475412498776554642663943692310),(192,1121499123834757255),(197,1121499123901980838),(198,4722659247634904195089),(199,1035923583082487942),(200,1035927981128999046),(201,297137347494756763937762803746),(202,100617193595030),(204,936862535235518603),(206,1121498023584948377),(214,9150148073741452017694),(215,262473513392659557448776220682),(220,13893132430),(224,16308322334),(225,1080962878159519873),(226,1116998272918863936),(227,7651278878),(228,1053944578930204810),(229,79173159346191),(230,52896777248758362060087318),(231,1116976274834137118),(236,71032878224385271357874344),(237,101167352160403),(238,9187564045425672847533),(241,128658297176175),(242,579410948679724465939022077969),(244,309520676490623888115099762719),(246,132506923630797),(247,576525631073271855),(248,16241401970),(249,33248374904214966652682257),(252,113813212414094),(260,614087777443074428932444323870),(266,136905371951218),(279,6862891425135704932366),(280,599221316474133020535635976306),(282,1085494517682217105),(285,9150436343705391923329),(289,282280554095039643588122443794),(297,851282596369686674),(298,1089971177462849682),(299,1089973376486105234),(303,69520097276047193354272799),(304,136901480063142),(309,516155),(310,1035930730914758803),(311,1121528813937361065),(314,14295687315),(316,309520977762821076142776508458),(319,131953811882113),(320,6161743979463571816470),(325,2287607951916737413137),(326,508942496047685664),(328,105563585986593),(329,355825057190502431),(337,113259563843727),(342,131951865372700),(345,265729972281516046),(346,126457662636143),(347,128651182596171),(348,833266547921461338),(357,136905372786883),(358,1116998272919207993),(359,1116998273120780440),(361,1116994424628682904),(364,8892285520461950369931),(365,32989308665882),(366,32989308600346),(367,1080964526017429616),(372,8929264576999940276363),(378,56220806559243337013362746),(379,584378731421040985658298343599),(383,927827290380312637),(393,869298643206905886),(395,508942495175229478),(396,1121529914053157037),(397,508950193299922958),(398,4612167936026263920666),(399,409860003831472142),(400,463901001410535438),(401,516151),(402,783669770032766991),(404,1080992566315237406),(405,4722659249834531618863),(409,16309198998),(410,133049564938353),(412,13288923274),(413,2914833287466285522969),(426,614090803520804293638116278302),(428,468430990793433135),(429,594273482669042598636180127761),(435,126456052023415),(437,1080966172666748955),(439,115462211027079),(442,127008761045127),(443,1035941177416278150),(444,9187573055923462529205),(447,4058644027621966602257),(451,576523981604479031),(454,269902967976462551764787347462),(458,279807698286494396312000520223),(459,1089933784067055643),(460,128656552321162),(461,842273747646120104),(462,136904701386921),(463,562999986703556637),(465,1116998272918429726),(467,1117005965943611470),(470,70729023460508926341406892),(472,13960323275),(474,941312800562167878),(475,495439944778072078),(476,495439944778039310),(477,495439394686681102),(478,571986937804114269992246542368),(481,1121528263443390671),(487,508942495779250208),(489,85772108693537),(490,8929061902373466005673),(493,954878033860771985),(495,1085496166949920910),(496,1058448728514674830),(501,127005875183761),(502,644048833722179606),(504,1022375945392742442),(505,8928737572271593594905),(509,495439944777654286),(513,1040455772025577647),(514,133055135768722),(524,614073271218727776875710906400),(529,1080990366889271354),(531,50583642456138),(532,562999986703786013),(533,50583642390554),(534,50033282596890),(537,1523775),(541,72540161344831919896117277),(542,13892788369),(543,1171591),(546,1121528812528042168),(552,62569069307998211073687698),(553,194621209362531),(555,1040445326396350602),(556,833231356367863840),(557,16242262243),(558,2914851293618390646801),(559,1089941486219149374),(560,277331515939561726010775109666),(561,6862891391048831197206),(563,16241279009),(564,7084234306634415071249),(565,98967590600871),(566,126457931743432),(567,58639802157849682434678950),(569,1085496714558021771),(571,414381199000559647),(574,6862891439979111907359),(575,8855270421928506237040),(579,124806650757288),(580,74962256293718160435437736),(581,1040432681274720431),(582,680079280008585230),(583,702593979610554382),(586,1085496168560328873),(588,1121523314097250473),(591,66528037625918),(596,1053956125546889354),(597,8596759261228663439377),(598,8855491110949664440362),(599,869290946692645017),(600,12953395353),(602,6862837339606965542934),(604,644073574545883183),(610,106115221553305),(611,10469466139),(612,1035930181091385402),(613,136905372541104),(617,1121529913986040021),(618,837755294745616398),(619,72544220182532472010277034),(631,136351925149754),(639,3947959048583220944910),(640,355820106770726929),(646,114363102224523),(647,8929264587446643253417),(650,106114684625049),(652,38690238206452976041844761),(653,70376663924814),(654,1103515514872553679),(655,2914878323462559227926),(656,562999986166915101),(658,16644964481),(663,211686776753012753),(664,134706416476340),(665,74960485185570015747227672),(666,563014832191496254),(669,56220991170780567198687263),(672,4464621029225822289967),(673,1117021362663121002),(680,15053083661530871676982),(682,878307482668359705),(684,8929260076152112398536),(686,126458669940936),(693,563013732679901276),(697,70376663924795),(700,9187559534127987941570),(703,1121517817277571266),(705,614090803558139176332473483398),(707,9187523452546557943868),(708,70376663924798),(713,1572927),(714,8928926761944890572860),(715,14942159955973048975366),(716,14499591230488700059682),(717,8966045463607238844446),(718,1080969473349263390),(719,644050482989621270),(720,14462787851172166025270),(721,3219811),(722,58033051509449222906961949),(723,1080930438942146622),(724,3357573164031870754841),(726,80273610948638),(727,53199193189115505691320342),(728,102816686727315),(729,134706416476306),(730,576527280139722814),(731,1035908187906162790),(732,453131393819343979041863761946),(733,1089998116437098653),(734,1121529364297343187),(735,1085494518957547718),(736,1085494515534741673),(737,702641815480746012),(738,1116972981198831736),(739,4685689757393953524971057843757088),(740,1053922586415644778),(742,1080977167783157775),(744,15705358563),(745,16241320039),(760,684627416971264024),(775,1121529914053157045),(789,1466515),(790,12282388627),(798,1121521114201645228),(805,563016481593196636),(807,864791192133902366),(808,72846488431801645016768544),(809,837749804301860922),(810,864771402066083904),(811,4722929496600848326685),(812,927821796849270862),(813,80273610948698),(814,116004584243226),(815,576523981403512894),(816,1117024664419237999),(817,132505983885488),(819,74962293200719307437859016),(820,869298093652418713),(821,74962293200719307437867208),(823,102266997989527),(824,1116991675178483841),(826,4243016880121228550169),(829,134706483716294),(830,136905573703833),(831,1121528811319795872),(832,1085468127255666827),(833,75264634858615126979215392),(834,102265050898493),(836,132505379668124),(837,114909703749777),(856,108864067788967),(882,1040445324852838539),(902,1053968768856678506),(917,1094489622309257366),(918,14765531293),(919,8928800655105191297071),(920,8486322025807343861928),(921,131956831797359),(922,33247747651866065744683025),(923,8634008563437687357575),(924,8929061901823307538601),(925,9187564043223428407462),(926,1094503917638443206),(927,576525628791570479),(928,2914851293618390671377),(929,1035930175721955355),(930,292751570045681678),(931,8486326530506415587462),(932,576525631073607742),(933,1058442681200550027),(934,1085466478256726191),(935,9150675063626660593871),(936,13960339591),(937,5571272530367122497553),(938,8855491103256975245371),(939,581888342240237849915522285598),(940,1121528813870244013),(941,1117019165250486383),(942,131957100691567),(943,9187564045425673101506),(944,136354878374007),(945,116009685147786),(946,535964093543481376),(947,1080990367291924544),(948,113812742217870),(949,131956831387759),(950,9150638988642702975007),(951,106115221594269),(952,2287643980713756401678),(953,75264524655623515695136942),(954,1040445326396309638),(955,1044962122311065775),(956,9187564043226314105007),(957,559606930624056423382736355374),(958,73144734966614030390001696),(959,16174932128),(960,4722659249834732945440),(961,1121528812326477993),(962,16174882976),(963,680077630741143566),(964,707150362641645626),(965,2287607951916737445905),(966,810745251450986526),(967,127007553347786),(968,1080994216724144288),(969,96768768655499),(970,819735405792378934),(971,75264561576121164908560528),(972,869290946961080477),(973,1040432131183337622),(974,16644055130),(975,131955691208861),(976,136349106577424),(977,136347428249630),(978,136351656632350),(979,131955220668446),(980,101167351849095),(981,616566985868164850988013240472),(982,1053955575388168256),(984,1597590),(985,1117025761380720704),(986,128656685785178),(987,1085473625686343855),(988,16644055070),(989,4868253717377428188883566316748847),(990,7121294495597542383646),(991,1121502420356202632),(992,596757829619333361351267836049),(993,136905506611381),(994,105561036013630),(995,8486430085806295597086),(996,1116978478152376347),(997,131951596937240),(999,121508719665298),(1001,113813212414112),(1002,941344690761965702),(1003,131956831969391),(1004,8154330176473512747144),(1005,6419876808651683659807),(1007,131957099716638),(1008,1044962120432017583),(1009,1040432130981970062),(1010,126457662529566),(1011,128656685785118),(1013,9187523489386238115992),(1014,73147612721769064545370159),(1015,1053928081825734717),(1016,927847088032440384),(1018,1035941176878686272),(1020,9187568551774012547272),(1022,1121523315976298665),(1023,1094498969097773234),(1024,15503843351),(1025,1040432681274695833),(1027,8929093428119875035250),(1029,126457662529626),(1031,73148646090723461042159678),(1032,8855495627750747005067),(1034,131957100232815),(1035,8855473063568490938479),(1036,4611978786491785805853),(1037,109964183208093),(1038,517946946456313882),(1039,4612222008912633413674),(1040,1085496168627437740),(1041,8892384587557446713513),(1042,126456051982426),(1043,69520134529876093897367686),(1045,4353954082180724908087),(1046,851282596570955932),(1047,4722929492202868924445),(1048,8596759265629327753272),(1049,136347294523422),(1050,3357586677029708939278),(1051,851249057170874460),(1052,4612231017210392879133),(1053,563012083009683516),(1055,100066296062006),(1056,6494042121949904592922),(1057,8633913992245169733770),(1058,433330398336668531378723717152),(1059,2287535890473804767246),(1060,131955220815950),(1061,8523328118790129049734),(1063,9150639005139001606187),(1064,1085484072456282306),(1066,1067423488820346940),(1067,544971292731113504),(1068,2914864803867114258449),(1069,8929309605300572397682),(1070,1058448728581857422),(1072,4353949569234174959671),(1073,355820107844632593),(1074,4353683833214512390169),(1075,4464643520833666670617),(1076,103915594293390),(1077,932341341543014539),(1078,136901480038553),(1079,16175038671),(1080,864776898683871263),(1081,136354878414967),(1082,101167351906355),(1083,136905372786872),(1084,7600761162795520892959),(1085,13893181590),(1086,113813145346198),(1087,4612194984014522097711),(1088,127007486197902),(1089,954876934147858626),(1090,7084252354570109820987),(1091,106115221545105),(1093,12885868654),(1094,9150670557827942711496),(1095,132506990534832),(1096,4612231018861204095058),(1097,1116998273120706712),(1098,14094573769),(1099,121509726716039),(1100,136905439903956),(1101,105561036013615),(1102,33248374904215516744073233),(1103,614076597019353569527541760152),(1104,6825826766117115674646),(1105,1053968769527701568),(1106,1121530463741853896),(1107,1117019164310954048),(1108,136902151053472),(1109,2398355969803246813198),(1110,132505044336838),(1111,106115020226720),(1112,7121280982050149761170),(1113,8634112134683976319087),(1114,132505379938498),(1115,1089977223501201424),(1116,1679520),(1117,101166680899713),(1118,131957100494959),(1119,1103452285839310908),(1120,4722929492202801815581),(1121,4722659249284238778385),(1122,13490462865),(1123,810742502202212376),(1124,133056142303399),(1125,4611978784842115702810),(1126,576527280475324478),(1127,127007620407462),(1128,4464404833902378024992),(1129,545000433682071614),(1130,130307833176236),(1131,1085497268072095913),(1132,563012083009732682),(1133,1121528813870252208),(1134,265729972281491478),(1135,409860003831472150),(1136,74962293200719307437891782),(1137,614061785242629139148117893146),(1138,8486150854381987700785),(1139,1085496168627806416),(1140,481939042305957930),(1141,4462605538603907146411177665495180),(1142,1085473625619144864),(1143,265729972281516054),(1144,563013731270271035),(1145,1089933786348789785),(1146,127007687565462),(1148,114363102093451),(1149,8486430085806295597103),(1150,900821639964467334),(1151,16242057417),(1152,75264524655624065786445995),(1153,2914864804417272725521),(1154,2914878315216154837009),(1155,1085497266461335697),(1156,1085494518957400233),(1157,869295894494912657),(1158,1085468127255675049),(1160,1035941176476033082),(1162,1053941280395296874),(1163,14027415695),(1164,562999985160208413),(1166,1720455),(1167,4612095881731566354463),(1168,864734563459538959),(1169,932356183674699911),(1170,106115490029721),(1172,1080992561818869790),(1176,13960224925),(1178,16242237641),(1180,7158178974346951868550),(1181,116010826260627),(1182,1080990366620901488),(1183,1040455771153162409),(1184,136905574195431),(1185,1089984916928380951),(1186,1703969),(1187,8892285520462017511618),(1188,576525631073411134),(1189,75264561576132708304060583),(1190,136904701403248),(1191,3357663238223441420305),(1192,43525904708527931017920543),(1193,128658296397854),(1194,15503868111),(1195,1121528814205984976),(1197,563014832191553598),(1201,127558852821199),(1202,14295441555),(1203,2914864804417272758289),(1204,72846377854976078946623658),(1205,563014831989858366),(1206,58032498107127562383130638),(1207,8929151943575056818238),(1208,562985691509030944),(1210,1053956675907190982),(1212,16242081990),(1213,58034195288669679358836796),(1214,1085496168627699916),(1215,132506856513737),(1216,133606166667471),(1217,576525631073640510),(1218,1121529914053157077),(1219,106114483200145),(1220,576523981604839483),(1221,9187564044875917402320),(1222,1121502421832769696),(1223,132506655146185),(1224,1089933785946120219),(1225,596758433233301061579059953696),(1227,1121529913650503881),(1228,576521232355672119),(1230,72540862402156670342135838),(1231,127007687368839),(1232,72845455256518530608226440),(1234,2914864803867382726673),(1235,9187568541326168752288),(1236,13959897233),(1237,1080992567255072880),(1238,58337644507935618976972953),(1239,8560329705972183711912),(1240,72846451475293346767110286),(1242,132506990485703),(1243,27505977125928692286144529),(1244,851283145722814630),(1245,4612231017210325770269),(1246,136903493353653),(1247,132506990485680),(1249,7158129430352400441490),(1250,8929061901822569136274),(1253,475416127804718949719674978335),(1254,3357451553647590817806),(1255,13490135185),(1256,481935193277063238),(1257,1085495067505336465),(1258,75264524556531677361733805),(1260,720662262310920328),(1261,127008761258150),(1263,8154037410059187527787),(1264,1089975025887764626),(1265,15503646855),(1266,56219662807054924290195473),(1267,1121502421899804825),(1268,136905439903965),(1269,1121529364297343197),(1270,136905439977673),(1271,133055739748507),(1272,132504171577501),(1273,70729798237272470224715911),(1275,9187564044322335940742),(1276,136904768495769),(1277,1049465719119863958),(1278,136904701304985),(1279,72846414644858892733243558),(1280,136905439715529),(1281,842273746773524627),(1282,16242041033),(1283,70729798291311267438452874),(1284,136904768413865),(1285,7084373966059203543104),(1287,891762757958107167),(1288,680077630741143578),(1289,1679563),(1290,563016481593065532),(1291,98967590625448),(1293,927840490828922958),(1294,13893034119),(1295,16308953235),(1296,1085496168627699915),(1297,75264524655613069059784898),(1298,16308682899),(1299,4722659249284775673885),(1300,1121529913448865973),(1303,1085481872359006368),(1304,121510196502728),(1305,1121528813870399695),(1306,15503843475),(1307,127007485812883),(1308,136904701190297),(1309,7674777888649905578151),(1310,1121530463137489065),(1311,116562125668512),(1312,13892763783),(1313,133604555956371),(1314,120960507830466),(1315,1121502422705283248),(1316,1040455770481967273),(1317,1053955574717079606),(1318,1089987120515678387),(1319,44131105699797611298676765),(1320,13960339651),(1321,475412500584538248063121621023),(1322,121509458231453),(1323,114362632650909),(1324,211686776753012750),(1325,819754099772031030),(1326,927841586246377526),(1327,1040428282691068039),(1328,70126220807211690409509038),(1329,1085463729074946190),(1330,932356186829086859),(1331,8486322025257252274310),(1333,1085463728604979342),(1334,1085496716772638891),(1335,1040445325121503367),(1336,120960171901073),(1337,563014832191529022),(1338,106114214731921),(1339,106115020071065),(1340,8117409665079062012051),(1342,7121294492848293650486),(1343,8486322008206566809616),(1345,7121294495598012334134),(1346,195),(1347,127005405601927),(1348,869296444452053046),(1349,132504171552921),(1350,4464404833902378016800),(1351,4612194984015260254237),(1352,6161707950666083065870),(1355,9150670557827942441133),(1356,873796744135131270),(1357,4612194960923368357905),(1358,576525630670618671),(1359,1040432681274695830),(1360,7158124910807975280774),(1361,58639802126322834567553158),(1362,1085473625149415454),(1363,8523413684433464967302),(1365,8375353297447588159543),(1366,127008761307302),(1368,7600900817820719300686),(1369,936862535571259531),(1370,8523413689381267292294),(1371,7158178969948368552070),(1373,6973711529761297465501),(1375,15503843478),(1376,936862535705018507),(1377,6862837357200896417807),(1378,1085473625619234989),(1379,132501620662305),(1380,101716906614955),(1381,6530723931569323991072),(1383,127008760782983),(1384,7121294495597609738408),(1387,725148263845945392),(1388,1121528813870399654),(1389,995410430507106461),(1390,995409330122784925),(1391,124808261623946),(1392,869298094256513184),(1393,71333560143779537324466315),(1394,136904030462136),(1395,128658296397871),(1396,64878568546366),(1398,576525630402322494),(1399,113259361722383),(1401,56826413423925238221193362),(1404,1080966175620202523),(1405,481935193277063182),(1407,927847080649941007),(1408,8854941592625858428942),(1409,1089970077414260850),(1410,136355683680375),(1412,1117021364273741935),(1415,1035942277330567362),(1416,128656685891695),(1417,1089998118249316509),(1418,810744701695393960),(1420,98967590600734),(1421,8523413676186657964167),(1422,72844680538322124993282214),(1426,58639654561377445085495434),(1427,85765866643483),(1428,563016481593212990),(1429,576525630670954558),(1430,106663165239441),(1431,481917598943272974),(1432,75264524642109965081100456),(1434,4058499894839288782865),(1435,864790096045736000),(1436,8855473078960982507582),(1437,265742616665235481),(1438,563014832191529019),(1439,72844680538322124993249419),(1440,292759816382890001),(1443,864749957629435968),(1445,127008760971335),(1446,6862977020473640075402),(1449,7600896307069098254368),(1451,1085495067773780144),(1452,923341288442667156),(1453,100617260753031),(1455,16242204859),(1456,1089950282781990928),(1460,56826413423925238221193367),(1461,869297544769216672),(1462,851283146326794409),(1464,14832705692),(1465,13490192540),(1467,115460935975058),(1468,1121502421899878560),(1469,265729422391451670),(1471,7600896253739697168406),(1473,1040455770549117063),(1474,1044962120163614886),(1475,116562259886225),(1479,1085466478122491934),(1482,1053944579802652841),(1484,1121528814205984944),(1485,128108608643282),(1487,38690090857706758429335614),(1488,132505916833986),(1491,1085495615515713566),(1492,132505177284623),(1494,8892262983769765953582),(1495,12550225950),(1498,1121502422705234089),(1499,113813010899089),(1502,1121502422503882782),(1503,1117024664621293736),(1504,15771516958),(1505,74962293182682366792278184),(1517,8929061902373466046630),(1518,6899911046515666509959),(1520,136903493427381),(1521,1121528814071316649),(1522,15771058206),(1523,4612194984014522097681),(1525,136902151209113),(1526,9187532497135450030186),(1527,8633913996085943459883),(1528,562982392370028573),(1529,927841582420713487),(1530,4612167953620597465117),(1532,563013731270271036),(1533,4612194985665400274992),(1534,4058576456033222402062),(1535,73146875099735434166681735),(1536,85765933981738),(1537,563013731270271005),(1538,128106460790951),(1539,85768014356507),(1540,8744810635517526139046),(1545,15906717868),(1546,4929100957977402469016370397888576),(1547,4612231017210392829981),(1550,85222285762590),(1551,4612167953620597694493),(1553,44130884320813096521424910),(1557,102816619479187),(1558,810742502202146832),(1561,16242204843),(1562,9150666051479267508390),(1564,1035926881885814886),(1565,7084198277837396107289),(1567,1080981022718935184),(1570,932341339932188702),(1571,113813077803147),(1572,828762948898177171),(1574,7121271967153038532638),(1580,16309338339),(1581,1099011915177935026),(1584,85772310077578),(1586,9187347845152077373612),(1587,7600851288121161212048),(1588,1058442681200779430),(1589,8597218666330316988586),(1592,136905506594969),(1593,4058639521273291726862),(1595,4722659249834464370713),(1601,128656685785135),(1603,869298093920878737),(1604,869297544030847121),(1607,644064778452729887),(1608,6863017558368784269427),(1609,914281307998478367),(1613,842269899086766219),(1614,932341891634380939),(1616,797205857883873312),(1619,562985691509096480),(1620,132506990280849),(1623,13892845713),(1624,106663366598801),(1625,4612194960923368349713),(1626,4611978786491987329056),(1627,4612230989720387510304),(1629,1121528813870244016),(1631,94012271190042),(1632,136905506693301),(1633,562982392370012186),(1634,4612194984015260246045),(1635,116561252974737),(1636,316948617998546871340302073879),(1638,1085473625216540847),(1640,4169256928722756698144),(1642,4722875449006535335984),(1644,4612194960923368480800),(1645,833234654902837280),(1648,517946946456313898),(1649,1121502422705283232),(1651,132506722099376),(1652,136905573802137),(1653,851243555451494426),(1654,4685689757393031021134186086137887),(1660,103916131229862),(1661,562985691508981786),(1662,3357663238224448061471),(1663,75264192136757357949976608),(1665,14765203601),(1668,1085489019251589277),(1671,1089999766509469807),(1674,133606769811486),(1676,133604488110110),(1678,1121528813870096557),(1679,932341341542989959),(1684,126457662529583),(1688,824254950418858126),(1691,131955220668463),(1700,1080949679992610877),(1701,1080949679992332315),(1703,113257147129886),(1708,3357573159633824243729),(1710,1116992773615968284),(1711,7083837987118360289294),(1712,7600923351755667136544),(1715,136355684073591),(1716,6863008500583537827867),(1717,1117025762320244814),(1718,927784408554381371),(1720,8154420235271450837128),(1722,851283145185796126),(1724,136901882740917),(1726,810742502202245148),(1727,4722659249833994739744),(1728,136354877857822),(1729,1080962878159519856),(1730,1085496168627544240),(1734,1085495066498539680),(1735,98967926169768),(1736,8929043885775195013239),(1737,100063545024542),(1738,133053121749022),(1739,126456051982451),(1742,136351656632410),(1744,23878572599384038466363409),(1745,8855491099955487432747),(1747,136351656673399),(1749,927843781712404495),(1751,1053968764628787306),(1756,1116994974384054330),(1759,3357586661636411891726),(1761,1117024661198004336),(1762,1035927980054863896),(1766,1080992567254687822),(1769,7121285486748886106257),(1775,102262903144462),(1780,102262903136283),(1782,8892384612848361922736),(1784,1117019163908300858),(1787,124806851911818),(1795,1116971880411979792),(1797,1040445325389774995),(1799,1053944575707963435),(1803,1080990362393010288),(1805,1089997567486255182),(1809,1085496168560468137),(1823,1040455771018895529),(1825,869297544769216688),(1833,4612194984014454841361),(1840,4612231017210325721117),(1842,837755300987248698),(1845,83572548124705),(1849,1080949682677350433),(1850,9150454359204419666040),(1851,8929093430319905046642),(1857,131956832059503),(1859,1040432681274704047),(1860,1089999768120082543),(1861,128658296504431),(1865,55616786528941771397922950),(1868,1053968769125048378),(1869,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc31f89531331 0x1d5c01b817b02fe 0x1846ba83070f1a 0xc1c3c689b90f7a) (w 0x32c23abc7bd0276 0x4ea3c6c6370256 0x4ac3ab878d190e 0xc041818b188eaf)) (q (w 0x12be11284af0682 0x6b6322842f0359 0x32a23c6ca8f0c75 0x10c441d864310aa) (w 0x159c31d864105fa 0x12bc31980610c92 0x1ebe09587570c1a 0xbf4321878d0c81))) (q (q (w 0x159c25786330c92 0x1d5c30687af0452 0x18dc59644af8256 0x552257c4af0eae) (w 0x8542c4475790da 0x18fc317854f006e 0x1e342b189528f1b 0x254c2c4478d8c8a)) (q (w 0x90448c47af806e 0x1ebc2b386310f7b 0x27b452b860d0c76 0x174324878d0a0e) (w 0x18dc317854f0efe 0x25ac324478d8c7e 0x18fc2a58633006e 0x1f364a9878d007e)))) (q (q (q (w 0x157a3e8cca10c91 0x1ffc206841b0cde 0x2c6422189d5080e 0x1f0c31887d117c6) (w 0x4ac3e686450aca 0x18cc2e886370efe 0x110a3c6c78d007e 0x1f364ab80a111aa)) (q (w 0x126c587478d8f1a 0x1e343e6844311ce 0x4342b4478d8c6e 0x173c0d48bfc8fbb) (w 0xdc6228079003a 0x74272863300ca 0x1e61938037188a 0x101c0838ab30f1d))) (q (q (w 0x220a3f4c37112aa 0x41c1e383c9074a 0x8543dc43a58c6e 0x18cc03c86308fe7) (w 0x190401f8565143e 0x18fc3f4845680f3 0x158c03c862f0a9e 0xe961e183a480f3)) (q (w 0xf241ee8a3112a9 0xe946c083711102 0x18ca03cc63700f2 0x1e408643a59806) (w 0x183409d881880f3 0x10ea1e1c633006e 0x29543068649085e 0x2c6221dc6330c6e))))) (q (q (q (q (w 0xde424883191412 0x1fde01f81c10876 0x27ea3fdc13b0779 0x27a43fd80db057a) (w 0xdc3fb89eb0c86 0x183401f863305fa 0x1fde31b864914aa 0x1fee01f88390c65)) (q (w 0x201632386490c1a 0x202608680db157d 0x191c31982a90bde 0x29543fb88050c8a) (w 0x203601f842f0c6e 0x1fdc40288090c89 0xf0c217863714aa 0x2954324803f101a))) (q (q (w 0x147451943c38c6e 0x2e9c3d2855b021a 0xe8c56388188a3b 0x183401b83e31316) (w 0x10ec324856314aa 0x18dc1e181c1064e 0x1e943f387c48f4b 0xdc193843b0a3a)) (q (w 0x10ee2b181c10786 0x198c4ff8c0512e9 0x3464272801d044e 0x34641f188e7006e) (w 0x1fcc28e85650b12 0x70428383c3006e 0x70621d86330ac6 0x190c68a807912b5)))) (q (q (q (w 0x192401b81c10877 0x28c4083878e8383 0x147631b8955080e 0xdc28e87a70b11) (w 0x16341e181c11b2a 0x6b228ec6490c86 0x192428e81c113d6 0xcfc1808aa4835b)) (q (w 0xa742f781510686 0x191c31782970746 0x16242728bae8747 0xd043d2c227003a) (w 0x20c428247f7806e 0x18cc3fb84410f4a 0xe8c0d682ef05fa 0x1ee44198e610c62))) (q (q (w 0x365428e89eb0c8e 0xdc1e181c10c8a 0x295430686490c76 0x130444641ad8c6e) (w 0x10bc22081c18c96 0x191432381ad0c92 0x191c41b83408747 0x745d483208787)) (q (w 0xf0c10382270382 0x18fc21780370746 0x19143238649035a 0xe9430641c18c5e) (w 0xe8c0e083548747 0x295421785ef053a 0x6b431f85d30c92 0x18dc41987b90c8e)))))) (q (q (q (q (q (w 0x1d220e0c62f0c8a 0xd021aac5d3006e 0xe8e0a88925154a 0xc0455285151631) (w 0xe940a888ed0746 0x18c40e083550c86 0x192431d842f1cc2 0x6b431f8a550c1a)) (q (w 0x18dc41987b90c8e 0x10bc32387fb0c8a 0x18dc52a860d0c92 0x10bc45f41c18c8a) (w 0x183431982fd00c2 0xd5631b864914aa 0x1a0a1d1c2bd0abd 0xdc1aa83a30276))) (q (q (w 0x18cc17e80610382 0x192452a860d007e 0x14d432143558c6e 0x174c1d1c649006e) (w 0x1eba1d2c1ad0c7e 0x159c0d6863f0ba6 0xbe4603881c8787 0x192431d83c30c62)) (q (w 0x191431b8a550c1a 0x15721aac3550c5e 0xd5402e83c38efe 0x7061d281c1035a) (w 0xf0c220878d0ac6 0xdc3e34355835a 0x36040e085070fe6 0xe963bf81ad06aa)))) (q (q (q (w 0x1924217882f17c9 0x141c3f98a550c1a 0xebc33584c10382 0x18dc0d68355111a) (w 0x10ec0d6c3a50882 0xde01b86490382 0x170a0e0c4db11c9 0x4c31b8355949e)) (q (w 0x17521d2c009001e 0x1ad20f2c69f03ca 0x3aa1d7c6b709b2 0x1852078c0f104ce) (w 0x2c9c35780f9180e 0x5d653a81748877 0x11062f1812f0c41 0x147630d82f10d81))) (q (q (w 0x118a335c1a90de9 0x4dc22e44338866 0x1a3c09b85d488bb 0x1a0e6b4869688c7) (w 0x1e3632181310c45 0xab23d2c03f1115 0x212c1e447af80ba 0x1b223c7c7510f1e)) (q (w 0x28946b347bb8f76 0x1fce28389ec8f8f 0xeae5cc83ab11b5 0x5e1b18851002d) (w 0x1fde2c081370f15 0x9e60d482790b11 0x190a3fdc7ad0b11 0x201636485e5026e))))) (q (q (q (q (w 0x11a2231c4630c5d 0x202635f85d91516 0x4dc2e585db1515 0x2992404c809026a) (w 0x1dd41b8880d8726 0x20a607e842c9027 0x822234c469024d 0x19c32142099066)) (q (w 0x336438a48318bca 0x20f601f889a906f 0x2ffa425c29719a1 0x12f4491484d800a) (w 0x61468f884d1086 0x1bfa429c00300fe 0x238242ac63f03d2 0xc4f9485f90a2))) (q (q (w 0xc03e88269107 0x6c410e81fe904f 0x1a2c2254889830a 0x36c09e812b117f) (w 0x170a46ac03f0276 0x143402848e18262 0x1d447c839100ae 0xe46470865480af)) (q (w 0x1e4a44dc4eb1135 0x15144ad48e19942 0x11ec0d18c3491cb 0xe140d284a491ef) (w 0x187c409861a834b 0x136426d84dd0c42 0x35c42643858c32 0x1866472862681af)))) (q (q (q (w 0x18442b388530709 0x186c26c862109be 0x20ac30a438589ba 0x113c1c286130ace) (w 0x189c2a285070e9e 0x187c27684dd0c36 0x186426c862109b6 0xaaa1c2c6270a5a)) (q (w 0x165c2d58545019e 0x9640b385990486 0x1a640d588cb0146 0x84410986910c9a) (w 0xbcc3c082f305ba 0x15cc179826b065a 0x28e13581230b1e 0x15cc0518cc90245))) (q (q (w 0x28e179858f04d6 0x110a067c10d088d 0x19ec4c74167879a 0x265c4be836306f6) (w 0xeac4c2894106c6 0x2b620d5c4910596 0x1dca109c46b090e 0x158c109821d0a2e)) (q (w 0x21dc4a0860f0336 0x153406682730356 0x90e09584468337 0x258c55684fd1475) (w 0x1604471425986e2 0x15243238d9d01fa 0x32c2155c19b04e6 0x1524375876d028e))))))) (q (q (q (q (q (q (w 0x191c2a680cd0ac6 0x329a1d5c5490336 0xeac36688df04ee 0x15243238d9d0556) (w 0x90c0cd82731b4e 0x9de2a4819b0df6 0x2ab455a80251481 0xdc41f183c88557)) (q (w 0x191c1398d9d191e 0xeae0cd82430a92 0x9da2c7c1f906c5 0xf8c6f642778756) (w 0x165e1b8878e8757 0x26044284599821a 0x9dc2d5c10d0b32 0x3342a4819b0dd6))) (q (q (w 0x19bc62d419b8a9a 0x106c42885370abe 0x7413c86c484ef 0x16042ba821d045a) (w 0x81c0cd854f0afa 0x157c337852884f3 0x30e413c86628c23 0x184429b853906c6)) (q (w 0x1c342e888e7093a 0x106c1b487150ac6 0x1b6c0868277082e 0xb5c0cd87610a9e) (w 0x9de139854d019a 0x9dc1fc84770c7d 0x66c2a7842f104a 0xf64221427784e6)))) (q (q (q (w 0x184420d427984ee 0x288c29cc3fd0a6e 0x33413c85630ba2 0x153c36d82d70a9a) (w 0x9e6139819b0ec2 0x110a137c49d04dd 0xff4236427784ee 0x11b2308c8b507de)) (q (w 0x184413b4619912a 0x66c13c854f0db6 0x187a0cdc54d019a 0x14646e242778852) (w 0x1cb40a286c50c7e 0x111c30c83f904ee 0x1c5441285750886 0x9cc2a680cd021a))) (q (q (w 0xe044ba42778a9e 0x22942ad835d06d2 0x66c2a680cd0ac6 0x9e613b82730ec2) (w 0x158c38689df1489 0x1b6c0cd893d0aea 0x14ac2a7871504ee 0x9cc3b082790a6e)) (q (w 0x17aa13bc54d019a 0x329c1988723042e 0x172a13cc5810aea 0xdc42c7435d9536) (w 0x14e2214c95507fa 0x1f8a28cc3fd1736 0xcdc56845398376 0x163e4d683408aeb))))) (q (q (q (q (w 0x18465568371140d 0x22bc47681a31629 0x52465846218686 0x19ee09b8cd08c9b) (w 0xfc36680610b71 0x164c32381230196 0xbcc3944699807e 0x1c1a3c7c03f0d9a)) (q (w 0x1e3c34c482b81fa 0x203a34cc6471056 0x2e42c4478f819a 0xfc19186a0901f) (w 0x117e22f882b8b26 0x20ac09383211285 0x83c033803f0d42 0x54419d860690a7))) (q (q (w 0x4ac01f86a1112b 0x191434388530df2 0x1be2465c12b0bce 0x191401f86a1112a) (w 0x127458148958256 0xa7414b8725158a 0x544673860710ca 0x216c01f86a1019a)) (q (w 0x8fc465871f112a 0xa7634386450496 0xa5c40388650c0d 0x1c7c42d88ed0686) (w 0xfc35080cd10a6 0xcec350449d88ce 0x234c38f433b807e 0x201c16488ed0e4a)))) (q (q (q (w 0x119c19d860701da 0xa7424e86f909d6 0x1a1c41580cd0bce 0x92c0578645047e) (w 0x20542d3429d8152 0xb2447685670e4a 0x53441580cd100e 0xcec6e9802e8677)) (q (w 0x374c118402f829a 0x34441580cd1142 0x8c601f86a10c0e 0xfc35083f30c0d) (w 0xbc11881470c4a 0x2bc12580a9053a 0x22da017c645047e 0xcfc095812700ce))) (q (q (w 0x1a84343882b01a2 0x95412e89e10c8a 0x181a054c03f005e 0x9544f080a9124a) (w 0x39da017c03f005e 0x3224403833f1216 0x119c3c540a9829a 0x1a1c41580a90bce)) (q (w 0xc1433482ec8153 0x2bc1cb8624815f 0x191401780a901ea 0x1c7c26f845e805f) (w 0x338c57040a98d0e 0x1c7c19a80a8815f 0x51e0f8845e8153 0x8d473b81530681)))))) (q (q (q (q (q (w 0x8dc22f84e90e22 0x8d603387708463 0x1a84415812b0c8a 0x8c42f38607007e) (w 0x1dfc343802f0152 0x20ac06687ed0152 0x2a7438c402f8d0e 0xba054c82b019a)) (q (w 0x119c18f402f83e2 0x179c382864500ce 0xbe343802f0d72 0x1be2118c82b0e5d) (w 0xbc0a98231195e 0x117a017c1f10d0e 0x1ae2118c02f00c2 0x1c142b3872703d2))) (q (q (w 0x181c4798687019a 0x2a4322802f0d96 0x2a601780610d0e 0x1c7c2f383f51351) (w 0x1b2c343820d0416 0x1ae212ac0a9005e 0x184461829d8ace 0x1c6412a802f0d96)) (q (w 0x179c545862509ca 0x1c7c27586f9087a 0x1b9c054868709be 0x20ac3c7402f8462) (w 0x1f8c12c871e8153 0x116c0178e8909b2 0xcbc36542318e32 0x343c3088e8884ab)))) (q (q (q (w 0x7c1f0433588b6 0x1f41184025804a 0x6ec2b38d0f193a 0x2882118c147005e) (w 0x81425483c708ea 0x1c7c1f1864507da 0x51c6878e8909b2 0x32c233802f1056)) (q (w 0xcee11885670e32 0xcec11885670669 0x20ac0f88589005e 0x20ac4b74231819a) (w 0xcee3928591066b 0xba1cbc9710d95 0x191407b82f91082 0xfb635c87270c4a))) (q (q (w 0x1c7c12ac22704a9 0xbc415871109b6 0x117c095820705f2 0xfce39381f10c4a) (w 0x127610382f90ef9 0x137437c880111dd 0x127436582270e3e 0xbc1f6845f07e6)) (q (w 0x19140f887270256 0xaca1f6c6b90c4a 0x4ac32283ed00ca 0x9521f6c6b90c4a) (w 0x7c40544255840e 0xfce0a884468153 0x47a22fc14b07d9 0x99c19d8b5915ba))))) (q (q (q (q (w 0x87c38f8b030582 0x321c3128219044e 0xbbc17c8341067e 0xbc373845f05ba) (w 0x33ec365433b85ae 0x20ac12a433b8676 0xcec3934255805e 0x169e1548724893b)) (q (w 0x1ae224ec49d0d71 0xbc0d381bd0676 0x184612e879a8677 0x1a1e1e5804f0951) (w 0x119c2b38ca70d71 0x1df624889008e5f 0xf223c7c1871405 0x14143f6c203180a))) (q (q (w 0x12441e08478900f 0x69c24e484191b6 0x1276017820110ba 0x181a429c9910c89) (w 0xa6c15486a11006 0x1c92401c297005e 0xcc414b880310ee 0x20ac11380610d96)) (q (w 0x200e1038467005e 0xe5e1038467072d 0x2d6449a8a55023d 0x2c0c185833f04ce) (w 0xe5c10c814b043e 0x216e01786e70c9a 0xfdc3f488970ee9 0x1f4a3f4c44b088e)))) (q (q (q (w 0x8943f4833506e2 0x200c38f802f0dce 0x216c1f68b73072e 0xe5e35c81f10e4e) (w 0x200c0f883350e3d 0x7c61cb8231157e 0x1ae4382894f0c89 0x21bc37c84670ace)) (q (w 0xcd622183f50bce 0x2a619a886f0151 0x232425f84c10b29 0xcec24e81ff122e) (w 0x15a407d82f90896 0x106c11886b907da 0x29542038625082e 0x1c1449a83630e4a))) (q (q (w 0x1b9c054866313d6 0x2a639381f1005e 0x136437c88130e31 0x2a438f86e709ba) (w 0x51c01781f1150e 0x3ee48b84be8153 0x7c6193806118ed 0x112a118c1510895)) (q (w 0x339c63581bd08be 0x3a24139802f044e 0x1c7c27386f907c6 0x2a4388814709b6) (w 0x3a24429833a866b 0xcee35c87270152 0x15dc23382550a05 0x1c7c27386f907c6)))))))) (q (q (q (q (q (q (q (w 0x2a4388814709b6 0x117e27c8c6a872f 0x9cc22f8acb0a09 0x139c37c83e3005e) (w 0x2a438884db0e3e 0xbcc19d83970aee 0x51c19a86cb0e4e 0x3a242b384670d72)) (q (w 0x1c7a017c0a9028e 0xbcc14e43358e92 0xbc350803f0d96 0x2a40a38e890e4e) (w 0x181c00b85a6853b 0x1cbc3738a8b086a 0x198c74487270d96 0xfc030829d04aa))) (q (q (w 0x21bc233802f0d42 0x1c440a384e70df2 0x159c1f640178152 0x1be43bf8e89002e) (w 0x2a4388814709ce 0x1840548711066a 0x33401786a1007e 0x20d436140179056)) (q (w 0x159c35380630c66 0x1e6c3f180650196 0x6fc592402f807e 0xfc0c386bf005e) (w 0x2e0c0d18c14805f 0x61c01f8e8703fe 0x17e442385d88153 0x32c54c80db00e6)))) (q (q (q (w 0x9744e287a90c66 0x1afc0318087048e 0x159c2b1802f030e 0x20a066c065007e) (w 0x1400580b511ea 0x86c5ed82570cde 0x61c3f180cd02e6 0x159c2b18739005e)) (q (w 0x91c50589c4816b 0x1ce405a81bf1b1e 0xbc2b38187007e 0x12ec49f40b58ac6) (w 0x7fc12e81b5010e 0x61c01780b51d0e 0x140a017c03f0cee 0x61c47b84030782))) (q (q (w 0x18c03087fb1d0e 0xfc33b802f08b6 0x1b045a383ba816b 0x100c1b2802f0d8e) (w 0x1dea066c03f0cee 0x9cc05a85531306 0x1b1c232806300c2 0x2d601f802f08b6)) (q (w 0x2d42be8aad0199 0x61c03281f71812 0xfc33b802f08b6 0x19dc0c38260816b) (w 0xf1c3fd40cd807e 0x30d43d984fd028f 0x210c6c7804f019a 0x18428780b50406))))) (q (q (q (q (w 0x116c3bb818700c6 0xb9c01f8677005e 0xfc35f846e816b 0x5ac0698892819b) (w 0x51a0dac03f0392 0x1e4c02784fd008e 0x18447b87b3036a 0x3343bb86bf00c6)) (q (w 0x2d43cd848b004e 0x61c017845b0806 0x2c92013c03f0cee 0x1afc1588d8f0f26) (w 0x2d4245893f030e 0xfc33b802f08b6 0x202446a4027804e 0x1f436086331206))) (q (q (w 0x176406587e300c6 0x116c5248c350452 0x61c01381ff005e 0x5b2023c03f0cee) (w 0x87459b804701ba 0x61c0ff86bf186a 0xbc22d8b1b1492 0x11e01f8677004e)) (q (w 0x1cc360831b0bb1 0x1dec06e865500fa 0x119413980470aa6 0x116c58d840306ca) (w 0x9c3f18065005e 0x1b02023c03f0cee 0x1b242ec831b155a 0x97459b874d0436)))) (q (q (q (w 0x1940238a9f0f36 0x9c3f181ff1492 0x61c22d840306ca 0x9e01f802f0cee) (w 0x1e6c06580d308d1 0x1f4319865504a2 0xfc33b806300fe 0x4244e54047804e)) (q (w 0x99c08686cf0d86 0x8742b2800d19f2 0x18cc15180830f26 0x2d601f801f0d82) (w 0x9743a685230151 0x1b1c0d180b50f36 0x9c2ec8047005e 0x2a601f8677030e))) (q (q (w 0x4cc086810900d5 0x33e413382af0bf2 0x1e4c10e8565001a 0x1f8401180830d02) (w 0x9c15186330152 0x17640238677030e 0x9243a6406b807e 0x1ac054c48b1d0e)) (q (w 0x1ae01f80270cee 0x1a9c367881f1679 0x19545c18021089e 0x61c0ff8793034e) (w 0x9c01786c70cee 0x12aa010c03f0d92 0x2d62ec86c900c2 0x1f84066c3650635)))))) (q (q (q (q (q (w 0x1b2433b8207016a 0x176402386c100d6 0x1ac1518021007e 0x8601f85d9008e) (w 0x1f8406683710d81 0x1764364823d033e 0x8410187e303a6 0x11e01f8677030e)) (q (w 0xfc08688eb088d 0x33e402580410dca 0x2cdc05482af04ce 0x1f8c0e980470446) (w 0x9c0c380210406 0x924592803f0cee 0x74c0238223166e 0x1afc01087e30406))) (q (q (w 0xfc0138677030e 0xdc403486c08043 0xfc0cf87e10c66 0x1060c380650406) (w 0x2c9437289210d81 0x74c0208b370492 0x8403287e30406 0x19dc0c386bf0bb2)) (q (w 0x1b02010c027007e 0x13c44086c311d2 0x37dc03987e3034e 0x113c3cd802f0d8e) (w 0x122c158818711ee 0x88459b80270492 0xfc33b82290436 0x944592402f8042)))) (q (q (q (w 0x7fc3c98a5f0caa 0x61c0138021005e 0x8601f86bf0cee 0xc3a017c1330515) (w 0x162c30540419a3a 0x159c2fb40478c12 0x1ae01f85f48097 0x164a05ac64d0b95)) (q (w 0x33619185f5007e 0x151c069cb2b0c05 0x182c304858b0c02 0x17e20a3c5670172) (w 0x39842f6814b11e2 0x21bc3bf842f0bfe 0x2bb42fe416d8c12 0x18242a3858b02da))) (q (q (w 0x5a0b6c26b0c02 0x182c0b681b58ac6 0x162c06981470bee 0x180430485470c16) (w 0x34e0a385f704d6 0x110c5d083fd0c31 0x20bc2f6416d90de 0x162c4468a550982)) (q (w 0xf8c21781470bee 0x14b400b816d021a 0x17ec304860b01a6 0x290c16c85f0828f) (w 0x1d440a3835f0393 0x5c0b6810d07c6 0x182c2fd80d30a5a 0xd7c16c40d38c12))))) (q (q (q (q (w 0x1742e9880e828f 0x34c2fd844702da 0x74e30085fd09ce 0x74c2ae810d13d9) (w 0x7244f641d381a6 0x1aa0e4c5fb06be 0x1f42f981550642 0x89c040406b80ca)) (q (w 0xf1c048806b02aa 0xd8c3448a13040e 0x29543bf860100d7 0xf8c3a881c910de) (w 0x91e06981d30bf6 0x19ba12acc590ffd 0x106c2af82550aca 0x21bc1238407081a))) (q (q (w 0x2eb2123c0d303a6 0x17d40c888c706b2 0x20642fc803f17c2 0x105c2af8365052e) (w 0x1d443008407081a 0x4ac43783b3012e 0x1ac1f1826f0efe 0x17b412389e90906)) (q (w 0xf8c3a881c914aa 0x34c0e9886f0efe 0x1ae30585fb0c02 0x25e2069c3e30b2d) (w 0x110c20b84070b56 0x726260864a8323 0x17e4113873f0be5 0x15142c580b91376)))) (q (q (q (w 0x74c0e4850283a7 0x166400b89eb0c12 0xdb452a85ed0bfe 0x182c221842f0322) (w 0x17ec03580d30bfa 0x159c4a785f68323 0x17bc5cf86030393 0x1ac06985fd0256)) (q (w 0x6441fa85cb0bf6 0x1824305858b0172 0xbe402541d3802e 0xd944e88603142a) (w 0x10d420385ed082e 0x18240e98447085e 0xf3403580d30bfa 0x5c0c885fb116a))) (q (q (w 0x7242f7404b8c16 0x17ec03580d30bfa 0x4ac0c883f50b96 0x274430141c9888e) (w 0x16f420b83650392 0x34c2fe804b13d6 0x6441e685fb00d6 0x27442ff404b8bfe)) (q (w 0xd942b185fd0c06 0x22d402583fd082e 0x1ac0698191079a 0x33c00b404b8bf6) (w 0x7440985fc80d7 0x137c26e86030c02 0x33e2fd84d909b6 0xdd41fc8aab0be9))))))) (q (q (q (q (q (q (w 0x180400e891d13c6 0x64626d84df019e 0x17ec09585bb0275 0x6460c885728393) (w 0x184066804b0c0a 0xbcc1de41d3802e 0x12c30285fb0c16 0x15342fa85f9019a)) (q (w 0x74c2a586010392 0x2d20e4c5f7002e 0x17e42fd813b026e 0x11541ba40b58bde) (w 0x33c3018601003a 0x74e26c84db09be 0x125c1b183a90b31 0xbcc21785870a32))) (q (q (w 0x2d40308cfe848f 0x17e42fb82f3019a 0x2e1c10b85ca84af 0x95c241851917f6) (w 0x182c1238443079a 0x74c2fb85f90bf6 0x12c30280cd0392 0xbcc1de8532848f)) (q (w 0x17dc2fc85fb0c16 0x3340e481d3016a 0x91e123804b0c0a 0xfe4221842f08ed) (w 0x172c06583e50836 0x17bc2ff8d5911be 0xf1a12bc0b50bee 0x17c403e85ff1926)))) (q (q (q (w 0x37142178751143e 0x134c2c48a45020e 0x17dc2f780610bf6 0x12c30281c903a6) (w 0x33412b801d048e 0x182c5c3835c84af 0x134c12b810d0886 0x17ec2c485470c12)) (q (w 0x2d42fb85f900c2 0x12c30280cd03a6 0x2d60e482470c02 0x159c30141c98aca) (w 0x2d402586051076 0x14d2123c60b085e 0x72458986010ba6 0x182c12382fd0bda))) (q (q (w 0x33402586050bf6 0x9452042478bf2 0x33c301801d0bfa 0x9626c84df09ba) (w 0x181406680b50f8a 0x14e400e40cf8096 0xbf42f8832f041a 0x2e1c04985ed04ea)) (q (w 0x180c5f385cb0c9a 0x18042fa89e30ace 0x33c0e485d3013e 0x110c22383cd0256) (w 0x2d42fc80610bf6 0x182c0258605019a 0x259c2fe40b5848e 0x17d404f8588819f))))) (q (q (q (q (w 0x16340668025007e 0x2d402586050c16 0xfec48140258aca 0x36842f7409f80d2) (w 0x4ac0a985ed0b96 0x4340e4c4470e5a 0x942fb80b5019a 0x3340e442478bfa)) (q (w 0x942fb80b50bfa 0xea447f83f68393 0x17fc3de860a84af 0x72412b864d0bda) (w 0x17d42fd8247002e 0x942fb80b5007e 0x1d042f741c98096 0x4ac0a985ed0b96))) (q (q (w 0x17f40e4844b1262 0x72601285f7016a 0x5c1208cc30c15 0x3dc01f85f5048f) (w 0x2d449885ed0bde 0x162214ec0250bee 0x182c2c685971b8a 0x18142fd829d03a6)) (q (w 0x74e01f80cd0096 0x91a14ec1c9016a 0x41c01f85f509a6 0x1cb42f685ef01ee) (w 0x12c0e4829d0af2 0x942fb80b50bf6 0x91c23e8abe848f 0x111c396812b0bde)))) (q (q (q (w 0x17ec0e4829d0af2 0x9405a80cd0096 0xff40c880168393 0x3342fd810712aa) (w 0x18142c880250bee 0x72430485490096 0x64605a803f0bea 0x3340c889490bf9)) (q (w 0x152402586050b22 0xfc2fa81c90c12 0x3342c44191816a 0x72430485490b22) (w 0x136c05a803f0bea 0x12c30281910c02 0x33c05a81d30097 0x17b42e585ef01ee))) (q (q (w 0x112c095814b02a6 0x2d401285f70096 0x1094289404b819a 0x14b41208a15103a) (w 0x207400b40cd8a92 0x17540348694819f 0x17a403486fa81ef 0x34245b983c28323)) (q (w 0x141c22d8773088e 0xfc0f3821500ba 0x72638b86df00c2 0x724427858b1c1d) (w 0x2fb45b541d383ce 0x17433f88ed122a 0x74c38e858b0e36 0x1c720e9c0610e2e)))))) (q (q (q (q (q (w 0x1baa0e9c1d30b1a 0x1bf2123c6ef0b16 0x4344f5429d874e 0x298430c42af8aba) (w 0x8ec457833f09fa 0x184476803f0ce2 0x388c2ae42d9848e 0x91c45a840705b2)) (q (w 0x112c2238785055e 0xabe0f380610efe 0x1e5c4d38c8904fd 0x22e42238579021a) (w 0x14940308a850896 0x17ac2c685e485b3 0x1a942c6869e861f 0xb6218dc061007e))) (q (q (w 0x141c2b442af855e 0x1adc197c2150643 0xabc70784ef0b1a 0x1b8a157c1d30352) (w 0x1dc219ac6ef0b1a 0x163430286431062 0x159400b433b8af6 0x192411a860a86b3)) (q (w 0xc3c18d857b0676 0xa2e2bd828a846b 0xcee324858d0c85 0x8d21aec0d10049) (w 0x1840a981510256 0x5440234235855e 0x544012436d80c2 0xabc095828a804b)))) (q (q (q (w 0x54c02e87a08517 0x8d415780610516 0x1a8c2c586a48517 0x18401f805d072f) (w 0xa2c0688024874f 0x1841578235074e 0x940a885f6804b 0xe9c030828b01a2)) (q (w 0x74c0d482af046a 0x8d402e87b8804b 0xe5a012c025055e 0x1ee43d0852f01a2) (w 0xfc095805d06da 0x34402541d380c2 0x18401f8396846b 0x22bc5e186708517))) (q (q (w 0x1840a8851513ce 0xb4c41142af88ca 0xb4e030803f05a2 0x1a5c60f888f0d29) (w 0x1a9453e81e10c26 0xb1c0e48ce114b6 0x9401f82d3042a 0x99403082ef09da)) (q (w 0x72419784ee8393 0x74c0308343055e 0xabe1ae852e8393 0x30b446381391632) (w 0xb241638a831afa 0xc041818305007e 0x1840e981c90686 0x339c0f9829c8273))))) (q (q (q (q (w 0x8ec3d081790346 0xc0c1a181390516 0x15ec2bb81d30392 0x1c4a09cc02500c2) (w 0x388c0e4c7150b16 0x7ce03083030476 0x19fc61c84870ee5 0xc0c18081f300ba)) (q (w 0x1a6a0f9c061007e 0x116c3b986b319c2 0x18401f82150a0e 0x4e40f982ef004a) (w 0x4bc15942c783ce 0x1f2416e42d380ce 0xc34338430189de 0x72471183010616))) (q (q (w 0x18409c81f3058e 0x4e6177802503ce 0xfd403081530895 0x74a09cc1390393) (w 0x4e4030834102a6 0x7ce1f183c68273 0x15ec2bb87350c7d 0x1dcc0128139040e)) (q (w 0xfc10a850708b6 0x1dcc53f81e700c2 0xfc10a850708b6 0x18409c823703ce) (w 0x5e439a862e858f 0x15ec2bb8a7f058e 0x9409c8237040e 0x854283845b0ee6)))) (q (q (q (w 0x7ac0f38061007e 0x4e4103857b0aee 0x15dc44e4179804a 0x1e8401282070af6) (w 0x5e40308139046e 0x7ac3bf829c83d7 0x4e411b81d302f2 0x22b4369413980c2)) (q (w 0x217a0bcc34d069e 0x74e251835f06fa 0x7ae19e815105a1 0x856030803f0682) (w 0xb1e2ea82d30c25 0x8bc159858d0d6d 0x4ac0a5833b055a 0x1c5a117c0610af6))) (q (q (w 0x1c0a169c71d0b1a 0x19c19d43018b1a 0x54c117832f861e 0xcec15780610272) (w 0x4ac0a88153061e 0x8be09c831b00c2 0x1c8c57c831d0d6d 0x182c59d86bc855f)) (q (w 0xc0c15682af0b1a 0x279c1a081c3061a 0x149403088af16f2 0x8bc09c82d30636) (w 0x1c46578848855f 0x15dc39a830f165e 0x4e416980250af6 0x961578207045e))))))))) (q (q (q (q (q (q (q (q (w 0x4e401282d90d79 0xb6435b42af845e 0x4e4157858d004a 0x9609c833b045e) (w 0x4e635b858d0d79 0x8be1a8835708d9 0xd3c5538335115a 0xfc1a98009069a)) (q (w 0x111a157c1e700c2 0xb4e012856313d6 0x1dfc3c2855d088d 0x3ec04c42d385a6) (w 0x105c0ea81df08e2 0x225c11584070682 0x9fc250825706c6 0x27a43c885791402))) (q (q (w 0x22e422588a9134e 0x1c2204cc061088e 0xb4c04c40fb8602 0x26615780250ac6) (w 0x15ec19787710675 0x17403081530256 0x17418d804b0132 0xb4445d40998132)) (q (w 0x77e030803f0ce2 0x32a2157ce4300c1 0x112a11bc061046e 0x13dc22542d187ea) (w 0x1ee4068802e85a7 0x1e84023828b0af6 0xbe04c85250392 0x26601783f300c1)))) (q (q (q (w 0x23b411d89250ce1 0x33a0e4c06102a2 0x29dc17787c90ac6 0x724277828b124a) (w 0x184012852511ae 0x18446b8671005e 0x33ac10a40cf8a4a 0x29542b187c9002e)) (q (w 0x33c0b9822d137e 0x9414582470132 0x18446b81c909de 0x19c204cc02f0a4a) (w 0x8c425884fb115e 0x1452067c06102a2 0x133c06741c98466 0x149401780250132))) (q (q (w 0x3cc00d8e928133 0x54433882bf01da 0xd8c11b840f00c2 0x1e140e480cf07e6) (w 0x7b46c6806102a2 0x91c0a887850946 0x14940e48099004a 0x3b2012c061005e)) (q (w 0xcc002801b0f9e 0x112c3ec80950706 0x2fac4f384b1088e 0xbc01282c902a2) (w 0x8d4093401b80c2 0x3612017c069004b 0x9204cc3410c42 0xb4c3dc80650256))))) (q (q (q (q (w 0xf8c673808d0fda 0x89c28a828b007e 0x15ec00d801d0a4a 0xbc3dc402580c2) (w 0xd0c443812b0f42 0x149411385150516 0x1842bd801b003a 0x2162017c025053a)) (q (w 0xfd43d087b9046a 0xa7401781a30a0a 0xa2c28a8047004a 0x742928061044e) (w 0x77a012c57b0036 0x742928227115e 0x94030857b0036 0xa741f18806805f))) (q (q (w 0x89c01f806500d2 0x15ec00d801d0a4a 0x78410a404780c2 0x7429282270ce2) (w 0x94030857b0036 0x1e840238126811b 0x8d4017812b02a6 0xbe2bd80610516)) (q (w 0x90400b87ff088d 0x22d415182db04a6 0x32a4603896907c6 0x363454b809d145e) (w 0x2343ce879903aa 0x22bc27782ef0ce2 0xbc0a8858f0682 0x89c1458247007e)))) (q (q (q (w 0x6c00e852500c2 0x963dc80250af6 0x6c00e82270675 0x1cc2017c0610af6) (w 0xd0433f8c651a3a 0x18401f80478686 0x7419d802f004a 0xcec02e857b0036)) (q (w 0x174023402f804a 0x6c00e803f044e 0x11e01280610af6 0xab4046cb3b0271) (w 0x9fc3e587990606 0x741a1834113ce 0x94030857b0036 0x276023831b005e))) (q (q (w 0x4ac0a882350b5d 0x15ec00d801d013a 0x11c18d802f00c2 0x33e5bd8138813b) (w 0x86413f85610049 0x74030809d008e 0x25e209cc57b0036 0x4e46028cc117c2)) (q (w 0x11c10c81c3007e 0x74030809d043e 0x4e6012857b0036 0x8640e1827f0edd) (w 0x18404e821f008e 0x70e2bd801b003a 0x8140328dbf01f5 0xc3c0e182ad0272)))))) (q (q (q (q (q (w 0x74030809d044a 0xbc023857b0036 0x87c6bc8d8e805f 0x15ec00d801d0686) (w 0x75413f802500c2 0xabc0464047805e 0x273407d408d8636 0xc4204ec84900d2)) (q (w 0x1f2c19d808d05c6 0xcdc0a8814b0f5e 0x75413f8025008e 0x2122023c061005e) (w 0x25e42508371136e 0x2f842b080fb16e2 0x33040a9830f0256 0x8d45da833d1b1e))) (q (q (w 0x2fac0a587af0676 0x9402380af0636 0x15ec00d801d005e 0x41c04e408d80c2) (w 0x363c5f0808d0886 0x4ac5da8335067a 0x54c187814b0f5e 0xbc057833b046a)) (q (w 0x74012804717d6 0xc6c030857b0036 0x9fc0d880ce811b 0x1ebc19d8235011a) (w 0x2fac05787cb0296 0x6c00e831b008e 0xbc01280610af6 0xd040ea8c64808f)))) (q (q (q (w 0x89c01780250686 0x15ec00d801d00c2 0x6e012804700ba 0x2cac38d40258b12) (w 0x6c1d980970ace 0x11e2328873005f 0x11e0238a370e25 0x197c02ec5670e35)) (q (w 0x194093864680c3 0x2112046c3b3012e 0x1b3417783b3012e 0x276046801b1cea) (w 0x1f8c38984e100b9 0x6c1d980970b12 0x11c12682ec80bb 0x17403e807f0b8a))) (q (q (w 0xa04102405d813a 0x1a8c1d98097011a 0x274176823f00ba 0x1fc39b8d1e80bb) (w 0xecc04b809a811b 0x146a02ec05d01ea 0x1d24389409b8766 0x88c39083b3012e)) (q (w 0x67c5c2801b03fe 0x1c4a04ec6eb03fe 0x5c04e817f00c2 0x6c1d980970aca) (w 0x26e00d809a80c3 0x2762b383710951 0x17a409b880100b9 0x39d4366809d00f6))))) (q (q (q (q (w 0xbc389800b00c2 0xbb454c8e0a80bb 0x1bac017871300ba 0x191c023800b000a) (w 0x11e04685c4805f 0xecc04b865f0e25 0x13f45df405d8036 0x32741b884790792)) (q (w 0x1f402e806108b6 0x159c38d802f008e 0x359a017c565002e 0x2c12023c5650fc6) (w 0x1f4023805d8aca 0x1740174061805e 0x61c61585c4811b 0x15940238d6700fe))) (q (q (w 0xbe0178061011a 0x1f8c58285630ed9 0x404022802f0df6 0x1f1a030c8730c8e) (w 0x93c5ad85c501ba 0x1c82046c7611ace 0xa5c58e85e90cf6 0x1ea45ad80770c8e)) (q (w 0x7fc1038c2b0b8a 0x79c3f181870042 0x174030808d0b02 0x17145af837480c3) (w 0x1742b281871856 0x2d7c61a409d811a 0x2cfc3c38187032a 0x17a409b8065030e)))) (q (q (q (w 0x79c010864700e6 0x2db406d82d4815f 0xbb4245879b19f2 0x11c0c381ff015e) (w 0x1842c0803f0aca 0x11e439805d013a 0x1a8a02ec01b101d 0x1861918593007e)) (q (w 0x1ce03b80730b89 0x58404683f106e9 0x1bac02381a70376 0x1bec2b3871b0e0e) (w 0x184012808b0546 0x2c1203bc5671612 0x22e0fd85651856 0x1dc2f48073008e))) (q (q (w 0x159c58480610b12 0x22c01740478036 0x11c03e807f0b8a 0x2ab4595871280e7) (w 0xbc0fd80610e36 0x159422d8073008e 0x340a023c01b0ace 0x5c030ccaf021a)) (q (w 0x284307821280e7 0x4f4095806080ef 0x68c07940618276 0x1b02045c1a5094a) (w 0xdc681408d90f2 0x1cfa057c785013b 0x7a435640cf8036 0x3ee06786fd0de2))))))) (q (q (q (q (q (q (w 0x279a09ccbbd1899 0x2794381417f844a 0x1b0c3848e6b0bbe 0x6c26e84f4832b) (w 0x68e05c8948833f 0x6962e781350b95 0x69409f81370bdd 0x1c0c65986ae827f)) (q (w 0x69631d87090bbe 0x259a0e1c2f31039 0x6c0d141c98172 0x77e10e8c688347) (w 0x15ca0f0c01b070d 0x2a1466341ed8036 0x23ea10ac15317c2 0x92400b422d8036))) (q (q (w 0x8de29480168467 0x116a11dc5070a7d 0x149c00b42478a0e 0x93e28b80168493) (w 0x1012129c01b0661 0x6c2ab427f8a0e 0xa2e1fe80168503 0x13ca14ec401002d)) (q (w 0x6c2b842ad8036 0xb4e00d84f0855f 0x5a16cc01b0ad9 0x94400b43018a6e) (w 0xc0e00d832c84a3 0x15ba187c01b0f01 0x141c3d9431b8036 0xcb62838898863b)))) (q (q (q (w 0x5a197c50712f1 0x1cf400b4331930a 0xcde00d8656866b 0x233219dc01b1181) (w 0x141c4f5433d8036 0xd76283893486af 0x23fa1b6c5071401 0x6c4c443878a0e)) (q (w 0xe9e2838a04872f 0x2221e1c5071389 0x6c46140898a0e 0xfc628389e887db) (w 0x252a1fdc50713dd 0x6c19543fd8a0e 0x10062838b608657 0x5a202c5071865))) (q (q (w 0x6c6bf44259a2a 0x113e2838d90886b 0x359a22ac01b0b69 0x141c3a7445b8a0e) (w 0x119e2838e1a88bf 0xf52234c5071ad5 0x134c00b43d58a0e 0x11c600d85b888df)) (q (w 0x171a23bc72b002d 0x141c58244798036 0x436086801688fb 0x1fe220cc01b0831) (w 0x141c2de44978a0e 0x128e2838558893b 0x14c20c6c01b0319 0x6c01844a58a0e))))) (q (q (q (q (w 0x12ae00d8a268063 0x5a25dc01b19a9 0xde400b44bf9452 0x46e283811a86f3) (w 0xba218cc319002d 0x141c2d942e98a0e 0x134e3e18016899f 0x5a03cc079002d)) (q (w 0x287c00b44ef8b36 0x7be00d81ee89e3 0x2a72279c01b1671 0x141c42644f58036) (w 0x35e28380d689f7 0x5a00dc01b0411 0xccc00b42098852 0x10a62838a4c8667))) (q (q (w 0x2c4a0d5c1ab002d 0x141c013450f8a0e 0x2a60548016804f 0x5a0b6c16d002d) (w 0x141c12b425584aa 0x1de03b801684af 0x5a283cc71002d 0x152c012401780c2)) (q (w 0x144e61f827e80c3 0x26218ac31500c5 0x3a0c0124099844e 0x145e2a680248a2b) (w 0x9228cc4e300b9 0x138c012451b9b2e 0x14963fa80248a47 0x149e35684e30d69)))) (q (q (q (w 0x11b2294c47d0049 0x2fc08e452f8946 0x2b640fa877c8a63 0x1614272801c8a67) (w 0x14e605c801c8a6f 0x75e25b81d71825 0x1a7a25bc19b0049 0x8d229fc69d09b2)) (q (w 0x64c169455782a2 0x1d740124193855a 0x156626082d8855b 0x4bc2fa8d030ba9) (w 0x158e309862f025a 0x8ac04a8a8901e5 0x322460b868c812b 0x13141648a890d46))) (q (q (w 0x112c5c3840f012a 0x1a94095869300e6 0x4bc2ea8563085e 0x18bc309812d0bea) (w 0x1a3c098862e812b 0x2cb204ac613012a 0x12ea098c0950d26 0x4c4231422b8986)) (q (w 0x1a7459483348593 0x83c2a0822b0d36 0x2a2435181150ce6 0xdec1c180f30f7e) (w 0x1a7c1fb84dd0702 0x254352812b107e 0xf3409885d50592 0x2a2c34a82430752)))))) (q (q (q (q (q (w 0x1a4c56d8693012a 0xb241188243012a 0x1a34649805081e7 0x1a5c08a8af3010a) (w 0x4440878a5b0cd2 0x111c258842f0226 0x3cc05d80c10256 0x4c404a862f08c6)) (q (w 0x83c548802a8183 0x38c08a8673010a 0xcfc1bd83831512 0x111c225811314aa) (w 0x118c07b812b107e 0x18bc545869f09ba 0x4c42ea86950d26 0x3cc05d80c10f2a))) (q (q (w 0x1a4c51f402b812a 0x25407980c30256 0x1a4c326402b8056 0x18ba04ac095010b) (w 0x17d404a85d50266 0xdb440d402b8056 0x1a3c1668cb4812b 0x2b7439640c18056)) (q (w 0x159c4ba40e38296 0x30434640f386d2 0x10dc35283dd01e6 0xecc04b869314aa) (w 0x1a7c10b841881e7 0xac396886f0d1e 0xecc04b80850baa 0x3cc1ee8930821f)))) (q (q (q (w 0x3ce349810f14aa 0x43e41f814b0b25 0x111a088c47d0219 0x136c012411395ba) (w 0x365c34d810f0d3e 0x4c62738024822b 0x90e437820f8d2a 0x159c2658ca10d19)) (q (w 0x138434a869d01e6 0x90c52a851b09ce 0x52c0a2868f0d4a 0x1a6c087802b0d26) (w 0x83a121c1151b2e 0x365c08a82430efe 0x9208ac10f0d36 0x64079420f821e))) (q (q (w 0x1a4c2258a57028a 0x85c4254019822a 0x2914204869f0abe 0xac349895501a6) (w 0x34c04f869481a7 0x175439683cd0d1e 0x11f4042850f0886 0x18bc0158693041e)) (q (w 0x1a9204fc115021e 0x34e43b8297194e 0x304352420f8056 0x1cb4346868f041e) (w 0x454087850f0ace 0x1a7c54584e30d3a 0x1a4c04f869509ba 0x3041f180188183))))) (q (q (q (q (w 0x48c2b386828033 0x43c317802b1002 0x6429f80c1022a 0x32cc3174019813e) (w 0x1a9434f80850baa 0x1a3434980e30d1e 0x3dc18f8696813f 0x1a34317802b013e)) (q (w 0xcc40b6409f810a 0x64349810d1742 0x126c3f540c1813e 0xf8c5458a5704de) (w 0x1a4c04f80c101c6 0x3060a28112813f 0x27e04f869301e6 0xac18f808501ed))) (q (q (w 0x1a5c04f868d0c5e 0x36e2042c01906b2 0x13a4012409f8336 0x3de4da85be81e7) (w 0x3272087c4c71039 0x3a6401241158366 0x5bc0d887308367 0x3b447e8d70841f)) (q (w 0xb140064243881e 0xc8c28b42bf857e 0x78626f81e0858b 0x1a7a164c4dd0d6d) (w 0x9a4109433589ba 0x88c10e88771282 0x8ee1b0823a86db 0x1b3a140c4830501)))) (q (q (q (w 0x2214367436192f6 0x89c46d437b8d0a 0xb4e10682d28703 0x110c01b814700f1) (w 0xea6212802480f3 0x51e0a381ad1741 0xecc04b80790751 0x28742d68147020e)) (q (w 0x136c03083510162 0x165c31f81470c86 0xd441d98097020e 0x1e60588a1d0b5a) (w 0x334414b855f039d 0x110c1f2813f0b3a 0x1024203886f0c86 0x18cc1d9809700f2))) (q (q (w 0x17c203cc0db007e 0x19403a86551156 0x32c1d980970796 0x36c50e803f0162) (w 0x15411e81fe828f 0x1f43b1816102d2 0x287401f80b106a2 0x29640958a3e80ab)) (q (w 0x25c4a38055003a 0x51c1a880cb0766 0x4f202ac06500f2 0x49c1d4c12b022e) (w 0xecc04b8045007a 0x1e40a3803f0196 0x154203840b00ca 0x195409f874480ab)))))))) (q (q (q (q (q (q (w 0x2c4065806500aa 0x51c06d8a1d007e 0xd6202ac3cb00f2 0x178427484b500c2) (w 0x5f45a083b3012e 0x51e01f83b3012e 0x106609f8c3b0095 0x10641d9809702f9)) (q (w 0x32c03c80db007e 0xba4467820882fb 0x46c70380248413 0x12d42f183590a6e) (w 0x5f41048b41050e 0x79c0a387750726 0x10641a883b3012e 0x36c02a83c9007e))) (q (q (w 0x32c0588079143a 0x4742058106828f 0x10b4213843b085e 0x65208ec3f906a2) (w 0x152c1ac828b10a2 0xecc04b86ff004a 0x5f601f80db06a2 0x37c443484d308d5)) (q (w 0x222c08e86b30a96 0x47601f841911be 0x21a4203886f0479 0x4741ac82ed065e) (w 0xf24435804302fa 0x1f8c10082050512 0xd44550804f009a 0x51c00e80b1143a)))) (q (q (q (w 0xe2401f80db012e 0xecc065807900aa 0x4741f1875c823b 0x2a841c9804f0fc6) (w 0x25c1e48147003a 0x287402a83510766 0x1d1432a404f8162 0x106402780650092)) (q (w 0x1e401f80b10196 0x12602a80db143a 0xb7c027c54b03dd 0xf6c1f3801d0516) (w 0xecc04b83c91542 0x28741a887750b6e 0x17c409a859f0162 0xfc05880cb0caa))) (q (q (w 0x12406d8a1d00f2 0x1adc02786b280ab 0x12403a8768809f 0x25c079404980aa) (w 0xf41d440558766 0x13408b403d808a 0x122021c1450086 0x1a143534049882a)) (q (w 0x136c37f404d86f6 0x3ce46f80798e06 0x12d208bc2970235 0x22cc012411d8196) (w 0x3a6c57486c2828f 0x13220bec1b311be 0x38c2e1419584ee 0x49c09b812f0caa))))) (q (q (q (q (w 0x7c03d8c45002a 0x32c1d9809700ca 0x105425480b106a2 0xf141d883988367) (w 0x220440a851a8413 0xf8c1eb828b0732 0x25c1a88209020e 0x10f404042098766)) (q (w 0x6cc104801f01c2 0x20620a80490162 0x4ac18f85670ca5 0x16b4032865b0896) (w 0x6ce0588081003e 0xf8c1eb83bf09ad 0x115c0b0816b0366 0x2040588351003e))) (q (q (w 0xf2c25e82048367 0xa2656f8aac8413 0x8241448d9709e5 0x7e408383e30516) (w 0x2040d983c90796 0xd441d980970ec6 0x41a040c4150092 0x5441f9844b080e)) (q (w 0x205404d415186a2 0x190a0d9c47d07c6 0xf2c032812703de 0x111c09581b30726) (w 0xf8c145840708fa 0x25c00e8351020e 0x105406581990766 0x6620d9c0490102)))) (q (q (q (w 0x111a0ccc081082a 0xa2c203811b01ca 0xd440d98199020e 0x124040800301c2) (w 0x10c1e541998162 0x5f201ec03d027a 0x11f422f8329104e 0xf422380e50abe)) (q (w 0x102c20483f3048e 0x41c1f18a310516 0x29941e483dd07ca 0x3840cc880d00fa) (w 0x12420a80810006 0xd4406583b3012e 0x174411b403d8162 0x9fc0864043836a))) (q (q (w 0x364542816a8093 0xac45ee818a8103 0xd2c44840b182e6 0xd642a480e18692) (w 0x384376417d8dda 0x32ec4e886d081c3 0x1b541c08227079a 0xd141ac82471662)) (q (w 0x1ba42538e2304e6 0xf455f417d82fa 0x237c36a419992aa 0x1aa455f86350196) (w 0x6cc095877e8367 0x6cc29186d08367 0x5f4354826b0336 0x138c25b86a882fb)))))) (q (q (q (q (w 0x148c2a683588337 0x1b440be83150336 0x774632417d8332 0x21820cdc22710ee) (w 0x1b720d9c3490696 0x1b520bec17d0ace 0x7e61a483471052 0x8261a483471051)) (q (w 0x18d40fc817d0d51 0x7e6270802482fb 0x1aa2104c2090c69 0x153c0da85670366) (w 0x4c20d9c17d0db2 0x5f436c854f0646 0x13842a780248263 0x5f436c81b30dba))) (q (q (w 0x236204bc131012e 0x1b52098c34b068e 0x159c354417d8412 0x13640d9c6dd02fa) (w 0xc8c04b86e1004a 0x4341da8442812f 0x1b442be8347068a 0x153c36c854d0332)) (q (w 0x23643704097812e 0xd6410486a8846f 0xd141dd42098daa 0x5f4354426b868e) (w 0x9ac038863482fb 0x9ac0cc86d084d7 0x13940d9426b8cf2 0x20f20d9c67904d6)))) (q (q (w 0x1b6427482090a96 0x25c34886790366 0x1ba42a280e08367 0x2b6411b40e18412) (w 0xd2c1a386dd048e 0x1a440d981870412 0x1b642b386ed012e 0x5f407082090a96)) (w 0x46f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1012658830855564870146263875615),(3,810744151738220686),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,105563586183201),(12,100066095161398),(13,74961886849868900757602334),(14,11677450286),(16,127005874454574),(18,7919747134),(19,1040432126954569774),(21,12214255649),(23,9150517408498885935224),(24,292766415130451997),(27,14832697374),(28,2150183024130998385228195511517224),(30,14161666199),(31,1581239),(32,75264524642091273853288628),(33,1099004767009914994),(35,1116995523670302840),(36,995412080043081874),(37,1245208),(38,105565599793213),(39,72544035516884413646848047),(41,1121499123834839191),(42,113807373164591),(43,936862535705043083),(45,72542633429225173632286752),(46,966766),(48,63229301415998),(49,12885426239),(53,13825736818),(57,87971199066226),(59,9187564043225106022514),(60,131956831281242),(64,779206858309255306),(66,12215099446),(67,98968060395688),(68,9187559539075991535731),(69,74962256302711064495333524),(70,7600923335263932129311),(71,1080966727188471920),(74,9187419907692843737203),(75,548919),(76,8892384591956231446688),(77,13892501614),(78,109961431621662),(79,9150670530336930062391),(80,1121528813870252205),(81,30242472477686442374165415390542512145),(84,8892371076209278574706),(87,1085455481395355678),(88,1121499123834855559),(90,12886147096),(91,7748434236364347834515),(92,63),(96,113812473880729),(98,7600896296072908234784),(99,113812541128848),(100,995394484165582994),(102,37783396492986988374745143),(103,64876488146991),(105,616566985867966611231621955616),(107,6863013050369298194547),(112,2031683),(113,113812474175645),(115,9150422813657874776121),(116,129200602669086),(120,815239503753166984),(121,72544035179083653254995990),(123,1085497268072366281),(125,510087515589913122974311120927),(130,8154384220769223819403),(131,116562259992770),(132,544750443661985150461935739019),(133,126457797525704),(134,14832746610),(135,702624767815409719),(136,1117014217448669303),(137,113812473905309),(138,932341891634405515),(139,1121512315490820153),(141,1121512318041210995),(142,6862868918131677724703),(143,544755279439118145865691332752),(144,113262180548635),(145,279240771163602966),(146,279240771163602958),(147,279240771163570190),(148,247715023680618510),(152,68727060914243),(156,75262753488934623635546142),(157,105563586494497),(158,105563586428961),(159,83572547919905),(160,1121528813870080169),(161,3948013104425213583391),(163,70730646607331134006018110),(168,116012369846425),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,1802321),(180,873791246241448070),(181,873793445264703622),(182,1085493968799023218),(186,7195099482442398113937),(188,16174833742),(190,1523779),(191,9187347839653445312657),(192,1121499123834757255),(197,1121499123901980838),(198,292764765258981393),(199,1035923583082487942),(200,9150512881256066441231),(201,19940712121438404135620792215157440546),(202,1035930181091385399),(204,1892559),(205,9187564045425672986799),(206,1121498023584948377),(207,508963937866866736),(209,7919771727),(210,1080966174814715969),(213,1121528813869990002),(214,132505983844382),(215,262473513392659557448776220682),(217,1425475),(218,1925234),(220,13893132430),(224,8486150854382591680561),(225,4612203968122623287322),(226,1116998272918863936),(227,7651278878),(228,355801964828901393),(229,79173159346191),(230,52896777248758362060087318),(231,1116976274834137118),(233,614091105900306089424719462568),(235,1941675),(236,71032878224385271357874344),(237,101167352160403),(238,9187564045425672847533),(239,1085496714558021798),(240,517976083514449967),(241,128658297176175),(242,594281947732693398967999184927),(244,309520676490623888115099762719),(245,614076597093140548022477062305),(246,7919747131),(247,64878769848367),(248,292766964819157017),(249,132505044336782),(252,64878367531070),(260,933955),(263,8486344547104082747565),(265,9187564043223227007144),(266,136902151151761),(277,4612194984014522212400),(278,1035941171912228911),(279,15436726467),(280,13960224921),(281,100617462112370),(282,83566574952471),(283,974915),(285,136355885195379),(289,547233880043450850055872970886),(291,15705333875),(292,124808731189362),(295,16443531378),(296,100617327632498),(297,292768064398032928),(298,1035949424625729650),(299,8855432565811024363635),(300,8892371099300633428145),(303,69520097276047193354272799),(304,136901480063142),(310,1035930730914758803),(311,136905372598441),(314,14295687315),(315,126451823632439),(316,72540862375135072578109472),(319,116562393710707),(320,1049405241550602296),(325,14295916658),(326,508942496047685664),(328,105563585986593),(329,355825057190502431),(334,117112149532786),(337,113259563843727),(341,1040455772629549230),(342,1080992568865374270),(343,68726725247036),(345,265729972281516046),(346,126457662636143),(347,128651182596171),(348,833266547921461338),(351,869296444452053131),(354,7718420535),(355,55011880825167410387869727),(356,1080966172600033338),(357,136905372786883),(358,1116998272919207993),(359,1116998273120780440),(360,16174547089),(361,4169459615997977174063),(364,68727262249020),(365,32989308665882),(366,32989308600346),(367,1080964526017429616),(378,56220806559243337013362746),(379,584378731421040985658298343599),(383,927827290380312637),(384,136905641074802),(385,292768064666533920),(391,292766965087731744),(393,869298643206905886),(395,508942495175229478),(396,1121528813869965426),(397,68727262117948),(398,1116998268691046464),(399,409860003831472142),(400,15704998003),(402,783669770032766991),(405,292766964886405167),(406,136904768651379),(407,14228701299),(408,1121528813870293106),(409,14295416946),(410,1080963973576777782),(411,563013731203112989),(412,13288923274),(413,563009333156601885),(414,66528171900990),(426,47153494062834282639138847),(427,1121528813870358643),(428,1532018),(429,594273482669042598636180127761),(430,15503794291),(432,7084252352374509142076),(435,126456052023415),(437,1080966172666748955),(438,1121528813869998255),(439,115462211027079),(442,127008761045127),(443,1035941177416278150),(444,9187564043223428407410),(447,4058644027621966602257),(450,74959156763271189135605788),(451,14027399283),(454,269902967976462551764787347462),(456,58034195383254618657267743),(458,279807698286494396312000520223),(459,63229301415995),(461,842273747646120104),(462,136904701386921),(463,562999986703556637),(465,131949315022878),(466,107212853870625),(467,13893181555),(469,1085496168560582832),(470,70729023460508926341406892),(471,1080992565912526906),(475,495439944778072078),(476,495439944778039310),(478,571986937804114269992246542368),(481,6863013045421294633075),(487,508942495779250208),(489,85772108693537),(490,6863017558368448749683),(495,1085496166949920910),(496,1058448728514674830),(501,127005875183761),(502,292766414593564689),(504,136904768725107),(509,121510196109427),(510,75264487744095128156168307),(512,648584874647511056),(513,1040455772025577647),(514,15235113075),(529,1080990366889271354),(530,131949046652958),(532,950359589014364275),(533,50583642390554),(534,50033282596890),(537,837755294745616406),(538,292766964349526048),(541,102265050619931),(542,13892788369),(543,1171591),(544,8633778867209890963487),(546,1121528812528042168),(551,6715425585332478730355),(552,62569069307998211073687698),(553,194621209362531),(554,66527836299326),(556,833231356367863840),(557,136354877857907),(558,2914878330059561844753),(559,9150666051479267827827),(560,277331515939561726010775109666),(563,1035941171979771982),(564,1117005965272440910),(565,98967590600871),(566,126457931743432),(567,1121528264047370354),(568,55313890563358362695893018),(569,1085496714558021771),(571,941366134594257010),(572,571983612963129057768741756960),(574,136351656632435),(575,8855270421928506237040),(579,124806650757288),(580,74962256293718160435437736),(581,1040432681274720431),(582,680079280008585230),(583,702593979610554382),(586,1085496168560328873),(587,9187559539076595515507),(588,1121523314097250473),(590,1121528813870276723),(591,66528037625918),(593,8486457153039699083379),(594,134704335847539),(596,1053956125546889354),(597,292766415130460189),(598,8855491110949664440362),(599,842269347316768798),(600,12953395353),(604,644073574545883183),(607,1121523863517569138),(611,10469466139),(612,1035930181091385402),(613,136905372541104),(615,134704335569011),(617,136901480063090),(618,837755294745616398),(631,7600896290577766015006),(632,12282126450),(633,1080990366084022334),(634,64878367195183),(637,6863013050369096867955),(639,3947959048583220944910),(640,355820106770726929),(643,136901345615986),(646,114363102224523),(647,1040453022977859699),(649,8855387528161456685171),(650,1080990368231505982),(652,7919722575),(653,1035927977571762238),(654,7600923335263932358715),(655,2914878323462559227926),(656,562999986166915101),(658,8486430120990667702334),(659,1053955574985515066),(660,1116992770864431166),(663,1035944476353822835),(664,66497856869814173953056908),(665,75264524655623515695079595),(666,563014832191496254),(668,1425454),(669,56220991170780567198687263),(673,1117021362663121002),(680,15053083661530871676982),(682,878307482668359705),(683,869283242459783191),(684,130300517449788),(686,126458669940936),(693,563013732679901276),(698,7121294495597542572193),(703,1121517817277571266),(705,614090803558139176332473483398),(711,7121285482350973812889),(718,1080969473349263390),(720,14462787851172166025270),(721,3219811),(722,58033051509449222906961949),(724,3357573164031870754841),(726,80273610948638),(728,102816686727315),(731,1035908187906162790),(736,1085494515534741673),(740,1053922586415644778),(742,1080977167783157775),(744,15705358563),(776,8523229028602338467990),(780,126457931768014),(789,1466515),(790,12282388627),(798,1121521114201645228),(806,13020405905),(807,864791192133902366),(808,72846488431801645016768544),(809,837749804301860922),(810,864771402066083904),(812,927821796849270862),(813,80273610948698),(814,116004584243226),(816,1117024664419237999),(817,132505983885488),(819,74962293200719307437859016),(821,8634004010904221769771),(826,4243016880121228550169),(830,136905573703833),(832,1085468127255666827),(833,837769589873172507),(835,1053956125547126926),(837,114909703749777),(844,1116993320955371552),(856,108864067788967),(902,1053968768856678506),(918,14765531293),(920,8486322025807343861928),(921,131956831797359),(925,9187564043223428407462),(929,1035930175721955355),(931,8486326530506415587462),(933,1058442681200550027),(934,1085466478256726191),(937,5571272530367122497553),(938,8855491103256975245371),(939,75262716644991569742758032),(940,1121528813870244013),(941,1117019165250486383),(942,131957100691567),(943,9187564045425673101506),(944,136354878374007),(946,535964093543481376),(947,1080990367291924544),(949,131956831387759),(953,75264524655623515695136942),(954,1040445326396309638),(955,1044962122311065775),(956,9187564043226314105007),(959,16174932128),(961,1121528812326477993),(962,16174882976),(964,707150362641645626),(965,2287607951916737445905),(966,1080949679992610849),(967,8523238035801190350995),(969,96768768655499),(972,869290946961080477),(973,1040432131183337622),(975,131955691208861),(977,136347428249630),(978,12281888878),(979,131955220668446),(981,616566985868164850988013240472),(982,1053955575388168256),(984,1597590),(986,128656685785178),(987,1085473625686343855),(989,594269252609549336162911911983),(990,4612203982416274448413),(992,596757829619333361351267836049),(998,1121528814071767248),(1000,797172872132165662),(1002,941344690761965702),(1003,131956831969391),(1005,6419876808651683659807),(1006,128657693196474),(1007,131957099716638),(1008,1044962120432017583),(1009,1040432130981970062),(1010,126457662529566),(1011,128656685785118),(1013,9187523489386238115992),(1015,1053928081825734717),(1016,927847088032440384),(1017,136905372541043),(1018,1035941176878686272),(1019,4390617849359256207377),(1022,1121523315976298665),(1026,1080969473349779489),(1027,72845455409661261185933454),(1029,126457662529626),(1032,8855495627750747005067),(1035,8855473063568490938479),(1036,4611978786491785805853),(1037,109964183208093),(1038,517946946456313882),(1040,1085496168627437740),(1042,126456051982426),(1043,8486434621845811880075),(1046,851282596570955932),(1049,136347294523422),(1051,69517404051404735983771680),(1052,4612231017210392879133),(1056,75264524642109966758838415),(1064,1085484072456282306),(1066,569490201357028887910840393760),(1067,544971292731113504),(1070,1058448728581857422),(1073,355820107844632593),(1075,4464643520833666670617),(1078,136901480038553),(1079,16175038671),(1080,864776898683871263),(1082,101167351906355),(1083,136905372786872),(1085,13893181590),(1086,113813145346198),(1087,4612194984014522097711),(1089,8634008573885799587975),(1091,106115221545105),(1092,8892172917275381571719),(1095,132506990534832),(1099,121509726716039),(1101,105561035759663),(1103,614076597019353569527541760152),(1105,1053968769527701568),(1106,1121530463741853896),(1107,1117019164310954048),(1112,7121280982050149761170),(1114,132505379938498),(1116,1679520),(1118,131957100494959),(1119,10738647185),(1122,13490462865),(1128,4464404833902378024992),(1130,12282200097),(1133,1121528813870252208),(1134,265729972281491478),(1135,409860003831472150),(1136,52896629553241570008326176),(1139,1085496168627806416),(1142,1085473625619144864),(1143,265729972281516054),(1147,9150666051479267647654),(1153,2914864804417272725521),(1154,2914878315216154837009),(1155,1085497266461335697),(1156,1085494518957400233),(1158,1085468127255675049),(1160,1035941176476033082),(1162,1053941280395296874),(1164,562999985160208413),(1167,4612095881731566354463),(1172,1080992561818869790),(1180,7158178974346951868550),(1181,116010826260627),(1182,1080990366620901488),(1184,136905574195431),(1186,1703969),(1190,136904701403248),(1192,43525904708527931017920543),(1193,128658296397854),(1202,14295441555),(1206,58032498107127562383130638),(1208,562985691509030944),(1215,132506856513737),(1219,106114483200145),(1221,9187564044875917402320),(1222,1121502421832769696),(1225,596758433233301061579059953696),(1230,72540862402156670342135838),(1231,127007687368839),(1232,72845455256518530608226440),(1234,2914864803867382726673),(1237,1080992567255072880),(1239,8560329705972183711912),(1240,72846451475293346767110286),(1246,136903493353653),(1249,7158129430352400441490),(1255,13490135185),(1257,1085495067505336465),(1258,75264524556531677361733805),(1260,720662262310920328),(1261,127008761258150),(1272,132504171577501),(1275,9187564044322335940742),(1276,136904768495769),(1278,136904701304985),(1279,72846414644858892733243558),(1287,891762757958107167),(1288,680077630741143578),(1289,1679563),(1291,98967590625448),(1293,927840490828922958),(1294,13893034119),(1296,1085496168627699915),(1297,75264524655613069059784898),(1304,121510196502728),(1306,15503843475),(1308,136904701190297),(1310,1121530463137489065),(1314,120960507830466),(1315,1121502422705283248),(1316,1040455770481967273),(1317,1053955574717079606),(1320,13960339651),(1321,475412500584538248063121621023),(1322,121509458231453),(1323,114362632650909),(1325,819754099772031030),(1326,927841586246377526),(1329,1085463729074946190),(1331,8486322025257252274310),(1333,1085463728604979342),(1334,1085496716772638891),(1335,1040445325121503367),(1336,120960171901073),(1337,563014832191529022),(1339,106115020071065),(1340,8117409665079062012051),(1346,195),(1349,132504171552921),(1350,4464404833902378016800),(1357,4612194960923368357905),(1359,1040432681274695830),(1360,7158124910807975280774),(1361,58639802126322834567553158),(1366,127008761307302),(1368,7600900817820719300686),(1371,7158178969948368552070),(1373,6973711529761297465501),(1376,936862535705018507),(1377,6862837357200896417807),(1379,132501620662305),(1380,101716906614955),(1383,127008760782983),(1384,7121294495597609738408),(1387,725148263845945392),(1388,1121528813870399654),(1390,995409330122784925),(1393,71333560143779537324466315),(1394,136904030462136),(1395,128658296397871),(1399,113259361722383),(1401,56826413423925238221193362),(1405,481935193277063182),(1407,927847080649941007),(1408,8854941592625858428942),(1412,1117021364273741935),(1416,128656685891695),(1420,98967590600734),(1422,72844680538322124993282214),(1426,58639654561377445085495434),(1428,563016481593212990),(1430,106663165239441),(1434,4058499894839288782865),(1438,563014832191529019),(1440,292759816382890001),(1445,127008760971335),(1446,6862977020473640075402),(1449,7600896307069098254368),(1451,1085495067773780144),(1452,923341288442667156),(1453,100617260753031),(1460,56826413423925238221193367),(1462,851283146326794409),(1464,14832705692),(1467,115460935975058),(1468,1121502421899878560),(1471,7600896253739697168406),(1473,1040455770549117063),(1474,1044962120163614886),(1475,116562259886225),(1479,1085466478122491934),(1482,1053944579802652841),(1484,1121528814205984944),(1492,132505177284623),(1499,113813010899089),(1502,1121502422503882782),(1504,15771516958),(1521,1121528814071316649),(1527,8633913996085943459883),(1528,562982392370028573),(1529,927841582420713487),(1530,4612167953620597465117),(1532,563013731270271036),(1536,85765933981738),(1550,85222285762590),(1553,44130884320813096521424910),(1557,102816619479187),(1558,810742502202146832),(1564,1035926881885814886),(1570,932341339932188702),(1571,113813077803147),(1572,828762948898177171),(1584,85772310077578),(1586,9187347845152077373612),(1587,7600851288121161212048),(1589,8597218666330316988586),(1593,4058639521273291726862),(1601,128656685785135),(1603,869298093920878737),(1604,869297544030847121),(1607,644064778452729887),(1608,6863017558368784269427),(1613,842269899086766219),(1619,562985691509096480),(1623,13892845713),(1624,106663366598801),(1627,4612230989720387510304),(1631,94012271190042),(1634,4612194984015260246045),(1635,116561252974737),(1638,1085473625216540847),(1644,4612194960923368480800),(1645,833234654902837280),(1651,132506722099376),(1652,136905573802137),(1654,4685689757393031021134186086137887),(1661,562985691508981786),(1662,3357663238224448061471),(1665,14765203601),(1678,1121528813870096557),(1684,126457662529583),(1688,824254950418858126),(1691,131955220668463),(1700,1080949679992610877),(1701,1080949679992332315),(1703,113257147129886),(1710,1116992773615968284),(1711,7083837987118360289294),(1712,7600923351755667136544),(1718,927784408554381371),(1726,810742502202245148),(1728,136354877857822),(1729,1080962878159519856),(1737,100063545024542),(1739,126456051982451),(1742,136351656632410),(1745,8855491099955487432747),(1747,136351656673399),(1749,927843781712404495),(1751,1053968764628787306),(1756,1116994974384054330),(1761,1117024661198004336),(1766,1080992567254687822),(1775,102262903144462),(1780,102262903136283),(1784,1117019163908300858),(1803,1080990362393010288),(1809,1085496168560468137),(1823,1040455771018895529),(1833,4612194984014454841361),(1840,4612231017210325721117),(1842,837755300987248698),(1849,1080949682677350433),(1857,131956832059503),(1859,1040432681274704047),(1861,128658296504431),(1865,55616786528941771397922950),(1868,1053968769125048378),(1869,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574642 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c0de836d03fd 0x137436c86dd0dc2 0x1a440d984e709c6 0x1e94348426b812e) (w 0x3840be826b012e 0x2ab211bc6d1046e 0x1a442a586d9030e 0x9ae0d98209012e)) (q (w 0x159c37681310db9 0x9ac04d413182fa 0x8240be8567048e 0x1de436c4237846e) (w 0x4c4370823709c2 0x5f42b386dd048e 0x1a440d9820901c2 0x60450b4097812e))) (q (q (w 0x18c29240b18162 0xd642b3824680c7 0x4c65c3844281c3 0xc920becb870899) (w 0x19432c85ad1542 0x6ce326813e8303 0xcf432342098276 0x5be0b781d8846f)) (q (w 0x17e42ec81330c65 0x15542fd413f827e 0x108c01241d98c6e 0x79c27940258172) (w 0xa263d6805c84d7 0x5fa174c1e300b9 0x2e428d414d829a 0xc566248c9082ff)))) (q (q (q (w 0x3b213ec0b904f9 0x2ec0a289d90342 0x68605c8b0081db 0xe7c21580a50719) (w 0x48c21882af0862 0x74038806f00da 0x19402d820710ba 0x19943918d490342)) (q (w 0x188c32184a7064e 0x17202dc0b90e06 0x2e428a406d89d2 0x29614c867480df) (w 0x106a0d0c75d00b9 0x385c02e432381aa 0x4c089806a864b 0xc9e05c8a8c80d7))) (q (q (w 0x7c2194c1b51179 0x1ada1a2c6b705e6 0x13c434f83590b52 0x1ac09581450c0a) (w 0x11c2035c6430e06 0x1adc179864306d6 0xdac508803f0d92 0x4621a3c0b90c86)) (q (w 0x2ec0a2847f0612 0x25422540bb81fe 0x2560098a7905aa 0x2540a4818d0bc9) (w 0x143c14b80bb0c0a 0x30ac3a385b10306 0x934047801d05be 0x2c0098005068e))))) (q (q (q (q (w 0x2e401f86c900d6 0x4c59640958e46 0x4d430288050177 0xfc3648643012a) (w 0xcc1c1844a812b 0x2ec06a89d901da 0xd6a05dc005028a 0x1a7c11a80130226)) (q (w 0x18142f28133012a 0x193405c86430176 0x66415641198026 0xd142b389030dee) (w 0x2e4321869f0a9a 0x1b240a485e50e46 0x46409586050296 0x25434f80bb046a))) (q (q (w 0x48a035c64300d6 0x2e4321806b1a96 0x190c2e68128812b 0x1c8473086b68177) (w 0x74112814d0b1e 0x17943918caf0176 0x1e34739812f0d92 0x188c38180950256)) (q (w 0x2e4321806b1a96 0x32c0a788be803b 0x76321801d046a 0x1bdc00e89a50bc9) (w 0x190c0358d4b0c46 0x159c156401d8172 0x1c0c39187bd0d6e 0x1ac31180b90a9a)))) (q (q (q (w 0x4c005801d0eea 0x28d44d5401d800a 0x352c047805b04da 0xfc364878d0c86) (w 0xa5c49d841a80b7 0xfc364878d194e 0x1adc00582df0e46 0x7434f806b00b6)) (q (w 0x16e05c8122803b 0x49a035c0b904a5 0x2e4092408f8172 0x46605c8302812b) (w 0x2062091c0b911a1 0x2e459441258172 0x53605c8992824f 0x11520c1c0b90679))) (q (q (w 0x2e424f424d8172 0xab605c83bc84a7 0x1e2a000c0970001 0x2e453940978172) (w 0xc0e05c853485bf 0x7ba062c0b90189 0x2e427a41ef8172 0xd1605c8384867b)) (q (w 0x33a07dc0b901f5 0x2e411640cf8172 0x18605c8060845b 0x13a0a3c0b9028d) (w 0x2e40fc404f8172 0x60605c818083f3 0x14a211bc0b9046d 0x2e413543478172)))))) (q (q (q (q (q (w 0x9ae45e805c8173 0x27a0cac2730329 0xfc458409f84e6 0x2e00581088693) (w 0x51a084c03f113d 0xacc30b4147832a 0x190404b85e28697 0xd6e573805c86a3)) (q (w 0x1721bdc2b10ac1 0x32bc09e438188b6 0x1721c6c12b070b 0x32dc38d43938fbe) (w 0x1c7434e86c70d6a 0xe7e162802a8733 0x267a1d4c0cb011d 0x1cea1d8c5d10492))) (q (q (w 0xd6435e43b5830e 0xef614b81188777 0x1c8a1ddc2d70775 0x3a2c02e43bf89ba) (w 0x182c52a8d02878b 0x1bbc062813510e2 0x19241dd803f0d9e 0x1f0429c81b512fe)) (q (w 0x3160da83bb07ea 0x17ac0e581370129 0x37a401f86cf018a 0x31637e86490776) (w 0x1720e5c20700d5 0x1f9402e43bb89ce 0xf5e488805c8797 0x13ec14a8233000d)))) (q (q (q (w 0x172003cb4d1a62 0x159c27d42339906 0x1a00fc1b5003e 0x61400f83e10006) (w 0x2cb4302400781be 0x1b8c3c68805026a 0x30b200fc6c90c86 0x582185c30d0616)) (q (w 0x5e43714161950a 0x14e2186c4d909c6 0xc7c36b43db80da 0x2d6c009816087c3) (w 0x13743814161964a 0xefc37e43f38de2 0x21dc13489408817 0x10663088a9e882b))) (q (q (w 0x219a213c1c90bc9 0xbcc091442b8482 0xc9e19383608247 0x14e21b0ce870a71) (w 0x3f435344378fc2 0x7bc29c444d8d86 0x115669b805c83df 0x7fa22bc7a300b9)) (q (w 0x101c2ad841708ea 0x32bc462855d081a 0x4240ea8cc7088e 0x321c13282250622) (w 0x35f2084c64d110e 0x12bc644812d16da 0x321c132804b0212 0x2a1432688870256))))) (q (q (q (q (w 0x18dc09985da8213 0xb7407e85de83ab 0x175c17781ff034e 0x87c1a18197060a) (w 0x12140cf41a78616 0xf34086850f0bc2 0x17a45ac844b023e 0x30b42f282c104ce)) (q (w 0xcfc103821f044e 0x4cc2ee81a70682 0x754071812b0f32 0x4ce08483d30096) (w 0x47c086850f0035 0x190c3d1826716b2 0x89c14b8bbd1632 0x1e641a0833f043e))) (q (q (w 0x27c43d3401b81c6 0x87c5bc87a300ba 0x38c099801b0626 0x4ac08483d303aa) (w 0x6e025803f0056 0x1572084ca850c99 0xda08fc447118a 0x7ba099c447118a)) (q (w 0x4b401f8d5d0036 0x424025812b0266 0x4a4644843a833f 0x186c1ce80711afa) (w 0x111c10a8caf0aba 0x6c29c819f118a 0x4b401f802b01a2 0x12c084812b0266)))) (q (q (q (w 0x4b41688e72825b 0x8b2084c12b0212 0xac086850f0a9a 0x12c0ea80e3007e) (w 0x6c29c810907a6 0x1ba00dc12b088e 0x4341ae81098a9a 0x111c0718a8b14aa)) (q (w 0xd14311412d950a 0x159c220419f8c52 0x100473085d70ad6 0x17942f485df0bd6) (w 0xfdc2bf819f025e 0x112c45c8b71006e 0x4b422383a5085e 0x4ac01f802b0036))) (q (q (w 0x3a4c15f8354825f 0x23b425888970646 0x101c3c280371172 0x4b41d288b5081e) (w 0x111c225803f0056 0x4a20cfc12b0036 0xafc239853915de 0x106c74983550196)) (q (w 0x22e43ee88970646 0x22d420784070efe 0xe94225819f0876 0xdc01f802b025a) (w 0x4ac223812f0f0a 0xd22097c01b0962 0x66406a825506b2 0x111c0868477020e))))))) (q (q (q (q (q (q (w 0x4b41d2812f0896 0x4ac00d803f0056 0x57c1128c9a825b 0xfc0708b85135e) (w 0x20b43a58080825f 0x1a2c4438c87044a 0x36ac09440818896 0x1f7205dc0bb03c2)) (q (w 0x10ec05d85390102 0x1cc09984b1025e 0x22e444b8caf0aba 0x22c34580cb12ca) (w 0x2e1c207840d19d2 0x231422583f5088e 0x4ac00d812d150a 0x5d2039c03f0056))) (q (q (w 0x1cc5968a77130e 0x17200dc01b025a 0x65402e40739be2 0x4ec326813e8103) (w 0x4ac40d813c8117 0x25141c180090036 0xb4326813a8177 0xb6004801b0176)) (q (w 0x2ee004801b0115 0x4a61018ac90409 0x111c52a804906dd 0x2400280c3020e) (w 0x2ec06c80eb128a 0x111a024c02d0256 0x3c407580490192 0x1409580bb01b2)))) (q (q (q (w 0xe1c52a4005805a 0xb60898447021a 0x232024c00f0c99 0x1f52046c7a709ba) (w 0x4ac06a89d901da 0x4dc32a40bb800a 0x60a00ac5ad002a 0x7f429c40c389ba)) (q (w 0x3566c0805c8193 0xa2c021c3010085 0xda401e841681b3 0x1ec29c403d90f6) (w 0x22e0ec808a81d7 0x14e2076c53d0cf9 0x259466340f18452 0xe42089ca850256))) (q (q (w 0x2a1408985ad0c9a 0x112a089c0050036 0x44c09e80150176 0x22c002801b0256) (w 0x12602480058036 0xfd436081a3003d 0xac2a6894507ca 0x6c024801711aa)) (q (w 0x7e016844a802f 0x140078017027a 0xe1200bc01b0256 0x6c09582090182) (w 0xae00b8005001e 0x1e3404688d5073d 0x5c223810d158e 0xb4015812b0036))))) (q (q (q (q (w 0x14007812b0896 0x14cc4208200800b 0x87429c4017844e 0xae0d885388037) (w 0x14e2016ccdb10ed 0x126429c40499112 0x236561808e8117 0x192205dc1230c91)) (q (w 0x172089c7e7024e 0x3ec3f841279496 0xab207dc57d0a72 0x2fd4309412d85e6) (w 0x298c29c412f8d2a 0x84c26e8d828267 0x8640b741379436 0x1e0c29c4175807e))) (q (q (w 0x32c0df81cc833f 0x6c665b8708834f 0x18fa0dfca5d0d35 0x138434e41cd8746) (w 0x76610e820e83ab 0x184a0f0c9050bad 0xbcc730881d010a 0x1a7c26d869a83df)) (q (w 0x8261d7805c83fb 0x11c2107c2f10559 0x4a454f42158196 0x1c8c26c871c8433) (w 0x1a7416f869e843b 0x8962ce8970843f 0x2952100c2010a71 0x106410c42678936)))) (q (q (q (w 0x29ac0c84219830e 0xef405442bf80ca 0x60c35d42c185e6 0x11e415f848c85bf) (w 0x1ca417987db030e 0xecc2a2831d08fa 0x1a8c0e18728857f 0x1bbc54543058d9a)) (q (w 0xafc0f6430b846a 0x106215fc00505be 0x193416a85d70ea6 0x2e5435386ab1516) (w 0xb54092861485ab 0x49635380a9052e 0x17dc073818d0bad 0x2fd430a8a8b0c9a))) (q (q (w 0x36e435e81250a72 0x6d435586a70d6a 0x336c0624125857e 0x3160f380210152) (w 0x2141c585211ab9 0xecc0628da70a86 0x27c09287db036a 0x27e002805d057e)) (q (w 0xa4409a8a8b0bfd 0xb04062c6c30dae 0x1c1c0c18d9d0e12 0x49604f86c30d5e) (w 0x218c09ac64d0bbd 0x14e403881a9091e 0x1b0c35786d7024a 0x60c0da8701018a)))))) (q (q (q (q (q (w 0x27e02e809f0e0e 0x101412e8909010d 0x1d2c74381ff02c2 0x21e0c381df0452) (w 0x49610c82a30785 0xa8a0c6c08703c1 0x32c10c83c3010e 0x1ad41d9818d030e)) (q (w 0x1e4c0438082831b 0x2542043c1870406 0x1c67680870452 0xecc013818d0642) (w 0x27c275853909c6 0x8d4326808c804f 0x20e2043c6ab1516 0x21c046c6151cca))) (q (q (w 0x1a9c35d868d0d7a 0x3f41824087804e 0xa6c0f786a4831b 0x13408c41e181fa) (w 0x9f4179830a8233 0x4640428241103a 0x63407e857d03c2 0x17e4545861683c3)) (q (w 0x1a3c367842b1cc2 0x21c0c681e10d7e 0x1404f857d004e 0x149c6768b10804f) (w 0x21e29c8021036a 0xecc04381b50731 0x9c04f84eb09c6 0x69c0b14027800a)))) (q (q (q (w 0x35c2458a9f062a 0x21e0c386d70572 0x21c2ff82a9194d 0x1abc0c381df0e12) (w 0x6c434b40878e0e 0x6d438386af010e 0x9c36187b5018a 0xecc04f84eb0a72)) (q (w 0x1a5465b86fc804f 0x21e36086ad0df6 0x7a404fcced0a71 0x29441f380c6818b) (w 0x2d41548030818f 0x177432683eb0c36 0x1b4c6768539012e 0x21c36086fd0df6))) (q (q (w 0x66401386ad0242 0xbcc2ac86508063 0x66437840878a5a 0x9e0028031004e) (w 0x1ab435d80c30d6d 0x1ab40d186b68063 0x1c8426e81ec812f 0x70c37e40b588fa)) (q (w 0xfcc02e40d78d2a 0x63601380308243 0x189a0c8c191063d 0x64432686eb041e) (w 0x1720d3c6eb0e42 0x69c2a280c5077e 0x11a406286fc834f 0x316013818d034e))))) (q (q (q (q (w 0x3f434f81c30e45 0x30c01380c50062 0x9c0628031016a 0x31401880fd01ae) (w 0x60c3834031804e 0x664013803107e6 0xb3411a827c8063 0xc60028030816b)) (q (w 0x664061c1a30d81 0x9c018831d0d92 0x14e467687228063 0xca402e8dc319fa) (w 0x9c37b86b70e06 0x86429c40c58062 0x636326843a81af 0x1aac28085d700b6))) (q (q (w 0x23dc124841a8347 0x69e0c38a9f0f36 0x175c210818d0cb9 0xedc14983d106ca) (w 0x32c0d385391b56 0x1aac35a838b0346 0x6d40138329018a 0x32c10c418d8062)) (q (w 0xc7c46f853900ca 0x14e20c6c18d19fa 0x35b415641a3834e 0x3140c686d30d5a) (w 0x1c24470865a831b 0x61c0d380dd01be 0xe5429c41a78d5e 0x1bc43578701034e)))) (q (q (q (w 0x9c19480c5031a 0x5f20c6c031036a 0x1824065814f0666 0x1a8c0c885a911be) (w 0x3314352417d8dd6 0x5f42a480850c26 0x150c6ce81111b72 0x6d4194818d00ba)) (q (w 0x6640188027018a 0x1b0c67e80208063 0x1b0426e81c50d4e 0x66401380310d92) (w 0x61c0924027800a 0x31619a86948063 0x14e2061c0c30d91 0x136439041118806))) (q (q (w 0x1c404a41258e36 0x55c18b866482fb 0x49465b821c82af 0x63659e86c8824b) (w 0x4ac0608a71027d 0x1b1c0c686ce8183 0x9c1c0418d8d4e 0x69e0ea869a8323)) (q (w 0xaba012c45b0049 0xe3c43e41b1885e 0x237c03280cb03e6 0xad435e87091bbe) (w 0xf14013845b00ba 0x6420e1c02708b6 0x70e01381c30ed6 0x23bc5f880cb10e9)))))))) (q (q (q (q (q (q (q (w 0xec21641c58c4e 0xb7416c81af0a16 0x13042f482110072 0x81c3bf85030292) (w 0x71438380fd12e2 0x129c14b829f054a 0x1a8c1f182f30e16 0x70c6538609014a)) (q (w 0x1c4c274875b0d76 0x21ba01cc191004e 0x81c28184c10362 0x10f431385e907da) (w 0xbcc1f180391516 0x9c37586bb0eb6 0x339a01cc1910386 0x1ac103803b8502))) (q (q (w 0x232052c52d01ce 0x244405286ab1516 0xe40c8802708b6 0x574288408d8386) (w 0xe840e8846102b6 0x116c4b882d90636 0xbcc29684a709da 0xa8401381c3011a)) (q (w 0x5e2052c039054e 0x29409140e789ce 0xe60e18039011a 0x116c38981f90e35) (w 0x172046c039004e 0x21a052c45b1d32 0x2940c881e307c6 0x70c0138039011a)))) (q (q (q (w 0x1c4c18187208073 0x10f40e0408d88b6 0x7426d860112e2 0x7f40038811102e) (w 0x3a0c046829b0552 0x644091875d0e66 0x70c01c808d004a 0xf452a401d804e)) (q (w 0x10b41fc841a804b 0x32c03281f30712 0x1fd4226805b012a 0x740c880270ece) (w 0x1ca00ec01d0d86 0x93437f4039804e 0x29600e81b4811b 0x1a64091c76100b9))) (q (q (w 0x1c5201cc039004e 0xe60138039049a 0x237a0a4c8830a71 0xe40adc2f3042a) (w 0x48c35d870701fa 0x3f4046415d804e 0x56c37f408d80e6 0x234039805d0a8e)) (q (w 0x48c013803902ba 0x199c0f94039804e 0x3a62039c3e307be 0x23601c8027014a) (w 0x3a2a091c1b503c5 0x9c00e8039036a 0x646273861a82bb 0xe400e80270245))))) (q (q (q (q (w 0x15f42748854803b 0x3a6c64780728247 0xe4046801d014a 0x32dc0fe401d804e) (w 0x6bc07e815a835f 0x9c00e80790cc2 0x760ae808d0072 0x1a9c05288a303d9)) (q (w 0x14013801d114e 0xe61378076803b 0x72203bc44f00b9 0x1e62ea86950d06) (w 0x76a046c46700b9 0x75c28140a58562 0x576264805c82b7 0x6be4a084a50835))) (q (q (w 0x10e20d8c2bb07a9 0x111c45c801f080e 0x2a1406585570836 0x10cc0a5801e8383) (w 0x1a9200fca850382 0x1a740e1c61317ea 0x71634b8695010a 0x74619b85091231)) (q (w 0x184c0eac6970d4a 0xfc346805d0032 0x7c0e241db858a 0x76e01f81db036a) (w 0x76a0f0c2b30c25 0xb2435641db8332 0x7be287872c83d3 0x643098e610d49)))) (q (q (q (w 0x6601f86a30d2e 0x23c30e80690269 0x1b5c37881c111de 0x3f40e088dc811f) (w 0x66400c808f026b 0x7040f784328033 0xfc00c86ab0d1a 0x149c09a8a4a8033)) (q (w 0x66400c81b50f6a 0x31200cc1db007e 0x76c0cc803f003e 0x91c00b8772803f) (w 0x27e42fe4017807e 0x13ac34a8b7f01a2 0x66c190408f807e 0x12440cc808f0a72))) (q (q (w 0x23e00c81db003e 0x34629c81b51905 0x66406882270355 0x76c00c808f003e) (w 0xfc0bf4019800a 0xfc6cb81ec803f 0x7e00c801e811f 0x201a068c0190101)) (q (w 0x5fa03dc3e700f6 0x57209ac69b09d2 0x90a0aec03f0032 0x108c0ae41ab86e6) (w 0x6ac20e415d8032 0x5443d883dd020e 0x155c657844b088e 0x1720a8c0cb046a)))))) (q (q (q (q (q (w 0xfc6cb815103fa 0x1b5c07141518032 0x237407ec0fd0876 0x5460da815d02a2) (w 0x544741808f02b9 0x31aa047c1b50032 0xfc1138ce714da 0x1acc1ed815187c6)) (q (w 0x6401f8d97011e 0x339c65f8c6a82bb 0x14e4352822705f2 0x1a6c309805d09d2) (w 0x365c11a80fd01c6 0x8c40ae8019007e 0x23c1d9817907c6 0x6ae3db8538811f))) (q (q (w 0x57407e808f00b5 0x365c1eb408f836a 0x3f60478019007e 0x57634d83bb0d29) (w 0x70400f88df1015 0x365c07e815d0032 0x6d40478019007e 0x7ec635401f800a)) (q (w 0x89c4ff8ce7100e 0xf8c00f8019007e 0xfc0408084811f 0x3f600f80190eba) (w 0xd9c29584310ad5 0x209401e88a50c26 0x1d840ca893d0e1a 0x643ae803f00ba)))) (q (q (q (w 0x20207ec0fd003e 0x57600f80190eba 0x47e07e8019023d 0x70634b81e50d29) (w 0x7c01f811f02ba 0x3440e0411f81fa 0x1d7401f811f02a6 0x3f607e801f0032)) (q (w 0x2140ca80e305d1 0x47e01f801f0032 0x2020aec2d101f9 0x7c07e877f03c6) (w 0xfc0ae80790032 0x57600280fd0efe 0x2b9c06882c70d19 0x7c00c808f0a72))) (q (q (w 0x54c08f80fd007e 0x34403c408f82ba 0x4ac0a9808f03c6 0x7c00c803f02ba) (w 0x4c0a3869280f3 0x7c03c8009001e 0xd0a00cc03f0032 0x7e0ba822718ca)) (q (w 0x18ea03cc01908ad 0x187a047c60d1cc2 0x254c02e40d18322 0x20208fc01901fb) (w 0x64321863f09b6 0x47e0ca811e828f 0x7b427481510a71 0x6431f8631032a))))) (q (q (q (q (w 0x47c0ca80190796 0x160a0a3c147023f 0x5ec29c415182ca 0x5760de853882a7) (w 0x14e20b2c1850a71 0x62429c407f80fe 0x5ee0ff853882eb 0x14e20c2c2030a71)) (q (w 0x89c29c41898446 0x6f60f382388323 0x14e20e0c2050a71 0x61c29c41bb8376) (w 0x76e0f38732830f 0x14e20f2c1fb0a71 0x7dc29c407d80fa 0x7de110853883df))) (q (q (w 0x14e20fcc21b0a71 0x79c0c741f583ea 0x7ee5338538831f 0x14e20ffcaa10a71) (w 0x270c29c4203971e 0x83e5ad8538840b 0x14e2108cbb70a71 0x311429c42158f26)) (q (w 0x86e0f389f68433 0x14e210ec7e30a71 0x1ddc29c422195a2 0x89e66685388447) (w 0x14e2114c4890a71 0x1e6429c423185ee 0x8e60f3826c846b 0x14e2121c90d0a71)))) (q (q (q (w 0x1a0429c42499022 0x9b65518538849b 0x14e2137c7fd0a71 0x58429c427d86ea) (w 0xa064d8853882c3 0x14e2148cc6b0a71 0x2aec29c429b98ca 0xa863cd8538853f)) (q (w 0x14e2152c7310a71 0x29bc29c42a78b82 0xace1d685388553 0x14e215cc48b0a71) (w 0x326c29c42bf963a 0xb1e22885388583 0x14e2164c74d0a71 0x79c15542cd9492))) (q (q (w 0xb562ba85388557 0x14e216ccb830a71 0x1e3c29c42df904e 0x11e023853885ef) (w 0x14e2017c02f0a71 0x77c29c40a98152 0xbe655b853883bf 0x14e2182c36d0a71)) (q (w 0x45429c41d983b2 0xc2e2998538822b 0x14e204cc0990a71 0x5bc29c419b8336) (w 0xc461da853882df 0x3ea094c1290a71 0x106429c40fb83ce 0x1e00385388627))))))) (q (q (q (q (q (q (w 0x14e2063c1e7018d 0xc429c407b80f6 0x6c60d885388063 0x14e20f3cc670a71) (w 0x241c29c401f803e 0xc5e4c68538862b 0xc6e0f68d970369 0x1720a3c199028d)) (q (w 0x4e2074c01901d2 0x173c7298317046a 0x18ec19d860d1962 0x192449486430c82) (w 0x183419d863a8273 0x192449481390296 0x51c00c86310c72 0x84a09cc07901d2))) (q (q (w 0x51e2488319097e 0x4e408f8e23058a 0x1e6542807901d2 0x38c30689190c91) (w 0x10943d382410c76 0x38e03c80190c62 0x112c1f781ad088d 0x23a074c01901c6)) (q (w 0x18c432480e90296 0x21ba047c0190c8e 0x6442828493035a 0x19043f384e507c6) (w 0x38c03c801912a6 0x3a40478bc081d3 0x1d7c6a7408f8032 0x5c3f340e98336)))) (q (q (q (w 0x47c0748e23028e 0x1e400c80e3011e 0x6431780190c6e 0xe5c3184017807e) (w 0xbcc066863a8033 0x1b438a40798c92 0x65403686b2811f 0x18c465b864880db)) (q (w 0x33600b801d0c66 0x1f92071c2530c7d 0x38c321805d0efe 0x740ca80cd0256) (w 0x5c03140cd802e 0x743234063832a 0x190a066c0cd002e 0x1af2071c63f09b6))) (q (q (w 0x1adc0ca86b30606 0x190c66c864881d3 0x22942048088823f 0x3cc06583a70836) (w 0x3340ca805d01c6 0x1be0ca806f01d2 0x4ac060cadd0181 0x1f5c060838c81c7)) (q (w 0x1bc0958017058a 0x140a037c1b50212 0x13341ec838f0462 0x3a600d816e8183) (w 0x1a9a03dc0f100f5 0xa5c08780170232 0xd8c026840d0abe 0x4ac43787f314ae))))) (q (q (q (q (w 0xecc0bc80c10896 0x5c066806f07c6 0x55413387ea81e7 0x3ce07981b48213) (w 0x17427481230d89 0x5c036808f021f 0x1b600280f3032a 0xef4222406380c6)) (q (w 0x1fcc085846d07d2 0x20448882b505e6 0x1b403780cd00c6 0x39c36d4063836a) (w 0x90448c80d113e2 0x17448882b51016 0x18c095806d032a 0x191a031c1b500de))) (q (q (w 0x9c319863100f2 0x2ea036c01700c6 0x18cc13986470c9e 0x5c0138bc080df) (w 0x482013c06300da 0xb0c109406d8a9a 0x30a03cc8771472 0x18a047c54d002e)) (q (w 0x38c1c640c38332 0xd3c108801481a3 0x344004800f0026 0x3e061808e8013) (w 0x56061854d012d 0x174205891f0f4d 0x153400a824100da 0x194a007c00f0186)))) (q (q (q (w 0x324011800b0546 0x65c04581550966 0x2e64109807904de 0x21dc00b830503ba) (w 0x5a200ac6ad019e 0x324011800b0546 0x65c04581550966 0x2e6409b807904de)) (q (w 0x5418281ed03ba 0x110c1fa80170082 0x21dc134832d0822 0xb2c1f884471282) (w 0x1534061800f0922 0x18e2005c063004e 0x2c02e84eb01f6 0x2e00b80c30a9a))) (q (q (w 0x3c24883f1088d 0x18c013800b0256 0x894324400b836a 0x560058320801f) (w 0x64a011c15902ad 0x822013c4c305f6 0x13417a40418016 0x2c35a80170a76)) (q (w 0x43422386310d7a 0x10426481990d5a 0x10635b801504e6 0x18e00b801d08ad) (w 0x1b600b800b0319 0x1d54360864d14a5 0x9dc31981990d86 0x1afc36486c700da)))))) (q (q (q (q (q (w 0x1b6020800b002e 0x1b4020812500c5 0xc3436f40798016 0x1d740cc88bc8117) (w 0xdfa047c00b00ba 0x192437e85eb056e 0x30e13d82da812f 0x25c061805b1339)) (q (w 0x340c0a2804d098e 0x15f4005806d002e 0x43422183cd088e 0x23c02082770332) (w 0xa6413c405b802a 0x104047805b0096 0x29c5bb404b80da 0xc0414584130836))) (q (q (w 0x110c02d804b170e 0x9dc5428199021a 0x541398079011e 0x5c6b040158082) (w 0x5600280148083 0x12e00b801d0c61 0x3a2c74d891f12a5 0x3a6412080171146)) (q (w 0x275202dc00b0102 0x56c152406d8036 0x9544ea4079833e 0x2454047c4430036) (w 0x30e0cf86030a0e 0x1804283808f1871 0x7c411f80c309c2 0xf8c0cf8e9b123e)))) (q (q (q (w 0xbcc0f18ae70116 0x2044518e991d16 0x33400a80170016 0x2c040895300b6) (w 0x206545813c80b7 0x10543d580e5035d 0x13b44a6887716ae 0x22d43e6408b8922)) (q (w 0x253400582c50662 0x5402d806309da 0x23e653864880c7 0x12c00b801d00dd) (w 0x66402d404b800a 0x111c182808a80df 0x1122045c24706ae 0x22d4103898b15ae))) (q (q (w 0x22c18c83311042 0x320c58887ad0a4e 0x12c4a6849100de 0x54276805b00c6) (w 0x2e00b82730016 0x116c00b801d0399 0x3ac18f81a4802b 0x454159404b80ca)) (q (w 0x1a340fe831a80b7 0x9d404440638016 0x6e40ff806f874e 0x18c00a8249000e) (w 0x1acc2118060802b 0x5c0258d5e80c7 0x12e00a806300ca 0x18c025800f0c65))))) (q (q (q (q (w 0x6d400b801501d6 0x2092007c0170012 0x1a9410f84c30676 0x1a7c34e80850c26) (w 0x56005800f0d1a 0xe4a025c00f0641 0x3c00b801d1b02 0xd8c286810480c7)) (q (w 0xf40ff8a45020e 0x3c0a484f108de 0x6e403180150096 0x86418f865280c7) (w 0x52427880c38cb6 0x3c031807d00ca 0x352007c0150096 0x240074015803a))) (q (q (w 0x10e2004c199002e 0x67c0748a5b01da 0xf8c22581550886 0x18bc00e807b0182) (w 0x2c0428009002e 0x1a0c051400f8332 0x2403d85d50d4a 0x1a7434680170d1e)) (q (w 0x18bc007800b034e 0x74317400f8016 0x24347868d01a6 0x3e007800b002e) (w 0x18c41f180870c91 0x5c00e86470c66 0x26f41b1404b8012 0xa0415880638fe6)))) (q (q (q (w 0x1aac0d880c1010f 0xd8a051c00f0012 0x194c064c7f304ea 0x287435580a300fa) (w 0x3c004804b0182 0x3040dc80868147 0x3246118218810f 0x32603e8065143a)) (q (w 0x22066c3e10c6d 0x304066800f0192 0x12c0d8808700ca 0xc840518009001e) (w 0x36040da80fc810f 0x28e0438017003a 0x934006801b00b5 0x13c40ff405b8012))) (q (q (w 0xa7402140c18372 0x1b40cf80108087 0x4c128804310a2 0x30403280c309a6) (w 0x28740da84d300b6 0x3c00480870146 0x91c00d81dc8027 0xc440d88ad90426)) (q (w 0x4c0c380090096 0x23c3184043801e 0x7405482970042 0x3c0048043002e) (w 0xf04050404b8026 0x2b6431e84370252 0x2a402584910622 0x3c00981870086))))))))) (q (q (q (q (q (q (q (q (w 0x18fa004c0050012 0x740048d8100aa 0x1ad2007c199002e 0x4d2009c009067a) (w 0x2c00481b50332 0xbcc34182dc8087 0x1a3400b868f0d4a 0x2c021800917de)) (q (w 0x22021c00b0c5e 0x184362404b809e 0x13e00481db002e 0x20da02ac0b90011) (w 0x2402a8e170a96 0x6640da804b009e 0x18431f404b800a 0x18c408f8632809f))) (q (q (w 0x9e12d802680ab 0x10241f2811d0835 0x125c04488a50886 0x6640078009074e) (w 0x9402682ae80b7 0x130c2378a45085e 0x1afc36486c70d9e 0x3c025805b002e)) (q (w 0x94026828c80db 0x5c2378a85148a 0x1b402d8009001e 0xdac67d8722804b) (w 0x1b401286b71b46 0x1540cc804b0012 0x960028009002e 0x2435984e900c1)))) (q (q (q (w 0x1c5427483968097 0xa1420d40558012 0xc042af80d90516 0x15c1a8405b9446) (w 0x2440de406d8b92 0x12c0878054810f 0x187a047c0170012 0x1bfc3f981d114ae)) (q (w 0x12c02a808f0a96 0x3c01283e3018e 0x21c223404b8012 0x239c1238e3f03e6) (w 0x1d643af88db1442 0x10c00b804b0922 0xf8c0078009018e 0x6d4009404b804a))) (q (q (w 0x1fdc2eb40138096 0x295c329843b00ae 0x4c278805b007a 0x10c50e80170d4e) (w 0x12c00781b507c6 0x4e0128009018e 0x7cc10384b900d9 0x295c50986630876)) (q (w 0x13c4221805b007a 0x10c50e81b50026 0xf8c0078009018e 0x28f2004c04b004a) (w 0xde41098909049e 0x10c02580090eb2 0xda004c025001e 0x24007c443007a))))) (q (q (q (q (w 0x26002802507c6 0x5c004896d0d81 0x2433586ac8027 0x1ab428e830e804b) (w 0x18201bc009002e 0x178201ec0091d06 0x74430f845d0c9a 0x1bfc3a1805d0e2a)) (q (w 0x18fc36286b30de6 0x3a0c00b822f007a 0x434098403d8012 0x273c04e404388de) (w 0x3a0c00b80148097 0x1a400940158012 0x18cc36085d90d8e 0x8aa009c009002e))) (q (q (w 0x1ab42eb86b5042e 0x2a6c2ee40558012 0x177c0a185e280af 0x15402b8a9b0b9e) (w 0x25c30c83f90026 0x8bc021844302ce 0x6d40048e83021a 0x109a009c015007a)) (q (w 0xdac37b86e30086 0x2400a80130c86 0x2bfc1a54013807a 0x2400b86a70c66) (w 0x5c00e8d80802b 0x152c12f8466807b 0x3140f640438012 0x15e004800b0d1a)))) (q (q (q (w 0x13600b864d0099 0x1374378809f0df9 0x2402e81e90f4e 0x16e00980570042) (w 0x186391809f0e05 0x8402d86b70c86 0x2422a801300ae 0x5443e8821480af)) (q (w 0x68c06e80df030e 0x18bc31886330a8a 0x7402b800b0c8e 0xcaa02dc013002e) (w 0x19340e7860d05e2 0x2bbc27f404b8096 0x151410681c70096 0x190c31886330c72))) (q (q (w 0x7402b80090c8e 0x15a025c05b002e 0x214309868d03aa 0x2140e1405b8016) (w 0x16c0da869d0d2e 0x2400586950c5e 0x8402682ac80b7 0x79a026c05b0026)) (q (w 0x2402680310396 0x98464882970042 0x4c02d81870096 0x25c096805480d3) (w 0x15f4004810d02ce 0x1a40da802100ae 0x136026805b0026 0x2143178bf303c1)))))) (q (q (q (q (q (w 0x156004800b0d1a 0x135200ac64d0029 0x16e00486311b56 0xa34178817d0c19) (w 0x83401b805b098e 0x56026864d002a 0xde2258257088d 0xcbc1b283b916a5)) (q (w 0x59c0048aef0afa 0xdc0aa850f0f3e 0x2400b89fd002a 0x15402580570026) (w 0x942564015809a 0x83401184ef0002 0x6d42d1804108a6 0x2400585a10aa2))) (q (q (w 0x154c02b801308ca 0x600a804d0096 0x2c34f80610025 0x190c35b80170d92) (w 0x33f438140158002 0x1adc37b8643002a 0x18da000c0090002 0xbcc3774015803a)) (q (w 0x1aac3718111051a 0xd4c1a686930d7e 0x2c00b80130002 0xf41e54001800a) (w 0x4e0048017003a 0x191a011ca8b0001 0x18cc0e786310176 0x8e0118017003a)))) (q (q (q (w 0x8540b183b104f9 0xc410182a31782 0x36c18980d70542 0x18bc0c380010012) (w 0x53c05740258016 0x740098001004a 0x73c2554013802e 0x183431986310026)) (q (w 0x4e00b801d0046 0x5c00e889b0c71 0x6a460040258012 0x191c0128545038e) (w 0x18c4319860d05e2 0x8c0098017003a 0x2c0df4013800a 0x4340b6401d8012))) (q (q (w 0x96004822c8047 0x1fcc1bb8a0f1015 0x244400e81b5000e 0x4004805d03c6) (w 0x7242f040078026 0x74438a401d8c9a 0x1bfc3a1801d0c3e 0x24233854b0d66)) (q (w 0x40048023000e 0x8a00ec025000f 0x1c000801d0086 0x1f9400c40078012) (w 0x24011863f0012 0x121a003c0070002 0x84347401983be 0x91a00ec00b002e))))) (q (q (q (q (w 0xc440c381b10032 0x34c34640198446 0x6400e80010016 0x106a005c0010922) (w 0x110c24e8ba90752 0x4c003800b06ae 0x22d401c400b8002 0x1c009800b0662)) (q (w 0xb4324400b8002 0x18c400980070002 0x1400580170c66 0x1c004822e800f) (w 0x2416580148013 0x600b8001000e 0x365c0d0400785ae 0x2e12280008013))) (q (q (w 0x2009c24b0001 0x159c0004015860e 0x660ae8000802f 0x200ec2e50001) (w 0xbac00040238202 0xb607f8000804b 0x2018c2ed0001 0xb8c000403786b2)) (q (w 0xae01580008073 0x201ec1bb0001 0xb84000404185ce 0x12e0db80008087) (w 0x1e22026c3090001 0x2da40004007800e 0x15e579800080ab 0x202dc39b0001)))) (q (q (q (w 0x38400040618442 0x1b611c800080d3 0x2043c5b10001 0x9b4000408f9562) (w 0x25e0a080008123 0x204ec29f0001 0x14c000409f8316 0x28615f800080a7)) (q (w 0x2051c2c10001 0xb7c00040a985aa 0x1260248000815f 0x205cc2f70001) (w 0xbc0004047808e 0x2ee17c8000805f 0x2060c1d90001 0x24e400040998132))) (q (q (w 0x605880008187 0x2c615d8153013d 0xce2062c381006d 0x31e21f81850052) (w 0x32606082911041 0x2f8c14d80610355 0x62402d40618322 0x124001820f018e)) (q (w 0xc540eb82008007 0x2b02024c0f101d6 0x11ac158806307b2 0x1f405881c10266) (w 0x7941308a1680c7 0x2ea03ec0b10056 0x682000c02b0002 0xf1a063c761002e))))))) (q (q (q (q (q (q (w 0xffc0838a451462 0x1cc0f7815a819b 0xba400b80c707c6 0x21ba068c0170ec2) (w 0xf8c069c1d311ce 0x31c064818905d2 0x31e3b0801701a2 0x1fe03f83730791)) (q (w 0x7ec25480290381 0x144c20d4029815e 0xb44040813e8193 0x30403040818256) (w 0x2600b800881a3 0xdc063801701a2 0xe1c251861881a3 0x35420488a481ab))) (q (q (w 0xcba06ac3870c32 0x110c1af83f106fa 0x2da06ac0d50216 0x2ec02080bd019a) (w 0x3ba05bc1ef142e 0x44055803104ca 0x106c203827f0c56 0x2dc01480650752)) (q (w 0x318420d4029802e 0xcc03c802907f6 0x3c03f810914ae 0x3441d384430896) (w 0x67c03d80af0182 0x3e00480c707c6 0x3c00b81e302fd 0x7c030400f806e)))) (q (q (q (w 0x4ac06380c10102 0x2601b8009001e 0x3e00b875d0189 0x105c14383c10251) (w 0x110c2b0853d0836 0x125c2508089099e 0xdc03783a7114a 0x13411e401f8162)) (q (w 0x7c0074029813a 0x794039400f8012 0x287401e80c302c2 0x90c069401f8012) (w 0x7e1f18009003e 0xac05d80a5142d 0xce00480b1143a 0x112c52b80c30ead))) (q (q (w 0x287401f83a700c6 0xdc019804907c6 0x5c007801f0012 0x3c0f18380801f) (w 0x16a00fc037002e 0x30a019c1f703f2 0xcc051817b02ca 0x7c06a80368067)) (q (w 0x14f445a4049801e 0x7d4053850304e2 0xe4158809f051e 0x450b81d70082) (w 0x600480b10056 0x5542ad84fd0139 0x14bc22383f50812 0x21b42ae810b08da))))) (q (q (q (q (w 0xdc007803f0fe6 0x401880090162 0x110a020c049003e 0x134427b836315ca) (w 0x8042b0816b15c6 0x10c0b282830996 0x18b405082c900b6 0x2c400080410016)) (q (w 0x2e0048049003e 0xddc05986b10235 0x702020c7f308da 0x18fc020809500ca) (w 0x3c174854b0006 0x12404080370002 0x5c00580f5003e 0x117c000c009007e))) (q (q (w 0x542354003848e 0x5c0014009809a 0xe23e801704d6 0x75c447400b806e) (w 0x61423a8338801f 0x2ec00783f50546 0x20840eb850305b2 0xac00580010322)) (q (w 0x3e00c8247007a 0xdc455681e50d0d 0x400c82470032 0x1060c48494803f) (w 0x17a021cb0900b9 0xb3c29882710476 0x2fc3268a8b14aa 0xf401c81d701ee)))) (q (q (q (w 0x2ec0158041142e 0x4005824704fa 0xd1a024c019001e 0xc9c3f782ff09c6) (w 0x3c00f80490512 0x49c021847d0032 0x3e00c801f08fa 0xc9c3f7851905fd)) (q (w 0x4c13e80ba8093 0x40078041142e 0x64123802b0016 0x9641d5400f800a) (w 0x17e00082470083 0x702031c0a90131 0x54326800d0106 0x49a004c04d0012))) (q (q (w 0x9f41778009064e 0x17c02182470002 0x4153806308fa 0x18342188bf88013) (w 0x18cc31d86491066 0x2c0048030801b 0x7aa004c017001e 0x2640c88063044e)) (q (w 0x3c000800b054e 0x104000400f802e 0x2a2c05a80848083 0x44c323405f88fa) (w 0x3c020823f00be 0x2c00b82470012 0x49c024804280bf 0x11f4020805f0512)))))) (q (q (q (q (q (w 0x5c004800f048e 0xbf400640098016 0x2e31986490c1a 0x2601b80050011) (w 0x2cc210400d804a 0x20cc01d400f815a 0x11f40d58297012a 0x9404a800a804b)) (q (w 0x8040488065003a 0xbc00082a901ea 0x964004800d0006 0x5c12380010006) (w 0x26404989d28017 0x740248288803b 0x8040bd800f08ea 0x49c0008205005a))) (q (q (w 0x80410280470546 0xc23e800d0012 0x10a004c00b002e 0x11f4093828910ae) (w 0x2c00482070322 0xdc0028003002e 0x23dc71f83608007 0xc03481870452)) (q (w 0x16c0b040098002 0xac01e82471212 0xc00481870032 0x13e40a6400b8002) (w 0xa5c034847b09fa 0x28402382b90102 0xfc005821d02f6 0xc00481870042)))) (q (q (q (w 0x1582001c0370002 0xc20f800988ea 0x14f4197400b8002 0x64123826f142e) (w 0x24001802b0002 0x4c00580a704e2 0x91c1378a170072 0x64001802b0002)) (q (w 0xce423a87ea8013 0x291c01e8009033a 0x91c1378a170072 0xc01580010032) (w 0x2e00c826a8013 0x1a74352812f0d2d 0x2c006c54d1b26 0x614041864d0032))) (q (q (w 0x2ec01e801f0012 0x2e0cc80008013 0x193452a872d0479 0x4e006826a801f) (w 0x7d44ed800b001e 0x64123826f0012 0x2601580010006 0x64123827d0001)) (q (w 0x13403b40098012 0x10a420d400f80ae 0x44026803100aa 0x91c45e82cd001e) (w 0x2c0048001002e 0x36006805c801f 0x2c00780170025 0x98c12e855e801f))))) (q (q (q (q (w 0x3c00180150062 0x2c00b80130012 0xe2c5a58c72801f 0x57c2d685c90302) (w 0xb40118007011e 0x91c45e800d0002 0x1e007800b002e 0x5d40e08069159d)) (q (w 0xdc0008009000e 0x1540568204800f 0x84c68e801b035e 0xdc123830b012e) (w 0x22a004c001002e 0x5c004817300c2 0x40018007006e 0xcc16380c8800f))) (q (q (w 0x1f401b80b9052a 0x61c04f82b10252 0x2600380010006 0x14c018864d0051) (w 0x1f4058803f0012 0x61c04f82b10252 0x2600380010006 0xfc004813b00d5)) (q (w 0x81c15e82970042 0xac4094807d02f6 0x40c38003013e 0x10fc2d64009800e) (w 0xb40d98065012a 0x11407a82bd0042 0x27c15881290012 0x400381870006)))) (q (q (q (w 0x307405c81028017 0x114005813b012a 0xaf401f800901ea 0x27c158812900ca) (w 0x400381870006 0x2400d82128013 0xac4094807d02f6 0x1c0c380b1013e)) (q (w 0xd6a000c0010006 0xe6cb8001002e 0x5c2a682330001 0x5c12382aa800f) (w 0x1e00180070002 0x1c31780170389 0x21a001c0030332 0x8343b2400788b2))) (q (q (w 0x10d401383ce8013 0x169430b400b841a 0x1b3c3dd86c70c9a 0x5c01f86c70002) (w 0x45c20d400d8006 0x2628f80cb0012 0xf3424183f10885 0x2007c87f05a6)) (q (w 0x83402e80070012 0xc69b800d0002 0x373400740078002 0x1c37e86c10dea) (w 0x5c0008d37007e 0xc7406740078006 0x1c000803f0d82 0x2c39440098006)))))))) (q (q (q (q (q (w 0x1742a2871b0cda 0x423280091a6e 0x1c1c08007002e 0x2bea003c0011a6e) (w 0x2fd4311850f02ce 0x1c5c37b87230e06 0x34dc00385cd064a 0x3a003c0170002)) (q (w 0x190469b86490986 0x190c01f8633002e 0x8dc0018001000e 0x1e00080071a6e) (w 0xdec2b08287035d 0x5c123849115b2 0x8ca004c0070006 0x1bfa005c001002e))) (q (q (w 0x1fcc08583cd15f6 0x1c40058daf0a96 0x240468001002e 0x1c00080171906) (w 0x2e0678000800f 0x1c01f831d0511 0x2cd2006c003002e 0xa4c1b2848102ee)) (q (w 0x189c32685e90416 0x1c6c383838b17ea 0x3400585450e52 0x42758017048e) (w 0x320c0c1400b800e 0x1c37d8001002e 0x34a41c0400b8016 0x1e00080070016)))) (q (q (q (w 0x18e42758009046d 0x18e2004c001000e 0x18fc2a58001019e 0x26c003c0070012) (w 0xfc0cc86c48013 0x664003400b8a96 0xff40b8818e801b 0x1c3c1e78297013e)) (q (w 0x28742a580010016 0x2400680070006 0x461f389a0801f 0x187c02c8c4700a1) (w 0x25406580f501f2 0x1bfc00885e11682 0x287403685b70096 0x187c1e08a568027))) (q (q (w 0x25406580f9083e 0x4c03a85e11682 0xac415e8c39006a 0x1b42db86ff0576) (w 0x1582009ca1d0002 0x178200ac09f0436 0xd403280670022 0xac415e80131872)) (q (w 0xe9c00780150576 0x2c006806d0b6e 0x287400080090a96 0x2b9a001c003000e) (w 0xc003c00d002e 0x341c040038002 0xe00080070006 0x1904272800d009d))))) (w 0x140008003002e 0xa85006e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h79 h95 h107 h108 h109 h112 h114 h119 h123 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u61 := (R u125 Z3124 125)
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1179 u95 95) u119 119),Z2100,Z3934⟩,⟨(R Z347 u79 79),(R Z1367 u155 155),(R (R Z2646 u119 119) u123 123),Z4028⟩,⟨Z652,Z1527,(R (R Z2907 u119 119) u128 128),(R Z4128 u109 109)⟩,⟨Z951,(R u98 Z1837 98),(R u63 Z3243 63),Z951⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3956⟩,⟨(R u1 Z417 1),Z1407,(R Z2696 u114 114),Z4047⟩,⟨(R Z746 u143 143),(R u63 Z1571 63),(R u125 Z2955 125),Z4163⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z3491,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1248,(R u112 Z2476 112),(R Z3976 u79 79)⟩,⟨Z497,Z1433,Z2753,Z4067⟩,⟨Z814,(R (R Z1656 u95 95) u128 128),(R (R Z3016 u114 114) u126 126),Z814⟩,⟨Z1069,Z1991,Z3852,Z1069⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),Z4007⟩,⟨(R Z559 u79 79),(R u125 Z1480 125),(R u63 Z2817 63),Z4095⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),Z2044,Z3912,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,(R u98 Z2151 98),Z3938⟩,⟨(R Z352 u79 79),Z1381,Z2654,Z4032⟩,⟨(R (R Z670 u79 79) u109 109),Z1534,Z2916,(R (R Z4132 u109 109) u126 126)⟩,⟨Z962,Z1852,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z962⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R (R Z2299 u61 61) u173 173),(R Z3960 u126 126)⟩,⟨(R u65 Z440 65),Z1413,Z2710,Z4051⟩,⟨(R Z750 u143 143),(R Z1627 u160 160),(R Z2962 u123 123),(R Z4167 u126 126)⟩,⟨Z1038,(R u98 Z1942 98),Z3553,Z1038⟩⟩,⟨⟨(R u65 Z233 65),Z1265,(R (R u112 (R Z2485 u111 111) 112) u128 128),(R (R Z3980 u79 79) u126 126)⟩,⟨(R Z510 u66 66),Z1439,Z2768,Z4075⟩,⟨(R u112 Z818 112),(R u34 (R u1 Z1668 1) 34),(R u63 Z3025 63),(R u112 Z818 112)⟩,⟨Z1074,(R (R Z2009 u111 111) u119 119),Z3868,Z1074⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R Z2615 u179 179),Z4011⟩,⟨Z612,(R u125 Z1492 125),(R u63 Z2824 63),Z4099⟩,⟨(R u82 Z901 82),(R u107 Z1777 107),(R (R u125 (R Z3175 u109 109) 125) u126 126),(R u82 Z901 82)⟩,⟨Z1139,(R u112 Z2051 112),Z3916,Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R u98 Z2163 98),Z3943⟩,⟨Z387,(R Z1391 u123 123),Z2678,Z4036⟩,⟨Z715,(R Z1551 u126 126),(R (R Z2934 u61 61) u185 185),Z4155⟩,⟨Z967,Z1882,(R u63 Z3269 63),Z967⟩⟩,⟨⟨(R Z188 u66 66),Z1225,Z2339,(R Z3965 u79 79)⟩,⟨(R u65 Z447 65),Z1424,(R (R Z2726 u61 61) u181 181),Z4057⟩,⟨Z780,(R Z1631 u160 160),Z2972,Z780⟩,⟨Z1051,(R u98 Z1949 98),Z3639,Z1051⟩⟩,⟨⟨Z244,Z1277,Z2499,Z3985⟩,⟨Z518,Z1444,Z2795,Z4079⟩,⟨(R u112 Z822 112),(R u98 (R u65 Z1694 65) 98),(R Z3042 u43 43),(R u112 Z822 112)⟩,⟨(R u18 Z1089 18),Z2021,Z3899,(R u18 Z1089 18)⟩⟩,⟨⟨Z320,Z1337,Z2623,(R Z4016 u126 126)⟩,⟨(R Z616 u108 108),Z1503,(R Z2881 u184 184),(R Z4104 u109 109)⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),(R (R Z3201 u61 61) u190 190),(R u82 Z907 82)⟩,⟨(R Z1154 u151 151),(R u112 Z2055 112),Z3921,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1210,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3948⟩,⟨Z400,Z1400,Z2682,Z4042⟩,⟨Z720,(R u63 Z1563 63),(R u125 Z2944 125),Z4159⟩,⟨(R u82 Z1000 82),(R Z1903 u109 109),Z3327,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1229,(R (R Z2380 u109 109) u126 126),(R Z3969 u79 79)⟩,⟨Z459,Z1428,(R u125 Z2743 125),Z4062⟩,⟨Z788,Z1649,Z2995,Z788⟩,⟨Z1058,(R Z1983 u167 167),Z3767,Z1058⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R Z2538 u114 114),Z3994⟩,⟨(R u107 Z547 107),(R (R Z1469 u61 61) u157 157),(R u63 Z2808 63),Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),Z3112,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),Z2040,Z3903,(R u82 Z1113 82)⟩⟩,⟨⟨Z333,Z1356,(R (R Z2641 u119 119) u123 123),Z4020⟩,⟨Z622,Z1510,Z2898,Z4111⟩,⟨Z935,(R u34 Z1811 34),(R u63 Z3235 63),Z935⟩,⟨Z1161,Z2064,Z3925,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1180 u95 95) u119 119),(R u107 Z2106 107),Z3935⟩,⟨(R Z348 u79 79),Z1369,Z2647,Z4029⟩,⟨(R (R Z666 u79 79) u109 109),Z1528,(R (R Z2909 u119 119) u128 128),(R Z4129 u109 109)⟩,⟨Z952,(R u98 Z1838 98),(R u63 Z3244 63),Z952⟩⟩,⟨⟨(R u65 Z127 65),Z1215,Z2281,Z3957⟩,⟨(R u1 Z420 1),Z1410,(R Z2697 u114 114),Z4048⟩,⟨(R Z747 u143 143),(R u63 Z1572 63),(R u125 Z2956 125),(R Z4164 u126 126)⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z3495,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1259,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),(R Z3977 u79 79)⟩,⟨Z498,Z1436,Z2755,(R Z4069 u109 109)⟩,⟨Z815,(R (R Z1657 u95 95) u128 128),(R (R Z3017 u114 114) u126 126),Z815⟩,⟨Z1070,(R (R Z2005 u111 111) u119 119),Z3854,Z1070⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z4008⟩,⟨Z594,(R u125 Z1482 125),(R u63 Z2820 63),Z4096⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 (R u125 Z3161 125) 127),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1121 82),(R u112 Z2045 112),Z3913,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R u98 Z2152 98),(R Z3939 u126 126)⟩,⟨Z353,(R Z1388 u95 95),Z2655,(R Z4033 u126 126)⟩,⟨Z671,Z1538,Z2922,Z4149⟩,⟨Z963,Z1866,(R u63 Z3265 63),Z963⟩⟩,⟨⟨Z139,Z1222,(R (R Z2300 u61 61) u173 173),(R Z3962 u79 79)⟩,⟨(R u65 Z441 65),Z1418,(R (R Z2721 u61 61) u181 181),Z4052⟩,⟨Z777,(R Z1628 u160 160),Z2965,Z777⟩,⟨Z1043,(R u98 Z1943 98),Z3582,Z1043⟩⟩,⟨⟨(R u65 Z237 65),Z1267,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3982⟩,⟨Z512,Z1440,Z2776,Z4076⟩,⟨(R u112 Z819 112),(R u34 (R u1 Z1669 1) 34),(R u63 Z3029 63),(R u112 Z819 112)⟩,⟨Z1075,(R (R Z2010 u111 111) u119 119),Z3895,Z1075⟩⟩,⟨⟨Z310,(R u82 Z1331 82),(R Z2616 u179 179),Z4012⟩,⟨(R Z613 u108 108),(R u125 Z1493 125),(R u63 Z2826 63),Z4100⟩,⟨(R u82 Z902 82),Z1778,(R (R Z3198 u61 61) u190 190),(R u82 Z902 82)⟩,⟨(R Z1151 u151 151),(R u112 Z2052 112),(R Z3917 u126 126),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1199,(R Z2166 u108 108),Z3944⟩,⟨Z388,(R (R Z1392 u95 95) u123 123),Z2679,Z4037⟩,⟨Z716,(R u63 Z1557 63),(R (R Z2935 u61 61) u185 185),Z4156⟩,⟨(R u18 Z985 18),Z1894,(R u63 Z3271 63),(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1226,Z2348,(R Z3966 u79 79)⟩,⟨(R u65 Z450 65),Z1425,Z2733,Z4059⟩,⟨Z782,Z1643,Z2977,Z782⟩,⟨Z1052,Z1958,Z3641,Z1052⟩⟩,⟨⟨Z275,Z1282,Z2512,Z3986⟩,⟨Z541,Z1445,(R (R Z2800 u114 114) u126 126),Z4080⟩,⟨(R u112 Z823 112),(R u98 (R u65 Z1695 65) 98),Z3071,(R u112 Z823 112)⟩,⟨(R u82 Z1103 82),Z2027,Z3900,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,Z1341,Z2624,Z4017⟩,⟨(R Z617 u108 108),Z1504,(R Z2883 u184 184),Z4108⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),(R (R Z3202 u61 61) u190 190),(R u82 Z910 82)⟩,⟨(R Z1155 u151 151),Z2056,Z3922,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1211,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3949⟩,⟨Z402,Z1401,Z2690,Z4044⟩,⟨Z721,(R u63 Z1566 63),(R u125 Z2945 125),Z4160⟩,⟨(R u82 Z1007 82),Z1905,Z3328,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1231,(R u63 Z2396 63),(R (R Z3971 u79 79) u109 109)⟩,⟨Z486,Z1429,(R u125 Z2744 125),Z4063⟩,⟨Z789,(R Z1653 u95 95),Z3001,Z789⟩,⟨Z1063,(R Z1984 u167 167),Z3774,Z1063⟩⟩,⟨⟨Z282,(R u18 Z1299 18),(R Z2539 u114 114),(R Z3998 u109 109)⟩,⟨(R u107 Z548 107),(R (R Z1470 u61 61) u157 157),(R u63 Z2811 63),Z4092⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1114 82),Z2041,Z3905,(R u82 Z1114 82)⟩⟩,⟨⟨Z336,Z1357,(R (R Z2642 u119 119) u123 123),Z4021⟩,⟨Z628,Z1515,Z2901,Z4112⟩,⟨Z948,(R u98 Z1826 98),(R u63 Z3236 63),Z948⟩,⟨Z1167,Z2070,Z3927,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),(R Z2115 u109 109),Z3936⟩,⟨(R Z350 u79 79),Z1370,Z2652,Z4030⟩,⟨(R (R Z667 u79 79) u109 109),Z1529,(R (R Z2910 u119 119) u128 128),(R Z4130 u109 109)⟩,⟨Z960,(R u98 Z1841 98),(R u63 Z3245 63),Z960⟩⟩,⟨⟨(R u65 Z128 65),Z1216,Z2283,Z3958⟩,⟨(R u1 Z421 1),Z1411,(R Z2699 u114 114),(R Z4049 u126 126)⟩,⟨(R Z748 u143 143),(R u63 Z1573 63),(R u125 Z2957 125),Z4165⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z3496,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1262,(R u112 (R (R Z2483 u108 108) u111 111) 112),(R Z3978 u79 79)⟩,⟨(R Z507 u66 66),Z1437,Z2762,Z4073⟩,⟨(R u112 Z816 112),(R u34 (R u1 Z1663 1) 34),(R u63 Z3019 63),(R u112 Z816 112)⟩,⟨Z1071,(R Z2007 u119 119),Z3857,Z1071⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2594,Z4009⟩,⟨Z597,(R u125 Z1483 125),(R u63 Z2821 63),Z4097⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R u127 (R u125 Z3163 125) 127),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1126,(R u112 Z2046 112),Z3914,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,(R u98 Z2160 98),(R Z3940 u79 79)⟩,⟨Z383,(R (R Z1389 u95 95) u123 123),Z2665,Z4034⟩,⟨(R Z694 u142 142),Z1540,Z2928,Z4153⟩,⟨Z964,Z1875,(R u63 Z3266 63),Z964⟩⟩,⟨⟨Z172,Z1223,(R (R Z2302 u61 61) u173 173),(R Z3963 u79 79)⟩,⟨(R u65 Z443 65),Z1421,(R (R Z2722 u61 61) u181 181),Z4053⟩,⟨Z778,(R Z1629 u160 160),Z2966,Z778⟩,⟨Z1044,(R u98 Z1944 98),Z3613,Z1044⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3983⟩,⟨Z513,Z1441,Z2782,Z4077⟩,⟨Z820,(R u98 (R u65 Z1689 65) 98),(R u63 Z3031 63),Z820⟩,⟨Z1076,Z2011,Z3896,Z1076⟩⟩,⟨⟨Z314,(R u82 Z1332 82),(R Z2619 u179 179),Z4013⟩,⟨(R Z614 u108 108),(R Z1494 u95 95),Z2859,(R Z4101 u126 126)⟩,⟨(R u82 Z903 82),(R u107 Z1780 107),(R (R Z3199 u61 61) u190 190),(R u82 Z903 82)⟩,⟨(R Z1152 u151 151),Z2053,Z3918,(R Z1152 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1201,(R u107 Z2211 107),Z3945⟩,⟨Z398,(R (R Z1393 u95 95) u123 123),Z2680,Z4038⟩,⟨Z718,(R u63 Z1560 63),(R (R Z2938 u61 61) u185 185),(R Z4157 u126 126)⟩,⟨(R u82 Z997 82),(R Z1899 u109 109),(R u63 Z3273 63),(R u82 Z997 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1227,(R u112 Z2368 112),(R Z3967 u79 79)⟩,⟨(R u65 Z452 65),Z1426,(R u125 Z2734 125),Z4060⟩,⟨Z783,Z1644,Z2978,Z783⟩,⟨Z1053,(R Z1979 u167 167),Z3670,Z1053⟩⟩,⟨⟨Z276,Z1285,Z2525,Z3988⟩,⟨(R u107 Z542 107),Z1446,(R (R Z2804 u114 114) u126 126),(R Z4083 u109 109)⟩,⟨(R Z824 u79 79),(R u34 (R Z1729 u2 2) 34),Z3073,(R Z824 u79 79)⟩,⟨(R u82 Z1107 82),Z2030,Z3901,(R u82 Z1107 82)⟩⟩,⟨⟨Z330,Z1350,Z2630,Z4018⟩,⟨Z618,Z1507,(R Z2884 u184 184),Z4109⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u107 Z1792 107),(R u63 Z3233 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1156,(R u112 Z2057 112),Z3923,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,(R (R (R u107 Z2220 107) u108 108) u123 123),(R Z3951 u109 109)⟩,⟨Z403,Z1404,Z2691,Z4045⟩,⟨Z722,(R u63 Z1568 63),Z2946,(R Z4161 u126 126)⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),Z3488,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1234,(R u63 Z2398 63),(R Z3973 u79 79)⟩,⟨Z488,Z1430,(R u125 Z2746 125),(R Z4064 u126 126)⟩,⟨Z791,(R (R Z1654 u95 95) u128 128),Z3007,Z791⟩,⟨Z1064,Z1985,Z3800,Z1064⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),Z4005⟩,⟨(R u107 Z554 107),(R (R Z1471 u61 61) u157 157),(R u63 Z2814 63),Z4093⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),(R u112 Z2042 112),Z3906,(R u82 Z1115 82)⟩⟩,⟨⟨Z342,(R Z1364 u155 155),(R Z2644 u123 123),Z4022⟩,⟨Z634,Z1516,Z2904,(R Z4113 u126 126)⟩,⟨Z949,(R u98 Z1828 98),(R u63 Z3241 63),Z949⟩,⟨(R Z1176 u95 95),(R u107 Z2093 107),Z3928,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1182,(R u98 Z2148 98),Z3937⟩,⟨(R Z351 u79 79),Z1375,Z2653,Z4031⟩,⟨(R (R Z668 u79 79) u109 109),Z1532,Z2912,(R Z4131 u109 109)⟩,⟨Z961,(R Z1850 u108 108),(R u63 Z3246 63),Z961⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R (R Z2297 u61 61) u173 173),Z3959⟩,⟨(R u65 Z434 65),Z1412,Z2700,Z4050⟩,⟨(R Z749 u143 143),Z1606,Z2958,(R Z4166 u126 126)⟩,⟨Z1023,(R u98 Z1937 98),Z3521,Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1264,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),(R Z3979 u79 79)⟩,⟨(R Z509 u66 66),Z1438,Z2767,Z4074⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),(R u63 Z3023 63),Z817⟩,⟨Z1072,(R (R Z2008 u111 111) u119 119),Z3866,Z1072⟩⟩,⟨⟨Z308,(R u82 Z1328 82),Z2596,Z4010⟩,⟨Z608,(R u125 Z1491 125),(R u63 Z2823 63),Z4098⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,(R u127 (R u125 Z3165 125) 127),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,Z2047,Z3915,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,(R u98 Z2161 98),Z3942⟩,⟨Z384,(R (R Z1390 u95 95) u123 123),Z2671,Z4035⟩,⟨Z704,(R Z1548 u126 126),(R (R Z2933 u61 61) u185 185),Z4154⟩,⟨Z966,Z1881,(R u63 Z3268 63),Z966⟩⟩,⟨⟨Z184,Z1224,Z2329,(R Z3964 u79 79)⟩,⟨(R u65 Z446 65),Z1423,(R (R Z2724 u61 61) u181 181),(R Z4055 u109 109)⟩,⟨Z779,(R Z1630 u160 160),Z2971,Z779⟩,⟨Z1046,(R u98 Z1948 98),Z3635,Z1046⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2488,Z3984⟩,⟨Z517,Z1443,Z2783,(R Z4078 u126 126)⟩,⟨(R u112 Z821 112),(R u98 (R u65 Z1692 65) 98),(R u63 Z3036 63),(R u112 Z821 112)⟩,⟨(R u18 Z1077 18),Z2018,(R Z3897 u79 79),(R u18 Z1077 18)⟩⟩,⟨⟨Z317,(R u82 Z1334 82),(R Z2620 u179 179),Z4014⟩,⟨(R Z615 u108 108),Z1500,(R Z2880 u184 184),(R Z4102 u126 126)⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),(R (R Z3200 u61 61) u190 190),(R u82 Z906 82)⟩,⟨(R Z1153 u151 151),(R u112 Z2054 112),(R Z3919 u79 79),(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1202,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3946⟩,⟨Z399,Z1394,Z2681,(R Z4040 u109 109)⟩,⟨Z719,(R u63 Z1562 63),(R u125 Z2943 125),Z4158⟩,⟨(R u82 Z998 82),(R Z1900 u109 109),Z3325,(R u82 Z998 82)⟩⟩,⟨⟨Z194,Z1228,(R u112 Z2370 112),(R Z3968 u79 79)⟩,⟨Z455,Z1427,(R u125 Z2735 125),Z4061⟩,⟨Z785,Z1646,Z2994,Z785⟩,⟨Z1057,(R Z1982 u167 167),Z3756,Z1057⟩⟩,⟨⟨Z277,Z1286,(R Z2537 u114 114),Z3992⟩,⟨Z546,Z1447,(R (R Z2805 u114 114) u126 126),(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),(R Z3093 u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R u112 Z2039 112),Z3902,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,Z1351,Z2636,Z4019⟩,⟨Z621,Z1509,Z2897,Z4110⟩,⟨Z917,Z1795,(R u63 Z3234 63),Z917⟩,⟨Z1158,Z2060,Z3924,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1213,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3955⟩,⟨Z405,Z1406,Z2693,Z4046⟩,⟨Z723,(R u63 Z1569 63),Z2948,Z4162⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z3489,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R u63 Z2402 63),(R Z3975 u79 79)⟩,⟨Z491,Z1432,(R Z2749 u119 119),Z4066⟩,⟨Z794,(R (R Z1655 u95 95) u128 128),(R (R Z3012 u114 114) u126 126),Z794⟩,⟨Z1065,Z1988,Z3813,Z1065⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z4006⟩,⟨(R u107 Z558 107),Z1478,(R u63 Z2815 63),Z4094⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1119 82),Z2043,(R Z3908 u109 109),(R u82 Z1119 82)⟩⟩,⟨⟨Z345,(R Z1366 u155 155),(R (R Z2645 u119 119) u123 123),(R Z4024 u109 109)⟩,⟨Z650,Z1519,(R (R Z2906 u119 119) u128 128),(R Z4127 u109 109)⟩,⟨Z950,(R u98 Z1829 98),(R u63 Z3242 63),Z950⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2094 107),(R Z3930 u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
