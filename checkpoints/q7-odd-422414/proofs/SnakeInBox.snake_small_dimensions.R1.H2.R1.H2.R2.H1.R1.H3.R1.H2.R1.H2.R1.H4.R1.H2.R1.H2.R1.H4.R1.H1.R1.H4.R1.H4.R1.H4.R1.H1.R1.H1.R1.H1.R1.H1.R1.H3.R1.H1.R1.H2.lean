import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3359103) (lf 141838208024582) (lf 141838208024582)) (lf 1035927981128999046) (lf 128656552321162) (lf 1974385)) (node (node (lf 3154370575) (lf 119858981978166) (lf 3154370575) (lf 3154370575)) (lf 97318524510375) (lf 1744981) (lf 66528306077785)) (node (lf 87421443301511) (lf 12685058197) (lf 990912328639266970) (lf 3227941)) (node (lf 121506572181645) (lf 103916399599773) (lf 57731273482279) (lf 3490139))) (node (node (node (lf 11208417415) (lf 128652524994576) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 15906611405) (lf 132506990543024)) (node (node (lf 44533509529617) (lf 1785946) (lf 44533509529617) (lf 44533509529617)) (lf 132503030849709) (lf 5973368903) (lf 14020102025498824900700)) (node (lf 7969822186296669536392) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3522863)) (node (lf 10551681742394114621454) (lf 696397) (lf 66528037642281) (lf 3342691))) (node (node (node (lf 1812062219) (lf 136349643374616) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 7584096337) (lf 16309313715)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 32439284424723) (lf 8120901657) (lf 8658067569)) (node (lf 50031738707987) (lf 1116994424628740248) (lf 139103053717661) (lf 3522875)) (node (lf 53328528793617) (lf 13423403142) (lf 1630362445917470762) (lf 3539307))) (node (node (node (lf 95117487743115) (lf 1294366) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 1728595) (lf 139104664576181)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 1089971177462849682) (lf 1794139) (lf 3514795)) (node (lf 120409073901723) (lf 846779546229620890) (lf 123709823844560) (lf 3457359)) (node (lf 56628540153895) (lf 14564270217) (lf 68726792233005) (lf 3539315)))) (node (node (node (node (lf 9799024774) (lf 3473791) (lf 9799024774) (lf 9799024774)) (lf 3825606697) (lf 6241755211) (lf 62129722499121)) (node (node (lf 96216999387271) (lf 131953610063926) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688294) (lf 6241853525) (lf 13872528070710125068344)) (node (lf 100615985488007) (lf 31339772796951) (lf 53332555817037) (lf 3211559)) (node (lf 990895282651873428) (lf 139100905906333) (lf 1612345848116068390) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 5033746447) (lf 64329148555347)) (node (node (lf 936828446616682632) (lf 1966192) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030833297) (lf 188022394601542) (lf 139104664527069)) (node (lf 17044376608787) (lf 66524279136281) (lf 139103322218715) (lf 3309875)) (node (lf 10551816850382935736334) (lf 1745101) (lf 136905372803303) (lf 3457383))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 837765199746654346) (lf 53331750395921) (lf 2007157)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 11289668611578937106450) (lf 66526963769369) (lf 8657969249)) (node (lf 87421711769739) (lf 33539064487979) (lf 1843297) (lf 3178821)) (node (lf 53328528744465) (lf 5973286983) (lf 129758144512202) (lf 3342701))) (node (node (node (lf 1171471) (lf 128653464518686) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 63227623530515) (lf 139104664330421)) (node (lf 2080579607) (lf 4094074931) (lf 1558296054712647754) (lf 3359007)) (node (lf 8043618172539944263826) (lf 102816283967642) (lf 123709823844560) (lf 3342675)) (node (lf 56628540137479) (lf 6107537483) (lf 139104396091627) (lf 3309941)))) (node (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 7315628109) (lf 13577380161132188794928)) (node (node (lf 711647915559436422) (lf 119859250413626) (lf 711647915559436422) (lf 711647915559436422)) (lf 1450033) (lf 16443416787) (lf 16712016089)) (node (lf 1253401) (lf 11437260579666835849238) (lf 68725718605901) (lf 3309867)) (node (lf 18144022454295) (lf 4228341815) (lf 15504007335) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833034) (lf 183623408467982) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 1777753) (lf 139104597409980)) (node (lf 32437539397651) (lf 11511308765289616048152) (lf 139103053766861) (lf 3424567)) (node (lf 10671571086) (lf 6912811079) (lf 136905372803241) (lf 3260777))) (node (node (node (lf 13624254603) (lf 126454307012636) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 123709085556881) (lf 68727329415253)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 123709622493337) (lf 3227907)) (node (lf 120407060603027) (lf 11584834534455804051498) (lf 70925010280529) (lf 3293509)) (node (lf 434217) (lf 7047159881) (lf 1941613) (lf 3482023))) (node (node (node (lf 2080514063) (lf 138549069316126) (lf 2080514063) (lf 2080514063)) (lf 1433647) (lf 63228026183699) (lf 2040051)) (node (lf 2080563219) (lf 7852236853) (lf 121510733439179) (lf 3490079)) (node (lf 1286173) (lf 33539064438813) (lf 194621209362531) (lf 3473751)) (node (lf 127005338443943) (lf 7181393995) (lf 139104127639725) (lf 3424633)))) (node (node (node (node (lf 11208302727) (lf 1179664) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 13758980237) (lf 132507057660081)) (node (node (lf 44531361898509) (lf 131953878499386) (lf 44531361898509) (lf 44531361898509)) (lf 62125695672337) (lf 14564368533) (lf 68727329366109)) (node (lf 119307280490633) (lf 12416639143) (lf 68725987057741) (lf 3408175)) (node (lf 17044242358287) (lf 4228309023) (lf 66528037642343) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 123155503644696) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 5436448785) (lf 16443662515)) (node (node (lf 3422773267) (lf 136354072559706) (lf 3422773267) (lf 3422773267)) (lf 32439284441139) (lf 6510288969) (lf 1139544861982818492)) (node (lf 50029859659795) (lf 136901614297241) (lf 123709890928797) (lf 3211577)) (node (lf 18144022470673) (lf 6912794631) (lf 1925227) (lf 3391851))) (node (node (node (lf 11476885643) (lf 136349911810076) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 132505178546321) (lf 13724936101522781667380)) (node (node (lf 99516339658901) (lf 133057014022256) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 136904298930329) (lf 3326211)) (node (lf 102815008776339) (lf 103916399648939) (lf 12987084341976316379168) (lf 3342667)) (node (lf 1482925) (lf 14564335817) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 3154239499) (lf 126455514972206) (lf 3154239499) (lf 3154239499)) (lf 11142112670088899674150) (lf 133605361344659) (lf 1990839)) (node (lf 3691241495) (lf 16443154611) (lf 120960977617098) (lf 3277089)) (node (lf 51131384602653) (lf 68723570745373) (lf 16242229475) (lf 3359067)) (node (lf 127005875364007) (lf 12175328519691929477130) (lf 139104127393965) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 128657491845258) (lf 62129722695761)) (node (node (lf 87420906365067) (lf 123157516910646) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510351) (lf 5973385299) (lf 66528305946681)) (node (lf 100615985504407) (lf 16443220149) (lf 120410617757850) (lf 3260709)) (node (lf 121508719730829) (lf 139100906021037) (lf 57731273252903) (lf 3539291))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 5436432455) (lf 132506722107568)) (node (node (lf 97316510998665) (lf 1835104) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 5973368855) (lf 14020102025498824900668)) (node (lf 972878684850667656) (lf 1515577) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 10551816850933027127318) (lf 178126521466952) (lf 13282160193960348811304) (lf 3359079))) (node (node (node (lf 2885804043) (lf 138548666662936) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 6510223377) (lf 16309182643)) (node (node (lf 14161191059) (lf 133055940280416) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 66526963769429) (lf 8658067553)) (node (lf 50031738707979) (lf 1116994424628641944) (lf 139103053652125) (lf 3309885)) (node (lf 18143888220177) (lf 15436669062) (lf 1630362445917274154) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 119857371365406) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 6107603027) (lf 139104933028053)) (node (node (lf 17044108140563) (lf 138555109113976) (lf 17044108140563) (lf 17044108140563)) (lf 1089973376486105234) (lf 51133398278219) (lf 3547567)) (node (lf 120409073868947) (lf 103366643826858) (lf 15101296856) (lf 3490127)) (node (lf 30239724199943) (lf 15638012041) (lf 13429734148749316948012) (lf 3178869)))) (node (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 7315497035) (lf 13577380161132188991568)) (node (node (lf 96217938927759) (lf 136351656640566) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 7852499029) (lf 13872528070709319761976)) (node (lf 711652314142883974) (lf 30239992635415) (lf 68725987057755) (lf 3326247)) (node (lf 990895282651873420) (lf 851282596235411612) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 85772107743256) (lf 110510650499207) (lf 110510650499207)) (lf 58827831894059) (lf 183623811153990) (lf 64329148424243)) (node (node (lf 936845489248256140) (lf 1982578) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030800529) (lf 188022394601494) (lf 139104664395965)) (node (lf 17044376608779) (lf 66524279119897) (lf 123709890977949) (lf 3326259)) (node (lf 87421510402190) (lf 14228750536) (lf 132506789404873) (lf 3506535))) (node (node (node (lf 5033517067) (lf 1277980) (lf 5033517067) (lf 5033517067)) (lf 1053944579064430763) (lf 62128917192777) (lf 68727597867123)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 11289920815357093109778) (lf 66526426767385) (lf 3162371)) (node (lf 102815008792731) (lf 33539064487963) (lf 53332555800657) (lf 3195205)) (node (lf 10625473221738958618640) (lf 7047028807) (lf 129758144512170) (lf 3285391))) (node (node (node (lf 17043571204107) (lf 131951999451166) (lf 17043571204107) (lf 17043571204107)) (lf 12684992653) (lf 7718264915) (lf 1135043461982863540)) (node (lf 1677910023) (lf 7852171315) (lf 1558296054712647706) (lf 3408159)) (node (lf 8043618172539944263818) (lf 1548349) (lf 1859683) (lf 3359063)) (node (lf 10847144907794660253702) (lf 7181279307) (lf 132507057873101) (lf 3252619)))) (node (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 14027432139) (lf 13577380161131920359472)) (node (node (lf 783705509597364358) (lf 123157785346106) (lf 783705509597364358) (lf 783705509597364358)) (lf 62125695688749) (lf 14295916693) (lf 136905641238745)) (node (lf 48932092846103) (lf 11437260579116744491030) (lf 68725718605853) (lf 3326251)) (node (lf 18144022454287) (lf 4228341807) (lf 15503777959) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616842) (lf 1712209) (lf 1666395641519685682)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 1080961229026295952) (lf 6510288981) (lf 139104597278908)) (node (lf 32437539397643) (lf 101717107974297) (lf 121510733389981) (lf 3473719)) (node (lf 10671538318) (lf 6912811079) (lf 132506789159081) (lf 3309929))) (node (node (node (lf 10403045515) (lf 128653330300956) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 132505178579089) (lf 68727329415221)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 136903762026649) (lf 3260675)) (node (lf 102814874558603) (lf 11584834534455804051482) (lf 53332287299617) (lf 3342661)) (node (lf 160532187676712) (lf 14027399367) (lf 68727060930667) (lf 3506545))) (node (node (node (lf 3154255887) (lf 100067235512366) (lf 3154255887) (lf 3154255887)) (lf 26941189316623) (lf 12470512453668838203410) (lf 2040039)) (node (lf 3691175955) (lf 12416622771) (lf 121510733439131) (lf 3522847)) (node (lf 33537319477275) (lf 68723570860077) (lf 194621209395299) (lf 3490135)) (node (lf 100616656707719) (lf 6107521035) (lf 139104396091597) (lf 3449251)))) (node (node (node (node (lf 10134610055) (lf 119856431841296) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 14832771277) (lf 132506789224625)) (node (node (lf 26940249612303) (lf 133053390143546) (lf 26940249612303) (lf 26940249612303)) (lf 11215841098488869093392) (lf 16443482325) (lf 68727329366077)) (node (lf 828746454143238280) (lf 12282388647) (lf 53332555702301) (lf 3440943)) (node (lf 34636696870935) (lf 4228243487) (lf 66527500755017) (lf 3228003))) (node (node (node (lf 900812294652502150) (lf 126454038577176) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 6510223433) (lf 134706483716275)) (node (node (lf 5570256915) (lf 138553095848026) (lf 5570256915) (lf 5570256915)) (lf 63225610018867) (lf 8120967257) (lf 1056831)) (node (lf 32437673615371) (lf 136901614280857) (lf 139103322218701) (lf 3277113)) (node (lf 53328528793629) (lf 6912794631) (lf 59930565173323) (lf 3441003))) (node (node (node (lf 13624369291) (lf 138548935098396) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 132506252353681) (lf 13724936103172250435636)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 136903761928345) (lf 3350935)) (node (lf 120407194820755) (lf 103916399648923) (lf 12987084341976047943712) (lf 3359055)) (node (lf 12081004712) (lf 15638077641) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 25840603750407) (lf 133052584837166) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899674126) (lf 119860996235410) (lf 1892535)) (node (lf 3691175943) (lf 12685090997) (lf 990912328639266970) (lf 3293473)) (node (lf 103914386186389) (lf 11658900734476825231388) (lf 16242262243) (lf 3391835)) (node (lf 127005338427527) (lf 129207314784459) (lf 1080994218401956012) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 1679437) (lf 62129722695729)) (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 97318524477583) (lf 6241820755) (lf 13872528070710125199448)) (node (lf 100615582834823) (lf 1499191) (lf 1810525) (lf 3309861)) (node (lf 846763051944411276) (lf 139100906021021) (lf 1612345848116297798) (lf 3244381))) (node (node (node (lf 13356032135) (lf 133050571571216) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 5436432399) (lf 1085497268139327664)) (node (node (lf 114908697043081) (lf 1884262) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849705) (lf 5973270551) (lf 14020102025498824769596)) (node (lf 972878684850651272) (lf 66524279136309) (lf 123709890978005) (lf 3162419)) (node (lf 10551816850933027127310) (lf 1679561) (lf 13282196222757367775272) (lf 3408231))) (node (node (node (lf 5033287691) (lf 86871887822876) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 7583965201) (lf 133605898215603)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 66526426865689) (lf 8658034801)) (node (lf 85232590957988797898440714) (lf 1116994424494424216) (lf 8265136760400524181660) (lf 3350935)) (node (lf 53328528777241) (lf 1646665) (lf 1630361895557480490) (lf 3244397))) (node (node (node (lf 918828891648401546) (lf 123155906297886) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 7718215763) (lf 139104933028021)) (node (lf 17044108140551) (lf 1482805) (lf 51133398278171) (lf 3383707)) (node (lf 120409073868939) (lf 103366643826842) (lf 15101296848) (lf 3539279)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 3195253)))) (node (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 6241787981) (lf 13577380161132188991536)) (node (node (lf 96217938911371) (lf 138550679928886) (lf 96217938911371) (lf 96217938911371)) (lf 96768768655502) (lf 14564368595) (lf 16712114409)) (node (lf 819738705199775878) (lf 11437260579666835947558) (lf 53332555816989) (lf 3162411)) (node (lf 990895282651824268) (lf 1135011022429913260) (lf 15638257891) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 86871619387416) (lf 92919001325703) (lf 92919001325703)) (lf 58827026554891) (lf 183623811153934) (lf 63228563054643)) (node (node (lf 936845489248256136) (lf 2031736) (lf 936845489248256136) (lf 936845489248256136)) (lf 797232803100295312) (lf 188022394503190) (lf 139104127525053)) (node (lf 32437673631771) (lf 66524279021593) (lf 139103053766869) (lf 3359031)) (node (lf 87421510402190) (lf 1630279) (lf 132506789404841) (lf 3178857))) (node (node (node (lf 10403029131) (lf 119857237147676) (lf 10403029131) (lf 10403029131)) (lf 1053937981860438154) (lf 62128917192721) (lf 66528306159701)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 103972048137830297449857048) (lf 3187075)) (node (lf 120407194837147) (lf 33539064422427) (lf 53332555800609) (lf 3227973)) (node (lf 10625756950164750401552) (lf 5973352521) (lf 129758144315562) (lf 3375473))) (node (node (node (lf 1140973575) (lf 133051511095326) (lf 1140973575) (lf 1140973575)) (lf 15906349229) (lf 6107586579) (lf 1117027414004367540)) (node (lf 3691192343) (lf 4094107701) (lf 1558296054712582170) (lf 3440927)) (node (lf 8043618171440365453450) (lf 33539064504349) (lf 63229100089443) (lf 3408215)) (node (lf 100617059377319) (lf 5167996939) (lf 132507057873069) (lf 3375481)))) (node (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 14832738507) (lf 132507057856721)) (node (node (lf 783713206178758790) (lf 126456320278586) (lf 783713206178758790) (lf 783713206178758790)) (lf 62125695688745) (lf 14832836821) (lf 1121530463204868280)) (node (lf 48932092911641) (lf 101717107957927) (lf 68725987057749) (lf 3457325)) (node (lf 18144022421519) (lf 4228341791) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380184383498) (lf 6510223437) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 1080961228892078224) (lf 8120901717) (lf 139104060407996)) (node (lf 50031738724379) (lf 136901614297269) (lf 139103053766813) (lf 3506487)) (node (lf 87421510402190) (lf 843847) (lf 1117020816129196200) (lf 3342697))) (node (node (node (lf 11476787339) (lf 131951865233436) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 132506252353737) (lf 68727597867093)) (node (node (lf 99516339626131) (lf 136355146301546) (lf 99516339626131) (lf 99516339626131)) (lf 133602810945683) (lf 136904298930377) (lf 3285391)) (node (lf 120407060603019) (lf 11584834534455803985946) (lf 12987084341976316444752) (lf 3162443)) (node (lf 1417385) (lf 14564270279) (lf 62129722712141) (lf 3539313))) (node (node (node (lf 25840603750411) (lf 1425454) (lf 25840603750411) (lf 25840603750411)) (lf 34637770743847) (lf 133605361361107) (lf 2039991)) (node (lf 30238650327047) (lf 12685058227) (lf 121510733373595) (lf 3178785)) (node (lf 51129505521691) (lf 68723570860061) (lf 133606435250403) (lf 3539287)) (node (lf 127005875314855) (lf 7181262859) (lf 139104396091565) (lf 3539321)))) (node (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15906513101) (lf 132506990739664)) (node (node (lf 44532435656719) (lf 136351925076026) (lf 44532435656719) (lf 44532435656719)) (lf 11216124826914660876304) (lf 14832803989) (lf 68727329235005)) (node (lf 972861642219094152) (lf 12282388631) (lf 68725987057693) (lf 3457327)) (node (lf 34636696870927) (lf 630857) (lf 66527500754985) (lf 3260771))) (node (node (node (lf 900812294652559497) (lf 131951596797976) (lf 900812294652559497) (lf 900812294652559497)) (lf 102815948431499) (lf 7583965257) (lf 134706483585203)) (node (node (lf 5570453523) (lf 126458870415456) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 6510288921) (lf 25636634686)) (node (lf 50029859659787) (lf 136901614182553) (lf 123709890863261) (lf 3359035)) (node (lf 18144022437905) (lf 127007083520135) (lf 59930564976683) (lf 3457387))) (node (node (node (lf 13624500363) (lf 100066161770526) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 1008921229187940496) (lf 139104933028083)) (node (node (lf 954862087250813074) (lf 138554572243056) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 1117015867454554312) (lf 3449251)) (node (lf 102815008776331) (lf 103916399583387) (lf 123709890961617) (lf 3408207)) (node (lf 1368103) (lf 14027399305) (lf 68727060930637) (lf 3473779))) (node (node (node (lf 2080497671) (lf 136351119769646) (lf 2080497671) (lf 2080497671)) (lf 11142112670088899641358) (lf 133055135768722) (lf 136355684073654)) (node (lf 87421443301523) (lf 12416622741) (lf 120960977617050) (lf 3178789)) (node (lf 121506572230805) (lf 103916399665309) (lf 1892455) (lf 3440987)) (node (lf 127005875298439) (lf 129207314768011) (lf 1135037413930401964) (lf 3391869))))) (node (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 5436448843) (lf 70926084186193)) (node (node (lf 87420906365063) (lf 128655075131446) (lf 87420906365063) (lf 87420906365063)) (lf 96218744414351) (lf 7852433491) (lf 13872528070710125199416)) (node (lf 100615985488019) (lf 34638441930803) (lf 53332555817045) (lf 3326245)) (node (lf 990878240020267148) (lf 139100905971869) (lf 1612345848116297766) (lf 3293533))) (node (node (node (lf 7305658333200028598407) (lf 136349106503696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 5436399631) (lf 1990771)) (node (node (lf 792713258540826760) (lf 1917034) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849681) (lf 5570617367) (lf 14020102025498287898684)) (node (lf 1269787) (lf 66524279136297) (lf 123709890977997) (lf 3277107)) (node (lf 10551816850933027094542) (lf 1745097) (lf 13282196226605859799080) (lf 3424615))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 129205167022219) (lf 62128917192781) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 63225878437907) (lf 66526963769417) (lf 8658034785)) (node (lf 87421711769747) (lf 1531963) (lf 9298154428528259072156) (lf 3547567)) (node (lf 53328528777233) (lf 5436416071) (lf 130307900137643) (lf 3309933))) (node (node (node (lf 918828892453707914) (lf 126454441230366) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 63228026200147) (lf 136905641074869)) (node (lf 30238650343447) (lf 3825639475) (lf 51133398212635) (lf 3244315)) (node (lf 8043492070650799079562) (lf 103366643761306) (lf 15101264080) (lf 3162451)) (node (lf 56628003266567) (lf 1663051) (lf 13429788193594314162220) (lf 3277173)))) (node (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 7315529805) (lf 13577312604388730732592)) (node (node (lf 96217938911367) (lf 1523770) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 14832804051) (lf 16712114393)) (node (lf 819742003734659206) (lf 11437260579666835947542) (lf 68725718605909) (lf 3244331)) (node (lf 1302559) (lf 1135011022027194524) (lf 15638257831) (lf 3408225))) (node (node (node (lf 110511187370119) (lf 95667712540696) (lf 110511187370119) (lf 110511187370119)) (lf 58827831861259) (lf 183623811121166) (lf 1666395641519816786)) (node (node (lf 936845489248239752) (lf 2064508) (lf 936845489248239752) (lf 936845489248239752)) (lf 1080961229026328744) (lf 188021991850006) (lf 139104597410012)) (node (lf 50029859676187) (lf 11511025036863824265240) (lf 121510733455517) (lf 3408183)) (node (lf 10671571094) (lf 598087) (lf 136905372803273) (lf 3211625))) (node (node (node (lf 11476770955) (lf 123155772080156) (lf 11476770955) (lf 11476770955)) (lf 1053944578930204810) (lf 132506252353741) (lf 66528306159669)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 136904298930389) (lf 3195139)) (node (lf 102814874558611) (lf 32439015923739) (lf 53332555735073) (lf 3260741)) (node (lf 368681) (lf 7047094345) (lf 129207784521898) (lf 3441009))) (node (node (node (lf 25840603766799) (lf 136350046027806) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 7718199315) (lf 1135043461982617780)) (node (lf 30238650327059) (lf 7852204085) (lf 1558295504352788506) (lf 3473695)) (node (lf 8043618172539877081226) (lf 68723570860085) (lf 194620672491619) (lf 3424599)) (node (lf 96218610196615) (lf 58829979623499) (lf 139104127639757) (lf 3408249)))) (node (node (node (node (lf 9597689991) (lf 102264245534736) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 15906480331) (lf 132507057856689)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 16443449557) (lf 2072701)) (node (lf 119307280507029) (lf 12416639155) (lf 53332555767837) (lf 3359023)) (node (lf 34636831121431) (lf 4228309039) (lf 1908841) (lf 3539297))) (node (node (node (lf 756688309946753158) (lf 119856968712216) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816082665643) (lf 7583965261) (lf 16443662547)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 5973385241) (lf 1139544861982818492)) (node (lf 32437673615379) (lf 101717107875993) (lf 139103322218709) (lf 3522871)) (node (lf 18144022470681) (lf 581639) (lf 1117024664621220008) (lf 3359083))) (node (node (node (lf 13624270987) (lf 133051376877596) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 123709085524113) (lf 68727597867061)) (node (node (lf 117110136283283) (lf 138554169589866) (lf 117110136283283) (lf 117110136283283)) (lf 102816619585683) (lf 123709622395033) (lf 3293443)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 12987084341976316444704) (lf 3244363)) (node (lf 1482921) (lf 15638012103) (lf 62129722712109) (lf 3359091))) (node (node (node (lf 2080497675) (lf 119858445107246) (lf 2080497675) (lf 2080497675)) (lf 34637770711055) (lf 120410819158163) (lf 1990887)) (node (lf 2080563207) (lf 12148170901) (lf 120410684874907) (lf 3211553)) (node (lf 51131384569883) (lf 68723570810909) (lf 15705358563) (lf 3178841)) (node (lf 100617059360903) (lf 58829979607051) (lf 132507057627309) (lf 3187075)))) (node (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 14027432077) (lf 132506990739632)) (node (node (lf 44533509398543) (lf 138550948364346) (lf 44533509398543) (lf 44533509398543)) (lf 97318524526737) (lf 9003002018649834406036) (lf 68726792364093)) (node (lf 972878684850667668) (lf 12282290327) (lf 68725718491165) (lf 3506479)) (node (lf 34636696838159) (lf 696393) (lf 66528037642313) (lf 3309923))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 129205167038635) (lf 5436416017) (lf 16309313747)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (lf 63225475784723) (lf 8120901705) (lf 8658067577)) (node (lf 50031738740763) (lf 1116994424628740264) (lf 139103322218653) (lf 3391803)) (node (lf 53328528793625) (lf 15436677319) (lf 1630362445917470794) (lf 3506539))) (node (node (node (lf 86321394720907) (lf 102265185058846) (lf 86321394720907) (lf 86321394720907)) (lf 90673421238059478307651596) (lf 1080978823225868432) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 136355683172466) (lf 954862087519248530) (lf 954862087519248530)) (lf 837769598330101906) (lf 1117012018828214424) (lf 3482023)) (node (lf 120407194820747) (lf 102816351084699) (lf 123709823844560) (lf 3440975)) (node (lf 30239724216359) (lf 15638143177) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 3154239495) (lf 1490998) (lf 3154239495) (lf 3154239495)) (lf 11142112669538808283150) (lf 1089990970819895442) (lf 2039929)) (node (lf 100615582834835) (lf 16443187381) (lf 120960977551514) (lf 3195173)) (node (lf 121506572230797) (lf 139100906021045) (lf 57731273482311) (lf 3473755)) (node (lf 1035923583082487942) (lf 119860459298954) (lf 1135039063399170220) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239640c829710e9 0xeaa473c4410855 0x200c3d148e987b2 0x1ba640186e88f47) (w 0x20f2475c4c91075 0x23b646d88c10992 0x23ae46788eb1179 0x1f3a477c7f30fe1)) (q (w 0x1c5a478c7f10fe6 0x1fcc3c847179006 0x156c3f8c7f111e7 0x1a1247bc68911eb) (w 0x1ba43c648f98b32 0x1b9440086bc91f7 0x23fe40187ec91fb 0x2002480c8030f19))) (q (q (w 0x1af43c689039006 0x1cf2483c55b120b 0x1b7c3d4473d9006 0x1fb2484c58b0f53) (w 0x242e35e89039206 0x23a2396c8ff0e59 0x200c3e648ff8826 0x184c487c801121b)) (q (w 0x1b8c37949118d7a 0x1d343f587c48de7 0xa3a489c3a30bca 0x79413c49158486) (w 0x246640586bc922f 0x203248dc6f10dc2 0x156a48ec6bd0dc6 0x21d248fc44d0392)))) (q (q (q (w 0xe6443049218726 0x692492c87f1247 0x8ac13d4927827e 0x24ae16e80089253) (w 0x1a8a392c7f70e49 0x24b635f865706de 0x24be14a85a10c19 0x24c614580570b99)) (q (w 0x22844518529115d 0x24d62f4861c9267 0x158c2b2848d11fd 0x1d3249bc4ff09fa) (w 0x14841d187850fd6 0x24ee2f485c89273 0x223a49ec4d70acd 0x1e3a49fc8af070a))) (q (q (w 0xd924a0c7fd0ffe 0xcdc08d4943870a 0x251e3ca8792928b 0x159a4a4c7d10ec1) (w 0x1e543b1494b88aa 0x1cc238fc71f0ec7 0x55400447318dba 0x200c3bc494d82a2)) (q (w 0x1cfa4a8c78d129f 0xe1446349538ffe 0x54c00449559126 0x253c3fd4957829e) (w 0x25660a48008929f 0x1b6c3a9495b828e 0x1af24aec7070746 0x247439b4807900e))))) (q (q (q (q (w 0x14ec29b83aa923b 0x1b7e36f871c92bf 0x5a60b5800702d1 0x56c0b5c15f0011) (w 0x258e370873492c3 0x1bb44b2c7f30edd 0x1daa4b4c4ad12cf 0x25ae3f6876b9006)) (q (w 0x1f524b6c7310dd9 0x21823eac6130dc6 0x1f44404496f872a 0x9f438ec6bd0e3a) (w 0x25ce371872092e3 0x1d7a4bac77504fa 0x10bc256897792ca 0x25ee29883aa92f3))) (q (q (w 0x25f644184bb1115 0x1ff24bfc76b0f19 0x1b8437849818ffe 0x1ce43fc86fe8dc3) (w 0x25a40d046f183a6 0xb2c36a87268343 0x1d241d146d58e06 0x74c36d87069307)) (q (w 0x1c1e04681b08db7 0xe5c0ae898590ea 0x261e447887f0012 0x5644c4c0fd035d) (w 0x261e44789871317 0x223c4c6c98b0011 0x26460b081b4931f 0x224c9c2410011)))) (q (q (q (w 0xa224cac15d02b2 0x2340da49978486 0x21d24cdc15d1333 0x90c2e6499d872e) (w 0x26864a9872e933f 0x1d6a4d1c15b0011 0x269e3c689a59006 0x1db43bdc7ff0ef5)) (q (w 0x22b24d5c4eb1353 0x1e9c2c449ad8d7e 0x26c636288ac935f 0xeac4af844f0ac9) (w 0x252437749b39152 0x1b7636e89ae936b 0x26be45186c71159 0x26de2c487a90ee1))) (q (q (w 0x25a40d349b9895a 0x26f63f9875e9377 0x22aa4dfc46b1165 0x21d24e0c8a108d6) (w 0x16224e1c8610736 0x5f406f49c58b32 0x21a24e3c0c1093a 0x15b445f49c98ada)) (q (w 0x213c09788b09397 0x187c1ed85b4939b 0x1e5440549cf8c42 0x274648d81a69017) (w 0x274e1ec83df0c45 0x213c46385131161 0x1ede40187b693ab 0xd02478c8f10d15)))))) (q (q (q (q (q (w 0x140a1a0c34303ae 0x1fcc3ed434388c2 0x13c02a80a693af 0x1f5e40187d6814f) (w 0x188c30f841d0bf9 0xcfa10ec21d1007 0x10024ecc1d503b2 0x276e27e8503082a)) (q (w 0xab24eec0550361 0x79445949df842e 0x1fb434549e19102 0xbcc17d836493c7) (w 0x279e4c087ee93cb 0x1b2a4f4c2630499 0x437e89eb8fee 0x89411689ed83a6))) (q (q (w 0x2654043881a93df 0x192c43749f182c2 0x27d63ff87d893e7 0x1e924fbc22b04fd) (w 0xe24fcc7d90ffe 0x27cc438403987c2 0x1b34365800093e7 0x1b360a681b08d97)) (q (w 0x93a4fdc64b0c65 0x1ffc38c49fd84c2 0xa3c4fe828c8e33 0x27fe0b084fc93fb) (w 0x6d2371c6e30e81 0x7942c5474181c2 0x1cf639e87fa9403 0x280e02c805b0b9d)))) (q (q (q (w 0x187c31083db08b9 0x15402b85ce940b 0x28262f485ca940f 0x1aba3adc90d0eb5) (w 0x90c145490d8c92 0x19241b586b29417 0x23c64788612941b 0x1aba4d0c9a10619)) (q (w 0x19d44624a0f8bd2 0x23c0044a119106 0x19cc33885789427 0x285e33d8578942b) (w 0x14b44bd4a198cf2 0x286e06481ae92f7 0x1f6250ec4970cd9 0x174448647198e32))) (q (q (w 0x58c27e47d98c5e 0x1ef63e887bc921b 0x287e35a83030d5d 0x288613282690515) (w 0x288e13182670515 0xa2a510ca210d6a 0x841004a25841e 0x289e145828f041e)) (q (w 0x27f4514c059051d 0x1abc181866c9457 0xb0c1a94a2d8d6a 0x28c611585c2945f) (w 0x1cbc3dcc7ff0f71 0x28d6248847c9467 0x2251bc6190bf5 0x28ee0808a3981fa))))) (q (q (q (q (w 0x16fc3ed87f30f75 0xf8410f47db8c5e 0x28fe3718350947b 0xda2520c5ab0c39) (w 0x126c35a4a4382c2 0x291e09381ae948b 0x1d9e3a487f70ecd 0x1d52524c5970b09)) (q (w 0x268c45c47558fee 0x292e1f080ae9347 0x5aa526c5d30d4d 0x293e27c84ff019a) (w 0x1842528c3291159 0x1fcc3d34a538ba6 0x295629383aa8fe7 0x6c252bc3751095))) (q (q (w 0x12541d54a5980b2 0xad60ec82b494b7 0x1874310821b0b69 0x297e24b83aa94bb) (w 0xeaa530c2670715 0x8ac4474a6389aa 0x29562928a5494cb 0x1a22533c365111d)) (q (w 0x7541584a698982 0x15b445342b18566 0x1f642df42b3914a 0x29ae122828e8fb3) (w 0x1c82536c7bd0b85 0x1fec35347218faa 0x27ac3a446e58dca 0x27b23a4c3a30002)))) (q (q (q (w 0x19ba3eac2b90582 0xeaa337c6ab0606 0x20c0d849eb88aa 0x159c20d856294df) (w 0xe941d484df14e3 0x29d616c836894e7 0x158a4aec95d03a5 0x1aba53bc56507b2)) (q (w 0xc0c1c74a79892e 0x1b0c4574a7b8d56 0x29fe226855a94fb 0x1aca3e9c7950fa5) (w 0x1b540e94a818a52 0x2a0e07481a28dab 0x1a22542c4510ac9 0x192c481c6bd1206))) (q (q (w 0x2a264828556950f 0x13a4545c77b1009 0x1b0c2858a8d8d7a 0xfa41f98748951f) (w 0x13e402d84009523 0x18f43364a9389fa 0x10842fe463d85f2 0x2a5e0b08364952b)) (q (w 0x2a662e2834f0c69 0x1b9627486e50ef1 0x1de62cb86490d09 0x110421689a70aa9) (w 0x2a762e985be9537 0x156a54fc5a90c45 0x68a4bfc4ad12fe 0x1d22550c13f072a))))))) (q (q (q (q (q (q (w 0xeaa551c46d08c6 0x188a552c4d709a2 0x133c5314aa78b2e 0x27ae22789ea94c7) (w 0x2aa61f8812f09d9 0x2aae17c830306c5 0x68a47dc8fb0ab5 0x1a2a556c395025a)) (q (w 0x23d62cc84c911ea 0x2abe40781b91055 0x2bc05580170075 0x2896512828e8077) (w 0x2ac627589510aad 0x1e4a559c5ef0b91 0x11042ac47938fa6 0x247648e830e8fa7))) (q (q (w 0x1dca55ac0830355 0x202435e496392c6 0x1d863b087d11013 0x246c0d14ab78862) (w 0x25b64b6830e9573 0x1dbe3b788f30aad 0x2a22479c4410c15 0x25a40d14abb8a1a)) (q (w 0x156a4b4c39901f2 0x83c0ff4abd8876 0x2b062b98584957f 0x202e35e880b0ee5) (w 0x201435e4ac3895a 0x2b1e28e8a88958b 0x2a22564c2650491 0x1ffc4024acb8a16)))) (q (q (q (w 0x1a843fec6bd0ffa 0x1d4e3a983a2900b 0x2b3607c83991585 0x173a567c7fb0d45) (w 0x24042aa4ad18ad6 0x1e543b948019002 0xd5c371880c8ee7 0x1d1c39b43578d7a)) (q (w 0x3b4194891c8e6f 0x24061ba83528e8f 0x1562485c90b11f1 0xed42544ad392a2) (w 0x2b5e07c81a295ab 0x2b66210841d0abd 0x1612487c90f0d79 0x1d341d14adb8b32))) (q (q (w 0x1cfc3ff8ac48e9b 0x1aba3ffc3550e7f 0x149c27c4add8cba 0x3840d94adf87f6) (w 0x2b8e09f84ec95c3 0x244a3a8c7510745 0x81c2d3491384b6 0x1af2572c5850b16)) (q (w 0x269c2ac48019002 0x118c5484ae7885a 0x1d9c1d14ae988da 0x1e063ca87808ecf) (w 0xc3a3cac1650a05 0x1741ff4aeb81f2 0xd4a576c5cb0b92 0x26f43d3473f8e7e))))) (q (q (q (q (w 0x197c29b86ae8f4f 0x24164828558937b 0x2a2e35e8a8b09d5 0x2bbe2b284950acd) (w 0x10aa578c0c7035d 0xed44734af3876a 0x2bde03881a495eb 0x23e2337c49b0cdd)) (q (w 0x23453548f98d8a 0x247e364891e94d7 0x29fa497c6c5125d 0xe6456b4a7f8d92) (w 0x2a6e3648a9a95af 0x23d24c3c9871249 0x1b5c00048f58d8e 0x1b6636c80008daf))) (q (q (w 0x2367c6cf0001 0x1b4c00046d18da2 0x1b4e37e81d28003 0x74a37ec6ff03a5) (w 0x1c0c0e946ff8e02 0x74e38281d28e03 0xe8a12fc71504bd 0x1d3c1d147038e96)) (q (w 0x1af640686bc8747 0x1e6212fc7d104bd 0x1fdc38647058fee 0x1c563fc87e48e1b) (w 0x1bf2367c7f90d9d 0x1fe438146fd8ff2 0x1d2e3f5879a8e07 0x1bfa368c7eb0da1)))) (q (q (q (w 0x1fac3a646ff8fd6 0x1d3e3e5879c8e9b 0x23ccc7cb0f61 0x1f2c38040018f96) (w 0xe8e3e583a28e03 0x1e1a37dc78b0df5 0x1e2c36b47878f16 0x1d463c587508daf)) (q (w 0x1c4a385c7450e15 0x1d1439547138e8a 0x1b663a286d88e57 0x28da31ec4910c79) (w 0x1b0c5654745883a 0x12fc25a87508f17 0x12bc0cc84308f37 0x1dec4b2894909de))) (q (q (w 0x1e7656288071012 0x1d723d8c3f115e5 0x4d448047cb8ef6 0x1f9628285648fa3) (w 0x2b123f5c3f109dd 0xfc454647f78ef6 0x203621086208ff3 0x24062cd859d12b9)) (q (w 0xd9251bc0590499 0x3344f4c36913d2 0x243c3084a8d800e 0x1ca636b87289597) (w 0x2b5a579c9770861 0x26d40d24af9825e 0x13ba57ec43115f7 0x9a42fe4aff9352)))))) (q (q (q (q (q (w 0x17ea580c61d0c46 0x2c163598b0384da 0x69c07b80f10db1 0x1a9c4a784ec960f) (w 0x2c261ba8513026a 0x2c2e1db83af0e91 0x372554c5131551 0x61c0c580bf0602)) (q (w 0x1b643d040dd835e 0x2c3e3b0842c961b 0x932588c53d1509 0x1f2c2774b1380aa) (w 0x1da636c8768962b 0x10b258bc3af1545 0x140b64afb95f6 0x1c42228afa9633))) (q (q (w 0x2c261f88b0895f7 0x13f2565c5d31595 0x2c760938b1b88c2 0x18bc58fc9d70ebd) (w 0x1b41dc842e9643 0x2c8e2388a9080db 0x1e92592c7cb09d1 0x253c27547a59302)) (q (w 0x1f7c3c084ea929f 0x2ca63c087aa964f 0xfc41da858509d2 0x4d44a786a49657) (w 0x16ec3504b2d86ea 0x2cbe4c084e90c5e 0x1a943e8862b09d5 0x42408380089663)))) (q (q (q (w 0x2cd62e885c89667 0x17fa59bc4910d65 0x2cee2e78b3984ca 0x2259ec0ed0955) (w 0xebc5484b3f803a 0x1eca5a1c3b71683 0x1b643da4b458ea2 0x2d264fa862e968f)) (q (w 0x1f1a5a5c9770951 0x9742f18b4d8ea2 0x2c36586856e969f 0x12a42df87bd0ee1) (w 0x11ac1f883b50ada 0x2d4e22f855e96a3 0x13fa5aac0870365 0x1c40d04b5782c2))) (q (q (w 0x4240d941a1876a 0x2cb62898b2c96b3 0x2d6e2ef85dd12b9 0x198c582cb050d5d) (w 0x2d7e09384fe96bb 0x198c3574b6187ce 0x11841f384f896c7 0x2d9e267856296cb)) (q (w 0x2cc628981351661 0x2da6097851309d5 0x1df25b5c3030d69 0x165c30e4b6d93ae) (w 0x2dc620a85c896df 0x20025b9c07d0e91 0x8342d14b758882 0x15042a183aa96ef))))) (q (q (q (q (w 0x6b25bdc6b516f3 0x1f225bec12700d2 0x125453c4b7f8db6 0x2e0615481da94f3) (w 0x29e45164b838556 0x184c1048686970b 0x174c3504b878b42 0xf5c1e9861c9713)) (q (w 0x18841ed861e87af 0x12b400684309717 0x15d42e44b8d876e 0x1a2c1778658971f) (w 0x17cc5494b918d0a 0x10242154b938bd2 0x3436c4b95881a 0x2e5e217842b008a))) (q (q (w 0x12a425680b708e5 0x2e6e20b84009733 0x1a225cec14d09f9 0x148a5bbc68516ee) (w 0x17223c2c74d0f0a 0xfe25cfc5eb07f6 0x2e86217842b008a 0x182c30984111225)) (q (w 0x10242df49138b32 0x25042ab4ba38822 0x192c5c44ba58d4a 0x1a0e34186329713) (w 0x9325d3c031043d 0x16125d4c3690706 0x55c1b24b6f96de 0x2eb6219861c9757)))) (q (q (q (w 0x15d45c7841515d9 0xd9c17a82e0975f 0x24d25d9c3691763 0xc3a5dac3d907be) (w 0x18725dbc737056e 0x54c1b34bb987be 0x11f25dec2471777 0x2b7c5dfc4ff019a)) (q (w 0x2f061d4852707f6 0x15925e1caa50ac5 0xf7c2b34bc593d6 0x2f262e88624978f) (w 0x2a325e5c0f71521 0x2f3623e8a8d819e 0x173c2e4823f0bfd 0x2f462ee860a979f))) (q (q (w 0x165c5e44bd3886e 0xe942d58b009793 0x2f5e1f384fe97ab 0x13fa5ecc5f31459) (w 0x1c0668bdb8802 0x15e25eeca9308fa 0x17a449a8aed0b56 0x49405f80de97bf)) (q (w 0xe0c0ed4be18246 0x14cc29783aa97c7 0x173c2108b3897cb 0x1c3c1194b398b92) (w 0x1d544c142338dfe 0x2d142d2470f9742 0x2f9e2f986ae8eab 0x13fc23083e70fb1)))))))) (q (q (q (q (q (q (q (w 0x118427c47d989fa 0x11bc07884ae97d3 0x2fb62d783aa97d7 0x2fbe28a84b30aa9) (w 0x134e26d84d30755 0x23a624a841b11d1 0x13e25f8c5eb0c39 0xfec5594bbf977e)) (q (w 0x17c41c186b49567 0x19941bf86b297e7 0xd9c06582e097eb 0x1b643ac4bf786c6) (w 0x10bc5d0807700fa 0x18ba5d0c3b517d6 0x15925fcc80713ae 0x48a47fcbbf11fe))) (q (q (w 0x27ac49a4bfb8062 0x2c8e2338b2297fb 0x2b525ffc4330c45 0x27ac5f84c0188d6) (w 0x300e4058c0097e3 0x1aca602c2a90c49 0x105c27c4c0784da 0x106c1d54c098842)) (q (w 0x2d7e2828b5e9817 0x2b72606c5f50d61 0x11d44bd83ab0be6 0x2cc61ba8b30981f) (w 0x18bc31a82eb0cb5 0x2cf625e8b3c9823 0xeaa5aecb5d0755 0x13fa5b1c97b16c6)))) (q (q (q (w 0x17bc5164c1397ca 0x18f435b4c158756 0x305e32586a48c7b 0x15123f8c7f10aad) (w 0x7842c34c19874e 0x3e40d34c1b8b3a 0x2ed453c83aa983b 0xea426e4c1f8bd2)) (q (w 0x3e45504c21874a 0x308e1ef84dc9543 0x13f2612c2dd06d1 0x1c9c1644c2786b6) (w 0x1fa63a887e88e4f 0x30a630587930ab5 0x342615c4bb0ab5 0x1dcc3ef4c2d828e))) (q (q (w 0x2f661d48bd8985f 0x1acc357841d1605 0x30c61d485fa9607 0x113453f87930c25) (w 0x30ce23584aa8f27 0x12a261ac1470359 0x16643094c3788d6 0x30ee49583649873)) (q (w 0x12ba61ec107035d 0x305261fc4e91352 0x1cac3a94c1592be 0xbae175872b8592) (w 0x159c2b284d512bd 0x310e34786ae9883 0x1ec2622c95f0ac5 0x1ac2623c3f1164a))))) (q (q (q (q (w 0x2d243b64c498cc2 0xeac2468a929693 0x313629485649897 0x1872627c5290ac5) (w 0x31462f986af0d26 0x2e92629c2690d61 0x40c0d94c558a3a 0x11a418382c898af)) (q (w 0x1c942b7862f0c62 0x2d6c36d86d30f42 0xc1e11085c08593 0x1c9632b865516b5) (w 0xdd42d0859f0591 0x1a1447c837906ee 0x1a945c486a10d12 0x1e343eb86bb0c96))) (q (q (w 0x1e44477878f1302 0xdde09a84ea8593 0x221bcc24106cd 0x9c4049459f828e) (w 0x168612183688127 0x1a9a3ebc0590011 0xfc42764b5b86ea 0x316e221855898b3)) (q (w 0x2a2262ec24706d1 0x4ec36c4c5f8992 0x4f436b4c61826e 0x14e41d54c638272) (w 0x103c2f34c658a7a 0x31a60b0850298cf 0x31ae1b382f506d1 0x18ba636c5370d69)))) (q (q (q (w 0x55c1b34c6f8c96 0x2ac62868ab098e3 0xa32639c58f0511 0xa9c1454c758112) (w 0x31e6121836698ef 0x11ea63dc2a10515 0xbd4359447b891a 0x30dc23589aa98fb)) (q (w 0x13fc06684f89357 0x3206127828898ff 0x298a4ddc0e91375 0xa325f8c4cf17e2) (w 0x52c0d84c83854e 0x321e1f885c4990b 0x32262bb86470cf9 0x13a2645c76b13c5))) (q (q (w 0x2546286855712a2 0x2bce1da8af31801 0x2bfe2358aff1801 0x26a627789a90951) (w 0x173c2e5841707fd 0x1fa63f48b90991b 0x802647c2a713a5 0x9a435a45938b26)) (q (w 0x8541004c9184ce 0x2e3c2ba8b3a9927 0x2e3e34086a09677 0xa2264ac3eb0b85) (w 0x32c1b14c9783e2 0x99c3104c9986ce 0x62413580649937 0x28542e54065830e)))))) (q (q (q (q (q (w 0x32760ee828e84d7 0x13f25b7c7a916dd 0x27e43174c9f92f6 0x328e17c82e09943) (w 0x31c652c01b0011 0x75415089ce994f 0x32ae4b9827a9953 0x1172390c72104f9)) (q (w 0xbd41c74cad8826 0x22658c267195f 0x123c6054cb3818e 0x1a8a605c50309fe) (w 0x9045d94cb58bb6 0x26864d08352996f 0x2b262e78ac90b91 0x18ca65cc7bd0b89))) (q (q (w 0x17442e64cbb8586 0x165c2c34cbd87ce 0x33064fa8632997f 0xc32661c97304f1) (w 0x9b42ff4cc58586 0x33263258686998f 0x332e0ad80c90369 0x33360a6853509fd)) (q (w 0x13fa5d4cba906c9 0x333e3ca847d091e 0x11f24f3c9e70d45 0x2cdc64f4cd1891e) (w 0x2a9a59bc3a70a5a 0xdbc1a84aa78866 0x1ad2669c3910572 0x192c45d45f98bf2)))) (q (q (q (w 0x335e2e986a299ab 0x187266cc56d0c61 0x105c2e74cdb8b5e 0x2044094cdd8b96) (w 0xed42174cdf80e6 0x338e222861299c3 0x21fa38ec71d04fd 0x1104614499d933a)) (q (w 0x2044e84c298d92 0x25c60f2897099cb 0x2072673c78b1141 0x2b1c42a4ce9888a) (w 0x3e42554ceb91ba 0x21840e0881899db 0x149c27f41c19146 0x27c40d94cef87f6))) (q (q (w 0x247c0df8863035e 0x52c0d7491f906e 0x216c0df887113e3 0x247c285850d1086) (w 0x1b2422085550ab6 0x33c628e8556923f 0x702679c5ed0b95 0x11042164cf5815e)) (q (w 0x232c1da843099ef 0x23ce36488f299f3 0x33742e58cc706cd 0x28fe51f86bc998f) (w 0x23f267dc08110c1 0x1e8c217858904ee 0x13b213bc3b5134a 0x2b4e35d850d15a6))))) (q (q (q (q (w 0x33f611886d70e21 0x40467fc08f0365 0x340e0ad89889a03 0x2cfa682c0530121) (w 0x2cfe145828900a6 0x2cfa683c15d06cd 0x219a684c3671932 0x123c23f4d0b876a)) (q (w 0x126c336447f89e6 0x343635a84f38d62 0x15ca687c31706c5 0xc641444d118e0a) (w 0x1aec4f386869a27 0x3456222881293cf 0x343c68bc23703b5 0x270c4928333066e))) (q (q (w 0x279a68cc96f111e 0x344a4f3c5d30b32 0x345c0ed8d1904ce 0x24941998337111e) (w 0x22a2689c96f1386 0x22ac32589e7139e 0x22b41b588a50cf2 0xcdc0ed826d04ce)) (q (w 0x263a4f3c2fb0646 0xa241468241011e 0xe4410b8211071a 0x267443f833f13b2) (w 0xbec34b8d1313ce 0x27660478a22871b 0x99c4ec82010511 0xcf44ce81db04c6)))) (q (q (q (w 0x344c17d838d0672 0x23c64c8008871b 0x267468b828f011a 0x276643f8391111e) (w 0xa34120808f1319 0x223c4ce8d130512 0x279e10b887f0722 0x346607e81590369)) (q (w 0x344c68dc1010365 0xfc42218ad29a3b 0x90468e800895a7 0x21fc1c8888f051e) (w 0x2345094d1d933a 0x344c4ce8d1d1a3f 0x34740ac83649a3b 0x223c4f389d905e6))) (q (q (w 0xe34689887f0722 0x276613289ce871b 0x344c4f3c103035d 0x192c5964d1d871a) (w 0x228433c88ab08d6 0x51c0ad888f1096 0x344c35d8d1d02b2 0x34761c68339115a)) (q (w 0xe4c43a8d1f1455 0x2c9c3174d21911e 0x2284425846b0a26 0x49c69081610296) (w 0x22ac325856d035e 0x2c9e08185b90cf2 0x2c9a690cd1f0369 0xe3419c88ad1a3a))))))) (q (q (q (q (q (q (w 0x8021c6c8a51a26 0x844689899d1a02 0x1fc43444b27871a 0xe3418c8b268fe3) (w 0xbcc17d8a66871b 0x299e43f833f0722 0x223c1b4826306c9 0x7e40ed88750726)) (q (w 0x8445338333062a 0xbcc18a833e964f 0xe444c343158422 0x34764ce887f03f6) (w 0x21d44ca8393111d 0x223a0fec1f903fa 0x21fc0fd8391132a 0x140a0fec1fd133a))) (q (q (w 0x34741c64d23819e 0x110c1f88ae69a3b 0xce45934ae78d76 0xe3468981fd1a3a) (w 0x3476490888e964f 0xe44692c67b10fd 0x34a633d838c9a4f 0x261e4ce808f130d)) (q (w 0xe346938d131a52 0xe44120888e871b 0x267443f8009051e 0x6cc081810101fa) (w 0xe366898b27071a 0xc5c2e5826d06c5 0x223c0ed823f1432 0x26741c98333066e)))) (q (q (q (w 0xc5e1c688a710ea 0x144c593cd031141 0x34ae1da88a49a53 0x6bc6894d2d8cee) (w 0x288c1b3888e9a5f 0x21fc0ed83910476 0x34c619c833b067a 0x76c1c8833310fd)) (q (w 0x8ec10b8d33911e 0x34d6147828d0486 0x212c4508d2909d9 0x1eac0a3815b0f02) (w 0xf9c02d85870012 0x172c2e685990ad6 0x76c15082691152 0xe34453833303ee))) (q (q (w 0x229410881dd024e 0xa046898d2f03fa 0xd8c44741fd862e 0x21fc19f839105f6) (w 0x84418b828103fa 0x34ca0fec315115a 0x9aa3d5c2430476 0x7f419d81db04d2)) (q (w 0x34d410887ab0516 0x7f618b838d114e 0x2cb2694ca191919 0x1eac6944b2d88d6) (w 0x263c1c8887f066e 0x23c0468d1f02b6 0x344c18b8d2f03fa 0x299a0fec38d114e))))) (q (q (q (q (w 0x8444ca83179a62 0x347c1c88d35111e 0x40407e899d10fe 0xe3445381fd0206) (w 0x84418b41fd9a26 0x197417043179a6a 0xe0c13483630d62 0xd8a1c6c33b03b6)) (q (w 0xc5419f898f85f6 0x223c18b8159071a 0x22bc689887f0722 0x8443d5828b03fa) (w 0xc5669a83191a6a 0x17c418bca190b95 0xccc19b81db0f56 0xa221c6c1fd115e))) (q (q (w 0x76c3d5c2170422 0x326417d83831a5f 0x21fc1c8888f0486 0x344c18a8d1f071a) (w 0x2fca18ac1fd115e 0xb641c185f109e6 0x76c11f838306c6 0xccc19c8337111e)) (q (w 0xc5443a899d0726 0x19b218ac1fd115e 0x1ad4358849b0cf2 0x7f445783830672) (w 0xe36199833703b6 0xe0c1c682651a1d 0xcdc0ed81fd115e 0x1e8c2c3438d8666)))) (q (q (q (w 0x347c5158d2089e7 0x10c40938b1497e7 0x2c9c1f8846b187a 0x19ec45588a5076a) (w 0x1c4fe80690cf2 0x40c18a88a717e6 0x223c1c988751a26 0x345a18ac319071a)) (q (w 0xe36147828d042e 0x345c58ac38317ed 0x2c9e1c6821103b6 0x261e43f8391130d) (w 0xcec5338d011329 0x223c4ce8d1303ae 0x2fce18a887f0722 0x344c5f98987164d))) (q (q (w 0x223c4ce81fd115e 0x2c9e18a887f0722 0xe0c32e8c530515 0x8440ed833f1a2e) (w 0x346c4ca4bf3871a 0x2fcc0eb833b14ce 0x26746898b27130e 0xc5443f8391111e)) (q (w 0x19b20fec1fd115e 0x301c3574315948a 0xa3c11d89fc930f 0x299e5a5842e948b) (w 0x6d2593c5f51951 0x288c1b34b4b811e 0xbcc4c74a23846e 0xc5618a866a85e7)))))) (q (q (q (q (q (w 0x19ae285850d10b5 0x224242dc1f7051d 0x225c40b884915a6 0x49c0ae815f131f) (w 0x5640ad898e95a7 0x263e5698009024e 0x156a569c9951125 0x1aec5584bf38882)) (q (w 0x2164264882a9563 0x22e42648836980f 0x343e1c8887e98a7 0x17a430f4d13911e) (w 0x1b6c3d085709a37 0x34c61f8842a9a43 0x2b9a699ca2b0361 0x110c2ad4d358a16))) (q (q (w 0x228469a88ae9a6f 0x34e60b083669a6b 0x19ac426851d1175 0x20a432588248cd7) (w 0x6c402a8366904b 0xb841b44d3b82ba 0x6c465383649a7b 0x34fe32e86b0994f)) (q (w 0x30ca6a0c3b512fd 0x15b4442476f8ede 0x329e69d8ca69a87 0x20d26a2c0731029) (w 0x17ea6a3c99d1a02 0xdfc1b14d498842 0x351e6a389249a97 0x6c26a6c0310159)))) (q (q (q (w 0x5740d84d4f932a 0x354e68c80091aa3 0x354c4c58d1f1339 0x2b9e0e38ae69aa7) (w 0x20d26aaccb3035d 0x351e6a389251aa6 0x6c26a9c1590361 0x52c6abc99d1a3e)) (q (w 0x356e1218c8c9ab3 0x19cc21987b11149 0x12c426088ad0ace 0x34b44554d5d9a8e) (w 0x35862568c331abf 0x358425e8d5d1145 0x1dfc3be894912ca 0xfc40938d4709da))) (q (q (w 0x1ad43a285649abb 0x144c28688af1146 0x8dc1ae8d5d0a0a 0x6cc010828d051e) (w 0x22846a380ed0b72 0x1d164ce887f02c2 0x229c48a80210365 0x347c42580090e8a)) (q (w 0x355c0ae8d59133a 0x322633b8c888e8b 0x1d126abc50b1141 0x107c2b24d539aa6) (w 0x355c0c380651146 0x87a6abc0070a0a 0x13541ef83e10682 0x14e429e83ab0ace))))) (q (q (q (q (w 0x311a6acc1110aca 0x229445088ab08d6 0xd0433886731abb 0xeac1ee83db043e) (w 0x10cc08885390a7a 0x61c20f80649ac3 0x34d26accd591ac2 0x355c6ac88a30392)) (q (w 0x6bc06480bf13b6 0xa0c14381db114e 0xda41c0837d0486 0x5640038d4706ca) (w 0x22c40c80690e8a 0x34d634b899d1aa6 0x56469a8943115d 0x1a3c26f4d358e8a))) (q (q (w 0x1744347c6af14f2 0x10b43ae87b90b86 0x15942b18a770866 0x212c28683f11146) (w 0x286c4ed4d578a0a 0x29dc3474d59800e 0x16546ae468f8ac6 0x257c32383d307b6)) (q (w 0x17442b5868f14f6 0x1d743dc85c30b8a 0x22841f88433085a 0x257c1ef8a3c8d1f) (w 0x31042b285670682 0x228c0d780c90d1e 0x35644508d5715ce 0xa0c14381db114e)))) (q (q (q (w 0xe0c1bf82210486 0x351c088836506d2 0x2064034874502b2 0x212c4ce8d530116) (w 0xe9c2a343419a6a 0x191c4554547874a 0x1a942b586290d1f 0x1ee44c084e90b8a)) (q (w 0x159251ec6bb0ef6 0x11144548621152a 0x28f43ae842d0866 0xfc42898ae71146) (w 0x6bc45083030192 0xa0c4538d59071e 0xdac1108243046e 0x1d140ac836506d2))) (q (q (w 0x354c045881900d2 0x22bc69a884b133a 0x111445443418682 0x5645788340947b) (w 0x19ac4ea43418e8a 0x151e2a38a768e8b 0x1aca4eac5d310d1 0xbfc53dc6b11a92)) (q (w 0xa24121880295cf 0x351e0f78c749a6b 0xeaa1a0c3411249 0xa326a4c45108ae) (w 0x76a6a9c01b0042 0x35761528d578542 0x106c4af897b0a89 0x33ca24dc49b16f2))))))))) (q (q (q (q (q (q (q (q (w 0x55427f45458476 0x1541274d6187fa 0x8440ea87ab051a 0x16643064d63842e) (w 0x12a44bb842a9acb 0x31c61c28c709acf 0x2f561d389eb17a9 0x2dae2f48b6b141d)) (q (w 0x126e358849b0d69 0x2c3a6b4c5a90c3d 0xdfc3584b0f87e2 0x13544a54d6b8cca) (w 0x27ac2af4d6d92be 0x35c62f486b09adf 0x31626b9c6650d5d 0x218a6bacac50ef6))) (q (q (w 0x11641d54d7787e2 0x35ee0ab84fc9af3 0x1aca650cca10b09 0xf7c2db4d7d870e) (w 0x360611585c09aff 0x9f26c1c50b10c5 0x141435a4d858e3e 0x29f653e88a29b0f)) (q (w 0x36265bc83890d71 0x24262b689091011 0x21f26c5c1fd023d 0x21cc41786750982) (w 0x10bc3e584ea905f 0x233c46f846b076a 0x10cc09389a30a0a 0x19e4034808f011a)))) (q (q (q (w 0x159c0d785630cf6 0x2314445886f0366 0x21ce25884bd0982 0x10bc23587cb06ed) (w 0x10cc28288371056 0x158c0ad8147076a 0x20fc41c80090ace 0x14c034808f1076)) (q (w 0x6cc33d86790976 0x20b44188841035e 0x20bc1ca84b110e6 0x34ca439c3930722) (w 0x20c243eca6b011a 0x224d1c88b0982 0x41c084831f10fa 0x1304437887390e6))) (q (q (w 0xe541c9882f1346 0x20b243ec391068e 0xd1c4d1887d10e6 0xe4c1c8882f072a) (w 0x20be23583768727 0xe4c439c67510fd 0xf6c2db43918722 0x12ec26088388727)) (q (w 0x210425e88c48b6f 0xed42c445b78b6e 0x16144fc863490fb 0xe9c1d4845e93f3) (w 0x28f26c7c55f1b1b 0xfc446b4a3d8c42 0x1e963d285869b23 0x1ae26c9c0550511))))) (q (q (q (q (w 0x17ee1d485370bf6 0x1ae633a84bb1159 0x362c0d780c11a3d 0x347468981030366) (w 0x25bc1c883470962 0x24c612289308723 0x252a689cd930519 0x337a6c9c3a5154a)) (q (w 0x30bc31a4d9588b6 0xa326cbc46b1866 0x200a6ccc21b042a 0xa1c1b44d9b8b62) (w 0x367608382d7036a 0x19a3aac3af0ea9 0x8842e6405180a2 0x368629589369b3f))) (q (q (w 0x69a6d1c0d90249 0x19a41d54da58102 0x134c19d8da28cd3 0x36a608080089b4f) (w 0x164a23fc0cd08fd 0x1b045294025804a 0x294e35f8c168b27 0x2d52526c6c11499)) (q (w 0x1b243e94c178202 0x33d60c78cf48fa7 0x366a6acc15b1ab1 0xed43aa4d9b83aa) (w 0x242e362890a8eab 0x2dd2543c6bf150d 0x1b145c34b758d92 0x2fbe3618bee970f)))) (q (q (q (w 0x249a5e9c6c117a5 0xe6460e4927872a 0x2e263628b88983b 0x2f7a65bc007196d) (w 0x1b144894bdf874a 0x110c039842e9227 0x11ac5584dab876a 0x1d0603487409563)) (q (w 0x161a6d6c50509f9 0xc58c4daf8ada 0x36c622188289633 0x93a6d9c4431021) (w 0x19d42da4db584ca 0xa246898db49b6f 0x17f61d285fc9b6b 0x16d26dcc31f0369))) (q (q (w 0x2aa6ddc56713a6 0xa2c132824f009e 0x7e46db404f8116 0x343c1a38d1d03da) (w 0x206422188a3178e 0x188c3108db5009e 0xd1c68e896f0866 0x2f1e2218818809f)) (q (w 0x22c2da83e30159 0x7e40f684431032 0x22c5e34db58866 0x24e26dacdb5051a) (w 0x1a8c350846506ea 0x1dac4c084a91802 0xed434287ed0fde 0x10fc45288ab0c96)))))) (q (q (q (q (q (w 0x206433d86790872 0xe4435d828d0116 0x22bc4b785d11a1e 0x347421986210bd2) (w 0x36ea027c04f068e 0x228c02781f903da 0x25bc2198d0f1b6a 0x22b42cb83471a3a)) (q (w 0x13e6878bff0cea 0xffa21cc7a10ae5 0x35461647ef8826 0x56c59688a081ab) (w 0x192c06a884b187a 0x273c0ed85e9115e 0x41c35d81ed0636 0x28642a2867b12de))) (q (q (w 0x19e445583471a3a 0x3566878675115a 0x2284596c15b1879 0x10bc3af89651802) (w 0x3541468069076a 0x34744b7804f0722 0x22ac33d88a5068e 0x299a06acd0f0cf2)) (q (w 0x3340da8069076a 0x229406a80cd88c2 0x41c02783910cf6 0x33206acd0f12de) (w 0x22944b781070722 0x2bca066cd0f0cf6 0x276c4508a6787e2 0x2ffe45381b500d2)))) (q (q (q (w 0x93a533c06914cd 0xa3414581ed13b2 0x2ffc0ad88a114ce 0x19d445288ab019a) (w 0x13c1c8867b0cf2 0x41c00383471a3a 0x3544538d0f12de 0xc7c0da896e809f)) (q (w 0xa2c0fb800900b2 0x34740278d1f051a 0x13e687834712de 0x7fa066c3b511a1) (w 0xa3206ac1d70cf6 0x16d2533cd130122 0x1aec62a45b58bfa 0x2ffe0a38c3c8bfb))) (q (q (w 0x1f5a616c6751a1d 0x347c146828b03ee 0x26dc6004c558196 0x7dc4b088a1076a) (w 0xd1c68e839103ba 0x166433c88ab12de 0x22a4687867b114a 0x26de61688ad009e)) (q (w 0x1a2c450896b1801 0xc8468f832302b6 0x22ac2cc89b7051a 0x1aec33d8679114a) (w 0x22a462a88ad0722 0xd1c68e8c2d009e 0x212a4dbcd0f12de 0x16459f4c55838a))))) (q (q (q (q (w 0x42408380091b6b 0x34744b78d0f136e 0xed44dc49b7868e 0x7740fc88a50b32) (w 0x3840838d1f051a 0x34744b78d0f0722 0x13c45488ad068e 0x6bc4b7404f985a)) (q (w 0x1612027c9b7009e 0x12b2314c4a90c52 0x1aec1da85991916 0x110435d8d40936f) (w 0x1bf439c832e9373 0x23442cc88e2985b 0x2340a481b09917 0x36de33c8d0e9a83))) (q (q (w 0x2d4a1f6c3ed0bc9 0x17961d383a9091e 0x172c2e4805d0491 0x2d4e1f085668493) (w 0x20626ddc6751159 0xc7c5144dbd888a 0x343c04681b30362 0x11ac4d44a299242)) (q (w 0x347c5ac80089353 0x36fe04581b296b3 0x28a45ac81071b7a 0x28a64b789211a1e) (w 0x2d66433859910dd 0x37061da867b10cd 0x2d626e1c37514a5 0x343c1ca867b0cea)))) (q (q (q (w 0x23e46e0862896b3 0x19d4433886d10de 0x343c1c8867b0cf2 0x1f343d1876b072a) (w 0x2d6430987cf11de 0x1aec514804f0522 0x172c66e85fe872b 0x6cc18f8d328c53)) (q (w 0x2d666ac8d1e8f9f 0x237e466859911bd 0x41c0848a030011 0x28640d981b10f9e) (w 0x141441789328f9f 0x30f40658320905f 0x1f3c68f8285020e 0x24840278d0f068e))) (q (q (w 0x1aec4784285872a 0x28a402782910722 0xa1445283230b32 0x19d44568d0f0cf6) (w 0x300445542859a1e 0x229c5b588ae872b 0x26ac1f885050a26 0xa840ed83911352)) (q (w 0x248414288a9054a 0x19e4455404f809e 0x212c1da804f050b 0x240ad81471142) (w 0x49c69388a51a1e 0xed402743918362 0x212c6db88ab009f 0xe440af81491142))))))) (q (q (q (q (q (q (w 0x6c40938d27114a 0x2284027884a8723 0x30f4093815b028e 0xe4468f86791156) (w 0x248469388a51a1e 0x13c04787ce809f 0x25bc4908d0f068e 0xe460628166809f)) (q (w 0xd923e7c23b0511 0xcb44ae48f1818a 0x3140ff83209243 0x17d435a495d800a) (w 0x17d418a8c0c92df 0x28a622285929353 0x174c2b687a50d45 0x90c2e547a58d76))) (q (q (w 0x349e16681da9a1f 0x34ce46e864b11b1 0x10026dbc5970d29 0x37162af8dc18826) (w 0x59a6e3c64b1115 0x372664c836700b6 0xd926e5c5990d0d 0x221a691c1631a46)) (q (w 0x37362e885d3133e 0x1b626e7c2431a11 0x13fa094c12b0252 0xff43ca412b82ae) (w 0xd9c1c08d269ba3 0xb341b04dd386d2 0x2241474dd586fa 0xb2616485569baf)))) (q (q (q (w 0x30ca573c1d915cd 0x30c43364dd98982 0x3722618ca7b1a1a 0x30bc3194dc989ea) (w 0x37560a98dd4985f 0x253e289894f14a5 0x253a6edc37f17c5 0x281c48a494f88d6)) (q (w 0x192c2cc87a49bbb 0x30c41348d0c8f4b 0x18a413485ca9bbf 0x345668a86129bc3) (w 0x164a595c46b1655 0x16d44014de38eb6 0x37961f385028b6b 0x294a6d6c4611b59))) (q (q (w 0x161a3fec6bf0ffa 0x25045294de78b32 0x202c61949418aae 0x58c59f4de990c6) (w 0x37b6161830e9bd7 0xd92697c2f31a5d 0x246c4934def86fe 0x32626f9c0711be3)) (q (w 0x4b44264df5846e 0x2cae2b68b2a9bef 0x1c66318871904f1 0xeaa6fcc3f11161) (w 0x4fc6fb4dfb88a6 0x3604519830c9bef 0xb0c1cb856d03ca 0x102c2438b449467))))) (q (q (q (q (w 0x18c41e5820b0b4e 0x161c2c585c50c6a 0x15b41158a3304f2 0x1ccc3de87a90dbe) (w 0xb0c186872f13ea 0x18d2397c39703ca 0x1b1c4824a3396da 0x317e3638c5e968b)) (q (w 0x203a6fec8931066 0x241a6ffc1c7038a 0x13c6624e018d8e 0x74127828a998b) (w 0x4fc4224e038006 0x3a442f4e05826a 0x3a44184e079066 0x1cc43af4e0981f2))) (q (q (w 0x9ec38f842c9c17 0x330e66186bc9c1b 0xed4707c0810861 0x384e07c83109c23) (w 0x219239fc04f0e7d 0x6c0d74e158102 0x386616083129c2f 0x386e53e8665135d)) (q (w 0x218265dc46b1975 0xfc44644e1d8736 0x387e217842d076a 0x3602710c8e51151) (w 0x8641574e238ba6 0x31da712c0ab0152 0x7bc1464e278116 0x38ae1218c709c53)))) (q (q (q (w 0x52c653cca7035d 0x2f462238bd09c5b 0x1d4a684c26d1a11 0x173a717c5190a2a) (w 0x131c55e4e3187fa 0x38ce3cf8570957b 0x7aa71ac2d106c9 0x88c36d40138026)) (q (w 0x2e3e5c785549c6f 0x38e619383250db5 0x61271dc14f0011 0x53c1b24e3d80be) (w 0x26260a389889c7f 0xa2a720c08b0361 0x1ef42e04e43848a 0x391e0a48a6e9c8b))) (q (q (w 0xd163d582f30689 0x23f2724c13b0d95 0x174c6144e4b809e 0x393622089069853) (w 0x393e2f583fb0b99 0x159c2b185391a91 0x394e5888aa51ca3 0x395635385bd09d9)) (q (w 0x346a72bc0f50d95 0x34c0874e598b5a 0x39765c5897a9cb7 0x2a9272fc01d1925) (w 0x14341bb4e61883a 0x121e243865a9cc7 0x2f1232dcd490ad1 0x19245074b6796ce)))))) (q (q (q (q (q (w 0x399e24c818c9ccb 0x3522517c04f145d 0x39a62b1856509a2 0x1b4a735c2c30e7d) (w 0x110447a4e6d86e2 0x372e3628dca91eb 0x161c2c583cb0b4d 0x274c21083aa9cdf)) (q (w 0x77c1864e718c42 0x6641894e73864e 0x4dc7244e7584fe 0xdcc0f181df0da6) (w 0xd5c1a88cd31cea 0x1af4371873712e6 0x3bc72b4e49809e 0x39d62b985869caf))) (q (q (w 0x28fe027822b147d 0x252a4d0c04f1341 0x14f45314e7794c6 0x15ba73cc5650ace) (w 0x18d273dc6d30e0a 0x18c2243c631090e 0x1e7c0e9856f0c9e 0x1ec03a86d69cfb)) (q (w 0x39fe32f86b280eb 0x184430683cf0b49 0x18822d2c25904ba 0x116c2b24e818bd2) (w 0x3a1629f86b49d07 0x2e12738c4951ce1 0x14a42b285631cc2 0x98413485cc9cc3)))) (q (q (q (w 0x188c2fb8bec9d0f 0x114c6bc45f78c42 0xd422fbc5f717db 0x10ec2154d798456) (w 0x1d643a983f90762 0xbfc17d86b08763 0x3a2e2b686349d13 0x10b2640cd131901)) (q (w 0x11645204e8d80e6 0x2dfe5bf85e69d1f 0x3a462d584590c45 0x2442749c5050fa5) (w 0x3a3c5bd4e958b32 0x2b143dc85c496f7 0x159274bc56d1d1f 0xfc45184e998a56))) (q (q (w 0x3a6e53185629463 0x257a228c56508a2 0x3106620845108ae 0x24f274ec3331b45) (w 0x5340d74e9f88ae 0x339e67388ae9d43 0x3072165c7290595 0x8dc401472980e2)) (q (w 0x2eee1208bba9d47 0xd941b48263071d 0x3a9e3e988da9d4b 0x51636886e70289) (w 0x9cc373c28d10e9 0xa4403481dd04e7 0xb2e05c82ca9d53 0x25b607c896d15ad))))) (q (q (q (q (w 0x512755c3b51401 0x375a756c07700fa 0x99c6b44dd78486 0x10ec4bf4eaf84da) (w 0x2742758c3af0972 0x3ace430887519f6 0x316c2ab84bb104d 0x21646d98c2a98b7)) (q (w 0x238c6d88c2a9d6b 0x30ae62d8eb50a3a 0x208e22184411045 0xa2a62dc443103d) (w 0x20442e429f853e 0x294652888349d6b 0x3ade70480ed1059 0x369275cc4431035))) (q (q (w 0x7b41464da581d2 0x13cc3c64ebb8546 0x1dcc27284aa89e7 0x3af648c8a891572) (w 0x188a75fc38312dd 0x171c5cd4ec18b66 0xff42e64b9b80ba 0x3b1622088a89d87)) (q (w 0x3962763c0731031 0x300443c4ec98556 0x206a43bc87710f6 0x21c243cc8290a16) (w 0x4bc45b487b9b06 0x1b2c3e14d8390aa 0x146c28b87529d97 0x13a405d86ca8a37)))) (q (q (q (w 0x1fc03c842509da 0x3b3e09f8ab89d9b 0x36160f28d8519c1 0x21f2768c56b1d55) (w 0xe244b74ed383ba 0x3b565c58cac92df 0x1d2276bc0f91101 0x103c5a74ed98272)) (q (w 0x62a350c6a10d4a 0x140b34b4f80c6 0x349c6f741678006 0xbe40ed4edb83b6) (w 0x2d3e1c48b4e9dbb 0x3b7e29780db030d 0x39d2770c0d90235 0xcdc5fd4e758e0a))) (q (q (w 0x38fe16b8e3e97f7 0x47c08d83e116f1 0x8fc2f6826e9dc7 0xed456d4ee580c6) (w 0x21f60f2887c9dcf 0x76a0d5c0870355 0x10ec4834ee9870e 0x11ac31a4eeb8972)) (q (w 0x141c3a94eed8586 0x165c43e4eef8a12 0x187c13688029de3 0x235c28588b49de7) (w 0x5040a186d69deb 0x3be649f884a9def 0xcc277dc64b17f1 0x141428046f18de2)))))))) (q (q (q (q (q (q (q (w 0x140623085009dfb 0x212a77fc4650e91 0x14344254f018376 0x30cc0c884ea9e07) (w 0xfdc277419188d6 0x9840ed43f7827a 0x36ba783c21b1e0b 0x30044644f0983ca)) (q (w 0xfc40978afa9e17 0x36c45638db295f7 0x15b46c04db3920e 0x3c3e0df88349e1b) (w 0x3af625e80e91d79 0x23ee6d2844111f5 0x23ec4dd83b51195 0x132444e48fb8102))) (q (q (w 0x209c264880e9377 0x36962ab85590886 0x37fc41581c91021 0x22ac60188a49bff) (w 0x210c26488e29e23 0x15243a28a889e27 0x26ee4dd88329e2b 0x156c2ab850b1b61)) (q (w 0x36942858f129e2f 0x3c6e25e88429e33 0x20ea78bcf191e2d 0x71442a4f19897a) (w 0x1a1242acb75107a 0x201c47788050c06 0x12f40df88fa8c07 0x23ee24587e8837f)))) (q (q (q (w 0x34da124c5e90491 0x369478b887918a6 0x237454388d890f3 0x91c2e74c5391b6) (w 0x278e47e89e29a6f 0xbe41714f178b32 0x3c7e2d688029e3b 0x1552790c29303a5)) (q (w 0x180e48c89470c06 0x23ea791c44110d5 0x242c3f684470896 0x166447e8e011512) (w 0x156c13b878c91f7 0x142c4a042778882 0x192c28586029e4b 0x210441e883f106e))) (q (q (w 0x208c70046039086 0xa5c4878ce29e4f 0x113414b8612921f 0x34cc66c4f298b32) (w 0x335a46cc8d911a6 0x234446688c90c96 0xa5c3c94cd79196 0x1f662b687d899b3)) (q (w 0x23f43c68bf319d5 0x3cae28e8b8899d7 0xea41fd8b39177d 0x3cbe33a8d0c9e5b) (w 0x6c2798c4bd1055 0x2d52799c08302be 0x192c4854b558212 0x215642a8a889e6b))))) (q (q (q (q (w 0x38826fecdfd1139 0xc1475b4e2184e2 0xd4e02783529d6f 0xd421aac04f06a9) (w 0x13c3e84351809e 0x24a602789288fa3 0x23c2573c2fb15cd 0x1b045e848f1818e)) (q (w 0x35963628d6497a3 0x3ca2772c2a91dc9 0x7644d44f298d8a 0x179624685e49353) (w 0x25726cec1591b39 0xe644b6495d8196 0x25c61cb897092db 0xd5a57dc1b915f5))) (q (q (w 0x1b1c47b4357809e 0x1e4e364879291ef 0x1ffa0e7c1cf0b49 0x37241b345a5809e) (w 0x2cc60278b308fff 0x2e3a4c7c04f131d 0xe647094b8f8d8e 0x37b60278dec9b93)) (q (w 0x39ca55ec6c71579 0xe645754e13872e 0x39ce1c08ee495d7 0x2b2a6bcc04f1af1) (w 0xaa42fb4acb8d82 0xe6e1cd8ce48bef 0x3cb2672c3971b09 0x110c2164d85973e)))) (q (q (q (w 0x3cb602b8cce9dcb 0x236646d88d91195 0x11f424783a917b5 0x2f6e796848f93b6) (w 0x20f446d8d3314d1 0x6c7968008907b 0x5840d881af187a 0x3ce66b288b69e6f)) (q (w 0x25ec3598bd90cd1 0x33662cc8cd89e77 0x22fa79ec13510a5 0x2d242544f3f8ba6) (w 0x3d060038f2c9693 0x2cbe3bd89f5165d 0x10cc7a1c5970c49 0x184c3ad8ce09e8b))) (q (q (w 0x28746c7866c8eb7 0x161a6c7c5291502 0x9d62b685c104ea 0x33827a3c0e91559) (w 0x9d447e4f499292 0x35943e687a30f6e 0x391c00442758ba6 0x9d62cc82748f47)) (q (w 0x1ede2b38aef09bd 0x21227a5c3ff0b99 0xc827a6c8910a26 0x322a06ac2f501aa) (w 0x158a7a7c9e3150e 0x204229cc5391cce 0x1d143fe4e67837a 0x230e46288c3118e)))))) (q (q (q (q (q (w 0x35ea557caaf1059 0x2a942b34f5188c2 0x3d4e29285271a92 0x6dc7334f559cd2) (w 0x13445e24e67955e 0x22ca7acc5631eaf 0x3d6e2568c33076a 0x34827aec5d31ac9)) (q (w 0x174c711892f125a 0x34862228ce0925f 0xee2b38a4b0075 0x265a314c26d0c51) (w 0xb5c004499783da 0x322c32588de9497 0x1e4447b88ef0d16 0x224a3c8ca7f089a))) (q (q (w 0x43934a7f8976 0x278c7a788de8e4f 0x68609381a091bf 0x235c46880cd1211) (w 0x16d62da89ce819b 0x314a066c0cd11c1 0x3d1c43348df91be 0x314e44a883b10a2)) (q (w 0x213a645c4bb118d 0x14143fe484f980e 0xdd40968352980f 0x370e2898dc29e8f) (w 0x3ce64598f391171 0x2abc42281c31025 0x15b477348139cce 0x23d619188f4955f)))) (q (q (q (w 0x27f2733c50d1171 0x14741644ee783ba 0x3d3e4b081b08593 0x390a7afc1ed1a25) (w 0x16646644e43810a 0x3c4c47687ed107e 0x237c47e84c911d6 0x237e2208ce0907f)) (q (w 0x244e1815d14dd 0x391c67548eb8562 0x33266a7810a91db 0x27d41238e4d11b1) (w 0x9d44554f61958a 0xdac66b88a7115e 0x3d846f0836711b2 0x1fec148857902a6))) (q (q (w 0x33ac56289f511fa 0xadc2a485b70012 0x3c3c6a7886084eb 0x2afc664832104ea) (w 0x2213ac8eb10ea 0x247c46c4cc98106 0x27d40298a071e5a 0x23f456280090f1a)) (q (w 0x33240858321056e 0x15242db88eb04ea 0x9d655f82b10af2 0x2182158c9c31d65) (w 0x41c15888eb9e1e 0x9d416b832101c2 0x336440c4275957e 0x247e43a88a51152))))) (q (q (q (q (w 0x22bc45582c91095 0x247c72382c99152 0x20c40c491f9386 0x57448f81c90362) (w 0x247e00488351386 0x2afe2a485b71e4d 0x16dc30181bf10f5 0x6fe0298f2d0a92)) (q (w 0x22aa0ffc21303fd 0x335c66cc8af1e6a 0x331c1b388d906d6 0x27d447e87fb0af2) (w 0x54c67548d9958a 0xc8415b8f6111b2 0x10cc0df80ad03fe 0x23b47008a890216))) (q (q (w 0x21d413a8abf0012 0x42e2a485b7123e 0x33240dfc1c91031 0x23ac79b8d4f0c06) (w 0x15242db891f0216 0x23660ac8c3c8217 0x3af445048ed9386 0x16dc544860310f6)) (q (w 0x7fc05646038a92 0x24340648321012a 0x2a2421985050c06 0x236400382751c02) (w 0x16dc16b88ed1e4e 0x23aa0ffc10b0a92 0x42e08581ff11b2 0x7fe4528cd91151)))) (q (q (q (w 0x236448f42759a3a 0x42c191883f1386 0x42e2a485b704ea 0x354213ac38106c1) (w 0x180e0048361811a 0x3a44dc483f8216 0x20d445288a911db 0x16dc41f8861123f)) (q (w 0x3674190483f8a92 0x34ca55fc2d7020e 0x208c47b88250f22 0x56419181b50116) (w 0x218441f8abf020e 0x42c2a485b7123e 0x236430188ea8f23 0x16dc0ff460391d6))) (q (q (w 0x59400448258a92 0x180c3c88824907f 0x13c447410b8216 0x16dc0ff810b0f23) (w 0x13c0ff410b8a92 0x19e40854825911e 0x270c0ae81ae8217 0x23664e18103131a)) (q (w 0x22bc45385991851 0x53c59f48f7914a 0x23dc1218cc71bc2 0x22a446c85790592) (w 0x347c0d942c98216 0x247e55f88f78206 0x1dac4c6cd2b0959 0x166432586850fda))))))) (q (q (q (q (q (q (w 0x65c45288af1156 0x22a4164891f10c2 0x1ae408581fd11b2 0x65e4c588f68217) (w 0x19e435c810b03fd 0x42e33c84bb104a 0x21d20ffccc91031 0x9de452859904ee)) (q (w 0x7240d88c3d03fd 0x270c4ca883504ee 0x1ae44e1899513ce 0x9de07089b883ff) (w 0xb261b383831db5 0x9da3b7c50d0edd 0x23b443048258c06 0xc8246cc8a51336))) (q (q (w 0x345a476c1ed11ea 0x212a47ac3691bde 0x58c0a788a11562 0x23b447bc8f5024e) (w 0x209446c800905ae 0x209645288350c06 0x13ca13bc2771149 0x143445385570ada)) (q (w 0x16c42588a10b9e 0x7b4164815302ca 0x2062279c24103ba 0xa3c14880850f26) (w 0x13ce12084f31a26 0xb5c19081ed11ed 0x229413b84f30012 0x38fc004427783fa)))) (q (q (q (w 0x2092279c3851776 0x9de452859904ee 0x9dc0cb81bb10c1 0x13cc42586b9104a) (w 0x7fc33c85791156 0x22a4027888f0216 0x20d42648e4c83ff 0x20964ca8ab484ef)) (q (w 0x212c4ca8385194d 0x20d413b81c511d6 0xb2411e8eda84ef 0x236635c8e4c8593) (w 0x17c0c5850516e9 0xe141b282d70012 0x21840e081bb1096 0x212a476c54913ce))) (q (q (w 0x265443081bb12ae 0x23dc35c88ec91ef 0x7fc085827711b2 0x23b62e886b684ef) (w 0x21b248fc3851c59 0x292c1b249b99bd2 0x9de13b88a8956b 0x10ba55fc1ff11b1)) (q (w 0x29bc67d84411a56 0x1f343b18f291032 0x21d445288fd1232 0x331e0df88349853) (w 0x30a2664c9e714de 0x3ba40c44c2983fe 0xc40198b79169e 0x18c1c48184969f))))) (q (q (q (q (w 0x46c199833703b6 0x6ec42580d3169e 0x23ac0e0886101fe 0x152400488d9187a) (w 0x61661481ff0216 0x20d2614c0d30235 0x6cc4258103038a 0x1ada0e2c0530292)) (q (w 0x3894133803316f2 0x10cc2e880ab0152 0x23f43e68e951aca 0xa541498c2c99af) (w 0x242c177864919ae 0x4442cc830513c6 0x23f43e68f291032 0x212c35c88a510ea))) (q (q (w 0x71447588610376 0x6ee46c804d00a6 0x212c455846b1cc5 0x335e44781470cf2) (w 0x5a4614803112b9 0x3144508cd711d6 0x2576780886082d3 0x206266bc15b02a2)) (q (w 0x1e041918f2902d2 0x23f448c89e30f9a 0x6ec00486b919ae 0x21d4452859911b2) (w 0x42c0ff8277030a 0x91471841699152 0x22843fb8e62830b 0xda20ddc88f1096)))) (q (q (q (w 0x228213bc24305ae 0x335e54488d99e06 0x180c0cb84f312b9 0x29bc71e895c99b3) (w 0x33ae17182f505ee 0x344e25d89c10955 0x34ce453856d1155 0x13f26a8ced30641)) (q (w 0x344c2308d9d8a6a 0x33ac6a880e10956 0x12ec4ae85490382 0x24643b987070cf2) (w 0xc8c2cc88070fe6 0x229466c84bb1e2e 0xe1455a4cd98012 0xc8c5a78c2899d7))) (q (q (w 0x70406984bb1e2e 0x23ac07f895d0a92 0x42c66c88a5187a 0x2d3e55f816903fe) (w 0x180c0cb815312b9 0x38433c8d12832f 0x632301c9190ee6 0xb8c17a82f71dc6)) (q (w 0x257447580071aa2 0x3c5c19186030cf2 0x201c3f985990976 0x229c3f588a0831b) (w 0x5540c688a48c07 0x1340cb81c512ba 0x47c01c811a809b 0x7b40458dff0073)))))) (q (q (q (q (q (w 0x3045ff83210366 0xc8c00480cb018a 0x2d3c02684bb1e2e 0x42c0ff8169157e) (w 0x17c4774418d914a 0x161c53c86b31a66 0x19e40ee84dd16f2 0xc8408f80310066)) (q (w 0x242c19186491852 0x166440387f31e2e 0x25742a481c111d6 0x31406084bb114a) (w 0x1340c680090196 0x5a40ff810b169e 0x3bac3a9404d957e 0x42e00680f10db2))) (q (q (w 0x134454416980ee 0x36ac43b404d915a 0x266c4d2876b1032 0x155c070878d104a) (w 0x22ac452850d0ede 0xfc46b3418d9142 0x20642358d2b0886 0x142c37241979c8e)) (q (w 0x17441b5893f07ce 0x91c2e58bbd0b9e 0x65c45341ff868e 0x12ec0c6884b03fe) (w 0x15e445588a108d6 0x2ac20c6c8610cf2 0x22ac42584bb025e 0x212c25d8aba832f)))) (q (q (q (w 0x137633c819703ff 0x155c36c83b31ddd 0x30cc07b80f1186e 0x1dcc45288ab0976) (w 0xecc3a446e5928e 0x30cc61b80f701e2 0x270c37289188ed7 0x31ba3b7c18f007e)) (q (w 0x11ac2b688af0fbe 0x22ac45384f30dca 0x19e401f876f114a 0x1dbc152828a8dcb) (w 0x281c6798dd503b6 0x13426e86e5048e 0x228433c8579031a 0x13760428c76831b))) (q (q (w 0x192c2ab8b2f0f1d 0x229c45784bb08d6 0x279406a46e59156 0x212c235895081ab) (w 0x17241f3876f9156 0x24fa3c7c38f0bd2 0x1e3c1b588ab1e4a 0xda4131824d01aa)) (q (w 0xb5c08386b9156a 0xd1c02689c30012 0x1ae43c540d58af2 0x193c395478f915e) (w 0x2c45fc8635078e 0x242b6846b0952 0x142477a88e111a2 0x2a24700878b0a0e))))) (q (q (q (q (w 0x201c4eb89190ee6 0x1f7e2358e8a8e57 0x3540ff8ceb0f1d 0x142c37240d5831a) (w 0xfc43b741ff915e 0x3540ff88a709e6 0x9dc00441ff8d72 0x1b9625d872a89e7)) (q (w 0x63406a84f303fd 0x22ac54388ae81ab 0x228433c80d4831b 0x1dcc1ca88a481ab) (w 0x3543c889190976 0xeec1e38aa281ab 0x30cc46684ad0956 0x226c085892683ff))) (q (q (w 0x24643b986e10ed6 0xe5654485090a0e 0x24d206ac67901a9 0x14142198a0f0ef2) (w 0x201c5448e0111de 0x1cae1528f5e8777 0x18d45fc83c705d5 0x24643b9846b186e)) (q (w 0x26e2175c80713ae 0x98c4d4476f9d9e 0xbaa3bcc2491412 0x226c44b80b10ada) (w 0xffa175c8950012 0x1e3e2f485c917b2 0x1e3c1ffc41507fd 0x7b4144478f8b92)))) (q (q (q (w 0x17b46544825854a 0x35606a88a090ef 0x225e50482630491 0x238602e8007199d) (w 0x2d224a8cd39156a 0x14146bd8461076a 0xdac2fe8ba51096 0x229c2b689c312a2)) (q (w 0xde455a49519156 0x1f741108cb886f3 0x76c1f3862f104a 0xe041be84ff08c2) (w 0x2e9442585051af6 0x25441bc836b0bfa 0x17f645588a70ada 0x2fe442585051ea1))) (q (q (w 0x17f44a8cac71512 0x229402688a70ada 0x3cdc4e145fd9156 0x13cc1fe8cce9373) (w 0x15fc2544abb84ee 0x35ec34284610aff 0x212c28287ed0ee6 0x2a2447e891912a2)) (q (w 0x192c55d89b9158e 0x229406a85fd1156 0x22bc35c88ab0c96 0x1a145e486a28bfb) (w 0x2ad4470836692a3 0x1f663ec88a691c3 0xeec28289d70f72 0x22ac5448807158a)))))))))) (q (q (q (q (q (q (w 0x17f44dc8abf914a 0x26e635c804d01aa 0x1002563c6ad1cb9 0x1cac56384ff17b2) (w 0xdfc55d81db054a 0x17f44dc8b2706f2 0x2fe22fec0d5009a 0x141427e84610afe)) (q (w 0x1fb43258a890d0a 0x24643b9888f1c96 0x22bc447804f114a 0x3542fe88ab0d72) (w 0x26e617c8c7c8aff 0x1342bf8abf01a9 0x2aee25d85fd1a3a 0x1e424ccc9990801))) (q (q (w 0x1f6445545fd8bfa 0x12044c147d9914a 0x1c01f847d0d96 0x5443380f10802) (w 0xed423084ab0952 0x12a407083c71332 0x13fc5ec84610956 0x1dcc282840d09fa)) (q (w 0x24641dd8a89120e 0x2aec2bf84bb0bfa 0x35633c80d5009a 0x270c33584bb1511) (w 0x3c521ddc15d02a6 0x240ac814f1386 0x3541dd80d50976 0x347425d8ce68777)))) (q (q (q (w 0x65c45043bb8776 0x13746d9819790c2 0x35402c815d02a6 0x65a2bfc04d0776) (w 0x17f60048159029e 0xd1c2fe86e51141 0x12ec06a83050afe 0x1e443c580cc8aff)) (q (w 0x7742bf88a1019b 0x1641dd8053051e 0x3321ddc4bb01aa 0x634191832103ba) (w 0x2406280cb0f22 0x228406a857f0776 0x58c41f40cd8976 0x22bc28e884a831b))) (q (q (w 0x1e442bfca890777 0x5442bf466b82aa 0x19ac2bfc7910012 0x35406684bb031a) (w 0x240a78f14819b 0x17f425d85791406 0x3542bc80cd1406 0x19ae0b180088bfb)) (q (w 0x15e406a8a030bfa 0x1e4467345fd819a 0x15fa372c4bb0bfa 0x1b9425d85791406) (w 0x33606a80cd0bfa 0x215c428876b1089 0x42a2bfc5070a1a 0x213455c81a50a2e))))) (q (q (q (q (w 0x1dcc370857f10c6 0x2a24483840d1232 0xfc0ae8153032e 0x42e06a8009024e) (w 0x5640a7819719ad 0x63425d80d50216 0x13744c7410b81aa 0x5b466b80591a3a)) (q (w 0x2564085804d01aa 0x1fac785405981aa 0xe54436418d88d6 0x22840ff818d119a) (w 0x3540b7803f024e 0x103448c87810ee6 0x1643c88a89120e 0x212202cc4bb0216))) (q (q (w 0x13c44d88911562 0x12ec093814719ae 0x5be08580d500b2 0x6344368169124d) (w 0x1b8428382eb0ede 0x103448c87810ee6 0xc144508a89120e 0x1e4425d8007024e)) (q (w 0x42c06a805902de 0x17a4501878e80b3 0x3342bc80d500b2 0x34ac2544059809a) (w 0x2f64549816988c2 0x2a2448c85050ee6 0x33402c804d0f22 0x3c34455416f8216)))) (q (q (q (w 0x63645388a5111e 0x5ba0cbc2fb0715 0x5441c5416f8976 0x13d40048b6b0d6a) (w 0x1de450185c91952 0x42c02c816f0bd2 0x3540268579019a 0x33244e140598cf2)) (q (w 0x35678888a0819b 0x42e16b8a8d01a1 0x220b7c4bb01a9 0x270c06681ff987a) (w 0x30f46648008819b 0x164066816e85d7 0x7160e28008819b 0x22ac450846b0375))) (q (q (w 0x16447b81c5028e 0x33402c88f71a3a 0x3344e1816e819b 0x71417540cd8cf2) (w 0x301c49f4147965a 0x11f44708d7b06d6 0x17c76f88ab068e 0x15240e080091386)) (q (w 0x6ee0a3895d11d6 0xcbc717836f0ff9 0x2a1c342820d0b36 0x71672587ed0c96) (w 0x714197cd9d115d 0x3dc36786d90e72 0x12ec69584ad17d6 0x201c4b2803f08fa)))))) (q (q (q (w 0xc14430888f1156 0x3b7c4e188a50222 0x6ec4ae88eb00be 0x3340a381c10012) (w 0x2fea0ddc0590a92 0x76c1d582ab13a6 0x36141be847701fe 0x33ac55a80d11ce6)) (q (w 0x15240e082d70216 0x34c07f80070af2 0x42e0a3895d11d6 0x15e429a87790fb1) (w 0x2940518950838b 0x2f940c4818706d6 0x2a1c1918c290066 0x1ee40e288af0c96))) (q (w 0x2b143f687fb13ae 0x22ac35c8e4b100e 0x270c2a481c1111e 0x257447580d301fe) (w 0x3340dd810b028e 0x28e33c804d00b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(18,109413622153383),(28,55616786497414924738887814),(29,68009751991583457846370444),(38,74962256289190918019350625),(39,516155),(40,918845935957803149),(44,614087779472288341232139903008),(50,66498447057536491931697290),(54,1504258905759424519),(58,1823983689688825871),(73,648596970684858415),(81,5030607089438461948000326067888225),(83,792727552393306248),(102,5030607100016895001093650665906273),(106,8929260079445076279358),(110,66498742214450520209424524),(148,1841989291971141638),(149,990912328102273181),(162,27202970889757340920266758),(163,8080498150436760199201),(179,981871590655615111),(180,188031925117016),(181,986375739971616902),(183,73148498570814067095380030),(194,1058470171944280203),(198,109416715953224384858914863),(200,856757874586225719177231212575),(203,851282596570955932),(208,46849675935680426162700305),(213,716157013214765191),(223,79171347030041),(224,123155906691105),(231,911232676960712175905661231149),(233,222104838832168),(254,12416393279),(255,824246153319104646),(270,76171219020309195453202601),(281,32038452888361113923944458),(292,76473450479738993033724076),(303,128452353101016640017219596),(309,136905037275306),(313,6494001589552519897103),(314,6899884019420209848474),(315,8670811988390866796691),(322,1499250),(335,788225053955334286),(344,783713205171257366),(345,128658296430691),(346,1080963428250878096),(356,9334894775043940892811),(357,34456525915544701768908806),(373,6752224487989836521505),(377,102816753819818),(387,1630397080600928354),(394,9150688575525389566132),(395,129758144159914),(407,986403777652408444),(416,12550848575),(417,120410080493651),(418,9150427335406826897560),(424,1414163272303001642),(425,1414163272303001626),(426,1414163272302936090),(427,576493191252230170),(432,102816082550923),(443,12765561280206010277917),(444,6936818045462168944774),(454,6899915548466227757198),(456,8043492070650799120522),(457,1117024664621293736),(461,576486592974413846),(465,220457719136328),(472,8276050094276458852959615952977930),(477,138548934877277),(491,132506990485703),(502,110016824868412173400244235),(507,12765628834200420605963),(511,121510666264714),(540,224308023345251),(552,136904298954897),(573,119861331779730),(575,133055739748507),(579,921139219441970303187357696050),(583,8929278094395086880906),(589,1139540462124204220),(617,136903761952921),(622,1085463728873414795),(633,71031291808897980798419078),(640,990912328102002771),(653,1837521980522823709),(668,1013427026764472460),(674,1085496717980590253),(675,1135030815786868892),(713,13577366650333239574576),(719,716158662817693830),(720,1058448728716075162),(722,576493741612023834),(730,623996742093032377854448730280),(731,136354475475033),(754,1080987619922960528),(763,1121528812594897041),(764,1139531665762648237),(765,626471413208890032881357258924),(769,1558374128561045530),(788,76171182140359338062487722),(798,76473708738656327737770163),(813,1013430876934668433),(820,1139545409590984885),(821,986391133134340230),(823,136355885326525),(833,111830102944381927290249266),(839,1099002567986659442),(848,63140926257732844179407098236942032968),(860,12281716825),(862,28992077886),(869,213856219643910),(870,120407194837134),(871,216055242899462),(872,218254266155014),(873,213308745809960),(874,34456525915544702910005266),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,1896072624640409638),(879,3481903),(880,3514655),(881,3547451),(883,96768164479022),(884,3383583),(888,4427475311459307946008),(889,3547423),(893,3318049),(894,216057524879400),(895,218256548134952),(896,220455571390504),(897,216059672625224),(898,3187043),(899,96217939001483),(901,3350823),(902,3186987),(903,826975986097646090927729082438),(905,3350827),(906,3219829),(907,3383599),(908,2353044269853599608671035514503206),(910,4722645731887884320782),(911,2744623),(912,2596428235151315378489095767769102),(914,37783396502006285545832488),(915,17531416866987303042629638),(916,1288059732145463313),(917,1085468127255666827),(918,3088695),(919,2434173912501107104681488659439663),(920,3449143),(923,3547447),(926,3121467),(927,576493741612089370),(928,87421509361679),(930,1135030266030686301),(931,4722911452513108901913),(932,3099395317538511470598),(933,3252579),(934,218258695880776),(935,3285347),(936,222656742391880),(937,224306009833544),(938,4427691501835755511848),(941,38689795660259783413727246),(944,22482518078),(945,3514703),(947,186372858675272),(948,186368428949510),(953,3514711),(956,626472622208528154501192302766),(957,3416411),(960,3514715),(962,37480131907821365445066780),(963,3318109),(965,4612122917624927993888),(968,1523775),(969,34155991763778151360233489),(970,986403780672577675),(972,3285353),(973,222659225526348),(974,38688983904425404801728543),(977,716158662213771398),(978,2535600816706752625042968336105510),(979,2941263),(980,3481959),(981,101716571013289),(984,1504261106326790224),(987,1117016416606290072),(988,3416427),(990,3481963),(997,2842959),(999,1058442681200779430),(1000,11585118278274758623261),(1001,1585329197751697440),(1002,17833685210871661313736710),(1003,94018647244934),(1005,35063092006408789468790858),(1007,13651108587333000847410),(1010,15101198429),(1012,62476312257366017395436919340032163912),(1013,1558304301049856026),(1015,119860794843274),(1016,316949224343182217754622492704),(1017,3449191),(1019,23287824446),(1020,4722848418613416312894),(1022,4612231017210392854588),(1023,66800641758581733673123996),(1024,4722803382616941264958),(1025,9298244509318241452204),(1026,4722929496601989447742),(1027,28186771518),(1028,28455206974),(1029,23019388990),(1030,1085489020191482032),(1033,711654513233231905),(1041,131951059804241),(1042,1085468127255675049),(1047,104580237416055585389371421),(1054,7626810007715158032248881940398136),(1063,9150593952648576835612),(1066,594258372572334214981888966718),(1069,824254950485901447),(1081,2039862),(1083,9150670557278186627245),(1084,7140032177226632102037444595818528),(1085,9298140884736309698590),(1086,1612345848115945519),(1099,76473450479738993235148974),(1121,5111781311527983705351631355232316),(1132,119857237205085),(1135,1504264404861722638),(1138,95667176218673),(1139,1504264404458881094),(1140,14832836817),(1141,86871619936289),(1142,1139544860908814445),(1143,3449209),(1144,103366643605651),(1145,1657386792527921249),(1146,9334894772295631700122),(1147,842258351462817825),(1148,13872496542763753201752),(1149,21270163250965454835942610632910028832),(1150,27717009470),(1151,8929237562552559018196),(1152,36573880323514957748928556),(1153,4722911482202137542712),(1154,4722803382616404246560),(1155,4722803380417380991008),(1156,38689869460746876463071270),(1157,4464634545523806371902),(1158,990912328639144083),(1159,4722875446806303858705),(1160,4722875446807511941168),(1161,61147003124512628533347499552801423432),(1162,1058448728514674830),(1163,91277699689437103546294314),(1164,28723642430),(1165,19261292606),(1166,4722645736836559159318),(1167,139100771573917),(1168,299606879753503323454850826265),(1169,10603716663),(1170,12215107647),(1172,11142315338119512449038),(1173,1094477525801844870),(1174,14020088512500382261301),(1175,4237642543515028428393852329292736487647207468),(1176,1062978716488294539),(1177,121504357154906),(1178,1139543212648366288),(1179,123709823869082),(1180,29017651170518961222123548),(1181,1139543212648317130),(1182,123709018415257),(1184,2596457950851484390713205973286944),(1185,1139513522008596634),(1186,6752269523437428572296),(1187,3514721),(1188,3481935),(1189,132506252411081),(1190,120407060603014),(1191,37783396492986988374499354),(1193,3416379),(1194,8264992611671437213754),(1195,102814874558598),(1197,87421711769734),(1198,86871888371745),(1199,139103322218696),(1200,120407194820742),(1201,2810167),(1202,3449175),(1203,2810143),(1204,3246942239185514520602),(1205,3088727),(1206,2066283061724913590298),(1207,1139543211641249949),(1208,4722830383871055749134),(1209,3547439),(1210,12654745684133082873870),(1211,2810191),(1212,396360752371515406),(1213,139103053766856),(1214,1117015865104736310),(1215,38689205292379185615208470),(1216,3416445),(1217,213310893555784),(1218,87421510311982),(1219,139104597278893),(1220,87421711753363),(1221,102815008759955),(1222,188031924109334),(1224,986391133402873998),(1225,842269349062525062),(1226,102815008776326),(1227,8670811988390934077609),(1229,842269348257251467),(1230,12215238719),(1231,1062978718233223343),(1232,18136064262251954405949466),(1233,1116992773347287094),(1234,3383631),(1235,2892111),(1236,9335169527061702738093),(1237,4243165518152600174618),(1238,16644055165),(1239,16644833409),(1240,16644055153),(1241,1139534415011577968),(1242,2744607),(1243,36574175471422335252627478),(1244,139102986346675),(1245,9150422813660022513722),(1246,1139544312227045589),(1247,1035947768780996691),(1248,16242131027),(1249,11678236735),(1250,13208413754460270542886),(1251,121508115734677),(1252,8633787858466026315806),(1253,8634085096041432768608),(1254,8265123215508995563547),(1255,9150670557827942449320),(1256,4722645723640808783886),(1257,132505715417264),(1258,8633787863964255625246),(1259,3449203),(1260,74962293182675219765354664),(1261,1053962723422060682),(1262,94018915745931),(1263,833263249520951440),(1264,8486484158686758821927),(1265,4722911475605067776056),(1266,102816753819802),(1267,100615985512601),(1268,8633918497494601515146),(1269,132506252378321),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,102815008792726),(1273,9298275992726473170974),(1274,3416435),(1275,91277847263391892178780174),(1276,34760454700612563551961138),(1277,13651153631026661179442),(1278,8633913992245169733770),(1279,990912328639144095),(1280,13208332681418425950255),(1281,129207784136843),(1282,8892393616199057277072),(1283,129207784038539),(1284,1139543212648317098),(1285,1058448728581857422),(1286,139102985822269),(1287,1139544862318485724),(1288,123153356161078),(1289,788217355763310730),(1290,2040035),(1291,16242204855),(1292,1859767),(1293,116009148301459),(1294,1117027414004408500),(1295,139104060407989),(1296,1139531663749259406),(1297,842269349196808334),(1298,96218677321870),(1299,8486322025257252348046),(1300,13577366650333239312401),(1301,8633913992245169840270),(1302,9335169527061367455956),(1303,11585073225236054728730),(1304,13355929156955450859567),(1305,1562812299193499698),(1306,134706416476306),(1307,1053937981860438171),(1308,716156463526002822),(1309,87421443301514),(1310,1062963873080549393),(1311,4722848401019082522671),(1312,1085497268072218825),(1313,986391134678106271),(1314,6862977020473640075402),(1315,10671538203),(1316,1612416766616289350),(1317,842273747645841542),(1318,14020088508102268911676),(1319,990912328102043782),(1320,136349642858551),(1321,14020088512500852293692),(1322,123709890977992),(1323,85770296074299),(1324,94018915647627),(1325,121510599164104),(1326,9150670557827942711496),(1327,134704738697416),(1328,851282596235452572),(1329,136904298930380),(1330,102261762416683),(1331,6494042135150621491334),(1332,13872528070710124806169),(1333,1058442130840871051),(1334,1914089222441615402),(1335,87421510361227),(1336,15101264077),(1337,136354543018136),(1338,1094477526070542490),(1339,15101296841),(1340,139104060383445),(1341,9335151511563211866284),(1342,16913268865),(1343,1008908579233275962),(1344,1139544861244612796),(1345,10551816850933027127321),(1346,123709823754385),(1347,4612231017210124419128),(1348,4722803382616941117472),(1349,4722780864068645797914),(1350,1053958323832209555),(1351,4612122917624525439038),(1352,3357685765020355543046),(1353,1053963273782313164),(1354,1135037413930541228),(1355,986391685037965471),(1356,7505387856700126030729720984199195),(1357,4169401060405654667278),(1358,13356005721448725102666),(1359,1121528813870252208),(1360,10551947470167238508575),(1361,3357681261970483920902),(1362,123709622419609),(1363,132502963167313),(1364,12765709907790410276893),(1365,134702725243050),(1366,10551803340134145040406),(1367,13208413755560453562471),(1369,1139539913509396685),(1371,576501438931779598),(1372,4722645723640808816662),(1374,1585333595798052896),(1376,108211921663782136115421254),(1377,576509135513174038),(1378,27918336062),(1379,9335137990317962666160),(1380,8670987639222433071242),(1381,4612194984014522073136),(1382,576509135513116703),(1383,15200693646216236204092),(1384,129206173646947),(1385,8264857502583775559738),(1386,188023401283666),(1387,1288059732145463322),(1388,130307229155533),(1389,13208413754460270772294),(1390,1139547611231781084),(1391,1058469622188753101),(1392,10671472663),(1393,12765561280205473407007),(1394,891425031574052344718489616454),(1395,1139542662825058485),(1396,409873200857022470),(1397,1396146674501828639),(1398,1062978719844090060),(1399,15101239504),(1400,98416962257043),(1401,4243215057748501282830),(1402,1504264404861722698),(1403,10551816850933027127313),(1404,10551947467966671740957),(1405,34156102417206701061283857),(1406,22367710486281730232893454),(1407,4243215057748501282842),(1408,9298244509318241714380),(1409,9335151511563212128465),(1410,9335151511563212128460),(1411,123623216872446766140735498),(1412,38690238400134150713991197),(1413,378344154905853962),(1414,3911169165215450349574),(1415,4722848418062922137614),(1416,123708816728209),(1417,1053937981860438159),(1418,76473487157030168680571050),(1419,3357681261970416812038),(1420,981886983818403975),(1421,120960977158227),(1422,120960976576539),(1423,3039567),(1424,1508769654561849426),(1425,4243161010154053894150),(1426,1508756458811572298),(1427,9335169526511208620205),(1428,2941275),(1429,4243233079294843125851),(1430,120408805466259),(1432,7708172398800220013494626989596701),(1433,100615985488010),(1434,129207784521837),(1435,1139531116543705242),(1436,9298240006267967611082),(1437,76171292834334579537576138),(1438,1540284404378034201),(1439,792729753094414482),(1440,3357685765020288434182),(1441,409873750612828178),(1442,4464548965584470523936),(1443,198463056855046),(1445,788217356300238983),(1446,200666509836360),(1448,4243237584543737929816),(1449,123709018415241),(1450,100615985438855),(1451,990912328102273183),(1452,1053962721073291407),(1453,114852675792881974466011165),(1454,76473745650166570851860680),(1455,120410079993883),(1456,120960976511003),(1457,9335174027361318961352),(1458,120960976576587),(1459,136905372737756),(1460,12765709898993713274909),(1461,1139543212648267957),(1462,3039579),(1463,128457260727661745998151750),(1464,1062978719844114637),(1465,25390246441282633329664010),(1466,508960090381549630),(1467,7627077366491404415415201427030088),(1468,139103053611165),(1469,76473450484245341574242449),(1470,87421240958991),(1471,37480832969660159670714408),(1472,1085466478122434705),(1473,132503232192657),(1474,9335169527061367455961),(1475,113652604392412726822567977),(1476,114852565094406983399596124),(1477,132506990485680),(1478,1540414696908734471),(1479,7708187196958688130282974519984208),(1480,7627107077052457967525339046019156),(1481,9335137999114123043026),(1482,183624683593798),(1483,15090940898555117887506),(1484,103375628089504463544025158),(1485,15906463915),(1486,990912328638914717),(1487,1085496717980950733),(1488,6937411063155642406598052764287007),(1489,1630361895557636173),(1491,70124486732194071539032209),(1492,76473192009122789901680778),(1493,986391685037965469),(1494,132506990739537),(1495,8966180598543021744346),(1496,73146911988722182323912850),(1497,8929066404872709161106),(1498,1139543212648243401),(1499,15975686546254390026262),(1500,1085497267132694729),(1501,846779546028187787),(1502,1058449279075721355),(1503,1089992070801293514),(1504,1090000317541212365),(1505,123709823746201),(1506,132506252443860),(1507,9664471121),(1509,27506161787046753481187346),(1510,8929278090550621724846),(1511,76171182131347189529133243),(1512,13577366650333038387277),(1513,1657393389933232205),(1514,9298244509318174744777),(1515,120960977158219),(1516,9335169527061703000269),(1517,73148646149302694207176847),(1518,8929278094949205311692),(1519,76473487400253688167137481),(1520,65289816507438526236926088),(1521,1139514622124392616),(1522,121510733349021),(1523,1139544862318362829),(1524,120960977551443),(1525,1540294299177181203),(1526,132505379938449),(1527,1585335794821406800),(1528,9187564045425740357849),(1529,12987084350772745011232),(1530,1139547609687875765),(1531,8929070911221921120426),(1532,4722888963654916128830),(1533,7969817691493336531089),(1534,9335137998015416770772),(1535,100615985537171),(1536,1540294301392265304),(1537,4722884453457749278782),(1538,8892393620597372199057),(1540,130306826453197),(1541,986403230916870298),(1542,1139544862318100653),(1543,76473745663681217957617864),(1544,921139219441970303187357958226),(1545,986399382491603098),(1546,76473708765686172778922184),(1547,87421443252359),(1548,8265136760399987286172),(1549,13208413748962376736809),(1550,1288059732145463310),(1551,1139543212648243404),(1552,136354476007629),(1553,1117020815726682324),(1554,1094477525197996179),(1555,8117553796212002873523),(1556,6789108968389319221384),(1557,871585959133831136442225270816),(1558,2103172047373022330904),(1559,1544798451580682290),(1560,626472622208523650349258932396),(1561,1540294300586934294),(1562,716158662482223246),(1563,1540294300586934342),(1564,111225898316026437949849648),(1565,8965964399367460831366),(1566,100615985512595),(1567,3394610782213591580694),(1568,139104932864145),(1569,1139547610761887961),(1570,139103322177736),(1571,3948067153119105663056),(1572,1139544312226742453),(1573,8634067138825179201736),(1574,139103322202320),(1575,139103322202328),(1576,76473745654662473696542925),(1577,708171222568765808353030750240),(1578,85768416796697),(1579,100615985504398),(1580,1558304301117038618),(1581,1035907085978312785),(1582,1058448728715903115),(1583,4464548965583262318617),(1584,1842004685268148230),(1585,1824007878944710662),(1586,123709890822301),(1587,13429788193594314203180),(1588,986403780672577695),(1589,102816485294234),(1590,1139540463198052540),(1592,1139531114798727325),(1593,1049465718582927530),(1594,792729752825897095),(1595,1085463728873414798),(1596,1058449279075868826),(1597,1085463729074946190),(1599,120960977551507),(1600,8633913992795529773222),(1601,1085463728604979342),(1602,102815008792718),(1603,1630361895557619754),(1604,74962403921718345498804402),(1605,1135030259722166361),(1606,1058470171877130378),(1607,1085486820698218641),(1608,139102986313901),(1609,1049465169229701254),(1610,1630362445917298730),(1611,1040428282691272873),(1612,103366643761299),(1613,1085497266528559277),(1614,96218677100583),(1615,1139531116342476954),(1616,35063091988392191936053318),(1617,1103514961828012178),(1618,83022926962826),(1619,103366643671194),(1621,15975159617400802197518),(1622,1008921229120831632),(1623,1135011021960085660),(1624,1135011021960126620),(1625,98416425255046),(1626,114852675792886373519163437),(1627,8929066404873044705419),(1629,13651113095329869160503),(1630,129204025663563),(1631,1612416766616289318),(1632,1878064824006098994),(1633,4722645732437975711782),(1634,11437499272096421175334),(1635,83572548182049),(1637,986404327542382734),(1638,1139531115805270173),(1639,73148092670419289255329931),(1640,133055739748498),(1641,11585118260682304167978),(1642,9298140864396686942298),(1645,1121528814205796553),(1646,129207784546474),(1647,86871082655759),(1648,183625354706958),(1649,13577380161131920097297),(1650,3800389597394148646926),(1651,9298140851200600817696),(1652,1008885488952279121),(1653,76471457997153916479946886),(1654,1540279456575709215),(1655,1058469622188712090),(1656,106390195055573522660458525),(1657,1085496717980573866),(1658,67707520536664406315245599),(1659,1504264404458881038),(1660,12323506031599903391758),(1661,10603585551),(1662,17531121683048928624328710),(1663,96217938968711),(1664,96217938993287),(1665,120407194804371),(1666,711653962940539014),(1667,846779545692659851),(1668,8744598960837414461610),(1669,126454440976414),(1670,9335169527061367193780),(1671,1062978719843836079),(1672,213862662881379),(1674,911171626797153476288197296158),(1675,842272098110234792),(1676,842260551761551502),(1677,1139543212648366256),(1679,96217938935951),(1680,1504264404861067278),(1681,986399381686542483),(1682,1892406),(1683,842273747646120104),(1684,1058465771481809034),(1685,1884231),(1686,1990727),(1687,842274846889312426),(1688,1504261105521393734),(1690,623994626140594960057253593254),(1691,1058470170803527819),(1692,986391685037899935),(1693,103366643671179),(1694,73146911988722732079726738),(1695,1139547611231781052),(1696,96217939026059),(1697,8486321992267675230262),(1698,819734300642893839),(1699,792729753027223687),(1700,123709286916241),(1701,1139513522210095274),(1702,7674638261116592070798),(1703,102815008669830),(1705,96768768532615),(1706,806231754809622662),(1707,1085466478122492072),(1708,128657558593683),(1709,8670987648018593210506),(1710,132503232192687),(1711,933959),(1712,1058466873409249419),(1713,1053944579802652841),(1714,13577348635934797389872),(1715,396361852554657862),(1716,1121528814205984944),(1717,1139547610761617589),(1718,1139547611097473245),(1719,1085491220020134100),(1720,1139544862318485692),(1721,1139547610761887925),(1722,4722848418613416149018),(1723,981871587366625310),(1724,11585037196439035723823),(1725,990912328639144093),(1726,1139544860908757149),(1727,1117024664621359272),(1728,13355929156955920621615),(1729,8855419025868774957083),(1730,9298249013467222335693),(1731,139104060145757),(1732,9335151509361906786461),(1733,972861642219094079),(1734,131955691233424),(1735,5132063721132225703145775495020688),(1736,1135035757280059467),(1737,132506252288153),(1738,8892344068353730928655),(1739,4243192539750364233750),(1740,128104850071694),(1741,9298280541963685331113),(1742,1139531116342124698),(1743,129758144315435),(1744,123709756252314),(1745,7969822201690302128264),(1746,871584746666182607667114770464),(1747,9187397382547679944840),(1748,716156463526068362),(1749,1504258906900520977),(1750,120406858768467),(1751,13208386729564038815782),(1752,1134986279256858705),(1753,623968933220035436399846473760),(1754,792729752087707787),(1755,1121530462130864233),(1756,824250551701291150),(1757,1499256),(1758,9664602193),(1759,96217938968721),(1760,128656887865482),(1761,114852565094406981922807837),(1762,8634089657373004750986),(1763,9150404784419448447030),(1764,1396146674501730335),(1765,13872496542763753201720),(1766,500184299868763656465291255862),(1767,1058449279075877039),(1768,1058466323049701515),(1769,6899906535768945041562),(1770,6899906541816393212043),(1771,8670811983992216232071),(1772,12618117945200270843926),(1773,139100906021032),(1774,8670987630975357599883),(1775,626472622208523650349258932401),(1776,9298240006267967250602),(1777,12359881541468409167920),(1778,120410617364555),(1779,13208413754460270772262),(1781,8080516174183870578843),(1782,11437499272096421175318),(1783,1139513522210095258),(1784,38688983814345163366719502),(1785,38688983814345163366719505),(1786,846779546028318867),(1787,981870484633411611),(1788,1008926170479853643),(1789,1085484072456224913),(1790,614085966194320428728758779936),(1791,702645114417979425),(1793,70729023428980979902242951),(1794,711654509138894875),(1795,837756402310529047),(1796,100065758928919),(1797,2744631),(1798,24181246789665060838260750),(1799,1504242962169978911),(1800,1504258905357017119),(1801,11437526291494759424041),(1802,1008893184392421391),(1803,87421510344839),(1804,93694038682141518159069203),(1805,134705208270977),(1806,10603716655),(1807,12323479010000729931790),(1808,131951059410991),(1809,109412398870107956040917039),(1811,1085463728873529489),(1812,792729753027199111),(1813,9335110967618539217053),(1815,1837537373954220104),(1817,222109000056931),(1818,846779546430816403),(1819,15089702393262884872232),(1820,1842038771873669164),(1821,842259452384067718),(1824,96217939001489),(1825,1058442681200550027),(1826,1914089222441812010),(1828,316950431165883833704062992415),(1829,27717009467),(1830,4722875442959758114848),(1831,1085496717511073962),(1832,123709554925713),(1833,123705595469969),(1834,63145347830456800377835441619514777626),(1835,1751930493697449994),(1836,9335137998015349260457),(1837,55011954670742183938793606),(1839,1049465169229701263),(1840,9335169527060629250201),(1841,12765583798204147130397),(1842,1139543212648267893),(1843,9150566911255912357917),(1844,123709823328401),(1845,4722884429816101527578),(1846,14314948153214964662301),(1847,891425031574052344718489354278),(1848,1085489020795486384),(1850,117581244339748101895807014),(1851,1121528813467566281),(1852,136904298856605),(1853,3911169165217732329512),(1854,8195009592078595304595239553302568),(1855,1139544311153205436),(1856,1139543212648169648),(1857,132506252443793),(1858,1139540463197847709),(1859,129206173704365),(1860,139104060121269),(1862,1504246260973297681),(1863,4722848421910810181674),(1864,1085494517279621265),(1865,1585388572453380128),(1867,38689869460746876731506730),(1868,123709756670109),(1869,136904298954956),(1870,7969817698090674757768),(1871,123708548259985),(1872,120407194837142),(1873,623994626214584604382704558251),(1874,9298001285247925452954),(1875,106394622792077815088644128),(1876,3288653839),(1877,1612345298024587311),(1878,27202970903268690162237455),(1879,1121528813870096557),(1880,576514083516579862),(1882,819741997224288271),(1883,86871619592215),(1884,981863890114265169),(1885,824254950418817166),(1887,1139543211641364653),(1888,1085481872895901865),(1889,1062978719373934731),(1890,16106922065),(1891,9664061455),(1892,9335137998015349203089),(1893,200662080110598),(1894,117580801518802893183246351),(1895,38688983814345163366719510),(1896,1612413468081053743),(1898,72846488503905427805044880),(1899,981884780364947479),(1900,225330477396380492665574211590),(1902,134702188298408),(1903,8080633257327412322444),(1904,6789217056979600720008),(1906,1504255606821888014),(1907,8633913992243559088167),(1908,1139514621117661341),(1910,13651108582384392953911),(1912,1612416766615937071),(1913,9298244509318241558704),(1915,1824007880823758854),(1916,103912170799132),(1917,38690238458685344386269246),(1918,986403780672307293),(1919,34759679815749979865169926),(1922,98967926169768),(1923,128105185681579),(1924,108203104088588605979025455),(1929,9298275989428407902297),(1931,38690090848697359949873208),(1932,1035911484024823897),(1933,1134990677303369817),(1934,1103514962096447634),(1935,76171219020334484220641449),(1936,14905478146905801613352),(1937,1080950778497736734),(1941,940872213253382008009491488797),(1943,9335142502161846821044),(1944,702645111263797276),(1945,120407194738827),(1948,911198831170329092483483123760),(1949,626472622208528145703354466485),(1950,8633778846318163615771),(1951,8634085101539662078048),(1952,8929210522808490254475),(1953,1085497266528452713),(1954,1085497264380387409),(1955,11585118260681968443421),(1956,233653133770766),(1957,8707921668563799457930),(1958,8043618171438351753274),(1959,120407194714246),(1961,1013431426891325585),(1962,123709756219537),(1963,1085491220020142233),(1964,132506252443801),(1965,12618608894186114187286),(1966,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a052c1510011 0x3340a3895d129a 0x15b464340a380b2 0x22ac45088a7019b) (w 0x1e4456287b90cf2 0x137472182210482 0x15240e082a7114a 0x308424683aa8217)) (q (w 0x54607f8d8b191e 0x229c457856d1df5 0x34423081511156 0x70427982d719d6) (w 0x34c07f88a50a92 0x5464ae88eb0012 0x42c0a8879102dd 0x13402c80a305d6))) (q (q (w 0x71c40c410b8cf2 0x1e4406a416f9096 0x42c47b84bb0cf2 0xcc6fd40d580b2) (w 0x2140538edf0156 0x21615384dd00be 0x2574042867902a1 0x51c47585490382)) (q (w 0x13402c80a301aa 0xc443b81da814f 0xc8c2b68c29114e 0xadc3258a870c62) (w 0x3fc06882cf065e 0x25944eb816901a6 0x1e4435c88ab100e 0x7044ae80850012)))) (q (q (q (w 0x13405188eb0a92 0x3540a388a5014e 0xb6c06840a780b2 0x3fc06980a708f2) (w 0x28c02680850012 0x25742a481c111d6 0x253402c80d5028e 0x16406a814712ba)) (q (w 0x28e2378efe80b3 0xc82053c0591159 0x59466740d185f6 0xdc1f240d5800e) (w 0x3fe1158354806f 0x42e1d48417177d 0x36da0a3c31d06d1 0x1cb46f641518646))) (q (q (w 0x61e0b08ca682d3 0x140a0ddca550ac9 0x77466241c58c7e 0xb3e1918694838f) (w 0x6c216dcb1b13f5 0x37a175ca03140e 0xcbe08e812305fa 0x21fa1cac5e915d9)) (q (w 0x1afc46e44dd94a2 0x1b04584457f8d8a 0x228445388af0ba6 0x236a2fec8a91096) (w 0x13aa372c6bf0d82 0x6dc430472d827e 0x20a20dbc84b106a 0x1c7239ccdb11d1a))))) (q (q (q (q (w 0x17b40ed471d83ca 0x17b631186210b62 0x22fa3b5c41b1019 0x108452e476f9aea) (w 0x3a1c3b5478f8836 0x115c2b3476b882a 0xc9c0f083108f23 0x1f6636088a883c3)) (q (w 0x238a406c9d510d5 0x3cfc460457f8afe 0x21362e98a30907f 0x22a242bc3f11539) (w 0x247443f489b9362 0x257445148cd89ba 0x23862f48b8a91bb 0x22a2493c3a51831))) (q (q (w 0x331c451493f8d92 0x25465ba88a8929b 0x15fa4acc9ad115d 0x2da4434457f8dca) (w 0x1b9627483f110a6 0x257640f81e51029 0x33ec452871d10fd 0xb4c68b498f9c3a)) (q (w 0x26b60ea8f1e9333 0xd924d8cbbb1875 0x31d24ccc3671332 0x18c12649d583f6) (w 0xa947144a3180be 0x2eec71d89b09563 0x20fe41f88c69363 0x1c823ecc7d9115d)))) (q (q (q (w 0x2064710844500e6 0x1d2c3e247219152 0x2ad66bb88688e97 0x2aee2f4849b14b9) (w 0x1f4255fc5b10c39 0x216a39ecdc30e7a 0x1dcc256485b8036 0x382475b885c9613)) (q (w 0x7944ba84ac9637 0x22aa4bac6bb01da 0xdd46bc4b2f8ce2 0x22bc453884b111e) (w 0x2d3e4b384ae9693 0xda5b4c3b5095d 0x5c1f240378786 0x186c2b343c3803e))) (q (q (w 0xa2c00e82008c37 0x299e1008a66974b 0x2eee1448e5f0515 0x159a5e4c071034d) (w 0x2042174c079ce2 0x10d428485589833 0x31be2828a4c9877 0x69263ac9b5085d)) (q (w 0x55c6e94c7d825a 0x121405d8748991f 0x32e62fa8c9a9953 0x7d42d68337174d) (w 0x1b1c25d880083eb 0x2e9e04081a89003 0x6a2663c183015d 0x23463d4cc99236)))))) (q (q (q (q (q (w 0x158c4e3811c999f 0x31760ae8c5c938f 0x289266bc0071b69 0x1bcc0d34cd98486) (w 0x344e115835699d7 0x31723ffc7ff0b99 0x356c4cd831d863a 0x1f2c218499b9432)) (q (w 0x67e0cd819f0c06 0x1dec218819d0c05 0x12bc3b8876d1292 0x6c4430419d833e) (w 0x25242188069033a 0x180c09383f10ee2 0xed4257876d0ef6 0x21820cfc5b909c2))) (q (q (w 0x291c30147cb95c2 0x1a4218875d0ef6 0x67443080e10f96 0xed42dc83f109c2) (w 0x28641a0419f833e 0x26523e5c2430b9e 0x6cc0d78123002e 0x36ea523c1fd0206)) (q (w 0x267452388350982 0x229c1f384b10f96 0xc7400447cb87e2 0x26aa18ec1070212) (w 0x1ae433c88ab1a56 0x212c093850d0cf6 0x26760b088a10296 0x26ae4528d211151)))) (q (q (q (w 0x22a2523cc331141 0x20d40748323136e 0x279268ec86103fa 0xa9c40c81bd0342) (w 0xcd44568d1d051a 0x223c4e188a5124a 0x7f441a80e9009e 0x13c447838d10c2)) (q (w 0xcd41c641a19386 0x223c0d084c1115a 0x20d449289c3009e 0x19ec69541a183fa) (w 0x34760de8834871b 0x22a2699c77b09dd 0x265c41282a31b7a 0x10bc1f888a70486))) (q (q (w 0x270c027888f0862 0x37746ad4d51924a 0x12bc0cd86031432 0x1d743af877b12ca) (w 0x11ac27088611aa2 0x270c0f686791156 0x66e027888f124a 0x245445383f10339)) (q (w 0x21841c6819b00d2 0x19e4455846b09c2 0x223c49289c303da 0xd7c247419b809e) (w 0x11144bc419d85ae 0x206445484c100e2 0x41475d82a5106a 0x270c430801b1aa6))))) (q (q (q (q (w 0x276a6a8c0e1124a 0x226bac1630192 0x19d44568d751aa2 0x9041c6819d0642) (w 0x24944e181ed0cf2 0x66c450804f111e 0x20643d38d208337 0x15b4151806915b6)) (q (w 0x2294144828f115a 0x22a41c6867b0cea 0x22ac453819b104a 0x24944e181ed0cf2) (w 0x18442e883168337 0x111421789a50f9a 0xa8c454838d1032 0x265c41280690522))) (q (q (w 0x1aec0cd8243122a 0x270c0f6804f111e 0x9d40ed419b924a 0x13c4478dd502a6) (w 0x223c6ed8362833b 0x19ec4524275809e 0x5944a788a0862f 0xda4456836b024e)) (q (w 0x19d442588af06c6 0x13c447819d04ea 0x18d45b684ee833b 0x229c2b683f108d6) (w 0x59402d88a10b9e 0x19ec2bc88a5024e 0x904455819d056e 0x66c4e1804f111e)))) (q (q (q (w 0x28cc554405b924a 0x22942b6886108d6 0x223a13ac9250cf6 0x22a21c6c04f01aa) (w 0xf9c02b8a9d18f6 0x22bc3ee87bd071a 0x9b449888a70ada 0xc1bc8cb11a4e)) (q (w 0xb241208dd3033a 0x2294027888f0336 0x22ac49289c30cf6 0x18c43258dba871b) (w 0x15b413a88a1071a 0x32c41368931114e 0x374c1bc88af1096 0x2294001805b0592))) (q (q (w 0x67469382b70cf6 0x24944e182411156 0x19e4027888f0336 0x11ac0cf405b924a) (w 0x67e6ad88a7033b 0x7e445282758af2 0x24944e1804f111e 0xb2645584e100b6)) (q (w 0x2454453819d062d 0x270c027888f0036 0x229a1c6c8ab124a 0x19ec452819d09e6) (w 0xb241c68009018a 0x13c44786791156 0xe3602d89251386 0x249419086790591))))))) (q (q (q (q (q (q (w 0x9d445542c9871a 0x19ec45282c905b2 0x270c027888f09c2 0x22ba13ac05b124a) (w 0x111469088a71bc6 0x206445485cb1a1a 0xa4413382a104d2 0xa3c14480690112)) (q (w 0xb5c69380091a2e 0x66c1908675059a 0x2294027888f00b6 0x24944e1867b0af2) (w 0x16d43d288a884d3 0xa041b588a7115a 0x9dc33a88af046e 0x58c47a836906f2))) (q (q (w 0x7740fb800905ae 0x16c0cd88ab04d2 0x13c44782751142 0x24944e1867b114a) (w 0x35d20cdc9250cf2 0x3382134c16304ee 0x187440c843300e2 0x22a42cb85d1054e)) (q (w 0x1ef456d85850b82 0x12b43b889490f52 0x22b4110856d0982 0x216c6a988a51a56) (w 0x20d4453867b0cea 0x7dc00d8105122a 0x19e445582690012 0x9d4450819b01c2)))) (q (q (q (w 0x2184027888f00b6 0x31ba02dc9251386 0x2924311419b86d6 0x22a43b884330f52) (w 0x34ac4db84ad12f2 0x90c14188a70ada 0xc8c4e1804f111e 0x3a433c88ab114a)) (q (w 0x19d445684c110c2 0x68403481fd106a 0x16c49283190cf6 0x7f44928675068a) (w 0x13c44789c300b6 0x68669584ae80b7 0x67a134c96b14d1 0x67e027888f09c2))) (q (q (w 0x9a213ac64b115d 0x13a2134cdd90c96 0x9de3b6877b07e2 0x13c44781070681) (w 0xd0444742c980b6 0xd1633c8319809e 0x240ce80d51141 0xc7445382c90212)) (q (w 0x16c027888f0632 0xc641a283171156 0x67402e8146833b 0xb240848009132a) (w 0x16c027888f0632 0x223c0b081af033b 0xb26450805b009e 0xc760ce81af00b5))))) (q (q (q (q (w 0x10cc22185651145 0x33844bb8c00871b 0x158c45284b10f4b 0x13c44783410cf6) (w 0x6ba1c6c38d0592 0x13c4478341133a 0x6741c688a300b6 0xc6633d8318871b)) (q (w 0x223c0d78b551329 0x6743d3c05b009e 0x216e027888f0682 0x23d60ce81b300b5) (w 0x216c40c838d00d2 0x23d4046819e871b 0xb2402d88a50af2 0x19dc452419f8c4e))) (q (q (w 0xe341a288aa90b7 0x23d63258a68871b 0x21d476387cb0861 0x22940cf8d2b1802) (w 0x16c027888f0632 0x1df44b2877f1292 0xd14455846b09d6 0xe34282831d024e)) (q (w 0x6741a087a70592 0x2a2a02dc04f111e 0x2d3c0d4419d88d6 0x11642298b62833f) (w 0x4fc0978ef88593 0xc76219842a8633 0x13ba1a0c0710859 0xbec359434588d6)))) (q (q (q (w 0xce619c887e871b 0x13a23d3cecb0bcd 0x1dec235844f0fca 0x22942588c010eda) (w 0x2f044508bf10b52 0x298c3ec8b2f0c4e 0x17223e5ca7d12b2 0x16a42bc87cb07ce)) (q (w 0x2cbc3138bf10bd6 0x29f43ec895914c6 0x30cc07688728f97 0x2cbc26c88350962) (w 0x1f9413b8a7d12b2 0x1f2c4538a63089e 0x25643ec8b2f08d6 0x332c23e427794fa))) (q (q (w 0x9dc0dd88a08f97 0x1f64531844f09aa 0x21ca0ddca7d12b2 0xdd43c186e3145e) (w 0x22bc425813506ee 0x22844ac8b2f08d6 0x941f24277911e 0x29f2012c2010032)) (q (w 0x21821bbc1bb0ace 0x49c07080f9035e 0x1dec4b284eb095e 0x11ac43f875d0ebe) (w 0x228433a83b519c2 0x14143398a55114a 0x11542198959165e 0x21d23c1c7d914fa)))))) (q (q (q (q (q (w 0x1e0c2b147e584fa 0x1a41bb81bb14fa 0xa2c121827690e7 0x18643c18ec710ea) (w 0x319452a857915da 0x2cbc31385050ce6 0x1154227845b12b2 0x21cc53e87d906ee)) (q (w 0x10ac5b284ae84ef 0x1ccc39a89490ee6 0x6ec13b85628e67 0x29542b1427794fa) (w 0xddc22a81bb0e6b 0x158a3c1ca7d0fb2 0x1d743bd84e90a0a 0x228423583f11a62))) (q (q (w 0x29f44ac8b2f0f06 0x229c1bb84330376 0x19cc45241bb84ee 0x25640dd83b504ef) (w 0x1c463a8bc88377 0x24fc45143778d76 0x22ac397887e8f07 0x21d4397c8a5114e)) (q (w 0x35ac5f186b08fb3 0x11ac34748738376 0x16c4439493188c2 0xcf419d81da929f) (w 0xc440a8860e92b3 0x1c6c38b87310f9a 0x21d447281e504f2 0xbcc5fb41518d76)))) (q (q (q (w 0x19c4397888f0c1f 0x1c5e191867f0cea 0x1eac38dcba50511 0x180433a871710ea) (w 0x25e609a89a092d7 0x1ad450f8cb903b5 0x358c3ec49978376 0x69a3ecc323111e)) (q (w 0x26760e088611636 0xcee70d833b0d29 0x268644d84d50f05 0x21824cec6bb1339) (w 0x12aa4dbc1c1034a 0x35e479e496792ce 0x2dbc3b849c3916a 0xed45a88c010ba2))) (q (q (w 0x89c3d34a338ada 0x122c3ed47a7845e 0x1eec4eb84e51822 0x12c451947db8b7e) (w 0x26bc4508b2f0f06 0x25ec6288c4a9467 0x24a47558d4494fb 0x1f043dd89730fe6)) (q (w 0xaac1528875031a 0x22ac2b683470f06 0x2aa614888a7114a 0x1e4007846f168d) (w 0x24a413c84a915ca 0x1eec4b989650fe6 0x1aec115818d0f82 0x1e0c30089af0cfe))))) (q (q (q (q (w 0x229c455856d068e 0x6ca0c6c8a5076a 0x1f060708b1b16b2 0x81c3d782270df9) (w 0x16142c58ae50b82 0x12b43b887a90f7a 0x2aa40ed82e50f82 0x1e0c300867f0cea)) (q (w 0x136c45388ab0ada 0x63443a88a5076a 0x12c41e28291135e 0x274c66d85d10bea) (w 0x229c519867114fa 0x22943c189af0376 0x6343488934831b 0x6363c189af0376))) (q (q (w 0x24d455f869310e5 0x1e0c4d781bb0bd2 0x1874349894e8d23 0x2cba439c783135e) (w 0x26bc25888a116a2 0x1ebc11286fc929f 0x162c57285c1040e 0x8963d487bd0b0a)) (q (w 0x2c6c69c8b131321 0x8943b884ad01c2 0xadc243422590ea 0x1ebc110871506c6) (w 0x1ef44fa8ae50b82 0x12b43b8876d0f52 0x1a5c17282250f82 0x1e0c300867f0962)))) (q (q (q (w 0x6ec33a83c5076a 0x26bc33888ab0ada 0x17406a4225914e 0x2fdc1528715849a) (w 0x2f74356822503b6 0x17d42e886750ce2 0x6ec3c185f309a6 0x2f72112c3a7135e)) (q (w 0x274a32ec65d0d52 0x17444a78a7d044a 0x223c34888a710e6 0x26bc0dd88a5031a) (w 0x6364d786730f06 0x1c62112c671135d 0x1a4635d81e50586 0x6ec47486191885))) (q (q (w 0x1c660c689af0f06 0x22ac3d2c7a51141 0x35a456e82c9114a 0x10cc3c189af0376) (w 0x229c4a782768f83 0x17440dd8453183e 0x23a438c89af0f82 0x2a4c0c687830962)) (q (w 0x2fb4229848d183e 0x63447487830376 0x21ce35d89b68f83 0x21cc5ab80ff111d) (w 0x18bc3f086f30dc6 0x49c1b586490ada 0x126c35788a708c2 0x32b45cf84f91816)))))))) (q (q (q (q (q (q (q (w 0x19c4455845d083a 0x1e944d781bb0f06 0x22ac6b488a50af2 0x1f0422e8671083a) (w 0x1e0c4d784b10e32 0x6341ec88e90866 0x17445a8827681ff 0x2a4c45088a70962)) (q (w 0x22ac4748453183e 0x6345f6848d0ce2 0x29e40dd89af0f06 0x1e0c0dd818d17da) (w 0x3fe07f8ec708a7 0x76a38cc673135d 0x6ec15082a51ae6 0x2f9a3d2c783135e))) (q (q (w 0x10743d2861f0d26 0x3fc43a845308ba 0x1e0c0c688e907b2 0x2f1207fc1bb135e) (w 0x3fc2ae81bb14f2 0x107650f81da831b 0x114e07f844f14c5 0x137442582c312f1)) (q (w 0xdfc1c3888f10fe 0x16540ee81f103b6 0x6ec2358d67075a 0x15ec359836b0cf6) (w 0x10cc25881bb0c4e 0x19222ec0ff0aba 0xb7c065838b000e 0x32e33b88aa80cb)))) (q (q (q (w 0x2a9430a85f508ba 0x2a4c45083f1092e 0x114c2ae8bc5091a 0x6340dd85e9114e) (w 0x33aa16fc0ff089e 0x1d944308b1b1026 0x74004842d011a 0xd64145828900d2)) (q (w 0x19e4032838505ba 0x1aec32386b31372 0x18642fa845b0866 0xfc424c8497154a) (w 0x2f142468a931142 0x3fc22788a70aba 0x6342f482df0aee 0x2d4445544538376))) (q (q (w 0x228416f88a508a6 0x229c5e2848d1526 0x6ec0c685d10bd2 0x3fc227855d0962) (w 0x10b44bb8dd8831b 0x21fc763883501da 0x2d44452867b115a 0x63443a845b0ba2)) (q (w 0x307c45383f10866 0x12c407f844f0376 0x307c54988a1170a 0x15740dd84cf09a2) (w 0x63607f88ab089e 0x180422a89b30375 0x12340c642df81fe 0x2864644418d85be))))) (q (q (q (q (w 0x6bc58d42df8c8e 0x1d7c4b284ad01c2 0x1941da87b106b6 0x12c433b8679114a) (w 0x228416f81bb1372 0x229c54986b30bea 0x125c2468499137a 0x2cbc5e28aa5183e)) (q (w 0x113c22d818d0c4e 0x3fc0dd84330aba 0x20d4076887e80cb 0x3fc0328aee831b) (w 0x97412b835486b7 0x11762948bdc88a7 0x1dec5c2850509d1 0x2d44235876d0ba2))) (q (q (w 0x117445083f11802 0x3fc25881bb114a 0x14ec5ec455d914e 0x1cdc188887e8d27) (w 0x13740c68c330eea 0x1654450867b03ba 0x15ec1ef83d508ba 0x307c2ae83ab154a)) (q (w 0x12c40dd86bb0d26 0xd6e07f88ab06b6 0x314222ec0ff14c6 0x1940dd845d0a76) (w 0x25d21adc0ff06b6 0x1942b2445d876a 0x19dc1ad455d81fe 0x1dd45db89308f83)))) (q (q (q (w 0x13740c684ad187e 0x228435d867910fe 0x21cc354861c90e7 0x1f042bb88a5076a) (w 0xf7c45088a707e2 0x257c29484d7176a 0x189c597855d0a0a 0x12c40dd806506b6)) (q (w 0x19c444d406581fe 0x19cc44d435b80ca 0x34ac6b3455d80ca 0x33f23e0c3f10962) (w 0x2a6412b800f0172 0x162c0208d970b8a 0x33e42b683b516a2 0x1ef43d489491196))) (q (q (w 0x1dec27789f50ee2 0xfc423584ab0eda 0x181c5a888a48173 0x12c42ae87c10172) (w 0xd6c455846b04e2 0x2df457f40b980ca 0x3a4430827715e6 0xd6c45580b901c2)) (q (w 0x226c26c88350962 0x2e61f8806501fe 0x21fa1adcd490ac9 0x11745798607850a) (w 0x20d42588e211d8e 0xfc407f889b09b2 0x157445280b910ea 0xeac29d835b00ca)))))) (q (q (q (q (q (w 0x226c0dd89a1099e 0x310a05cc06501fe 0x26841d5853b082e 0x6ec44d80ff099e) (w 0x19c45df435b80ca 0x133c1d5853b06b6 0x228407f89a11136 0x2e60dd80650172)) (q (w 0x6ec29d85ef1885 0x268444d84cf0756 0x3fc03280b9114e 0x2e629f856280cb) (w 0x3fe3c180650ac5 0x1e0c0328c4f0375 0x1ec42b68b2086b7 0x1e44622445d88d6))) (q (q (w 0x192422e88a6899f 0x117c56c86af0b92 0xd6c450895f0abe 0x28544548819088a) (w 0x19c44558673114a 0x6ec0328783099e 0x20bc447455d9136 0x5443b682430ef6)) (q (w 0x24fc0328697095e 0x14fc42588a91136 0x54611081bb0f06 0x24f44ac83db0d29) (w 0x17c43548151031a 0x229c2e485cf0ba2 0x157407f8505188e 0x229469588ab08d6)))) (q (q (q (w 0x19cc50a867110fe 0xd6c450889b0cea 0x1e0c2678819088a 0x3fe45481bb00ca) (w 0xed42358b250855 0x206422288a102a3 0xf9c4548065099e 0xd6c0dd87830a0a)) (q (w 0x9dc44d8b2f01fe 0x1e0c03285631136 0x9de07c837681ff 0x311206fc0df0239) (w 0x6ec4d7835b9296 0xf6e07f837780ca 0x3fc2358b2f06ed 0x346c2c689ce86ef))) (q (q (w 0x98c0ea8c911412 0x17a45b58c6d0716 0x35bc2af84131526 0x2e429484f913fe) (w 0x1940dd89af1142 0x6ec032835a8abb 0x17dc76a476d81fe 0x198c1c58cb904ce)) (q (w 0x6ec3578a1f0d6a 0x13f44ff814d1726 0x33922fbc1bb09f2 0x3a2434a47839d8e) (w 0x1f0603281bb1c36 0x21d433987831149 0xa4407f82a50f07 0x22942b6869090e7))))) (q (q (q (q (w 0x22ac45386730456 0x2c7c216469190ea 0x15ac1f3889b8c62 0x19243488a090b9a) (w 0x98443a86b11d8e 0x21cc0ed82a104ce 0x10cc22c82910586 0x19d466d8b8b10fe)) (q (w 0x1f0433888ab111e 0x22842fb897b0b5e 0xddc2ae876d0376 0x276a498c0ff08c2) (w 0xe0c69c805d047e 0x34f249fc1610a06 0x21ca4a5c00700ba 0x24d4470843308b2))) (q (q (w 0x19d443f894b13b6 0x584281893f03b6 0x16bc33887c11262 0x1db445085f712f6) (w 0x3fc23083770aba 0x289c43a49318376 0x17402b8717036a 0x6ec29884f50802)) (q (w 0x94147494f8cea 0x25ac43a8d1f0c32 0x223c3ec824f0e5e 0x140c0ad816102be) (w 0x1a5433a8323129e 0x17a435686a90ce6 0x16bc33889310bea 0x1db445085f712f6)))) (q (q (q (w 0x11841bb855d0cfe 0x3fc30080650376 0x9468f89fc86ef 0x19d43ec88750c32) (w 0x19cc34a871712d6 0x17d435686a9049e 0x16bc338867f0c02 0x15760dd89af00ca)) (q (w 0xa8435886490d21 0xa4443981db04ce 0x2e2c43f843308b2 0x15743e0867519b6) (w 0x17dc4bd85af0ce2 0x56c0dd89af01fe 0x15760b0888f02be 0x17a4397ca150b91))) (q (q (w 0x26bc07f85030aba 0x15ac44d455d8376 0x282432482c31d8e 0x984358888f10ea) (w 0x76c133893f0542 0x10cc22c887f10e6 0x24d447087c10cea 0x16bc33888ab0bd2)) (q (w 0x26bc07f85f712f6 0x21ce2ae83e70376 0x11641488ec71c19 0x8ac66d8b8b0866) (w 0x17dc4bd86bb111e 0xf9c0dd80ff135e 0x1aee43988a70aba 0x13d433886751295))))))) (q (q (q (q (q (q (w 0x76a44dc9af0bee 0x357443a4931854a 0x226c35d8b8b127f 0x10044bd85af0f82) (w 0x26bc2fb853110e6 0x1aee2ae81bb01fe 0x1aa4339894f0d29 0x157443986bb0d5a)) (q (w 0x6ec2fb897b0b5e 0x26bc07f860100ca 0x19c41d3847c8abb 0x17cc2008007135e) (w 0x1f622fbc1bb0bd2 0xbec33a81db1296 0x198c3398b370d2a 0x13dc20085f70756))) (q (q (w 0x17cc2fa867f0c02 0x26bc03286710bd2 0x65c34a44f78376 0x25ec3318b570d66) (w 0x33344d780650756 0x11fc50d41978376 0x19c42f48bdd08fa 0x17cc0cb83a7135e)) (q (w 0x65e27b81bb0bea 0x223c1da82c313f1 0x22ac5fa856d10fe 0x303c0ed88a50cea) (w 0x16bc2d885a912f6 0x17a445381970b2e 0x26bc1bb80ff0bea 0x2f9a0cbc55d0376)))) (q (q (q (w 0x16bc5b1897b0d1a 0x187a23fc1bb135e 0x16a635a84f784ce 0x6ea2fbc1bb0a62) (w 0x3a1c34845a98b52 0x2e2c43f82910542 0x13dc35886490cea 0x17dc5b185a909e2)) (q (w 0x223c0dd89af0ce2 0xa94397869089ef 0x1ac45c586490522 0x25ec27885350716) (w 0x76c33a887f111e 0x6ec3e0867109ee 0x3b1c43a45a9935e 0x10cc5f687a5085a))) (q (q (w 0xf9c4a4861d0c3e 0xe2c3198ccd0fba 0x1abc35a86490cc6 0x19d443f82c30b52) (w 0x22ac3e0888f09ee 0x15740cb847f0ce2 0x6ec4d780ff06ee 0xa443d2878289ef)) (q (w 0x187430f843317da 0x6ec357866301fe 0x11fc33a887f135e 0x16a64d7819701fe) (w 0x2f34067828306d1 0x28542e4847d0f96 0x16a4278852d0c3e 0x11fc33884f702c2))))) (q (q (q (q (w 0x3fc0dd855d032e 0xf345724197935e 0x2d441da87b10f32 0x13bc27487db0fce) (w 0x1efc3f987630f02 0x1a5c2b685bf0f76 0xfc433f80ff0c02 0x6ec4d786711156)) (q (w 0x105455f899688ff 0x6ec2e483950826 0x3d0c6504415935e 0x19240ed83b504ce) (w 0x6ec35a86af143e 0x1054453856d06ee 0x1c6445286270af2 0x3fc0cb89af165e))) (q (q (w 0x1abc324845c89e3 0x6ec278843308bb 0x105445388a51142 0x2cbc31387190af2) (w 0x13c607f8197135e 0x2294450845d0375 0x1c642bc8415114e 0x65c4d78b2f0c4e)) (q (w 0x13c42d88bad01fe 0x284222ec0ff135e 0x162c31a85510616 0x1ea44b289d7186e) (w 0x1df41da8c47187e 0x117428284e90efe 0x105445383f10ada 0x2294450867f06ee)))) (q (q (q (w 0x2cbc31387190af2 0x105607f8197135e 0x17442f4847f114d 0x228438c88a5082a) (w 0xddc07f81bb032e 0xdde02086ca832f 0x19407f835b032d 0x85c0ed41978376)) (q (w 0x161459484ee842f 0x11762fa8cda882b 0x25942778199095d 0x1ec43ae875f0ef6) (w 0xe5223fc3f1076a 0x54445544f1942a 0x13c445383f10ce2 0x10cc20d8673114a))) (q (q (w 0x3fc45083db0376 0x2cac45541518a0a 0x22942cb88a70ce2 0x54454f86231d02) (w 0x22841ed81bb0a0a 0x10520a8c0ff054e 0x4fc455846b0ada 0xfc45fa888f044a)) (q (w 0x17d445383b503b6 0x3a0445285970b62 0x6ec54f86230c42 0x65c43083db01fe) (w 0x11fc2358b2e844b 0x19cc50788a5114e 0x8942198bed0cc6 0x21d440c82a702a2)))))) (q (q (q (q (q (w 0x2184450808100e2 0x65c07f81bb0eda 0xb3c6e4415187b6 0x2fb439986150cc6) (w 0x89607c84330592 0x324c0ed8bf51c05 0x8943118e810b62 0x21fc45281dd076a)) (q (w 0x19d43398a21051a 0x1c440c82a700d2 0x544430808110ea 0x65c0dd806507b6) (w 0x16bc311422581fe 0x894296897b17da 0x1c443a8819054e 0x6ec0a888610102))) (q (q (w 0x5461ed819701fe 0x1ab438b87150495 0x76c70d87c10d2a 0xaa415588750ce6) (w 0x19c449a8601054e 0x14b41d585af0c46 0x3fc1ed85290a62 0xf5a112c1bb00ca)) (q (w 0x86434a83e50cba 0x188c49a82ad13be 0x14c429683ab0b5e 0x6ec03280ff07b6) (w 0x14b41d5845d044a 0x6ec07f83db0a62 0xa3c3dc83068433 0xdc4ce83c30dd6)))) (q (q (q (w 0x19cc01288a50ada 0x76c2e8833b0cea 0x86415282a119b6 0x24d44538623044a) (w 0x19c44558151032e 0x14c429683ab0b5e 0x14a41ed806501fe 0xed413b40258376)) (q (w 0x19d4339887f114a 0x20640cb886107b6 0xeac012843308b2 0x14c429a852d11ba) (w 0x6ec0cb80ff0a52 0xde33a83da804b 0x25242578b650861 0x3e437686ef12ca))) (q (q (w 0xdc43f4219983a 0x19cc45283b50432 0x2184012815107b6 0x23ac4514037832e) (w 0x48c0108e5a8433 0xcf4018821f024a 0x8962d886750556 0x92e0ed8e1b1af9)) (q (w 0x23744b78219044a 0x3fc03280370382 0x940dd83db032e 0x9603280250ac6) (w 0x54401bcc1d10fd 0xf6c0cb88610cea 0x22841f888a684ef 0x33842188433126a))))) (q (q (q (q (w 0xed413b86ef1292 0x16c401281510376 0x19cc45283db01fe 0x387c450427787b6) (w 0x23741128218859f 0x65c07f80650382 0x6ec1ad827707b6 0x188a112c0ff00ca)) (q (w 0x16bc22c833b1702 0x3fc03281bb16f2 0x23740e0822507b6 0x1960cb876d0432) (w 0x2374032896f0495 0x65c07f81bb0eda 0xed45a74065844a 0x21fc60e80f908d6))) (q (q (w 0x54433888ab0cea 0x22840cb886100ca 0xf6c33988a5004a 0x19623584ea804b) (w 0x12ba07fc97b0d65 0x17a424d415188d6 0x17242098aec832f 0x1dac13186b48377)) (q (w 0x201a112c5f51412 0x1612125c63113ae 0x3a425542778766 0x8ec14f43078982) (w 0xcee3b984ae853f 0x1d8c0d484a70861 0xf0e6608ac48767 0x143c27783f71db1)))) (q (q (q (w 0xedc1d7877b0a22 0xfc43ce8ac50ff2 0x10a425743db88d6 0x3a0a1fbc4ef0352) (w 0x202220ac45b180e 0x31947ac441b94da 0x4144a2447f9b26 0x9448c402d805a)) (q (w 0x68e0d186e109e3 0x62227bc5ad0c45 0x2a222a8c36b0a0a 0xf6406f455d804a) (w 0x76415740df874e 0x7c1e042af83ae 0xf6604081a48783 0x174c36088fd159d))) (q (q (w 0x17de2208aca8b53 0x257a30ac0cf05c1 0x1a36734865d9d3e 0x267a348c07312e1) (w 0x23f22f7c5ef07f6 0x199453d46bb804a 0x2aac35846eb83b2 0x90c504471586fe)) (q (w 0x16541e983c08e2f 0x16b40f884f7051a 0x187c68488028783 0x16b6194890287a7) (w 0x37a20dc3f10835 0x3d409440df87ba 0xd8a38cc1a5034e 0x2412397c365146e))))))))) (q (q (q (q (q (q (q (q (w 0x9435e47338a16 0x1d7e1f3842c8ebb 0x180a1e9cea307a5 0x11ac3f546039382) (w 0x1db644088870ed7 0x218c434876b10d9 0x1df656d88a48ed7 0x10c006822713d9)) (q (w 0x1b8455c81a506aa 0x13c56289531232 0x12cc25c87528eff 0x1e663b087b08f07) (w 0x10f621e84370ea5 0x1e9633b857b0b29 0x1eee361851d1209 0x1efe1478a250401))) (q (q (w 0x13c23e0c3b51585 0x9440347cb8ee6 0x1f6e01289068fb3 0x36fa3eec0250f81) (w 0x192c402486d81c2 0x21ce22a8a54900b 0x226e2b981e70b15 0x30c218dc31b06d1)) (q (w 0x16c56248eb95ce 0x91c5d84945804a 0x19bc27e494b98ba 0x19c431c863706ca) (w 0x9b43568a948c73 0x253e32586308cdf 0x273a4acc0251589 0xd5a4b5c1d50bea)))) (q (q (q (w 0xef42ca49758586 0x25de3608918877b 0x276a4bcc2a5192d 0x265e0038163151a) (w 0x15924cec02f0241 0xf8452d499f8a7e 0x30524d0c11b023e 0x341a268c4d109ae)) (q (w 0xf9c5af49af848e 0x3e45a78c1c9367 0x20946ab8288936f 0x15b412549c1859a) (w 0x273e61784aa8497 0x22f24efcd1510d5 0x12f440749cb9396 0x2a246d684aa901f))) (q (q (w 0x3a6a4fcc80712ca 0x5424fecc651622 0x10640284151876a 0x14ec1c185f880a3) (w 0x9402d89188833 0x3d6a508cb090bf3 0x91c3ff4a218ee6 0x21ee43d88648fff)) (q (w 0x208e4118ce91181 0x31f23f8c6c70fe1 0x1114217491b9236 0x28ce0388814944f) (w 0x248e0c789231991 0x12f451bc0ed0959 0x29b623084a894b7 0x23bc4568a691069))))) (q (q (q (q (w 0x228253ec0250dda 0x229c45288ab0fbe 0x229412588aa9513 0xf02125c025114e) (w 0x76458a43c1854a 0x23e625d88f8951b 0x3fe1d3866301fd 0x29b2331c4bb0aad)) (q (w 0x34646d44a6d876a 0x6d254fc1b5152b 0x2aa60b0808f0212 0x125e2b1849711fd) (w 0x209a47fc8f10369 0x367446e4acb80e2 0x2b665b08430959f 0x206256dc3851755))) (q (q (w 0x6e642588610372 0x33c256ec23f19e5 0x14c45ec4ae78d86 0x7d615581f48a63) (w 0x245a11cc239199d 0x13c63e4917872e 0x2bce3648bf295df 0x42a02cc6c700b1)) (q (w 0x1afc47a410b8842 0x2bfe0038d7491eb 0x3b3a584cab31b09 0xe943c7404f809e) (w 0x29e01280a68f1f 0x1342134c6bf04d1 0x15fc41e44d189b2 0x20f635f89408aff)))) (q (q (q (w 0x252a1ccc3990e31 0x16c1254719800e 0x233601288cc8497 0x1ffa390c05b0e41) (w 0x19fc02c47ff977a 0x1b163628f1680b3 0x20121cbc3970e39 0x5947a046bf8d7e)) (q (w 0x1b263648e4c8e3b 0x212158c0250561 0x944c7408582aa 0x233602d88cc900b) (w 0x191a3ffc9af0ffd 0x1c44db46398c72 0x4045a54647876a 0x1fc625d87f09283))) (q (q (w 0x2da24a5c37f03b5 0x2f5c216498f81f2 0x2c7e1b98cb4962b 0xa72590c3e70639) (w 0x189214ec6ff0e46 0x307c54945b38b66 0x31345e2844f091a 0x186630c81ba889f)) (q (w 0x241c78d87bb1e61 0x2ca63b08d20964b 0x3362595c761059d 0x26e40ed4b37940e) (w 0x2cde59b8d5a968f 0x1872576c5ff15d9 0x17ac0dd86211e0e 0xe144d841bb99ba)))))) (q (q (q (q (q (w 0x187609f87ea8bd7 0x1fae00280070121 0x21ee492887b1209 0x10b2492cd911175) (w 0x26c662c83f10326 0x1692165c2e70595 0x6ec1ca42e79c0a 0x246437083d88377)) (q (w 0x21ee43d886487b3 0x228440c8df3111d 0x2d2e02d8861004a 0x140a5a7c6611af9) (w 0x24825a8c4ff19a2 0x131626284cb0656 0x219a265c627142d 0x228a490c88501f2))) (q (q (w 0x110444c416f82de 0x2d5e7058dc8942f 0x1c3e21584090e1d 0x12ac25483b51241) (w 0x156c21d8e2e96b3 0x3cc4f64b5f8aae 0x36825b0c32701f6 0xeb42544b6582ae)) (q (w 0x24e620889388953 0x115e73c845713f9 0x297a4fec1fb051d 0x297e29f80b914ee) (w 0xb9c3fd877b1ca9 0xb9e70288fd158a 0x1d6a39ec2c30e79 0x44c257475b8b32)))) (q (q (q (w 0x33925b4c46b186e 0x22b25b6c073052e 0x9445488a51872 0x20be417884a96df) (w 0x22a440c844516dd 0x2e061f8842c96fb 0xbf609182fd0239 0x22440978e051091)) (q (w 0x1fdc3014ba59bee 0x1b841d94603804a 0x1b8457b88148767 0x1fde55c891901f2) (w 0x2a8a40ac22b0b49 0x32ea5d5c07700fa 0x27d44a98a2f141a 0x2ec6235898e941b))) (q (q (w 0x16fa5dbc2a51cb1 0x229c1f888090f7a 0x34ca5dec0251142 0xfc44a285f90766) (w 0x158a1d9c08100b6 0x7644c38675143a 0x8fc3ff8f4a978b 0x14a41c184190be2)) (q (w 0x7647974419978a 0x275c54447ff8706 0xadc02d8025100e 0x10643ff826506c6) (w 0x19ec1c18bc50a52 0xe4c2b342658cf2 0x130441643939afe 0x3884514441990de))))) (q (q (q (q (w 0xe323ffc8a91032 0x1e41cb438d85fe 0x3cc70c482d8452 0x101c20785be9453) (w 0x8341028586881f 0x2f362a08e7e978b 0x2f6641a8c551145 0x241a5f1cd43110d)) (q (w 0x3d243774be78976 0x2fc65e4844300e2 0x1f5a5f9c22b122d 0x39047138d0101fa) (w 0x1d8c21847d79b7e 0x16c012876097eb 0x1fcc77886229803 0x10cc4b888070522))) (q (q (w 0x3004513842f1152 0x302e1da805b004a 0x16c0128d2b156d 0xf9c0348677181f) (w 0x8841cb887e982b 0x19dc45285cf0cf2 0x140c23c8d1f10ea 0x30560348025182a)) (q (w 0x15d460783e70389 0x21fa0e2c069182a 0x15ac75585758cf2 0x201c1f387f31592) (w 0x21d4012857d181e 0x14c047885b00b6 0x714034896102c2 0x15d46058818838b)))) (q (q (q (w 0x1a4047808710ea 0x2462605c677114a 0x10c421f8ae90676 0x8d63888234887f) (w 0x94c09e8c63027e 0x15d41cb89711246 0x3e42ba4711804a 0x1a42dc800b0e22)) (q (w 0x229443a8c0b10c2 0x3382388c8a10cee 0x21fc07c8761087e 0x22440c8d2b0cf2) (w 0x16c01280690e22 0x218433b88a50016 0x17e221fc8a11816 0x1a40d287118dc2))) (q (q (w 0x3056605886100b6 0x155a617c9b70ae9 0x1bcc3c681a70946 0x14142188765134a) (w 0x118428184fd07ce 0x1a460a8127185e 0x302c430805b004a 0x1d9633b843f1a56)) (q (w 0x140c4d2c3e7181d 0x2b5261cc069182b 0x16c0128c3f9016 0x49c4b485749887) (w 0x229462184611872 0x1c14560457590c2 0x29541f289830b2e 0x13e42198407079a))))))) (q (q (q (q (q (q (w 0x1fcc4a483e719c2 0x49c37686ef15fa 0x128c2418c39034e 0x16e4313806908c2) (w 0x2294430801700b6 0x1d942ba84b11146 0x19dc605843f1a56 0x1a46958c2f003e)) (q (w 0x15d633b8c0b10c2 0x29540db84d7065d 0x6a2376c5250a56 0x1dc4379894915b2) (w 0x30fa3b2c4ad0eea 0x20d45528adf08c2 0x158c258876501d2 0x16c0128d2b0dda))) (q (q (w 0x1d9633b88a510c2 0x2b524b4c05b0f95 0x13e467084610aa6 0x303c48c83e70ec6) (w 0x228c452805b004a 0x5c33b843f0eca 0x302c03480050036 0x16c012880b0aea)) (q (w 0x48c19c88ac9017 0x12bc25884bb01f2 0xccc0ed433995aa 0x33d44d0802d0552) (w 0x5fc0be84331d8a 0xf9c3b1850319c2 0x16c0128c0f1232 0x5f629988a3114a)))) (q (q (q (w 0x48c670832316ad 0x79425684b10aa6 0x11840be887f01f2 0x21d440589690672) (w 0x237410c80891a56 0x15d43b288a30382 0x22946058861087e 0x1400d80170cee)) (q (w 0x14c052417d80d2 0x5fe49585a0814b 0x2960be80a51871 0x10d42a98b070f05) (w 0x1d8c3b98ce115aa 0x1a435e89190de6 0xfc430805b004a 0x246b0852b1146))) (q (q (w 0x5f4052846108f2 0x3382052c57d038a 0x1bbc1fc8949080e 0xce60968aef15fa) (w 0x1bb421fc03314a9 0x1d6419c81b911ba 0x3c407b88350db2 0x4b40cf80e101d2)) (q (w 0x212c43084e100b6 0x23747a981b6833f 0x29d443f89b70372 0x1184695819f111e) (w 0x15402b850309fe 0x16e40348007007e 0x2942be81c510c2 0x2423c8c14807f))))) (q (q (q (q (w 0x15f40be8069007e 0x16c012891a807f 0x47219cc88f033f 0x2b7c5528563087e) (w 0x24419c88dd036e 0x314425886100d2 0x2423c81630182 0x5f4052803f00a6)) (q (w 0x303a01fc85b038a 0x29645088a707e2 0x3062f48b710729 0x38e44f184a50621) (w 0x1ea42c385730f42 0x71635e87371012 0xce60b786cd0381 0x243a21fc59f035d))) (q (q (w 0x20642bac05b004a 0x206423f8d1c8b3f 0x229c1f38b3a8ddb 0x20244a48b81085a) (w 0x16c0128071088a 0x34ac51346ef9032 0x1bbc404894900e2 0x22a402d80251032)) (q (w 0x228429f853d0dda 0x14f60dc81c10a56 0x241a377c50b1001 0x1b320e4c4430392) (w 0x164a3acc14d1c2e 0x4722c9c8a91c42 0x11ac66a4765891a 0x12aa405c6350c62)))) (q (q (q (w 0xccc770485b8ee6 0xb8e33c82e2920f 0xc823b2c4930ec9 0xa8414442e385c6) (w 0x1cd2487c1f7046e 0x32bc63c47359d3e 0x75c15a491b8b42 0x26de32487f0856b)) (q (w 0x38ca314c6290b95 0x8ac494891700ea 0x1d41cb8570922f 0xa5436981d30e0a) (w 0x8ac71189170526 0x113e294844e8ae3 0x245e22280731701 0x1cca560cf191179))) (q (q (w 0x18c2fd46c38d86 0x2c446a48a5f0a72 0x373a29cc53f0aca 0x17ee12186291bc2) (w 0x2b9a314cb33035d 0x29547ac47338976 0x39dc52a4a5f9b26 0x4aa56ccb670a4e)) (q (w 0x301c2b24adf8a6a 0x2ae405b84ee95cf 0x2ae648c87810272 0x2bbe1da84bb0959) (w 0x2bf6010801b1229 0xc4259dc05b0345 0x16442a24b578652 0x2dc622087ba8a8b)))))) (q (q (q (q (q (w 0x283a51bc4c1146d 0x13d450f4c07958e 0x65e4708196943f 0x126e5c5849b0c41) (w 0x10aa24fc667093d 0x3c41fb466789c6 0x26e419043f788da 0x1408281f705c6)) (q (w 0x7dc0fc80589817 0x65e0cb8e8083f3 0x16522a2c5450511 0x7ec6eb4c158c2e) (w 0x8ec1508544985f 0x30e630b8bba8a8b 0x284261fc13f0351 0x4d44254c438982))) (q (q (w 0x2a661f38a98988b 0x88427f819b06cd 0x174c54e85c107ce 0xafc23486348337) (w 0x1f0c3e286cb0e9a 0x82c30285e716fe 0xf2c022801104b6 0x25cc6d7827f1986)) (q (w 0x27d440487a90d7a 0x15b4747840b158a 0x5d40b98a52857f 0x1d361ba87fc88d3) (w 0x34c22d4c64b0b51 0x9434847618ec2 0x1f0e2b688568d23 0x1b0636083750e7d)))) (q (q (q (w 0x17a45da8a7909bd 0x154c574842a89bf 0xed43e084af0972 0x1f0648c87730ec6) (w 0x13ae2a684a309d5 0x2a4403f83b7085d 0x154c259854d09d2 0x14244c147c58972)) (q (w 0x2cc27545098a0e 0xed456a87c5095e 0x338403f87c089d7 0x1e0427585530946) (w 0x13ae48c87630ee6 0x2ba2333c6670aa9 0x3b3421883f11136 0x10d42a789830e0a))) (q (q (w 0x251c3d486670876 0x16c2fc88090f02 0x199e1da846308d6 0x15c2382c22b1c91) (w 0x1ef416182b90582 0x1af4404870512e6 0x25d458e83c28ae3 0x40406f46bd8586)) (q (w 0x22f44118b6c8f8b 0x215e441881d1182 0x226e1da844312fd 0x22e22adc6c70ab5) (w 0x12bc23588370982 0x113c1ad46c7895a 0xd6c4af8f56889f 0x39c41a49199b26))))) (q (q (q (q (w 0x29e629484fc81cf 0x2b22316c62d165d 0x14145064ac984e2 0x30fe0408c3e941b) (w 0x1712038c0711a41 0x1c1a117c22f07ea 0x11145b645c582be 0x1fe434c8bf88e0f)) (q (w 0x16c40487bd0b7e 0x76a5b6c02507e2 0x90c6358cd91446 0x312e4c584dc988f) (w 0x22a2612cc251155 0x313e45788a70b52 0x31460db8f550371 0x32f44534c5591ba))) (q (q (w 0x144c1738b5b09da 0x23f43fd8c551142 0x88402d8ac50ef6 0x1a3445783750b4a) (w 0x4b446e81b70372 0xb9e012884b10c2 0x15862b08433170d 0x25243bd89b1114d)) (q (w 0x26c60128809158a 0xa440348a0b10e9 0x2dbc4478ce11832 0x252417388a51a56) (w 0x19dc47e88090f9a 0x159c28284331362 0x2284338805b1cd2 0x23740dc81b70e6a)))) (q (q (q (w 0x21fa338c861004a 0x9433c8d2d159a 0x19c633884b110c2 0x4f45c68b170861) (w 0x1b9462c83f10326 0x25244038965114e 0x16c562877b1012 0x2ebc3c74677804a)) (q (w 0x2a9420284210cee 0x39a42b384b109b2 0x297c450851308b6 0x1a34457884b0ce2) (w 0x218446e81b70372 0xf6601283d8880b 0x2442173c2e7111d 0x11ac77d4421804a))) (q (q (w 0xfcc2774671804a 0x4e41fb4677827a 0x19e63be88a887ef 0x3064372cb430859) (w 0xa843e747358102 0x1ce039895c8efb 0x22aa169c2d31155 0x198445542d585aa)) (q (w 0x19b6313866c8cc3 0x15ea3c7c92b1155 0x18ec455457b8c4e 0x191632288aa8c77) (w 0x22aa31fc63f1155 0x189c17046418c82 0x155e012855685c3 0x1a2232fc65f1155)))))))) (q (q (q (q (q (q (q (w 0x943454689804a 0x1a1601286848d17 0x22aa343c0250d0d 0x189c23e447588ea) (w 0x11e623c88aa88fb 0x1842321c6431155 0x943054611804a 0x1a9e01286a68c17)) (q (w 0x1a8a306c0250c19 0x942ac46a3804a 0x155601285548ab3 0x19f2352c0250d49) (w 0x18dc455467d8c4e 0xb6616c88aa8c6f 0x184a16ec2dd1155 0x944e84613804a))) (q (q (w 0x201e3138a348f9f 0x28722bcc6270af1 0x944bf48fd8c4e 0x2476012891c9223) (w 0x22aa3a3c0250e8d 0x94566492b937a 0x26c63138a2c92ff 0x240a3cec0250f39)) (q (w 0x945bb4903804a 0x20260128808937b 0x2e423fcc0250ff1 0x941ab49d1804a) (w 0x282e0128b3086af 0x2efa50ec62717b9 0x189c5ef4a2d8c4e 0x2b163138bc0946b)))) (q (q (q (w 0x2e12566c0251805 0x947254b178c4e 0x2d0e3138cb69663 0xc523f4c0250fd1) (w 0x9458743158c4e 0x24260128908961f 0x338a5adc02517f1 0x944824b77804a)) (q (w 0x26a631389a8920b 0x34325c2cd3f1155 0x189c6184b878c4e 0x2ebe3138dde9723) (w 0x1cfa534c02514d1 0x9455b473f804a 0x2efe3138e60956f 0x28fa5e0c0251ca9))) (q (q (w 0x940e74a3f804a 0x2f760128e96839f 0x25c25efc0251985 0x943504971804a) (w 0xe6e012839a8d43 0x3ac22d2c0250b49 0x946154bf9804a 0x30ae0128da49807)) (q (w 0x23ea618c0251cd5 0x189c2bf48fb804a 0x230e31388c28aff 0x3cea631c6271b1d) (w 0x9443c4c6d8c4e 0x278e01289e290f3 0x2c2242ac02510a9 0x189c38e4b098c4e))))) (q (q (q (q (w 0x136012804c8e3b 0x13a3bcc6270ef1 0x189c085404f804a 0x14c631385308217) (w 0xe5a06ac62701a9 0x943904397804a 0x26664cc88aa8e43 0x1a4a545c0251515)) (q (w 0x9461d46938c4e 0x676012819c9877 0x123a53aca751155 0x189c307448f8c4e) (w 0x2fde3138bf68c1f 0x328a16fc2df1155 0x944ba4c6f8c4e 0x1dfe012877e92eb))) (q (q (w 0x3a3a1edc02507b5 0x9420d4c75804a 0x1dae313876a8837 0x1e6238cc6270e31) (w 0x943314799804a 0x27e601289f88cc7 0x2b0a491c0251245 0x189c5444ac3804a)) (q (w 0x92e313824a9513 0x277a592c0251649 0x189c5d949df804a 0x125e31384969767) (w 0x36ca268c62709a1 0x941e14c7b804a 0x18e631c88aa8787 0x2c7a594c0251651)))) (q (q (q (w 0x189c5464b1f804a 0x2d463138b50951b 0x1fda595c0251655 0x189c30147f7804a) (w 0x17ae2f588aa8c07 0x1d6a5a7cb4f1155 0x94689475b804a 0x16b601285ac98fb)) (q (w 0x2d7a644c0251be1 0x9443d4b5f804a 0x20b6012882c90f7 0x20525e6cbcd1155) (w 0xfc4554815804a 0x1dbe012876e807f 0x3c720bfc17f1155 0x189c30a4c918c4e))) (q (q (w 0x72601281c88c2b 0x22aa29ec53d1155 0x9455c417d82fa 0x71601281c49573) (w 0xafa5f3c02517cd 0x943b042bf804a 0x1f0601287c08ec3 0x199a275c02509d5)) (q (w 0x943824667804a 0x15c601285708e0b 0x23aa35ec0250d79 0x9444d48eb8c4e) (w 0x226e62488aa804b 0x22aa313c62717b5 0x23943f24405880a 0xc4c39887d88fcb)))))) (q (q (q (q (q (w 0x2f6e73388c49157 0x312645280cd1141 0x872461c05b1185 0x1aec3fd421d83aa) (w 0xdd45e083549927 0x24121aac1350a26 0x9143df4bc18886 0x19a2046c003011a)) (q (w 0x17ce35a86b30be6 0x19a6404856d1c89 0x92a359c41b110d 0x21fa3dfc87f0586) (w 0x328645288a71e12 0x240a651c2c318f9 0x6a2656c2df0c92 0x14ec6104cb580fa))) (q (q (w 0x32de09a819c9843 0x1e32660c51d0e99 0x3ccc0044cc38d76 0x13e42468a2c9993) (w 0x332e0478874891b 0x192c52989390d45 0xeac20f80dc9273 0x107e3e58c3281bb)) (q (w 0x26823e5cd9f0b49 0xcfa24ec3a9093a 0x46432d433f85f6 0x36e0198c6501b6) (w 0x2f5a08cc14d1b41 0x12ec2ae465b8a56 0x22b402d89a19146 0x14d428282a902de)))) (q (q (q (w 0x1ea44044c658a52 0x17d46328b8a999f 0x10cc4004b8b92f6 0x3346065896a98cb) (w 0x2e2c35a8cd584ce 0x2b1a5c5cb2f0bea 0x336a606cc0d04ce 0x21d266ec9050866)) (q (w 0x1a4614882a10d22 0x11745f6881d0936 0x1aac2968cdd117a 0x14142948c0d12f6) (w 0x3012355c05b0bea 0x5bc3554c0588b2 0x17d44bd85af180a 0x1aae33985350a52))) (q (q (w 0x30c431981270a01 0x32e4209888f0586 0x16c3ec89d70c92 0x1ad41b585af16c6) (w 0x261c5c58ebf0bea 0x1ad4133861f0d56 0x229a280c5f50d56 0x21d444782c3147e)) (q (w 0xdac2bc8b270ef2 0x2e2c28089a90706 0x1aae63988748c67 0xdac16188a7147e) (w 0x17d4319861f04c6 0x2e2c28089a904ce 0x14044d48383111e 0x16342e5497b9716))))) (q (q (q (q (w 0x98c319861f12f6 0x2e2c28089a904ce 0x29fc48145018bea 0x18ce48e82c3113a) (w 0x26a44d88389124d 0xf0a44ec3a70bea 0x18cc53f84a30586 0xd6c02d88ad1206)) (q (w 0x141440088a28c67 0xaa43108433130e 0x17d46c4816f115a 0x18cc324835b00b6) (w 0x18ce280835b113a 0xf7c31282671351 0x23a424a8c210756 0x18cc47e89870bea))) (q (q (w 0xe0c5c343df83b2 0x17d41ef849583b2 0x1a4406588bc87bf 0x23bc34484bb103a) (w 0x1ac4324805b0fb2 0x334445683df0bea 0xaa4668463387be 0xeaa319c3df0c66)) (q (w 0x12c4481453b8a76 0x18cc45689eb0ace 0x1ac4324865f00b6 0xf7c66a83df0bea) (w 0x18452c826e87bf 0x1862fa82a90106 0x2004452809d12e1 0xa8440c88ad10ea)))) (q (q (q (w 0x32c28282910552 0x228c4d486b50936 0x17d402d8a511232 0x2364632426f87be) (w 0x246445688a31936 0x16c1c485010bea 0x9be13783df14a2 0x229473184eb0ccd)) (q (w 0xf7e02d88a11096 0x30c444b8a3f1385 0x223c59785790586 0x389c43a875d0dc6) (w 0xdac02d850102de 0xe0c13183891d5e 0x35b45b3426384de 0x13ac13188dc89d7))) (q (q (w 0x22131c26f0712 0x197e4c58633982e 0x197c44783df1145 0x23743eb806110ea) (w 0x25643bd88091292 0xaa46b48bd900b6 0x1404137826302de 0x16bc60240618bea)) (q (w 0xf7c5bc896e87bf 0x340443a43df8bea 0xf0a333c0090cbf 0x1ac4324889d88d6) (w 0x247c44782c31142 0x16c03083df0382 0x17d41318b850a02 0x18613784eb04de))))))) (q (q (q (q (w 0x98e1c485f51d09 0x9be4b7845d16f1 0x22c445f87b11179 0x30440489051292) (w 0xe242fa8b850af2 0x9bc21986730a0a 0x98c02d80610a02 0x1bc4b8426392de)) (q (w 0x141429f89a080df 0x1841c485f50d6a 0x18613188ad00b6 0x2f9c131cbdb10b1) (w 0x8dc38d426f920a 0x8941ca41d583aa 0x321c1108bf6844b 0x229c1c1856d114e))) (q (q (w 0xc1411288a1111e 0x20243de857903b2 0x1fe21c4c50100b6 0x1ad428288b3137e) (w 0xe2444a88c90706 0x140402d85f5044a 0x19243df42258af2 0x8841b58a090d62)) (q (w 0x228409a89751862 0x15e428085f5060a 0x896030884b044a 0x22821c4c6731351) (w 0xdac5178395988a 0x1b8c11280610712 0x223c02d85010eba 0x17d41128673092a)))) (q (q (w 0x1845978cd100c3 0x22943488818844b 0x18406582250552 0x89676380a480c3) (w 0x15521c4c5e10d4d 0x4c18643df888e 0x38420f4013861e 0x226c6d18c290962)) (w 0xc3e1c380331d12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,6288274916705013683695291581448232),(18,3800466176728681857041),(22,824251650810216583),(27,1288129551133827086),(28,55616786497414924738887814),(29,68009751991583457846370444),(31,129207314276466),(38,9150666050926625734753),(39,409860003831472150),(40,111611974221965),(44,1035928528602734689),(45,63),(48,139104395567159),(50,1558308699163549722),(54,1504258905759424519),(55,3800277003555106447377),(56,1504264404861181969),(57,8486322008206566809615),(58,1823983689688825871),(66,72845861093901949281116299),(70,8671005642625087955083),(73,648596970684858415),(81,4243124977508542398470),(82,128658297274382),(83,1117019163707097185),(92,139103322177693),(96,9335137998015014084826),(101,1892466),(102,13355960682153648021546),(104,6973693518111768363158),(106,986399381619040371),(109,8301741982433435328649),(110,544757698065646726459652522136),(111,63173790476715710720688274),(115,83566574952471),(127,1139547609620979900),(133,130306826412147),(140,123709756268701),(148,1841989291971141638),(149,990912328102273181),(162,27202970889757340920266758),(163,842273747041992855),(168,1540294301392265238),(179,981871590655615111),(180,13909362977973501091862),(181,986375739971616902),(183,123155772473377),(190,129202213937266),(191,71031291772857637833588850),(194,1058470171944280203),(195,120409141239967),(198,12215058455),(200,856757874586225719177231212575),(203,1139543212648005808),(205,7708211984171665776226566818062434),(206,517964540789899290),(207,265729972281516046),(208,188031924060182),(209,279240771163602966),(213,716157013214765191),(219,86871888822305),(220,86871888756769),(221,9335137998015014060212),(223,79171347030041),(224,123155906691105),(226,20106885893416393068258079256806260774),(227,11437733490063571353655),(228,436897546527514641),(231,111234457600773039487164461),(233,222104838832168),(234,8486344547104082747565),(240,93696215596104448922165270),(250,8892371075658583056529),(252,824254950284402785),(254,12416393279),(255,824246153319104646),(267,101716906614956),(268,123155906756641),(270,9298244509315087335593),(274,1053968771272802351),(279,1630361895557357579),(281,32038452888361113923944458),(282,14905446625006609326090),(284,1085463729074856075),(292,76473450479738993033724076),(293,1053968764427460658),(303,128452353101016640017219596),(305,9150593986733705986141),(306,1139534413333717165),(308,37783396492986988106031126),(309,136905037275306),(311,614085967374930066594666627104),(313,6494001589552519897103),(314,138546586230899),(315,1612345848116297801),(322,1499250),(334,4132304886632550826000),(335,1058442131310518414),(343,131953543487662),(344,95668115079190),(345,128658296430691),(346,131953543487632),(351,20605366681673887102344423472401563686),(356,76473745654671269923790993),(357,34456525938062699905761286),(359,12323479010009252757518),(361,102816485367922),(362,99517816004722),(364,102816619585650),(365,916142128071627735384957280306),(366,102816350888050),(367,9150684067525970772082),(368,819754100241612915),(369,56221839838157080735432850),(371,102265185861665),(373,129207784169611),(377,102816753819818),(382,972877035583225992),(387,1540297598517370905),(391,42041622513071031753830153023895855166),(394,9150688572223633391731),(395,1499238),(396,851248505401106459),(397,842273747042099354),(398,183632468197446),(407,65289816381322892860866696),(412,1008926722719072289),(413,235850747658262),(415,1116996623853338792),(416,1504246260973166609),(417,120410080493651),(418,1558308699096301594),(424,1414163272303001642),(425,1414163272303001626),(426,940939013525403961419945697309),(427,32438948806682),(429,139104395993304),(432,102816082550923),(443,1751915099662180358),(444,6936818045462168944774),(452,14020088496555383291949),(454,139102986379445),(456,8043492070650799120522),(457,1117024664621424808),(458,119857236893723),(459,463901001343385614),(460,123623216840921568749264910),(461,25840670990358),(465,220457719136328),(472,8276050094276458852959615952977930),(473,481935191062077466),(477,138548934877277),(478,8560329705973458714759),(480,1085494518957334697),(481,522480784197009458),(489,76171219020335034714685615),(491,132506990485703),(492,279249017567961114),(493,4612203991214515011615),(495,12987016787981905887309),(502,110016824868412173400244235),(507,104584702257691366313418771),(511,121510666264714),(514,86871888511009),(519,1630361895557537869),(522,132506252083345),(524,1116979579207753758),(525,486447589735514154),(526,1139540462862172328),(527,517963990832758806),(528,508963937866727472),(540,224308023345251),(542,224307956056145),(543,716158662482149510),(551,139104395993307),(552,136904298954897),(553,1414190210337841178),(555,136904298438801),(564,114852565094406978030247963),(570,120410819158130),(572,120410684416114),(573,119861331779730),(574,116562393710707),(575,132506251927705),(579,921139219441970303187357696050),(582,990912329109028979),(583,8634062599486658658419),(587,1103505618529640563),(589,1139543212715114672),(590,995412627986522262),(591,75263749811297729922900116),(596,188029843734610),(610,4464512927989814886425),(613,15235211379),(615,139103322177681),(616,9335110970919087186035),(617,136903761952921),(622,136351656902713),(623,9335169526511544508568),(632,3506238),(633,71031291808897980798419078),(635,1085494517749383337),(644,1747449987975569480),(653,1837521980522823709),(664,9335169526510470668403),(668,76473413581746696365514897),(669,1139534415615656136),(670,8154172528493234233375),(674,1085496718316134573),(675,1135030815786868892),(680,707149813825380413),(683,1585320401323098144),(684,1585320401323032608),(685,12987052816778656350240),(686,436899747295903776),(688,7627097202852137012845863269965865),(696,309519165923631669388991914015),(698,62129386676241),(700,15436898419),(701,15705333875),(703,931007081019907696403256574008),(713,111230030490288337657135151),(719,79172421353519),(720,1058448728716075162),(722,32989308600346),(724,37783396492999086156791868),(726,4464634531777159290905),(729,8892393607402762928297),(730,623996742093032377854448730280),(731,136354475475033),(738,120408268595339),(754,1080987619922960528),(757,9334894770645156020338),(758,9187564045424129376432),(759,9335110967619747274927),(761,9335137989766931775669),(763,4612194984015662923824),(764,428),(765,9298240006267967332527),(766,9298240005717674393659),(769,1053962167290150938),(771,933942),(773,1657386792527921232),(774,1657386792527921200),(775,6936818046562150465651),(776,1657386792527724592),(777,1657386792259289136),(778,950359589014364275),(780,8892389113699881328817),(781,1085495618402189489),(782,12765628834200420835359),(787,70730240963617894016606323),(788,100615985512586),(790,136895842115635),(793,716156463190515850),(795,16443400306),(796,68312389427989571186147442),(797,134705409581170),(798,76473708738656327737770163),(799,15235440754),(800,15235178610),(801,14161436786),(802,124808731189362),(803,3800398604592329515025),(813,1013430323218956363),(814,1139534415615172753),(815,87421443170350),(816,139104664068210),(817,1585333595798208544),(819,716156463190458414),(820,4243237584543737692202),(821,986391133134340230),(822,1117027411990839411),(823,130307833176253),(824,4612231017210795745342),(827,1558295504352436235),(828,13208949747138566045766),(830,136354878374003),(833,111830102944381927290249266),(834,1693419988130267224),(835,1693419988130267192),(836,1693419988130136120),(837,1693419987324829752),(838,139103321661585),(839,1099002567986659442),(841,9335169526510873321587),(848,7707625169460437423097580949741640),(849,1711436585663037500),(850,1711436585662906428),(851,1711436585126035516),(853,1049465718582886446),(857,70728875548737428693368874),(860,12281716825),(861,3383358),(862,544759810254353795049513738282),(863,4612231017211466842174),(864,4612194957624229470234),(865,4612122917624391122976),(866,4464621029226359275576),(867,103372308143979643743551510),(868,508960090112901152),(869,213856219643910),(870,120407194837134),(871,216055242899462),(872,218254266155014),(873,213308745809960),(874,34456525915544702910005266),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,1896072624640409638),(879,3481903),(880,3514655),(881,3547451),(882,100948663623589305155469326),(883,96768164479022),(884,3383583),(885,9335174029561348718773),(886,8892344039765488967711),(887,4612231007314721243198),(888,4427475311459307946008),(889,3547423),(893,3318049),(894,216057524879400),(895,218256548134952),(896,220455571390504),(897,216059672625224),(898,37782879731931553494065183),(899,508963386433069073),(901,3350823),(902,3186987),(903,826975986208353579167042306118),(904,287),(905,3350827),(906,1139540460647653546),(907,9335137998015013806255),(908,71031291804385585078034547),(909,8486322025807343861928),(910,986391132329042035),(911,2744623),(912,1080943082385825830),(914,37783396502006285545832488),(915,17531416866987303042629638),(916,1288059732145463313),(917,1085468127255666827),(918,12765561280206010277919),(919,8633923006042299809964),(920,3449143),(921,12987070844371908952093),(922,100948663623589303544963090),(923,3547447),(924,100954603745421208274419759),(926,37783396492986988307603485),(927,32989308665882),(928,87421509361679),(930,1135030266030686301),(931,544969643463688217),(932,3099395317538511470598),(933,2990435),(934,37783396492987538264776733),(935,3285347),(936,222656742391880),(937,224306009833544),(938,4427691501835755511848),(940,120407194837127),(941,4464621029225822289934),(942,3539006),(943,183632065593358),(944,481935193276989502),(945,3514703),(946,959382729375531144),(947,186372858675272),(948,186368428949510),(949,104580717454763507585368090),(950,104580717454776701725098010),(951,70730425021196976469295130),(953,3514711),(956,626472622171607639805522198643),(957,3416411),(958,1085496714558021798),(959,2170366398229017461856369264246802),(960,3514715),(961,224306882355276),(962,37480131907821365445066780),(963,3318109),(965,4612122917624927993888),(967,842271545871089778),(968,123709555286161),(969,34155991763778151360233489),(970,986403780672577675),(972,481941791085035582),(973,222659225526348),(974,3357676757271211130911),(977,716158662213771398),(978,1053969871657287846),(979,2515296122368783587787465577086982),(980,3481959),(981,101716571013289),(987,1117016416606290072),(988,3416427),(989,4612122911575868964893),(990,3481963),(991,8634112154473709068347),(992,31133418933288654067646470),(993,109412398879118454434881627),(994,517519691585268614672229220487),(997,8707921659758041849882),(999,279240771163570190),(1000,11585118278274758623261),(1001,1585329197751697440),(1002,17833685210871661313736710),(1003,1085463728135282833),(1004,3440702),(1005,436897547735777312),(1006,56630754918422),(1007,13651108587333000847410),(1010,91280319496422626523660302),(1012,7626493056676983223126425174900808),(1013,86871284777103),(1015,119860794843274),(1016,4464634536726974890016),(1017,3449191),(1019,6715263395263626338330),(1020,481935743771099198),(1022,4612231017210392854588),(1023,13577884581334025592879),(1024,544988887400448062),(1025,9298244509318241452204),(1026,1035927980456927274),(1027,134704335569011),(1028,3473470),(1029,111834936455217595212906546),(1030,8855491084563197567006),(1031,684626314707804176),(1033,711654513233231905),(1034,481918149437284378),(1041,131956428898385),(1042,1085468127255675049),(1046,463903200903553035),(1047,104580237560175722542923835),(1054,309521584070576447957808676896),(1055,9298240005718076661856),(1062,109412398870107955571154991),(1063,9150593952648576835612),(1066,72541305245629223711473726),(1067,72544035688058038629695535),(1069,235851150409750),(1078,96217938927639),(1081,1085491220087267537),(1083,9150670557278186627245),(1084,871585959134110364018242494496),(1085,623989487689330235919275655198),(1086,1612345848115945519),(1099,76473450479738993235148974),(1102,522480784800989234),(1109,279253416822489110),(1121,623996741465770981068261556284),(1126,1116992773346967574),(1132,119857237205085),(1134,123155906789409),(1135,1504264404861722638),(1136,1139543212648112304),(1138,95667176218673),(1139,1504264404458881094),(1141,626472622134709627167687671923),(1142,1139544860908814445),(1143,3449209),(1144,103366643605651),(1145,1657386792527921249),(1146,13872514559911175585817),(1147,842258351462817825),(1148,13872496542763753201761),(1149,2515318406800869481697668424515616),(1151,6936818032266620067982),(1152,36573880323514957748928556),(1153,544999332492329016),(1154,436899746759032864),(1155,6752323568832181616776),(1156,4243233078742872473638),(1157,4464634545523806371902),(1158,990912328639144083),(1159,8892172917275381571719),(1160,3579064711052024610838),(1161,61147003124512628533347499552801423432),(1162,1058448728514674830),(1163,12322934006825852723217),(1164,139104395993241),(1165,76170997447705630625464474),(1166,279253966913945622),(1167,139100771573917),(1168,1035927980457377815),(1169,247715023680618510),(1170,1135035763588563019),(1172,11142315338119512449038),(1173,1139540463198052466),(1174,14020088512500382261301),(1175,4237642543515028428393852329292736487647207468),(1176,1085466478122492076),(1177,121504357154906),(1178,1139543212648366288),(1179,123709823869082),(1180,63140865400600210088290008187105935388),(1181,1139543212648317130),(1182,123709018415257),(1183,132503232192558),(1184,788217356300263559),(1185,1139513522008596634),(1186,416),(1187,3514721),(1188,3481935),(1189,1139514622124327080),(1190,123155504037921),(1191,13651153631026661310514),(1192,1080917243057602622),(1193,3416379),(1194,8264992611671437213754),(1195,102814874558598),(1197,87421711769734),(1198,8486322008206566809616),(1199,139103322218696),(1200,120407194820742),(1201,2810167),(1202,3449175),(1203,157785824837654),(1204,343),(1205,9335169526511208628397),(1206,2066283061724913590298),(1207,1139543211641249949),(1208,463901001410535438),(1209,3547439),(1210,517946396431958042),(1211,235303877877822),(1212,1085494515534741673),(1214,1117015865104736310),(1215,48383209693215),(1216,3416445),(1217,213310893555784),(1218,87421510311982),(1220,87421711753363),(1221,102815008759955),(1222,188031924109334),(1223,1540287702912917535),(1224,986391133402873998),(1225,842269349062525062),(1226,102815008776326),(1227,1053962721878720659),(1228,6936818041063652671602),(1229,8670951602178875580575),(1230,65289410679054060817121415),(1231,139103322112157),(1233,1116992773347287094),(1234,15436701710),(1235,2892111),(1236,9335169526508390031475),(1237,1504334232372256782),(1238,9298244509318174343337),(1239,1058449279075737739),(1240,9335169523761758765171),(1241,120402764980251),(1242,2744607),(1243,9039449585005080543264),(1244,139102986346675),(1245,9150422813660022513722),(1246,931039717331005828323848421448),(1248,72844680538322124993282214),(1250,13208413754460270542886),(1251,68010047157495888950247560),(1252,8633787858466026315806),(1253,8634112177563386011744),(1254,8265123215508995563547),(1255,4280162587441778540566),(1256,931043344219167655751412547668),(1257,132505715417264),(1258,1040428282691068039),(1259,3449203),(1260,74962293182675219765354664),(1261,1053962723422060682),(1262,94018915745931),(1263,111230030553349177599197214),(1264,8486484158686758821927),(1265,544992735422562360),(1266,102816753819802),(1267,100615985512601),(1268,8633918497494601515146),(1269,132506252378321),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,102815008792726),(1273,9298275992726473170974),(1274,3416435),(1275,91277847263391892178780174),(1276,66194370657973196384632854),(1277,13651153631026661179442),(1278,1040427732599685255),(1279,990912328639144095),(1280,13208332681418425950255),(1281,129207784136843),(1282,8892393616199057277072),(1283,129207784038539),(1284,1139543212648317098),(1285,940939013525403965817992208413),(1286,1032518461565267796311451033626),(1287,1139544862318485724),(1288,5906153494),(1289,788217355763310730),(1290,2040035),(1291,1080966171660525626),(1292,1859767),(1293,116009148301459),(1294,8634067138824843657331),(1295,9335115471219240378523),(1296,15828342363011576168470),(1297,842269349196808334),(1298,96218677321870),(1299,1504264402646474766),(1300,11437260581316103290899),(1301,8633913992245169840270),(1302,990912328773484659),(1304,8633859946850014077069),(1305,819734300642762767),(1306,76473450479734596463829107),(1307,1540297597712261145),(1308,716156463526002822),(1309,87421443301514),(1310,1062963873080549393),(1311,481918149437308975),(1312,1085497268072218825),(1313,986391134678106271),(1314,6862977020473640075402),(1315,1540350927046377494),(1316,1612416766616289350),(1317,842273747645841542),(1318,14020088508102268911676),(1319,990912328102043782),(1321,14020088512500852293692),(1322,123709890977992),(1323,85770296074299),(1325,1540284403572727833),(1326,9150670557827942711496),(1327,132506252435609),(1328,851282596235452572),(1329,136904298930380),(1330,102261762416683),(1331,569507430690109528331179393158),(1332,1693419988129873945),(1333,1058442130840871051),(1334,188030649163864),(1335,87421510361227),(1336,15101264077),(1337,136354543018136),(1338,842273747041992818),(1339,15101296841),(1340,1139534415481421978),(1341,9335151511563211866284),(1342,1292669442698674232),(1344,1139544861244612796),(1345,10551816850933027127321),(1346,123709823754385),(1347,4612231017210124419128),(1348,13651644583316340760626),(1349,414381199000584218),(1350,9334894774494520754291),(1351,4612122917624525439038),(1352,3357685765020355543046),(1353,1053963273782313164),(1354,6899798440030898339978),(1355,986391685037965471),(1356,7505387883296789250697935456788507),(1357,4169401060405654667278),(1358,13356005721448725102666),(1359,6899798440580788371594),(1360,10551947470167238508575),(1361,3357681261970483920902),(1362,123709622419609),(1363,132502963167313),(1364,8080516178032161185927),(1365,134702725243050),(1366,10551803340134145040406),(1367,13208413755560453562471),(1368,1085463728806281351),(1369,1139539913509396685),(1370,1053962170175938590),(1371,40686628356110),(1372,3357640721874572009491),(1373,76473708761182573486997692),(1374,1585333595798052896),(1375,1121528814205796521),(1376,1035951069798907993),(1377,48383209750550),(1378,1058469622188712051),(1379,9335137990317962666160),(1380,8670987639222432776239),(1381,1116971880478400527),(1382,517970588104065086),(1383,76472823218374094898806817),(1384,129206173646947),(1385,8264857502583775559738),(1386,188023401283666),(1387,1288059732145463322),(1388,136905372737755),(1389,1139531114798792861),(1390,1085496717980688557),(1391,1139531115805499549),(1392,10671472663),(1393,12765561280205473407007),(1394,891425031574052344718489616454),(1395,132506252345520),(1396,409873200857022470),(1397,1396146674501828639),(1398,76171182131347190468673708),(1399,1540297599927197718),(1400,98416962257043),(1401,1585329197751664672),(1402,1504264404861722698),(1403,10551816850933027127313),(1404,10551947467966671740957),(1405,34156102417206701061283857),(1406,1058448728514551943),(1407,1053962721878532243),(1408,9298244509318241714380),(1409,9335151511563212128465),(1410,9335151511563212128460),(1411,123623216872446766140735498),(1412,1058470171944525939),(1413,378344154905853962),(1414,3911169165215450349574),(1415,481935193276923918),(1416,123708816728209),(1417,1053937981860438159),(1418,12323415953562860650510),(1419,9335169523761758806131),(1420,981886983818403975),(1421,100066162573335),(1422,120960976576539),(1423,14020088509751536082989),(1424,183632469254214),(1425,4243161010154053894150),(1426,76168082704473110430072864),(1427,9335169526511208620205),(1428,508963386902585358),(1429,8634112174262502014990),(1430,120408805466259),(1431,2039922),(1432,3383355),(1433,100615985488010),(1434,129207784521837),(1435,8670987648018593210537),(1436,9298240006267967611082),(1437,17594266632214),(1438,1540284404378034201),(1439,792729753094414482),(1440,3357685765020288434182),(1441,6899902034917157068915),(1442,4464548965584470523936),(1443,1139531664017686696),(1444,94909975052706117683920943),(1445,981886983952531488),(1446,200666509836360),(1447,1139531664151781490),(1448,986399379404505203),(1449,123709018415241),(1450,100615985438855),(1451,93696215411453014768295958),(1452,12618608874397790568530),(1453,522480785270915134),(1454,76473745650166570851860680),(1455,15054128499941815549984),(1456,36572109219893505184423946),(1457,9335174027361318961352),(1458,123709756498077),(1460,12618090910406958063641),(1461,1139543212648267957),(1462,4612203991214985011282),(1463,13577920662914648899632),(1464,4612194978515755728925),(1465,25390246441282633329664010),(1466,508960090381549630),(1467,1657386792259026961),(1468,139103053611165),(1469,76473450484245341574242449),(1470,13577920662914649423920),(1471,37480832969660159670714408),(1472,1504261105521393678),(1473,132503232192657),(1475,9335169523759611019379),(1476,114852565094406983399596124),(1478,1540414696908734471),(1479,7708187196958688130282974519984208),(1480,626472622134709627167352127603),(1481,9335137999114123043026),(1482,183624683593798),(1483,15090940898555117887506),(1484,103375628089504463544025158),(1485,15906463915),(1486,990912328638914717),(1487,1085496717980950733),(1488,6937411063155642406598052764287007),(1489,1630361895557636173),(1490,8043618172539943247899),(1491,10551816859179364335638),(1492,76473192009122789901680778),(1493,3357681261970484092943),(1494,132506990739537),(1495,626472622134709627167352168563),(1496,12618090917005437100063),(1497,6899902032168378056819),(1498,1139543212648243401),(1499,9335137998015349252265),(1500,1085497267132694729),(1501,8597218666330316988586),(1502,1053962166820683838),(1503,9335169517714377220211),(1504,436899745550827537),(1505,123709823746201),(1506,1612345298024603689),(1507,9664471121),(1508,10551816850933027094545),(1509,27506161787046753481187346),(1510,1139527816330846322),(1511,76171182131347189529133243),(1512,13577366650333038387277),(1513,1657393389933232205),(1514,9298244509318174744777),(1515,120960977158219),(1516,123155772538913),(1518,4243233078743140909098),(1519,279249568330498086),(1520,65289816507438526236926088),(1521,8634112154473641828406),(1522,121510733349021),(1523,544988886594994208),(1524,120960977551443),(1525,1540294299177181203),(1526,132505379938449),(1527,1585335794821406800),(1528,31133418802667772065267729),(1529,91277847448039477437923375),(1530,235850210787342),(1531,6936818044912748806259),(1532,53331213156374),(1533,7969817691493336531089),(1534,9335137998015416770772),(1535,100615985537171),(1536,335),(1537,106394770402078996147478560),(1539,76473561187229983072297136),(1540,130306826453197),(1541,626464157661498782072014315655),(1543,15435644942),(1544,921139219441970303187357958226),(1545,986399382491603098),(1546,72846525428928118129041574),(1547,87421443252359),(1548,1504246260704862239),(1549,13208413748962376736809),(1550,1288059732145463310),(1551,1139543212648243404),(1553,1117020815726682324),(1554,842266599142613106),(1555,8117553796212002873523),(1557,106394622395774242019573792),(1558,2103172047373022330904),(1559,8671010148973494280327),(1560,517946946456313882),(1561,1540294300586934294),(1562,716158662482223246),(1563,1540294300586934342),(1564,72846525437937515333279914),(1565,1585320401255899168),(1566,100615985512595),(1567,86441553689123016774246422),(1568,139104932864145),(1569,66525151305750),(1571,1058448728514576526),(1572,13356478657134496407594),(1573,9150427333756485525561),(1574,139103322202320),(1575,76171182126785859567468604),(1576,1013430323286081569),(1577,708171222568765808353030750240),(1578,120407127719969),(1579,100615985504398),(1580,1558304301117038618),(1581,1035907085978312785),(1582,1058448728715944075),(1583,4464548965583262318617),(1584,1842004685268148230),(1585,5132063720527209363977608889499763),(1587,13429788193594314203180),(1588,986403780672577695),(1589,102816485294234),(1590,626472622171535567917967384691),(1591,1103481976277581939),(1592,1139531114798727325),(1594,481939041164967978),(1595,1085463728873414798),(1596,1058449279075868826),(1597,76168082668444313947979808),(1598,481917599077490714),(1599,120960977551507),(1600,8633913992795529773222),(1601,1085463728604979342),(1602,102815008792718),(1603,1630361895557619754),(1604,3357586677029776121870),(1605,1135030259722166361),(1606,1058470171877130378),(1607,8080516178031825715357),(1608,1103484175300837491),(1609,3121214),(1610,1630362445917298730),(1611,1040428282691272873),(1612,103366643761299),(1614,96218677100583),(1615,1139531116342476954),(1616,108207494967663784778072111),(1617,4243233054552609906714),(1618,83022926962826),(1619,103366643671194),(1620,28110587807869520008265734),(1621,15975159617400802197518),(1622,5030617001119172938764076362219576),(1623,1135011021960085660),(1624,1135011021960126620),(1625,98416425255046),(1626,10551816850382935736327),(1627,4243165518150855254045),(1629,13651113095329869160503),(1630,129204025663563),(1631,1612416766616289318),(1632,37783396492990287043846173),(1633,2891838),(1634,11437499272096421175334),(1635,66800826230520022209536136),(1636,986375739367628934),(1637,87420772081710),(1638,1139531115805270173),(1639,2940990),(1641,11585118260682304167978),(1643,96768768565387),(1644,1058448728514699406),(1645,1121528814205796553),(1647,86871082655759),(1648,183625354706958),(1651,9298140851200600817696),(1654,1540279456575709215),(1655,1058469622188712090),(1658,67707520536664406315245599),(1659,1504264404458881038),(1661,10603585551),(1662,17531121683048928624328710),(1663,96217938968711),(1664,96217938993287),(1665,120407194804371),(1666,711653962940539014),(1669,126454440976414),(1671,1062978719843836079),(1672,213862662881379),(1679,96217938935951),(1681,986399381686542483),(1682,1892406),(1683,842273747646120104),(1684,1058465771481809034),(1685,1884231),(1687,842274846889312426),(1690,623994626140594960057253593254),(1691,1058470170803527819),(1693,103366643671179),(1696,96217939026059),(1699,792729753027223687),(1700,123709286916241),(1701,1139513522210095274),(1702,7674638261116592070798),(1703,102815008669830),(1705,96768768532615),(1706,806231754809622662),(1708,128657558593683),(1709,8670987648018593210506),(1711,933959),(1712,1058466873409249419),(1714,13577348635934797389872),(1719,1085491220020134100),(1720,1139544862318485692),(1725,990912328639144093),(1728,13355929156955920621615),(1729,8855419025868774957083),(1731,139104060145757),(1734,131955691233424),(1737,132506252288153),(1738,8892344068353730928655),(1740,128104850071694),(1741,9298280541963685331113),(1742,1139531116342124698),(1744,123709756252314),(1745,7969822201690302128264),(1747,9187397382547679944840),(1748,716156463526068362),(1749,1504258906900520977),(1751,13208386729564038815782),(1756,824250551701291150),(1757,1499256),(1759,96217938968721),(1760,128656887865482),(1761,114852565094406981922807837),(1762,8634089657373004750986),(1763,9150404784419448447030),(1764,1396146674501730335),(1765,13872496542763753201720),(1766,500184299868763656465291255862),(1768,1058466323049701515),(1771,8670811983992216232071),(1772,12618117945200270843926),(1773,139100906021032),(1776,9298240006267967250602),(1778,120410617364555),(1779,13208413754460270772262),(1781,8080516174183870578843),(1782,11437499272096421175318),(1783,1139513522210095258),(1786,846779546028318867),(1788,1008926170479853643),(1790,614085966194320428728758779936),(1791,702645114417979425),(1795,837756402310529047),(1798,24181246789665060838260750),(1799,1504242962169978911),(1800,1504258905357017119),(1801,11437526291494759424041),(1802,1008893184392421391),(1808,131951059410991),(1811,1085463728873529489),(1812,792729753027199111),(1813,9335110967618539217053),(1818,846779546430816403),(1819,15089702393262884872232),(1820,1842038771873669164),(1824,96217939001489),(1825,1058442681200550027),(1831,1085496717511073962),(1832,123709554925713),(1833,123705595469969),(1835,1751930493697449994),(1842,1139543212648267893),(1844,123709823328401),(1846,14314948153214964662301),(1847,891425031574052344718489354278),(1850,117581244339748101895807014),(1853,3911169165217732329512),(1854,8195009592078595304595239553302568),(1856,1139543212648169648),(1857,132506252443793),(1859,129206173704365),(1860,139104060121269),(1864,1085494517279621265),(1865,1585388572453380128),(1868,123709756670109),(1870,7969817698090674757768),(1872,120407194837142),(1874,9298001285247925452954),(1875,106394622792077815088644128),(1876,3288653839),(1877,1612345298024587311),(1878,27202970903268690162237455),(1882,819741997224288271),(1884,981863890114265169),(1885,824254950418817166),(1887,1139543211641364653),(1888,1085481872895901865),(1889,1062978719373934731),(1890,16106922065),(1891,9664061455),(1892,9335137998015349203089),(1896,1612413468081053743),(1899,981884780364947479),(1902,134702188298408),(1906,1504255606821888014),(1907,8633913992243559088167),(1908,1139514621117661341),(1910,13651108582384392953911),(1913,9298244509318241558704),(1915,1824007880823758854),(1918,986403780672307293),(1922,98967926169768),(1929,9298275989428407902297),(1933,1134990677303369817),(1936,14905478146905801613352),(1937,1080950778497736734),(1941,940872213253382008009491488797),(1945,120407194738827),(1948,911198831170329092483483123760),(1954,1085497264380387409),(1955,11585118260681968443421),(1958,8043618171438351753274),(1959,120407194714246),(1962,123709756219537),(1965,12618608894186114187286),(1966,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a22ec7f9114d 0x1174230846b05aa 0x141418785e90d52 0x369c29a88a100b6) (w 0x8640e08b790066 0x18c05742d58a86 0xaac76040638552 0xcc16a806303b6)) (q (w 0x70410c8b7917da 0x292057c8dd0a82 0x238405682a980d2 0xcc46e85351d22) (w 0x1b6216ac1c10432 0x4f42318753171a 0x10d43b187730272 0xfc42fc83b308ba))) (q (q (w 0x12c45da88a71002 0x43a187c3c500b6 0x3a2430b83e50046 0x3a74092811d021f) (w 0x3646d388ad061e 0xa9c155887503b6 0x22842a1850505aa 0xcc03180af0a6a)) (q (w 0x36646e81c10432 0x3a7417e810f1b45 0x18c05782ab03b6 0x472087c8dd0066) (w 0x2b40c0805f194a 0x864019810f19ea 0x2bc1d581c117da 0x17e46e85410a86)))) (q (q (q (w 0x198444982d305bd 0x1e043b78191027e 0xaac0ed85f90ee6 0x2ed426d847b13a6) (w 0x18c06c805f0962 0x22841d58bed0066 0x16c28281c10432 0x150c29a8541015e)) (q (w 0x1b1202fc86111ba 0x2fb451a40af8976 0x2dd43fc88a9114e 0xeac25e81bf1142) (w 0x2284235805b1146 0x150429f8505106a 0xc5a06cc5430a6a 0x107a087c05b159a))) (q (q (w 0x1e44258810f031a 0x257c49981c31032 0x1a5c02d884b106a 0x36606c8bd90a92) (w 0x31745d98b130361 0x22087c15d1686 0x14dc29d893d0f8a 0x279c170810e823b)) (q (w 0x3644c5811d02ba 0x184444c410f82de 0x1aec48e87cd0586 0x29ac2e888751c42) (w 0x37a092ca7b0d62 0x10cc003812501c2 0x271c0d741258716 0x49408e818181fa))))) (q (q (q (q (w 0xcf40fe887f0cda 0x43c19183370422 0x24f46c9803517c2 0x3640ed853b09ae) (w 0x24ca01ac16f0a6e 0x1a5c447884b196e 0x5bc02d85490a0a 0x43c1bf8d3a821f)) (q (w 0xbf408080fd0012 0x14ec26b893d07ba 0x5bc29b80d9006a 0x37c11e8da8806b) (w 0x764132898b151a 0x604004410f927a 0x143e2411d83b2 0x2474161888e824b))) (q (q (w 0x37c070810310fe 0x43c092811d000e 0xf745f0832303fa 0x76429d84d7127a) (w 0x5bc29b80d9006a 0x197406c40358372 0x239206fc8dd006a 0xc5a087c2710c66)) (q (w 0x1d8c3f28a270b06 0x1d74278842112e6 0x21d43008e2100b6 0x347c0348819088a) (w 0x32c452411d810e 0xf9c2e687a4824b 0x184421682210ba2 0x1f343b1859704f6)))) (q (q (q (w 0x1aec278842112e6 0x21fc4b888a50eba 0x7400f806900b6 0x347c43a86011c42) (w 0x4740438819088a 0x16f42e688a6823b 0x9ec308842d0ba2 0x13c44b987cd0ec6)) (q (w 0x388402d875d0d76 0x206422288750c02 0x2402b80550106 0x4760348d1f023a) (w 0x2b3a0c0c6ad1219 0x259c0d341bf94f2 0x11942458b5a83fb 0x8f61e782768423))) (q (q (w 0x76a13bc14312e9 0xca454342d59b32 0x3b420f88bb1172 0x2a1c18483c285bf) (w 0x2104235841f0c96 0xbf641888371086 0x27f2187c15d1685 0x203c40e433d811e)) (q (w 0xf3e61780088767 0x22842358b3d1145 0x326414388fe87bb 0x244a583e582b2) (w 0x31ac0ed445d861e 0x7c40fd845c88f7 0x35542d0445d8cf6 0xcf4004830f02b2)))))) (q (q (q (q (q (w 0x122e33d830f0486 0x284c0ac8d5506d1 0x1256047830f0506 0x2c3c2e884331479) (w 0x228440c88a70836 0xd94168800889af 0x88426b44db86fe 0x22c03484950512)) (q (w 0x189a24ac67b00b6 0x23c4ca84951ab2 0x29a431584a8892b 0x20d446687a50982) (w 0x259454f82d509ba 0x6d43ec80e111de 0x19cc187837f06ba 0xa3c245867b00b6))) (q (q (w 0x24c45d742d588ba 0x1ac40118c148953 0x6d41b282f909b6 0x58430144d78af6) (w 0x135e02d84d7024e 0xd9454b81270c05 0x12a426b8a7b05f2 0xa3402d830f05aa)) (q (w 0x1174339848b092a 0x21d433988ad0cf6 0x23c4ca8ca685ab 0xda45788bb285f3) (w 0x1176047867b132a 0x23bc2cb8c4b0d0d 0x313c3ec864b1a6a 0x16c68f836b115e)))) (q (q (q (w 0xa0c33d8673115a 0xb5417c845d0486 0x23c4ca847a85ab 0x1ff2143c28703e2) (w 0x22bc450884b0a26 0xa1e14382d485f3 0xd7416ac33d0011 0x11760d8815902ba)) (q (w 0x2d8223dcc4f1159 0x1d2c2f1448b808a 0xf9416a44958ade 0xb561218915135e) (w 0xd840fd83e50011 0x22e415b8a9686c3 0x165c43f89e3123a 0x107c56183ad0b2a))) (q (q (w 0x2a5426e85b707cb 0x90416a857b00b6 0x186c1c944a9851e 0x2a5c36383ad0b2a) (w 0x12c44d1891d056e 0x1f644b284dd07ca 0xf940808d4e87cb 0xb542bd805b0952)) (q (w 0x6cc070828d03ae 0x8c004436186c2 0x165412081b311e2 0x76c0f88d99144a) (w 0x117416a857b06c2 0x19ec3398023850e 0x295c457428790ea 0x196289806485ab))))) (q (q (q (q (w 0x30c40ce869d0785 0x29321b0c2c308d6 0x174c33443e59926 0x12a62958d7a88bb) (w 0x13c2037c29700dd 0x322c47142978676 0x228c5f388ac8677 0xb5616a888e89af)) (q (w 0x136e41a8c431159 0x2f7c3ae80731955 0xbf416f887e80e7 0xfec51642df80b6) (w 0xdb473642fd8752 0x4cc0988a3f0d96 0x77c0f18ca30586 0xfee0768b5683bf))) (q (q (w 0x1692275c46113b5 0x8742da45018442 0x2ec3b48472843b 0xed43ee82970906) (w 0x1f3c0d1804100fa 0x108c07d84ac8347 0x10ec54584ed15d2 0x13c43c087730a9e)) (q (w 0x11ce372842e8847 0x120e294864309f9 0x35ba29bc05b1011 0x14ee1d38529176a) (w 0x13ca296c52d16b9 0x13ce0fb81850cd6 0x150603b813d0349 0x31d22a1c37d1c69)))) (q (q (q (w 0x15562dc805b0566 0xa122cacb550f45 0x17861f8822b0aaa 0x18822cacbff0b29) (w 0x3d1443e45e397da 0x1e622fac05b0f32 0x1fcc2fa88a90c12 0xa4420d85d10fb2)) (q (w 0x178443f81e517be 0x1786115805b114a 0x15a2068c0d106c5 0x336410045f58a56) (w 0x26e41704201922a 0x185e27a86b48c13 0xc4c6e480410595 0x1bcc39b8ad7183a))) (q (q (w 0x20640de88608597 0x1e436541bd906a 0xbc444e407980fe 0xf2434242f185d2) (w 0x2daa30dc59b0b0a 0x2e6c4d840c18182 0x1045ca87488c43 0x2a4455b84e909de)) (q (w 0x16c23584bf096a 0x13bc1bb87768c4f 0xdde54884cd0862 0x161a266c05b1985) (w 0xeca2c3c05b199e 0x16c5928c7b0886 0x156e25d855a8767 0x1aea32ec05b0eb9))))))) (q (q (q (q (q (q (w 0xdd441e466b80b6 0x16c3ed466d8a3a 0x150472b85088d23 0x1f6c2ae86e10876) (w 0x1d82356c05b09e2 0x16c2a585090792 0x30606081ba8a97 0x2b5c0348127188d)) (q (w 0x349c6a541bb983a 0x16c54746bb83b6 0x1d2e6008c188dcb 0x2472266c4cd0cc5) (w 0x109c3ed475d80b6 0x1eea213c05b1586 0xc2c257476980b6 0xeaa185c05b1212))) (q (q (w 0x2f9427e82fd08ee 0x1dbe2718ad485fb 0x16c278876308e5 0x67602d819c89e3) (w 0xfee02d81e507f5 0x9ea13ec05b04f9 0x16c13c427b80b6 0x9fe02d827e84f3)) (q (w 0x6920d3c05b034d 0x16c0d441a580b6 0xc4602d83108353 0xc4a186c05b0619) (w 0x16c3e7431380b6 0x1e8e02d8a828eef 0x2a1a2aec05b0ab9 0x16c3c547b180b6)))) (q (q (q (w 0x1d1e02d87468f17 0x240a3cec05b0f39 0x16c5ba47bb80b6 0x1f3e02d87d88f8b) (w 0x2c1a3ecc05b0ff1 0x16c57b47db80b6 0x1fe602d8acc8fcb 0x2d6a404c05b1211)) (q (w 0x16c482480f80b6 0x226602d890a9083 0x1ff244dc05b1c19 0x16c5a247fd80b6) (w 0x23a602d8bdc91cb 0x2bea477c05b17bd 0x16c47d48f180b6 0x1b1602d86c491f7))) (q (q (w 0x215247ec05b13c5 0x16c364485580b6 0x240e02d8ce68d93 0x2a2a482c05b12a1) (w 0x16c0f0490980b6 0x242e02d8bc883c3 0x1afa400c05b1001 0x16c3ee46bf80b6)) (q (w 0xf6e02d83da8fbb 0x106a48ec05b18e9 0x16c4bb441b80b6 0x1e6602d8798924f) (w 0x31ea49ec05b13f1 0x16c1e1494b80b6 0x254602d8b288787 0x1fda4acc05b1655))))) (q (q (q (q (w 0x16c30147f780b6 0x259e02d8bbc8c07 0x28a22d6c05b0b59 0x16c644497780b6) (w 0x261e02d8dfc92f7 0x1082377c05b0ddd 0x16c0e4442180b6 0x268602d8bf08393)) (q (w 0x7124d1c05b1571 0x16c5b841c580b6 0xf6602d83d8937f 0x1f024e1c05b187d) (w 0x16c2b847c180b6 0x17de02d85f68ae3 0x1af215fc05b057d 0x16c3b046bd80b6))) (q (q (w 0x19c602d86708ec3 0xfda4e3c05b17cd 0x16c62743f780b6 0x16a602d85a893a7) (w 0x9ba17cc05b05f1 0x16c26b426f80b6 0x1ce02d807289af 0x2ba4f1c05b1981)) (q (w 0x16c5e040af80b6 0x117602d845c93f3 0xa5a3a6c05b0e99 0x16c20f429780b6) (w 0x1b0e02d86c2883f 0x32d24fec05b174d 0x16c65b4a1380b6 0xf9602d83e4944b)))) (q (q (q (w 0x32b2334c05b0cd1 0x16c4fb4a2780b6 0x22ae02d88aa93ef 0x11ea359c05b0d65) (w 0x16c009447b80b6 0xd8602d83608027 0x8420fec05b03f9 0x16c0d1421180b6)) (q (w 0x108e02d84228347 0x317a2a0c05b0a81 0x16c1654a2980b6 0x227602d889c8597) (w 0x157202dc05b05e1 0x63c5d242f18a0a 0x14f60c7853c945f 0x67e447819f1095))) (q (q (w 0x6e251ac461052d 0x21fa376c1c10dda 0x1dda51ec88f1862 0x1da44384a4d81f2) (w 0x33f2422c865108a 0xfc464385bf04ae 0x36bc3d4853694a3 0x3b478d802494af)) (q (w 0x57c49240259086 0x6c407e8009011a 0x36ac43a8d010366 0x3004670842b00d2) (w 0xc141da857d0886 0x3e44d04025804a 0x238a012c02510e2 0x223422189c70cea)))))) (q (q (q (q (q (w 0x2e543c14025804a 0x210e07984a5172e 0x1d742fc862b10b5 0xca619480ed0b5a) (w 0x12aa213c4270eed 0x1c440c45ad92d2 0x1c645288a910c2 0x320a315c71113f9)) (q (w 0x28646ad47118112 0x241c0dc475d8006 0x5c0ed8b4b037a 0x34a411d808f0112) (w 0x8ee3ae801b0006 0xb8c19b81bd1695 0x23c044823b03ae 0x1d74002801b03ee))) (q (q (w 0x1d766f082888477 0x1c22f2c5e508f9 0x22442dc5f90ec6 0x20d2492c67b011e) (w 0x1ddc0cf80e908fe 0x23c49288610dda 0x76a047c0690112 0x243c41289c101a2)) (q (w 0x132c2fd40d183ee 0xa143d581db04ca 0x22400d80d1056a 0x7dc04782430512) (w 0x14a46138c628997 0x19d42bc85fb0bca 0xad4265867b0642 0x90c142828901a2)))) (q (q (q (w 0x6c044823b011e 0xb8a047c1f7000a 0x372a068c28d042e 0x229445688af0c96) (w 0x85e33587ed0afe 0xbfc540867b050a 0xc8c199833505f6 0x140018a4501a2)) (q (w 0xcb44f6423b83ee 0xd445f5837300ee 0x34ac4578c0f106a 0x1974371888f10c2) (w 0x85c45685f90ee6 0x2a042ff85c907ce 0x324417a8f551612 0x19d450c8285056e))) (q (q (w 0x2c11d867b0642 0x36fc172828f0442 0xc52280d1056a 0x23c1468005122a) (w 0xa4539421783ee 0x2bb41d283bf004e 0x291406882b50477 0x19ec14680050006)) (q (w 0x23c48a8a190cea 0x1062171c21703ee 0x11ac3fc8e070e5a 0xeb479c8c530d8e) (w 0x1f3437987730f02 0x19ac32e85f9004e 0x36429f85d10056 0x2d1c358850512be))))) (q (q (q (q (w 0x324417a82e30d1a 0xa441908675050a 0x34415a8dbf03ae 0xa340028003148a) (w 0x23c48a82170cf6 0x20bc447402b83ee 0xe3429f85f90f02 0xa1411d85490d2e)) (q (w 0x19ec01583351432 0x34414682b5042e 0x23c48a8003148a 0x9a015c00503ee) (w 0x159c3db83e107aa 0x19ec2bc8619042f 0xac1428675051a 0x2d2a11dc1f7011e))) (q (q (w 0x8ec23f81b30372 0x7dc01589150e22 0x14a45b5423b811e 0x171c5dc8a5c851b) (w 0xf2171c55f091a 0x11541df802714be 0x1c440eb828f05c6 0x34411d86750cf6)) (q (w 0x24540028003148a 0xac14281f7011e 0xc8417b899c807b 0x85c0fb8333154a) (w 0x2b1401e887314aa 0xac14286750476 0x2454522800501a2 0xae0fb808f0006)))) (q (q (q (w 0x212c2588e511031 0x229455687dd1216 0xf644788610cf6 0x5441da8beb1d59) (w 0x1974379803c81a3 0x2454015810901c2 0x136a01ec1f7011e 0x6dc22b867b1a56)) (q (w 0x424070803d037a 0xd4a015c02b020a 0x229a01ec351008e 0x108c377408f94ca) (w 0x85e15388a8820b 0x36fa11dcd01087d 0x174c20d42e381fa 0xbee15f866885eb))) (q (q (w 0x67217fc0e102a1 0x6540c98c330a9a 0xcce2598a90865b 0x17e219ac1dd1011) (w 0x3b0a1c6c3b517ea 0x160431843a5848a 0xe1c5bc85f2875b 0x10b42048840877f)) (q (w 0xf562fc8763086a 0x1b5a1f0c2ab09ed 0xee421840e381c6 0xbe4456441980fa) (w 0x228409f888e8847 0xf243658508887f 0x139c215842d0022 0x1afa22ac5410272)))))))) (q (q (q (q (q (q (q (w 0x130c4c144cb8a16 0x1b842a08e570d5a 0x29bc00444f78bf2 0x88c11487d48aff) (w 0x197437183530b4a 0x160639e884a86a7 0x17267098e7b0c61 0x70e40c81c31095)) (q (w 0x30c20dfc1bf115d 0x70c41a45e585aa 0x17ce71388748387 0x212c456874d115d) (w 0x132c45145ff911e 0x186632586848997 0x3522356c2a710e9 0x474454449d893a))) (q (q (w 0x1b4a363c1b1023b 0x1b743e747ab80f2 0x96435341c5838a 0x182c30681d30a9e) (w 0x19545e887250ea2 0x200434c860a84b3 0xc9434282590896 0x26043e687ed064e)) (q (w 0x12ec4a2866b11fa 0x5b607e816c84b3 0xfe6368875707f1 0x1cec1b983890745) (w 0x1a92198c3310de2 0xcc619882ed05de 0x119432884b3139d 0x153e093893c8713)))) (q (q (q (w 0x3182306c2b70625 0x3b9c189469980fa 0x19743bb873700d2 0x1a4455388fc8da3) (w 0x3c00888088dbb 0x11c024891c8e4b 0x1d4616183128e77 0x1d5e104820504f1)) (q (w 0x21d23eac2a110e9 0xed45604237846e 0x21ce5118874905f 0x21d2487c56b1491) (w 0x674450492599b2 0x18b4189499d887e 0x277a316c1e51d56 0x1fe444249a18b2e))) (q (q (w 0x68c46749cf9102 0x6ee0dd887493bf 0x2292511cc4710e9 0x10e411e4a458fba) (w 0x69211ecae90db2 0x109c45e44398e76 0x7741884a498fba 0x219c3fc886294b3)) (q (w 0x10ec3b38b9894bb 0x25944a48b950a2a 0x1f3c29b855d0d22 0x29246858a108ecf) (w 0x3b44b28f5a9423 0xe324e7c9cf0f9e 0x28c03b81a50092 0x25245ca843b15aa))))) (q (q (q (q (w 0x1a4407b86f312ca 0x19743e785370aba 0x248a524c3b50fba 0x1c2436780770276) (w 0x37b4189832703d6 0x7ae32e87370586 0x150a367c965148d 0x3e43a84543829e)) (q (w 0xed45ca8ba08e13 0x207a3a8c7d30882 0x3ae2394c8850e52 0xa840ea4a658ff2) (w 0xa8636488ca83ab 0x2fac1fa8b7319c1 0x2bd42208751172a 0x1a421fac7d3076a))) (q (q (w 0x2924150444b8896 0x21a42358b6c94d3 0x29ce4e4886310e2 0x29fe45083db114d) (w 0x9623b6cad70ed9 0xa9c2f142598b32 0x2a0e79188448bc7 0x1b84437890b104d)) (q (w 0x10ba413c5f9138e 0x1d8c252886f1596 0x17e44138691138e 0xa2e1458874885f) (w 0x2a8a413c0f90735 0x1094276490b827a 0x228446c8a879082 0x1dec37081a51146)))) (q (q (q (w 0x63c46e89450bf2 0x320c5654a2f945e 0x75c1564a8b80d2 0x65c6b88b7b062a) (w 0x107218ac5e91352 0x14140ce441d92de 0x10762f48bb7083a 0x125227bcabd09ed)) (q (w 0x22bc265867108a6 0x13bc45383e9083a 0x22b4235813f0c3a 0x18042be88a1111e) (w 0x25143bd8953145e 0x203c73288ae883b 0x1b643d0856f0ce2 0x19dc07b8505114e))) (q (q (w 0xfdc4e1872d0c3a 0x15f444788ad08d6 0x1dcc37089450ef6 0x228420e88750bf2) (w 0x85c20a441d8196 0x4fc1ec88751696 0x1074300818f111e 0x14142588190882b)) (q (w 0x15942b3877b0ee6 0x1bb422d89450bf2 0x32c20e818f082a 0x307c1ad41919142) (w 0x395c36944158d26 0x125607c887e883b 0x223c450804f0cf6 0xcb428384728997)))))) (q (q (q (q (q (w 0x844239432d8882 0x1e7c0e6856f088a 0x3dc00086d70df2 0x11ac33b80811386) (w 0x197437983f7065a 0x17e43b187730f02 0x3e450981ea865b 0xc1c196867b10fe)) (q (w 0x1bcc3b9878107ee 0x16e432e85f9133a 0x223c21f857d0c06 0xb9c0b888a108d6) (w 0x22b4454818f0996 0x1e0a0c8c0cb0322 0x28dc41a43078db6 0x10d428c8558865b))) (q (q (w 0x301c2488c9e8997 0x14c40cb88e10756 0x318426587828a0f 0x19ac59d807d0f1a) (w 0x109a2acc777084e 0x19ec43f84bb01f2 0x135a213c8a3115a 0x267c457461d9d8a)) (q (w 0x1e842b7880f0c96 0x383c219801518c2 0x13fc23083e7085a 0x49c295876309fa) (w 0xe6c1ec819f0bf2 0x16e42be818f19f6 0x22b444784270322 0x24cc16a8a52833f)))) (q (q (q (w 0x1384282852b0a52 0x1f40f544278a92 0x3e459d8777026e 0x15f40cf867b10fe) (w 0x67e06588ad111e 0xa5c25584b51615 0x4ec09b84fd08c2 0x1dcc37089fd024e)) (q (w 0x10dc58a46778bf2 0x1b844fe8677024e 0x1d92369c5f90ec6 0x1194255472d8052) (w 0x1fec3b986a101c2 0x2cc42fc8801120e 0x12ec3e281f503b6 0x1fec35041f58c96))) (q (q (w 0x1d963258b311002 0x21fc07c82c30712 0x22a422c806303ea 0x1f141e28033115e) (w 0x8642828be50a6a 0x228c25d818f0382 0xe8428c876483eb 0x3b240ed43a1873a)) (q (w 0x7aa3b2cb6b12de 0xe841db846f0cee 0x3e425d897f0786 0x1d94457864b0586) (w 0x15f4300867b10fe 0xb9c0fa88a30382 0x67c44788ad031e 0x221d0c1910b72))))) (q (q (q (q (w 0x28b463f84f90e5a 0x1b4c21680e107ce 0x63c0e0821919f6 0x7aa33bc5f90ec6) (w 0x25fc67683b708de 0x19dc33d887f01f2 0x22a476285f90ee6 0x15f40fa8d610742)) (q (w 0xb9c44781910b72 0x63c45688a30976 0x23320fac0cb033e 0x21fc07c82c31786) (w 0xb9c295888f0cf6 0x6440cf8ac5031e 0x15620cfc0cb03ea 0x198c75341f581f2))) (q (q (w 0x15663c18b5e8743 0x33b233bc5050cc5 0x14c454984610976 0x1d4c2618b5e8da7) (w 0x4a396c4cb157a 0x38e43438cc5040e 0x2c7c382872d0e16 0x1b4a009c2c30c96)) (q (w 0x17e43b981910cee 0x19ec43f8013115e 0x1fb43fd87cf0e62 0x22b4453866b0f1a) (w 0x18742be819f111e 0x49c0df40139146 0xedc0f58ca30e0a 0x33b44bf846108de)))) (q (q (q (w 0x1dcc0c782c301f2 0x4c25d8d250bf2 0x223c45688a71146 0x32c0cf81910afa) (w 0x69e07a81a68027 0x2cea0dfc54f1675 0x1b620f5c7770d32 0x7ae0f580f501de)) (q (w 0x113c24b8b031899 0x5546e0444f8a52 0x15942b18da1091a 0x1a0c67641558a56) (w 0x14c4549846115d6 0x153e07388cc892f 0x22bc7a3884b08fe 0x64421382c3092e))) (q (q (w 0x21fc456888f0026 0x17e43b9866b0ff6 0x1b8c3e789d70e62 0x32c33d819f0cba) (w 0x153e2a7887e892f 0x184420483410535 0x1e2421e87230a42 0x2bac1938e390dfe)) (q (w 0x27ec1b78373090a 0x15c42e98b891e8e 0xb0c22788af08f6 0x4c2a4819109c2) (w 0x21fc45388ad111e 0x1d8c33587fb0f9a 0x1f3c4eb87310bf2 0x19ec0cf865d0dc6))))))) (q (q (q (q (q (q (w 0x4e06584971152 0x6464588df90689 0x268c2df807d0f4d 0x1af214dc97b190e) (w 0x104414d43418c92 0x2a6214dc5bf15c6 0x130c489434588c2 0x110436487d3157a)) (q (w 0x960128828887b 0x1e2c26184c70d41 0x19ac3fd850b0d86 0x89c2ed85c0892f) (w 0x1ad429d83fe8a43 0x91612285e91576 0x2e2090caa50241 0x25ac1c5457189a2))) (q (q (w 0x14ec1468abb14c2 0x14ee4fc88188717 0x65c35a82170a0a 0x3ba210bc5e90c02) (w 0x4b4283884b054a 0xdac2d28127087e 0x282443b8221042e 0x4c44785790ef2)) (q (w 0x19a41a687a2842f 0x187412e8b7e8c3b 0x223c41a8a291746 0x1ee42fc86e1115a) (w 0x1f3c3f98bc5128a 0x18761768013114a 0x95459d841d1859 0x16fc334804b069a)))) (q (q (q (w 0xbb43e787f3178a 0x103c20888e4883b 0x44420e825d16fe 0x22b444782ed0c3a) (w 0x1fcc5e289450f72 0x187600988a50f9e 0x10fa33bca491149 0x1a0e2aa812717ae)) (q (w 0x4c41a84c90ced 0x13fc21f4699915a 0x302c02c46a1824e 0x133428286a1147a) (w 0x36042df887507ce 0xc8c4a287b9111e 0x114a369c8a70566 0x1a0e44782570d06))) (q (q (w 0x2dfc32782bd0495 0x13342828ba30d06 0x2f1430e86990da6 0x223c10b82b3114e) (w 0x180445788a5115a 0x197437187cf0fe6 0x187600989450f72 0x10fc14689310a0d)) (q (w 0x9141b585a5024e 0x282443b893b0442 0x223c00985790ef2 0x74c07280e2848b) (w 0x12c1a682551676 0x2f142df8669083a 0x38e17687cf0fe6 0x2b8c072c9330d69))))) (q (q (q (q (w 0x9745bf84110816 0xdac17680e30ba2 0x1ee42fc8781115e 0x1f3c3f98bc5128a) (w 0x10fc29486a0851b 0x2d415e877e85db 0x29e2205cb3b0e7e 0x49c21f82ed068a)) (q (w 0x2f14146840b05db 0x228c12282b3114e 0x22bc452888f0c3a 0x1f3c4eb87f30c02) (w 0xa3600989450f72 0x85e10b82451145 0x74c2ce84bb0d15 0x3432780b70dae))) (q (q (w 0x2cec0d2824b0c6a 0x12c1a682550692 0x229444785bf0cd2 0x17e4370866b0fda) (w 0x25143dc87cf13ae 0x2d32025c8a70566 0x103c1e68c670986 0x361c122c8410aba)) (q (w 0xdac02585d104ba 0x25143dc88af0c02 0x19da025c8a70566 0x14143508a3d0d72) (w 0x1ee42df83e7099a 0x95645382b3128a 0x10fc09685351095 0xd3644784530d06)))) (q (q (q (w 0x4b429184811361 0x1414457888f027e 0x3416387a6881f 0x2cec2d2873f034a) (w 0x179c3e38787081e 0x17441a682451746 0x22b4447804b04aa 0x1b8c2fc86e10c02)) (q (w 0xa344a287b90cba 0x85c45380130566 0x2a044b3404b915e 0x19a41a4824b0c92) (w 0xdac45382b3114a 0x39607288ae848b 0x138414d85bd1891 0xdac12285d101ca))) (q (q (w 0x17e43c08601111e 0x4c15989450f72 0x228c4578217114e 0xbb444742458096) (w 0x25143dc87cf13ae 0x167464e8a5684ab 0x102c43a822100d2 0x95440a85a5034a)) (q (w 0x229c02588a3048a 0x17e437082170566 0x4c45288ad111e 0x10f4451404b915e) (w 0x1e3445288ad1152 0x4c025866b0f9a 0x4c69542178b72 0x6940348272848b)))))) (q (q (q (q (q (w 0x77414885f90dc2 0x4b474c884a84ab 0x9144e28255087e 0x223c6b2860b0866) (w 0x229445688a90b32 0x1f3c3f9866b0f9a 0x91610b80130096 0x14a435784911361)) (q (w 0x956093843f14f2 0x242457183c51645 0x39435a850512be 0x15242fc8781115e) (w 0x8842e540e58ba2 0x34072836b0b4a 0x174412a8b3b034a 0x223c2bc8217048a))) (q (q (w 0x4c2fc86e1115e 0x36741a286a081cb 0x10fc096884b0a6a 0x1f3c4eb888f024e) (w 0x19e210bc9450f72 0x1fcc07282b31a56 0x4c456804b0f9e 0x14141a582da8097)) (q (w 0x49c32586bf0d46 0x2c053887e81cb 0x4dc39686d903d6 0x12c456888f0276) (w 0x916009866b0f1a 0xdcc48084bb0d09 0x1a8c49685190a2a 0x1fb4325888f0d7e)))) (q (q (q (w 0x1b6212ac66b0ff6 0x1cb403b8273858e 0x17442e5822106ae 0x2cec0d2800d04aa) (w 0x22944478579048a 0x19ac3c688ad0096 0x91600985f90dc2 0x49c21f8427126d)) (q (w 0xa3633587fb115a 0x212c23f87a31069 0x1fec44788a11416 0x197437187810cd6) (w 0x206214dc5f90dc2 0xa6c21387e51d06 0x12c12288a3051a 0x1b8433587fb115a))) (q (q (w 0x1fb447c42458bf2 0x4c45288a90cd6 0xa36456804b0c96 0xb0c15e85611859) (w 0x177c23084c513f6 0x109c07284fd0bba 0x192c4478127087e 0x19ac3fd87ed0f9a)) (q (w 0x228c25887cf13ae 0x48c06d8b4a81cb 0x2284505884b023e 0x19ac3fd888f031e) (w 0x228c32e86e30f02 0x36e59d80e10bf2 0x35240ed80d70011 0x15a414f80310052))))) (q (q (q (q (w 0x20640c2811f0246 0x63c67d87e510ea 0x36c21381a500d2 0x2cec0708113106a) (w 0xc8c14688a301ca 0x22a444c8dcb0962 0x192c4528579048a 0x1fec3f688ad0096)) (q (w 0x4c2fc86e10cd6 0x1a1428a89008063 0x9542ec84bb0aae 0x2c7c3f6878d114a) (w 0xaf433587fb0c96 0x121449c40d7911e 0x4fc096834b0ffa 0x31dc4ec85b481b7))) (q (q (w 0x21d440c8ebb054e 0x1a40c78cfb0fca 0x35c06d8697034a 0x1fb430d88a70f7e) (w 0x203c45287cf0fe6 0x192c018824b0566 0x22b4025866b0ff6 0x4c2fc86e1111e)) (q (w 0x372c2e980e281af 0x229c06b88a908f6 0x1fb43dc80310566 0x2294447866b128a) (w 0x12c32586970026 0x11543e94031915a 0x6640d1404b8882 0x2b5c43f40d7871a)))) (q (q (q (w 0x304487893481b7 0x3962f1887481c7 0x232a089c0f915dd 0x47e25d8aef15e6) (w 0x164396800b0db1 0x22604488748247 0x10c4203804907f1 0x2a1a122c0f719c2)) (q (w 0x142c4bd85f90f02 0x13c142849484ab 0x13e018888f1142 0x1cb409181eb10fd) (w 0x12ec56a4123915e 0x212c0918d9d08c2 0x49c096813b026e 0x19ac3c688a5111e))) (q (q (w 0x181a091c5f90ee6 0x13c456812315ae 0x4c2fc86e10062 0x13f4295884a8247) (w 0x212a09bc127025a 0x49c09680d70cb6 0x3d5440c40d789c2 0x3a441a80d70fca)) (q (w 0x1384452888f0346 0x48c45185f90dc2 0xc60098031009e 0xfdc0a880f70c4d) (w 0x1d8c37087f9076a 0x13e2fc87810ee6 0x1a9a06bc3f10719 0x2a8a074c4ed197a))))))))) (q (q (q (q (q (q (q (q (w 0x1f403b87dd097e 0x48e277838d032a 0x2b5414b84bf1795 0x1444287812309c6) (w 0x1e04370877307ee 0x2742096c3b50bf2 0x13b423183e90f36 0x1e0433587ed1212)) (q (w 0x1d3c3f3879f0bf2 0x48c3cd876e8277 0x1d8c3cf813b172a 0xed42fc87810ee6) (w 0xfc45ca81228277 0x244a091c3b518b2 0x27120d1c39d081a 0x12840d48aa3001e))) (q (q (w 0x3382007c4a3097e 0xfcc0ca80f7047a 0x1e043b181230fba 0x11b43e787f30bf2) (w 0x12c448484ed01ef 0x116c74185670a0a 0x17e43c0818f0dda 0x48c09d85728353)) (q (w 0x4ee2fc87810ec6 0x2f4c1f9800f01ed 0x1664370866b0f9a 0x13b448487cf0fe6) (w 0x13e2007c5f90f02 0x11842fa80f79642 0x14ac25684af0962 0x13e42588a6c83d7)))) (q (q (q (w 0xe3421983e70bea 0xed40f5819519c2 0x14ac2fc87730ec6 0x1264611821e83d7) (w 0xaac19b81f317f6 0x18c48381db005a 0x29c2198ec50052 0x3840ca887f19c2)) (q (w 0x17e43ee897f0ec6 0x63c0e08219114a 0x34ac45688a30976 0x63c00982e7005b) (w 0x4b400740638062 0x22a433c85990276 0x13c3e781a90fe6 0x229445688a1087e))) (q (q (w 0x4c0188d2b00c6 0x3c0f588a4801f 0x63c01882e70026 0xc6339800f80c6) (w 0x18e44886c3113d 0x3a096c07d034d 0x9840cb413b965e 0x65644b8a090492)) (q (w 0x65e2f482c91d01 0x69e2f48ab31409 0x11845828c090d5d 0x6a631886350c92) (w 0x7ae2b1879114a9 0x229a0dfc4bb037d 0x14d406f41f39252 0x33b42048ca8843f))))) (q (q (q (q (w 0x25fc3e283af076e 0x8f602485f90ee6 0x7ac22884d514a9 0x159453b845e83d7) (w 0x9862308a268493 0x33dc39a84b30479 0x17e449187630272 0x794384423d81f2)) (q (w 0xa6e2308efc851b 0xa7e2fc86e115ad 0x7a43bb80111389 0x463e787f301ea) (w 0x68e22381a31081 0x18aa153c4c70895 0xdbc51f42c781f2 0xb1c43f42bd857a))) (q (q (w 0xb1415d89ee858f 0x1cc43bb831300f6 0x1b5c11a407b8f9e 0xe5c4b8804704a6) (w 0x11e07780f50332 0x3d633587cd0345 0x1dc0d2804919ed 0x22540a8889080ef)) (q (w 0x3ec5868eec8333 0x8d615f8a008347 0xf0c2e1864911d9 0x1ee428284e509ce) (w 0x27c1cb42bf928a 0x125a04fc22b17e6 0x26412f42c98c96 0x266497892906e6)))) (q (q (q (w 0x11043e983b50e1d 0x1b2212fc4b90966 0x3cc19942db8976 0x10ec3c586e501f6) (w 0x1dcc031889f0332 0x1b0a031c46b0bf2 0x38449e42e78886 0xff45a842ed835e)) (q (w 0x19b20afc00702be 0x192c44e43338976 0x1c9405143378586 0x2e8c31a88df0972) (w 0x1b243e989c9045e 0x217c433886b0586 0x275c2fc89470ec6 0xd164a287b90f9e))) (q (q (w 0x27da11ac2351b01 0xdb41b881310f56 0xb0c51f8ca303be 0x1cb2098c65d12e6) (w 0x3d44c143498db6 0x3d615388fb0986 0x271c08f886d1045 0xd2e2fc89470ee6)) (q (w 0x3ec242882d0e91 0x2b5450b843501e6 0x271c1d0811f0542 0x251c55e87730976) (w 0x1cdc1fd411f8bf2 0x47c43a42a18eea 0xa44039411f8696 0xd363c587668697)))))) (q (q (q (q (q (w 0xbc625d82f116d5 0x18d42308de51239 0x7221abc7cf13ae 0xdb641988171376) (w 0x20ac408884f0391 0x212422187688393 0x30aa1b7c89f102e 0x252c0e48f130a3a)) (q (w 0xdc62c188fc8393 0x192c66283ad0d0d 0x130419443a18586 0xebe506819c875b) (w 0xf0e41980ed0331 0x21d42e28d010011 0x12c43ee43c59a06 0xbc19743e98ac6))) (q (q (w 0x7b443a402f8202 0x90e121887483db 0x21d20fbc1f710e9 0x7bc43a41fb83f6) (w 0xa26144887483df 0x932152c2a510e9 0x9c4156424d84e2 0xa3e1478874855b)) (q (w 0x21d2120c24110e9 0x9c404a408b8116 0xa0e1418874812b 0x21d20f8c1f110e9) (w 0xa0443a42a38546 0xcbe51588748503 0x21d21fcca6b10e9 0x9c45d443fd9686)))) (q (q (q (w 0x102664b8874880f 0x21d2205cb2710e9 0x347c43a440f967e 0x10c66ad8874883b) (w 0x21d2223c91510e9 0x373443a444b98ee 0x11566a9887488a3 0x21d2231cdbf10e9)) (q (w 0x38ac43a44819c52 0x12466fa8874890b 0x21d224bcd2f10e9 0x9c415844999bd6) (w 0x12b66eb88748563 0x21d225fc82510e9 0x9c40ca437986f2 0x130e3958874832b))) (q (q (w 0x21d20c2c18510e9 0x390c43a4085810a 0x131e4cc8874898b 0x21d2271c27113d1) (w 0x9c451844e593aa 0x13be5dd887489db 0x21d2287ce4110e9 0x299c43a45119336)) (q (w 0x148e63c88748a2b 0x21d22abccd710e9 0x8e443a45618b42 0x1596138872e8473) (w 0x21d22b9cd0f10e9 0xf0443a45a18e2e 0x16fe38d88748783 0x265a1e9c3d310e9))))) (q (q (q (q (w 0x9c415745cb84e2 0x17665588874855f 0x21d22eec97910e9 0x2aa443a45df8bde) (w 0x179e4e088748bc7 0x21d22f7c94110e9 0x351c43a45f5966e 0x15162a288748c0f)) (q (w 0x21d230ec7d710e9 0x5fc43a46279906 0x18ae6a0887482ff 0x21d22fdc5fb10e9) (w 0x2bf443a464f9236 0x19b661c88748cb7 0x21d233bcc2f10e9 0x1df443a45eb8bd6))) (q (q (w 0x7e60fc88748d07 0x21d2343c99310e9 0xf3c43a41d583aa 0x2360468874879f) (w 0x21d219ec33d10e9 0xc3c43a40238046 0x1a2e6408874861f 0x21d2279c4f310e9)) (q (w 0x8ec43a42018402 0x1a6636888748477 0x21d21d2c3a510e9 0x33fc43a46a18e22) (w 0xae01588748d6b 0x21d2171c2e310e9 0x2edc43a46bf8eba 0x9c613883148da3)))) (q (q (q (w 0x21d218aca8b10e9 0x34442c345c58b8a 0x27413e45878dea 0x4042db409d8142) (w 0x38406280090fba 0x338403481b10366 0x37fa062c5f90ec6 0x5d439f427d8cce)) (q (w 0xdcc1a8417582f2 0x275c19285c90446 0x1f3c3d887370dc6 0x28fa0bcc2c30cba) (w 0x31620b9cc7d02e6 0x16dc42a450d8a1a 0x199e00788608b93 0x2bd4577848b11bd))) (q (q (w 0x1dcc479832504b6 0x108405787cd0ec6 0x3b1459885f90b32 0x223c45288a31152) (w 0x1ad46818008815f 0x2be05788ac8843 0x39d2245c3050cf9 0x16643e780f50fe6)) (q (w 0x88c149827881eb 0x166432e81c512e6 0x108407141c583ca 0x1fcc070818d0866) (w 0xc143e787dd018a 0x22944518d2b0976 0xc1433380af011a 0x34ac5004279915a))))))) (q (q (q (q (q (q (w 0x15ac45287cf0fe6 0x9e60578279032a 0x24d428284331001 0x23f43248597141e) (w 0x228a149c4bb0f76 0x22ba08fc667023e 0x229445188a904b2 0x47e4568279023e)) (q (w 0x228426e8a3b1d41 0x278c16483a11096 0x229408f86010b72 0x1cdc33587ed1146) (w 0x22bc3e789d70cba 0xc14046888f04f2 0x12ec1a6411f8cce 0x228c08f82599a56))) (q (q (w 0x38da08fc279115e 0x342c483970b3a 0x2d415c86d90772 0x197439b830d0622) (w 0x20b40f287cf0fe6 0x1fc16086d88573 0x88c1b9839706a2 0x47c41682b91c72)) (q (w 0x19743c686e30e5a 0x229445188af0cd6 0x206203fc279111e 0x314070844308c6) (w 0x2294182808d0fba 0x6b40348396818b 0x72a08fc127069e 0x1bf45c786f70892)))) (q (q (q (w 0xdd434d869d1202 0x3ec08f835306e6 0x167432a865701c2 0x23f43dd8311061a) (w 0x1fec3c681e50976 0x197439b83fb0cd6 0x1a744808684823f 0x2744008bef0a32)) (q (w 0xdd437e86f70396 0x1fb43c684bb06e6 0x27632e89730cd6 0xc244f6822306a1) (w 0x2743ee882d01f6 0x25dc08f8327064a 0x197439b86e307f6 0x229445780c503ca))) (q (q (w 0x9e4333800f111e 0x5ba03fc07f0976 0x1fc45140c59312 0x37c202407f915a) (w 0x1f2a0d6c0b90ac6 0x14a41ff836b026a 0x174435786b11266 0x212c40c84450c16)) (q (w 0x12c432480b9099e 0x1a5c2a486c51b96 0x166433587ed0f9a 0x1b5c1f6842c826b) (w 0x38e40e980690f92 0x182c03682990366 0x11145bb80b101fa 0x1a3432f88190012))))) (q (q (q (q (w 0x4d426e8327064a 0x16e445288a90b32 0x1f34182808d0d2e 0x1fc2fc87630cd6) (w 0x137a036c88f0cce 0x38a09ac0b908fe 0x122c6af892b13d6 0x17a445281350716)) (q (w 0x1fc3e787f300da 0x23f4252831080db 0x7944e2865d0e6e 0x38e3e787f30b32) (w 0x38c26e868d0e41 0x229445481e50b32 0x32fc5fe40e3860a 0x15e4452892b03ca))) (q (q (w 0x38c2f481950ad6 0x1b403f87cf0fe6 0x197c51c823a80db 0x8ee260883481c7) (w 0x1404074427981c6 0x1fec45083950a26 0x212c2fc87810cd6 0x3a41e2823a81d3)) (q (w 0x223c362827905aa 0xb54074423b915e 0x13741e280e304f3 0x223c45288af0476) (w 0x22a41828667011a 0x34ac196423b80da 0x297c41a429988fe 0x1dcc0748d5f146e)))) (q (q (q (w 0x95c11942b98bf2 0xd443518327064a 0xb0c32583a1007a 0x22bc14c82d50572) (w 0x1fb42dc888f114a 0x1b8c39b866b0ff6 0x275c2fc87730cba 0x1b403f823b0f9e)) (q (w 0x27ec25383128467 0x275c32e87370586 0x7143e787f3138a 0x223c45288af03ca) (w 0x716119806d0b72 0x63211dc47f0319 0x8ec16a80e914be 0x197439b83050622))) (q (q (w 0x9e212bc8af111e 0x95c26e847f14be 0x223c45288af03ca 0x714454807f060a) (w 0x28da036c06d0466 0x1b4456407f8b06 0x2cbc550875080db 0x2294430888f0b72)) (q (w 0x19ac3c688a91146 0x1dcc3b1865d0de6 0x13e20e2c06d0bf2 0x1184597899d043e) (w 0x1f7414b83e70a9a 0x71407c8d2b15ea 0x228c45485f90ec6 0x7160368861114a)))))) (q (q (q (q (q (w 0x2bd412f84e7075d 0x228c45486c90fa6 0x1e344a2888f114a 0x16e42fc87630cd6) (w 0x5ba119c06d165e 0x2407e80e308c6 0x1b341ee42578cbe 0x20d44a68bd90116)) (q (w 0x2342fc877304ae 0xc1403681c5165e 0x2b8467d41c58466 0x79446f831300d2) (w 0x229445188a90586 0x1d8c32e8737111e 0x7160e282338bf2 0x2cba12bcb2f00d9))) (q (q (w 0x212a0e2c06d038a 0x97e2828933144a 0x63426c85630172 0x152434b83051bda) (w 0x10fc230813684f3 0x1bcc07c8ad7052e 0x97a09bc88f0cba 0x152426c856301c6)) (q (w 0x118407b855e84bf 0xa5c45089330962 0x20d40c68b690fba 0x4dc430808d04be) (w 0x223c4528d2b04f2 0x7142a48697060a 0x1dcc3b1865d0e6e 0x6da07bc06d0bf2)))) (q (q (q (w 0x136453181bd1622 0x4543ee4137835a 0x9e412f818d106a 0xc140468697114a) (w 0x197439b888f026e 0x2cbc0e2806d01ee 0x1a3440c40f780da 0xc4c383818d022b)) (q (w 0xc1445288a903ca 0x223c161865d0e6e 0x1b459780f7038a 0xd8409f886081ef) (w 0x2fa209fc8af1142 0x3e41f382971672 0x228c454886111ce 0x4fc1da85f90ec6))) (q (q (w 0x15e407b88a5111e 0x38c1e2816c835b 0x1a441a81b30362 0x1d8c3b988df14b6) (w 0x22a44578d2b124e 0x23407b88a51146 0x5b611981ad060a 0x3d1c425845700e1)) (q (w 0x223c161816d10c2 0x22bc45489270ec6 0x1b432e86e301ee 0x49c6d082d480e3) (w 0x1afc110897506a2 0xf140c6831303ba 0x1b8c39b888f0586 0x3dc0b685790cba))))) (q (q (q (q (w 0x38c0c641ad860a 0x282c0a8884b038b 0xc1404681ad1142 0x249c3c08773111e) (w 0x3dc45788a51152 0x1974371866b0ff6 0x35240dc407180e2 0x206424e856681ef)) (q (w 0x63438384d90ac6 0x3314189832301c2 0xb0c45288a903ca 0x1cdc0b68305111e) (w 0x1c603680710cba 0x5b6452828d10c1 0x2282038c07104ad 0x6b64578ec50d86))) (q (q (w 0x1f02074c0e9115d 0x218446f80f900fa 0x17e43b188a31152 0x95e11482768467) (w 0x35c209fc13f111d 0xa94782836b0cca 0x2d8c11088e106a2 0x97e5cf85e91412)) (q (w 0x228c43081f5115d 0x15e432e86e304be 0x1c4036888f0586 0x12e4102833083eb) (w 0x1c2457583890a9a 0x228c43080f912fe 0x19ac3fd82190222 0x22bc161865d0e6e)))) (q (q (q (w 0x7041da86ad032e 0x19fc0fa88a5111e 0x22ba0cbc07100da 0x2184450843f04aa) (w 0x30409f41f59146 0x4fe2bc8071032e 0x2d8c1f3831d19b5 0x65e5cf85e91276)) (q (w 0x28ec750846306dd 0x1dcc52d8833032e 0x22541da85f90ec6 0x4fc04685791126) (w 0x65e182807100da 0x118c12ac3bb0a75 0x296c41a8a3b1d42 0x1dcc12f88a31a56))) (q (q (w 0x15e432e85f90dc6 0x65c1618305011a 0x65e09f807100da 0x30444980631121) (w 0x18e0388579032e 0x22c0d9845512b5 0x212c40c850f0d5a 0x22bc2858a0b13f2)) (q (w 0x19ac3fd88a31142 0x17e43c0865d0dc6 0x15e40cb80c100c6 0x5ba031c13f00e2) (w 0x296c41a861d01c6 0x17e43b988a31a56 0xc1409f808d00c6 0x18e0368b2f00e2)))))))) (q (q (q (q (q (q (w 0x25dc07d86d90ab1 0x79441683130996 0x229445188af0586 0x1cdc335878d111e) (w 0x1c42bc81950cba 0x1f441d8413f80c6 0x169c0e5839d073e 0x1b6400087b50df2)) (q (w 0xc4c4bb820d01f6 0x21f40c78a5b198a 0xb0c0f2882d1b56 0x228c0b688af1a56) (w 0x1b8c39b888f114a 0x17e43b987630cba 0x65409f87cf0fe6 0x180433f85b90af2))) (q (q (w 0x2cbc036806300e2 0x97c060400180da 0x1c456c800080c7 0x8ec425413f80da) (w 0x4fc4508a0b02a2 0x1dcc3c08063115e 0x19742fc87fb0dc6 0x223c45282c30cd6)) (q (w 0x4038806d060a 0x194435240638af2 0xf4416a8f4d06ee 0x3b407d80f308fe) (w 0x6641e1846b0ff2 0x21f41da8ad91122 0x152433f8895113e 0x15e403881950002)))) (q (q (q (w 0x1dcc3b1866b0ff6 0x1f3c3f985f90f02 0x3a209fc06d00c6 0x63411d8a5f05aa) (w 0xc1445281e50626 0x15e403881950002 0x4fc161865d0e6e 0x60368b2f00c6)) (q (w 0x20d4031c62b01c5 0x22a2038c84b00db 0x38e45688a305b6 0x3a6000819f10c1) (w 0x10b445083f30345 0x20640348961088a 0x3cc23181b3035e 0x11ca09fc65f01c2))) (q (q (w 0x1b3c2228069096a 0x340c40c81b31142 0x2405882e301fa 0x4fc18981dd07f2) (w 0x1d8c4eb88350cbe 0x17e43e787470e6e 0xb0c2be85b90cba 0x3a444788a9115a)) (q (w 0xd42b1413f8002 0x256a01ac4d10d1a 0x26dc6b8416d8cbe 0x76c5b583870a0a) (w 0x37b20cbc0610da2 0x228439b815f038a 0x1fc4344850b0fea 0x65c457864b0976))))) (q (q (q (q (w 0x18c26e4197860a 0x65e4568305032e 0x18436882f103b5 0xccc45741998002) (w 0x228c0cb884b0332 0x223c09f8001115a 0x634466419781d2 0x2f620ccc30500c6)) (q (w 0xb0c0cc816f0c3a 0x3a409f8197111e 0x20d413488a0832f 0x1374456823b115e) (w 0xc1409a847f0232 0x6340b488f4826b 0x228452f84dd106a 0xc1442588af0e7a))) (q (q (w 0x223c09a841502d3 0x22b409f80e9032e 0x11842958b9c81d3 0x22bc19b89fb1142) (w 0x21843a388350ae2 0x275c45680e30586 0x40cf888f0f9e 0x141458e88a0826b)) (q (w 0x289209fc9fb0d82 0x2efc2b188a10a0a 0x4fc3a6419789a2 0x20d40cb88af0b02) (w 0x275c09a884b0e8e 0xb0c45688a90f9e 0x33da09ac0e3111e 0xf9c23084ab0e82)))) (q (q (q (w 0x534666853509fa 0x3cc12b81a2827f 0x24120ccc8a1148e 0x228c25d884b02ea) (w 0x71632581788347 0x6640d1813f115e 0x22a42dc88a30976 0x17e43b987630586)) (q (w 0xd209fc7cf13ae 0x78c36b40358ae2 0x1af4189879f0452 0x11bc251856f084e) (w 0x27ec0bc86311142 0xd4457864b066e 0x1cdc4eb8835027e 0x19743e787470ff6))) (q (q (w 0x223c45682c31662 0x3a4430857d0b72 0xd609a8001033e 0x212c19b8197115d) (w 0x20d452f847f1142 0xb0c45680350e8e 0x78c1894135911e 0x384c73e413f81f6)) (q (w 0x88c09f86d7115a 0x35c41b58351007a 0x18d4318846f0c92 0x1f3c39b86e313ae) (w 0xb0c2be85b90cba 0x223c07481950ad6 0x71201ac001006a 0x16e445188af0976)))))) (q (q (q (q (q (w 0x3a44478035115a 0x32c09a80010afa 0x49c1a140358002 0x275c16189750c6a) (w 0x6b4451403d8f9e 0x4339803481d3 0xd607c86988003 0xd209ac3a70a59)) (q (w 0xd1443440358002 0xa3a0bcc00110ca 0x7740038b5100ba 0x1c2401a8069024e) (w 0x5e407c877715ae 0x1cdc379888f0586 0x85c14f40358cba 0x5e400088a70566))) (q (q (w 0xd601a888f03ea 0x1c2457582050de1 0x2184161865d0e6e 0x1ee432585210ca6) (w 0x275c2b68631128a 0x6a20bcc2c30f9e 0x22840bc88af043e 0x15b416181111dda)) (q (w 0x229c452888f0432 0x43e789d7006a 0x210428281a8806b 0x275c4518ec50566) (w 0x10f446441798f9e 0x1e3445f88d311aa 0x5e20cbc66b0f9a 0x5e644780010586)))) (q (q (q (w 0x6663e789d71511 0x223c161800102f2 0x49c0a685e482f3 0x18d41f3829a833f) (w 0x229c1598a9d0fa6 0x1e3445188af1152 0x1ee43e789d70cd6 0xd4000819f128a)) (q (w 0x3a40bc888f0586 0x18cc5ec417982f2 0x356420e83390d9a 0xb0c0cc419f8b8a) (w 0xd40bc888f033e 0xb0c54440358002 0x22843e188a682f3 0x66645288af1152))) (q (q (w 0x113c0008179111d 0xd400087cf13ae 0x81c0f489ec806b 0x194c404858508de) (w 0x34ac290822f0c6a 0x22bc45382b30f7e 0x1ee43f98305114a 0x1f3c4eb82c3128a)) (q (w 0x401a8179911e 0x2fcc3028d80806b 0x22a445382b31942 0x25cc4478305114a) (w 0x1ee43e787f30cba 0xd601a8001128a 0x2efc0d1c3950c05 0x38c3a3883500c6))))) (q (q (q (w 0xd400988ad10c2 0x6a6000888f0586 0x16f42dd803d1141 0x23cc473876107ce) (w 0x19ac3e683d10792 0xf645485f90ec6 0x6a601a86730351 0x2894450844f033d)) (q (w 0x20d4031884b02ea 0x4c45688610e8e 0x19cc44782c30002 0x2532009c0350352) (w 0x316045841d018a 0x11ec3a3806d05a9 0x19cc0098001115a 0xd401888608027))) (q (q (w 0x223c16180128063 0x3252009c031006a 0xafc0bb87850baa 0x2bcc3e9803d0912) (w 0x19ac3c688a31d8a 0x22a434b89450f72 0x28fc1b58ca30456 0x223c1618001114e)) (w 0x3d8026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(7,16644522015),(8,36574175471404191230189575),(9,1080966172868272174),(17,614088081851533394453029871662),(18,9297807599672589295648),(21,1058469619772219438),(22,9150621011630071488543),(23,534854177456031129846848569479),(24,1080966175754444855),(26,1080990366889304119),(27,1288129551133827086),(28,55616786497414924738887814),(29,68009751991583457846370444),(30,76473413536689254715285536),(31,129207314276466),(35,262474420308425731350280232983),(37,58492806847479776270408966346908098587),(38,9150666050926625734753),(39,544998783743385631),(40,111611974221965),(44,1035928528602734689),(45,63228026003509),(47,9335137991967364071457),(48,139104395567159),(49,87421711753262),(50,12765709912188456771610),(55,4169428061659701960721),(56,87414261645336),(57,8486322008206633984042),(58,1823983689688825871),(59,100955857984391784306040843),(60,213858165866511),(61,19109822793423367188100046196108943382),(63,103367622162051221562908697),(66,72845861012834956428271662),(68,79724190687278),(69,87420906364974),(70,8671005642624014049326),(71,128655343083563),(73,648596970684858415),(74,711647365468045359),(76,1432403508107330042181900375915180327583513747116402656373032150712337),(78,11419330876944643449414968183578153070633911828504),(79,747748126294438480562763456529),(81,4243124977508542398470),(82,128658297274382),(83,1117019163707097185),(87,9150666050929377624119),(92,139103322177693),(96,1139543212648317146),(98,1008893737302343713),(101,1892466),(102,13355960682153648021546),(104,6936868841789886739469421718454287),(106,986399381619040371),(107,58830785044494),(108,1139532211961094177),(109,1288129551133827098),(110,544757698065646726459652522136),(111,9335047883686570516513),(113,136355549806624),(114,1085497266796634158),(115,83566574952471),(116,1135039062526869536),(122,2515318406800869495211766445293600),(123,8301989711199870353441),(127,1139547609620979900),(130,309521583406466637505262526490),(133,130306826412147),(135,48060446690969484299477039),(137,12618117938603603976223),(138,139103321661456),(140,123709756268701),(142,131952066838671),(143,216440357003577609081793375633442158682142),(144,68009604453651418717520008),(145,7018540703383674711204479551922202),(146,933990),(148,1841989291971141638),(149,990912328102273181),(150,1288059732145463303),(152,34760565182894980355915805),(154,76473745650166570784825548),(155,1139547610023182369),(157,12483182623),(159,1396146124410445831),(162,27202970889757340920266758),(163,842273747041992855),(168,1540294301392265238),(170,1053966022560948339),(175,1058466319626756211),(179,981871590655615111),(180,5111781311225788864693704405246007),(181,986375739971616902),(182,716158662817816622),(183,123155772473377),(185,3947868971642803986461),(188,9298212981918739095607),(190,129202213937266),(191,71031291678273249297186862),(192,76473302833720013427794067),(194,1058470171943985198),(195,120409141239967),(198,12215058455),(200,104580348519858393358008346),(202,9335137998015013797935),(203,614090803668837671664438034464),(204,109417084915129658791116915),(205,7708211984171665776226566818062434),(206,63228093358106),(208,188031924060182),(209,1053962170042048571),(210,1288047087694594062),(211,626470506330021851826008490128),(213,716157013214765191),(219,86871888822305),(220,86871888756769),(221,86446866914363999456067615),(222,86871620321313),(223,8080218893168157122582),(224,123155906691105),(225,85772108693537),(227,11437733490063571353655),(228,7140032177226853480985126740172832),(231,111234457600773039487164461),(233,222104838832168),(234,8892366574258851520558),(239,34760565182894980355907613),(240,11437526317883373985814),(245,136904298946705),(246,100616656707630),(247,92919940833326),(248,127004935774254),(249,11142887295272188502030),(251,100616522227758),(252,824250549150687278),(253,127004801294382),(254,3246996269736592064526),(255,824246153319104646),(256,71032878246906565814698030),(264,63228496027733),(268,123155906756641),(270,623996742093032377855052742828),(271,9335047917221809381409),(274,1053968771272802351),(279,1630361895557357579),(281,72543814029848144442220577),(282,4036922185888840249218562394648995687376961574),(283,102815948431406),(284,1085462628623540270),(285,1085491217469513751),(286,279803768687289336509740867598),(288,102815813951534),(289,129205167022126),(290,55497419014481076277212345713727520782),(292,1080987620392665232),(293,1053968764427460658),(294,1053936882281431087),(298,1134992877668802592),(300,8486065290387919740960),(304,614088988213581960630267174968),(305,9150593986733705986141),(306,1139534413333717165),(308,37783396492986988106031126),(309,136905037275306),(311,74961665939322517894856736),(312,5132063720829809807805934358913071),(313,15089954598690576482310),(314,138546586230899),(317,1360113478899417102),(318,393712085986813761698077720609),(319,1360112928808026126),(320,97318256042030),(321,97318255845422),(322,1499250),(323,8523238029752802369582),(324,96768433111086),(325,96768432914478),(327,93469629595694),(329,9335137998007966638136),(331,5503500310),(334,4132304886632550826000),(336,12655011426748204441625),(337,97318121644078),(338,132503030800430),(339,544997683828957216),(340,128658297274511),(342,797231703320035375),(343,131953543487535),(344,86864572973078),(345,128658296430691),(346,131953543487632),(350,4612203991212367454255),(351,5131915129939209256279175743225883),(355,100058712498202),(357,8782565626241584057686447997763590),(359,12323479010009252757518),(361,102816485367922),(362,138550948626493),(364,102816619585650),(366,102816350888050),(367,76171477202666982470475864),(368,819754100241612915),(371,563003285842427921),(373,129207784169611),(374,8080390061294441136160),(377,102816753819818),(378,563012083009675306),(380,9298140883638408863804),(381,307043890308155370335036063782),(382,71032472477069996270444659),(383,1540314093406969947),(387,3579069212451420864552),(389,846785747436581176239911788595),(390,1396146674501828646),(391,6899902026120057217070),(392,1396146674501730326),(393,1396146124410372118),(394,74962292894414048764092431),(395,1499238),(396,851248505401106459),(397,842273747042099354),(404,544998782736457753),(407,8633913987296629211182),(410,752164366870962246),(413,1135043460572610649),(414,1040424983082360878),(415,1116996623853338792),(416,74054824005140013426073642),(420,871547571053319614282514890784),(421,8486322026355018293290),(424,1414163272303001642),(426,940939013525403961419945697309),(427,66194370739048437453832234),(429,139104395993304),(438,9150422813663176695866),(440,4464575984982607462439),(443,31608697295080418924138855075098418329493780447238),(444,6936818045460759494702),(453,5132063720829809803322679857987740),(454,6912819214),(456,8043492070650799120522),(457,1117024664621424808),(458,119857236893723),(459,463901001343385614),(460,123623216840921568749264910),(461,25840670990358),(465,220457719136328),(466,1062978719373680686),(470,66528171450393),(473,76170591479711774303592480),(477,138548934877277),(478,8560329705973458714759),(479,1139543210299138205),(480,1085494518957285422),(487,71032915140374922225860654),(489,76171219020335034714685486),(490,53331481591822),(491,132506990485703),(492,25840670990362),(493,563013182521303071),(494,12618581872588349693977),(495,12987016787981905887309),(496,1085494517749325969),(498,563012083009683516),(500,123709822918678),(506,3925396716716939097658544245706516263455686687),(507,12766687287315840360467),(508,1058437182568620078),(509,11437526317883374034969),(510,6899902023371278147630),(511,121510666264714),(514,86871888511009),(515,76473192009122788559372335),(516,1040428282355720238),(517,9335169526511208603694),(519,792727003308638254),(522,9335169526511544574067),(524,1504258905356886023),(525,59380809293866),(526,87420973473838),(527,63228026224662),(529,9298276025714439249980),(531,114856254893638867550675059),(535,9150296708472409554976),(536,8670987648018592907310),(540,86442144147048117584379915),(547,1058448727910498350),(549,1085460978416599086),(551,1139539363686473843),(552,500184299868538469886584078382),(553,1414190210337841178),(555,136904298438801),(558,4612203994514123972650),(561,87421241925678),(564,114852565094406978030247963),(569,12322834914988928417806),(570,120410819158130),(572,120410684416114),(573,9298276037814301646908),(574,116562393710707),(575,132506251927705),(576,792726452680319022),(577,9335065931621728469106),(578,9335110967618539069486),(579,921139219441970303187357696050),(582,990912329109028979),(583,8634062599486658658419),(584,846779545893888046),(586,12214067223),(587,842274846687969326),(588,8080516174183534911534),(589,1139543212715114672),(591,75263749811297729922900116),(596,1013430326775996573),(598,8670811979043004538926),(607,1085468126920122414),(609,1085468126852767790),(610,1058442679187234862),(611,6936818037214422122542),(613,1585335794821341216),(614,66526963793952),(615,139103322177681),(616,9335110970919087186035),(617,136903761952921),(619,136354474885152),(621,136349642965014),(622,136351656902713),(625,8633918497493259206703),(626,1040428280677720110),(629,1053962719663833171),(630,8633846428353745231919),(631,8597218666330316947502),(632,409873750947938318),(633,71032730817071915744944174),(635,7139707791294703826635941063417879),(643,626472622171607635956560248947),(644,1747449987975569480),(646,12765628837499559452698),(647,87421510361134),(648,8670951602178875449390),(650,569507430690077997635290054702),(653,1837521980522823709),(657,1058449279075696686),(664,9335169526510470668403),(667,424),(668,76473413581746696365514897),(670,995374690136760351),(672,1288079523354763275),(673,102816485187731),(674,1085496718316118062),(675,1135030815786868892),(677,14315155339691296514137),(679,1116992773346967583),(680,707149813825380413),(682,1035891143395065898),(683,96767426256942),(685,1585333595798110240),(686,53332488683552),(688,1058448728715903022),(690,8633923006042299793455),(697,1062978719843835950),(698,62129386676241),(700,15436898419),(701,15705333875),(703,716157012946329734),(707,10662731543242737508390),(713,111230030490288337657135151),(714,100615985537169),(719,79172421353519),(720,9335137998015013806126),(722,32989308600346),(724,4612231017211802509372),(726,5906251798),(729,8892393607402762928297),(730,623996742093032377854448730280),(731,136354475475033),(735,8486322025807008301102),(738,120407194689582),(740,74962256262154478055858268),(741,1053962721878499375),(748,1085460428459401262),(750,1085494515199189038),(751,9335110967619747274798),(752,1035886744274690095),(753,8080516178031087247406),(755,72844680538322124657705006),(757,9334894760748007702574),(758,9187564045424129376432),(759,716157013416009774),(761,1085460979356147758),(762,8670987648018593161262),(763,563012083009724464),(764,428),(765,9298240006267967332398),(766,9298240005717674393659),(767,9298276008122253205596),(769,128657491124250),(771,792726452881645614),(772,9335043393282626437235),(773,1657386792527921232),(774,1396214294466838550),(775,6936818046562150465651),(776,1657386792527724592),(777,1657386792259289136),(778,950359589014364275),(779,9335115471219240435867),(780,13872514559911175979096),(781,113652235457531251960594505),(782,1085454931639541806),(784,76473708666594335116320883),(787,1085458779393343534),(788,100615985512586),(789,87421711638574),(790,886458769066294875691212464150),(795,16443400306),(796,68312389427989571186147442),(797,134705409581170),(798,76473708738656327737770163),(799,15235440754),(800,15235178610),(801,14161436786),(802,124808731189362),(803,3800398604592329515025),(807,76170997447703980284264494),(813,1058448726903808046),(814,432),(815,87421443170350),(816,139104664068210),(817,1585333595798208544),(819,16644522142),(820,517973337956999210),(821,413),(822,72846525437937515333238830),(823,130307833176253),(824,563016481593114715),(827,8671010148971480932398),(828,13208949747138566045766),(830,136354878374003),(833,1085496714423746606),(834,1693419988130267224),(835,842267148361449518),(837,8633913992795328397358),(838,139103321661585),(839,1099002567986659442),(840,53332220182560),(841,9335169526510873321587),(848,1085458779393286190),(849,1711436585663037500),(851,1711436585126035516),(853,1049465718582886446),(854,132503030603822),(857,8633895941007986835498),(858,87421241843758),(860,12281716825),(861,9334894775044209459368),(866,544997684231733304),(867,131952066904210),(868,62128917250080),(869,213856219643910),(871,1896135297608646678),(874,34456525915544702910005266),(876,224851335921670),(878,72844274430684240670031904),(879,3481903),(880,3514655),(881,3547451),(883,96768164479022),(884,3383583),(885,9335174029561348718773),(886,1085454381278830623),(887,563016480385097808),(889,3547423),(893,3318049),(896,220455571390504),(897,216059672625224),(899,508963386433069073),(902,3186987),(905,3350827),(906,1139540460647653546),(908,71031291804385585078034547),(910,986391132329042035),(911,2744623),(912,1080943082385825830),(914,517972787932028935),(915,17531416866987303042629638),(916,86446682424454196249231391),(918,15054128499943426236448),(920,3449143),(921,12987070844371908952093),(923,3547447),(924,100954603745421208274419759),(925,58830448975883),(930,1135030266030686301),(931,66524144877593),(933,43985163116575),(934,4612231017210392829981),(936,479174403896110729694757221858359938121759),(937,224306009833544),(938,4427691501835755511848),(939,1360118426701742121),(940,120407194837127),(941,4464621029225822289934),(943,183632065593358),(944,58829979648070),(945,3514703),(949,104580717454763507585368090),(950,7018421895296153251793291576598554),(953,3514711),(955,17594266599438),(960,3514715),(961,224306882355276),(965,563003285842886688),(967,842271545871089778),(969,34155991763778151360233489),(970,986403780672577675),(972,58830785044560),(974,409872651034083359),(978,1053969871657287846),(980,3481959),(984,563016481593032760),(987,1117016416606290072),(988,3416427),(990,3481963),(999,420),(1001,1585329197751697440),(1002,132503030833198),(1004,58830046847058),(1005,15090724699382107717642),(1006,6912933910),(1007,13651108587333000847410),(1010,1288047087694594065),(1012,7626493056676983223126425174900808),(1013,86871284777103),(1015,119860794843274),(1017,3449191),(1019,819734299166367770),(1020,63228831555672),(1022,563016481593065532),(1023,13577884581334025592879),(1024,66526963794000),(1025,9298244509318241452204),(1026,1035927980456927274),(1027,134704335569011),(1028,517972787932479526),(1029,111834936455217595212906546),(1030,8855491084563197567006),(1031,63779392733266),(1033,711654513233231905),(1041,131956428898385),(1043,30239724142623),(1047,1035951069798801479),(1054,309521584070576447957808676896),(1055,9298240005718076661856),(1056,53332488618016),(1057,100948885025055534723031063),(1058,76170591488721168286089246),(1062,109412398870107955571154991),(1067,72544035688058038629695535),(1069,131956831666320),(1081,842268248410013742),(1084,871585959134110364018242494496),(1085,623989487689330235919275655198),(1101,2951812344557387202574),(1102,63779392675890),(1109,30239925518358),(1121,623996741465770981068261556284),(1126,1116992773346967574),(1132,119857237205085),(1134,123155906789409),(1136,1139543212648112304),(1140,517972787932512298),(1141,626472622134709627167687671923),(1143,26391433527334),(1144,4169446095848346984465),(1145,1657386792527921249),(1147,842258351462817825),(1150,66527433523256),(1151,6936818032266620067982),(1152,36573880323514957748928556),(1153,1135026959375073312),(1156,50583642456090),(1157,27506124898062205689487366),(1158,990912328639144083),(1160,3579064711052024610838),(1163,12322934006825852723217),(1164,139104395993241),(1166,58830449360938),(1167,139100771573917),(1168,1035927980457377815),(1169,247715023680618510),(1170,1058448728111824942),(1172,11142315338119512449038),(1177,121504357154906),(1181,1139543212648317130),(1182,8080367511959618453526),(1183,132503232192558),(1185,1139513522008596634),(1186,416),(1187,3514721),(1188,3481935),(1190,123155504037921),(1191,13651153631026661310514),(1192,62129319321614),(1193,3416379),(1194,8264992611671437213754),(1195,102814874558598),(1196,1053968771272278030),(1197,87421711769734),(1198,8486322008206566809616),(1199,139103322218696),(1200,120407194820742),(1201,2810167),(1202,3449175),(1204,343),(1206,2066283061724913590298),(1208,463901001410535438),(1209,3547439),(1211,1396148323769171987),(1214,1117015865104736310),(1215,48383209693215),(1216,3416445),(1217,213310893555784),(1218,87421510311982),(1219,74961665795205130460020768),(1221,102815008759955),(1222,188031924109334),(1223,1540287702912917535),(1224,986391133402873998),(1226,102815008776326),(1231,139103322112157),(1232,111230030891126848917733406),(1233,409868250168680467),(1234,15436701710),(1235,2892111),(1237,1504334232372256782),(1238,9298244509318174343337),(1239,1058449279075737739),(1241,120402764980251),(1242,2744607),(1244,139102986346675),(1246,931039717331005828323848421448),(1247,563012082338103325),(1251,66526963695648),(1252,8633787858466026315806),(1253,8634112177563386011744),(1254,8265123215508995563547),(1255,8486484158688436879385),(1257,9298240005711164497980),(1259,3449203),(1261,1053962723422060682),(1262,94018915745931),(1263,614087777147908495055494832150),(1264,8486484158686758821927),(1265,4612231017210728374301),(1266,102816753819802),(1267,100615985512601),(1269,132506252378321),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,102815008792726),(1273,9298275992726473170974),(1274,3416435),(1277,13651153631026661179442),(1278,1288055334031802390),(1279,990912328639144095),(1280,13208332681418425950255),(1281,129207784136843),(1282,8892393616199057277072),(1283,129207784038539),(1284,1139543212648317098),(1285,940939013525403965817992208413),(1288,8486511167090249170966),(1290,2040035),(1292,1859767),(1293,116009148301459),(1294,8634067138824843657331),(1295,9335115471219240378523),(1296,15828342363011576168470),(1297,1058448727105191982),(1302,990912328773484659),(1305,819734300642762767),(1306,14160543766),(1307,1540297597712261145),(1311,481918149437308975),(1312,1085497268072218825),(1313,986391134678106271),(1314,15435759638),(1315,1540350927046377494),(1317,842273747645841542),(1318,30238717501454),(1319,990912328102043782),(1320,7342497225312351914061631659786246),(1322,123709890977992),(1324,1396207697464320022),(1325,1540284403572727833),(1326,8486484145494297346078),(1327,132506252435609),(1329,136904298930380),(1330,65891770349261106879070289),(1332,72544035197118946243510303),(1335,87421510361227),(1336,15101264077),(1337,76170960693819721980370974),(1338,842273747041992818),(1339,15101296841),(1340,1139534415481421978),(1341,9335151511563211866284),(1342,1292669442698674232),(1343,1053962167961673759),(1344,1139544861244612796),(1345,623994323613861535831061430302),(1346,123709823754385),(1348,13651644583316340760626),(1350,9334894774494520754291),(1353,1053963273782313164),(1357,4169401060405654667278),(1362,123709622419609),(1365,134702725243050),(1367,13208413755560453562471),(1370,1053962170175938590),(1374,1585333595798052896),(1375,1121528814205796521),(1376,1035951069798907993),(1378,1058469622188712051),(1379,9335137990317962666160),(1380,8670987639222432776239),(1384,129206173646947),(1385,8264857502583775559738),(1386,188023401283666),(1387,1288059732145463322),(1388,136905372737755),(1389,1139531114798792861),(1390,1085496717980688557),(1391,1139531115805499549),(1394,891425031574052344718489616454),(1395,132506252345520),(1399,1540297599927197718),(1400,98416962257043),(1401,1585329197751664672),(1402,1504264404861722698),(1404,10551947467966671740957),(1407,1053962721878532243),(1408,9298244509318241714380),(1413,378344154905853962),(1419,9335169523761758806131),(1420,981886983818403975),(1421,100066162573335),(1423,14020088509751536082989),(1430,120408805466259),(1431,2039922),(1432,3383355),(1433,100615985488010),(1434,129207784521837),(1437,17594266632214),(1440,3357685765020288434182),(1443,1139531664017686696),(1444,94909975052706117683920943),(1447,1139531664151781490),(1448,986399379404505203),(1449,123709018415241),(1450,100615985438855),(1452,12618608874397790568530),(1457,9335174027361318961352),(1458,123709756498077),(1462,4612203991214985011282),(1463,13577920662914648899632),(1470,13577920662914649423920),(1472,1504261105521393678),(1473,132503232192657),(1475,9335169523759611019379),(1476,114852565094406983399596124),(1480,626472622134709627167352127603),(1481,9335137999114123043026),(1485,15906463915),(1487,1085496717980950733),(1489,1630361895557636173),(1493,3357681261970484092943),(1494,132506990739537),(1496,12618090917005437100063),(1497,6899902032168378056819),(1503,9335169517714377220211),(1506,1612345298024603689),(1507,9664471121),(1510,1139527816330846322),(1511,76171182131347189529133243),(1514,9298244509318174744777),(1516,123155772538913),(1521,8634112154473641828406),(1526,132505379938449),(1527,1585335794821406800),(1529,91277847448039477437923375),(1531,6936818044912748806259),(1532,53331213156374),(1535,100615985537171),(1537,106394770402078996147478560),(1543,15435644942),(1544,921139219441970303187357958226),(1545,986399382491603098),(1547,87421443252359),(1549,13208413748962376736809),(1550,1288059732145463310),(1554,842266599142613106),(1557,106394622395774242019573792),(1562,716158662482223246),(1563,1540294300586934342),(1565,1585320401255899168),(1566,100615985512595),(1568,139104932864145),(1572,13356478657134496407594),(1576,1013430323286081569),(1578,120407127719969),(1579,100615985504398),(1581,1035907085978312785),(1582,1058448728715944075),(1588,986403780672577695),(1589,102816485294234),(1590,626472622171535567917967384691),(1591,1103481976277581939),(1592,1139531114798727325),(1599,120960977551507),(1602,102815008792718),(1606,1058470171877130378),(1607,8080516178031825715357),(1612,103366643761299),(1617,4243233054552609906714),(1619,103366643671194),(1620,28110587807869520008265734),(1623,1135011021960085660),(1624,1135011021960126620),(1625,98416425255046),(1629,13651113095329869160503),(1634,11437499272096421175334),(1635,66800826230520022209536136),(1636,986375739367628934),(1637,87420772081710),(1641,11585118260682304167978),(1647,86871082655759),(1648,183625354706958),(1654,1540279456575709215),(1655,1058469622188712090),(1659,1504264404458881038),(1661,10603585551),(1662,17531121683048928624328710),(1666,711653962940539014),(1669,126454440976414),(1681,986399381686542483),(1683,842273747646120104),(1685,1884231),(1691,1058470170803527819),(1700,123709286916241),(1702,7674638261116592070798),(1708,128657558593683),(1711,933959),(1714,13577348635934797389872),(1719,1085491220020134100),(1729,8855419025868774957083),(1734,131955691233424),(1738,8892344068353730928655),(1741,9298280541963685331113),(1742,1139531116342124698),(1749,1504258906900520977),(1756,824250551701291150),(1757,1499256),(1761,114852565094406981922807837),(1762,8634089657373004750986),(1763,9150404784419448447030),(1764,1396146674501730335),(1768,1058466323049701515),(1772,12618117945200270843926),(1773,139100906021032),(1779,13208413754460270772262),(1782,11437499272096421175318),(1783,1139513522210095258),(1788,1008926170479853643),(1800,1504258905357017119),(1801,11437526291494759424041),(1802,1008893184392421391),(1808,131951059410991),(1831,1085496717511073962),(1832,123709554925713),(1833,123705595469969),(1835,1751930493697449994),(1844,123709823328401),(1847,891425031574052344718489354278),(1857,132506252443793),(1859,129206173704365),(1865,1585388572453380128),(1872,120407194837142),(1874,9298001285247925452954),(1876,3288653839),(1877,1612345298024587311),(1882,819741997224288271),(1887,1139543211641364653),(1890,16106922065),(1891,9664061455),(1896,1612413468081053743),(1899,981884780364947479),(1902,134702188298408),(1906,1504255606821888014),(1913,9298244509318241558704),(1915,1824007880823758854),(1922,98967926169768),(1936,14905478146905801613352),(1937,1080950778497736734),(1941,940872213253382008009491488797),(1945,120407194738827),(1959,120407194714246),(1962,123709756219537),(1966,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6240d7811701b9 0x2e429c8d8d14ee 0x4c4425899f0a7e 0x197439b88ad1c26) (w 0x28fc1b58ca3024e 0x2a02036c2c3114e 0x206205cc5290682 0x22841ca89170a72)) (q (w 0x28fc1b5803d0172 0x22a4453822b1946 0x400985f90ec6 0x367201ec88f0586) (w 0x164a05cc0ff08fa 0x3764548819089a 0x132c5798295060d 0x19ac3c688a30bee))) (q (q (w 0xb0c51f8373057a 0x229c454803d115e 0x3fe0098001111e 0x139c23084fb1141) (w 0x49c5c489fb0a0a 0x115c3ff411787ce 0x3fc08b88ad02eb 0x8ac65185d30b86)) (q (w 0x22a445388af1692 0x1b8c33587fb0f9a 0x1ee43e789d70cba 0xb0c0008013128a) (w 0x11f201ec03d111e 0x36740c4849301a6 0xf1c4c140ff8a6a 0x20041ef86cb0c9a)))) (q (q (q (w 0xafc0a08cbb186e 0x20d407f88a10286 0x19ac3c684bb0e8e 0x1f3c4eb85f90ee6) (w 0xdea0cfc1270586 0x16c3a187b3039e 0x30c0c4405b9dee 0x228429a8d9d0172)) (q (w 0x49c34b88ad00b6 0x228a02dc84b06d6 0x16c33f819f00da 0x5cc09f836b1096) (w 0xb0c1158ca3147e 0x223c45488a70062 0x19ac3e680350afa 0x4009865d0e6e))) (q (q (w 0x1bec0e54035807a 0x82c3aa81d314b6 0x23cc2fb83eb17de 0x25c45485d31d8a) (w 0x19ac3e6878d01ba 0x16e0c785f90ee6 0x22b402d81751145 0x2d241b985c3022e)) (q (w 0x28fc0b982bd0ba6 0x22bc161822b1946 0x223c45488a70062 0x1b8c33587fb0f9a) (w 0x1ee43e789d70cba 0xf40008013128a 0xc65978013806a 0xd60708a59065d))))) (q (q (q (q (w 0x3140d980e115dd 0x229445188ad10c2 0x32c057403d801e 0xd40d8405b8026) (w 0xd600080c50366 0x16e0098b2f00b5 0x34ac33c85bb0855 0x1a3440c84450c16)) (q (w 0x22a406588a50b32 0x1304362406d915a 0x1b4057c83509ba 0xc1445680cb114a) (w 0x16c00988a71152 0x17e43b1866b0f9a 0x1b600087cf0fe6 0x356400440b98062))) (q (q (w 0x197c2fe80c38b8a 0x2bc447800100c6 0x218445688a9114a 0x2282057c305001e) (w 0x197c42583550186 0x30e43088a700c6 0x2e400980cb015d 0x359404c40af8062)) (q (w 0x8ac71088190b26 0x357c26d40998ba6 0x21344508f55031a 0x4c45688af0132) (w 0x1fec3e6853700b6 0x25143dc865d12e6 0x1b433588a71152 0x2bc44783050002)))) (q (q (q (w 0x13740e340138062 0xc14356861d0d16 0x2184009888f0002 0x110c2ad4031801e) (w 0x22b44478b310f1a 0x197439b80311032 0x291a018c01300c2 0x847a7831312c6)) (q (w 0x12ec070832f03ba 0xc406281b30362 0x22b444780010586 0xc6451800f10c2) (w 0x16e430861d178d 0x63447e807f0621 0x135c02d84dd106a 0x17e439b8773007a))) (q (q (w 0x32c45284bb0cba 0x22b418288a30062 0x68a018c00f0026 0x22b202dca5f08fe) (w 0x16c41a82c30e8e 0x4009888f0062 0x13041b88a3680b7 0x137441a818d0622)) (q (w 0x17e439b87731232 0x16c06588a50cba 0x22b400983050062 0x198c15f88a08063) (w 0x4c4425812701fe 0x384c2fc89470456 0x328c456865d0e6e 0x223c1618a3f06d6)))))) (q (q (q (q (q (w 0x16e00088a70062 0x1b641e383ef0ea5 0x30dc274864d1002 0x32ec15f81410286) (w 0x212c07f88a108d6 0x16c0b984bb027e 0x1e043b9822b115a 0x275c32e87370bf2)) (q (w 0xdac65181270f9e 0xc444782c3147e 0x20d202dc001114e 0x223c161805b0e8e) (w 0x1a46a6405b915a 0x27c1cb82911032 0x494219822b17e6 0x198c2828b4f03b6))) (q (q (w 0x22b44478061138e 0x19744b985f9128e 0x400988a70062 0x293a036c8a300b6) (w 0x2b4055802900a2 0xe5c148881900d2 0x10cc1158bf3013e 0x26f40e886588053)) (q (w 0x1fa43f387af0b46 0xa455e83a30e06 0x103428288d90a2e 0x212c25d89c70cc6) (w 0x18434b860100da 0x3c43088ad111e 0x19ac3f685f9128e 0x229c018865d12e6)))) (q (q (q (w 0x228c02d80010026 0x72c03c86f48053 0x2fcc1cb89770136 0x32c11588a503ca) (w 0x197439b897302e2 0x2b54184826080a3 0xadc45688a50fba 0x14442581730196)) (q (w 0x22b408880290976 0x17e43b9888f001e 0x16c00088a70062 0xfec45240299146) (w 0x32c32e873700a3 0x228c02d8029106a 0x212a014c031115a 0x37b4662823b03be))) (q (q (w 0x16e32e8737060a 0x197439b80511159 0xc40148919106a 0x137402d80cb0026) (w 0x229c01880291232 0x4c0008305111e 0xc630e816e8053 0xb9436587e3090d)) (q (w 0x1a2c15281db045e 0x37b40ee81e9016e 0x19fc0308697198a 0x25143dc865d0e6e) (w 0xb0c31a8001114e 0xa400987cf13ae 0x8ac0f2823480a3 0x1fcc45388a50566))))) (q (q (q (q (w 0x1b63e789450f72 0x445282b300a1 0x1a5c000806d111e 0x9741a84051911e) (w 0x1f9c38082270cd2 0xacc1778487178a 0x1b8c453824b114a 0x1f3c4eb87f30cba)) (q (w 0x444782c300a2 0x2cbc014867f0d2e 0xa601486730052 0x14645682750495) (w 0x1974379806b0871 0x4014817880d7 0x1b409d886080db 0x13241aa807080f3))) (q (q (w 0x1c645789031142 0xa4457806d04b1 0x26659788ac80ff 0x1fe03688a300fe) (w 0x229407684c10fb9 0x197437180c3106a 0x1e04457866b0ff6 0x40c780290bf2)) (q (w 0x223c03c806d0132 0x29545a980ac80f3 0x178422d8e831142 0x1fc04cc0691d8e) (w 0x8ac5f983970522 0x25cc00988a7114a 0x1e444780010cba 0x28fc1848aee80ff)))) (q (q (q (w 0xfec6698327013a 0x218411581e5023e 0x1cdc007803d115a 0x17e43b9865d0dc6) (w 0x223c03f8001114e 0x228c01488af114a 0x2b9a01ec06d165e 0x262036c45b0d5a)) (q (w 0x8ac5f983970522 0x4c44788a7114a 0xf4000865d12e6 0x143c40c403d80f2) (w 0x198c1dd814d0886 0x1e3445184d700e2 0x1974371866b0ff6 0x1c645685f90f02))) (q (q (w 0xb0c11d80631199 0x32c456830502d2 0xf4447886100e2 0xa400988a7001e) (w 0x2c7c1a440798002 0x1e34161864b1c26 0x334c39b866b0ff6 0x223c32e86e30456)) (q (w 0xf40658029115e 0x137423f8b4880ff 0xa4182805b0586 0x32c44780130002) (w 0x22b403f88a300b7 0x229c32e86e3007a 0xc203cc0790002 0xc1401a84dd00c6))))))) (q (q (q (q (q (q (w 0xc600788610026 0x227441a8a5f1141 0x32c161864b0e8e 0x223c45788ad0062) (w 0x4c32e8737007a 0x6e2009c0790052 0x284400403188fe 0x170c0f981cb0d3e)) (q (w 0x74c02480410df6 0x384c09f8b1f13da 0x278c19480bb147e 0x328c161864b13f6) (w 0x25cc33587fb001e 0x1ee43e789d70e6e 0x229c1158cd3128a 0x432e86e30026))) (q (q (w 0x12ec01488af111e 0x32c03c88ad1146 0xf4453805b007a 0x4c000865d0dc6) (w 0x4d2000c03d0ce6 0x12f4523400f8752 0x21fc35c86c88027 0x21fa014c0011152)) (q (w 0xf633a80358002 0x1622014c0291145 0x1f343d486131d52 0x14dc2cc844512a2) (w 0x22b440c8d2b1662 0x5aa020c88f114a 0x118c2878109020e 0x16e33380350082)))) (q (q (q (w 0x10445082ff08c5 0x16c2fc8773114a 0x16e01e88a90cce 0x16e02d82850069) (w 0x199a031c1090d69 0x2d540044079807a 0x167c03fcb2d1e66 0x22a445288ad0b32)) (q (w 0x16c01a80790133 0x1fe204dc0350cea 0x282c45784cf0962 0x16544258285111e) (w 0x1e044a989811032 0x16642fc89450aea 0x22a445288ad1142 0xd402d8029013b))) (q (q (w 0xa601e809b00f2 0xa402dc67b0069 0x26e02688a28053 0x43c3ad409f96aa) (w 0x315c0a48069018a 0x22944118bff13ce 0x21fc0b7894d115a 0x21fc04f80010052)) (q (w 0xfe2014c6670002 0x27e2318b33063e 0x22c04f831f065d 0x21fc33384630a1e) (w 0x26404e409f8002 0x199c014800110fe 0x672014c041013e 0x10645188a111b2))))) (q (q (q (q (w 0x443f867b0051 0x443f86751152 0x1640fc86a08053 0x20c426486dc8133) (w 0x4441888b09ba 0x16944c3409d8052 0x56c060874505aa 0x2461a81b5024e)) (q (w 0x8842bc84c51666 0x187404e81f70be6 0x1ab403c808b0dce 0x155c6dc409f8052) (w 0xa4373840b049e 0x2ae4ad850e8143 0x1ab437381f71e9d 0x2b603c80290116))) (q (q (w 0xb5405680a71185 0x7dc04f80a10156 0x187435686e7013a 0xa403c85f30116) (w 0x76c50f81b4813b 0x69c1418b33054a 0x30449d8a09074a 0xa403c840b0bd2)) (q (w 0x1e3460188a2813f 0x40c75080a18cd6 0x2b60b689e68157 0xbb2050c0350142) (w 0x16dc45183b3029a 0x21e445140af8142 0x284057866b0f1a 0x27401a8579013e)))) (q (q (q (w 0x110c4e3409f80f2 0x2be46a88210143 0x7dc665824f051d 0x29c45140b98006) (w 0xa420580b90177 0x2e604f8079006a 0x2bc056807106d9 0xd4335878d1806)) (q (w 0x27404f80b91146 0x2d5402c407180f2 0x228c055809d915a 0xd42bc8029032a) (w 0x1ec204fc07900e2 0x7419083230b6e 0x27ec08482b7036a 0x118439c88ad00b2))) (q (q (w 0x141427f84fd07ce 0x27c0e48c2b029a 0x251c4eb88a3013a 0x6542fc87cf0ec6) (w 0x1c401a85790052 0x1744502409f80f2 0x229c49486690522 0x223c4528ec7011e)) (q (w 0x27432e89730052 0xa429880351146 0x1cb41178272811f 0x22bc1598051114e) (w 0x2c29b87bd111e 0x228c4568059011e 0xd404f85f9128e 0xd2028c07900e2)))))) (q (q (q (q (q (w 0x299462d4071813a 0x1c445684bb138e 0x16c03c80511146 0x1c603f807880a3) (w 0x17fc1ca84150c05 0x3a0c282888f0b2a 0x4014807910fe 0x144000887f00e2)) (q (w 0x1fe08c807880e3 0xa41c585311525 0x28c0998452811f 0x147c195859b1202) (w 0x1d343d886850d46 0x23c45782d50c96 0x2b54075846108ca 0x16c45284c10fba))) (q (q (w 0x1fb40148a5f106a 0x17e43b9865d0dc6 0x1fec213807f1096 0x23e456888f1662) (w 0x18ac004409d80a2 0x1e404fcbff00c6 0x22bc06086028157 0x228442583951b86)) (q (w 0x2b62bc8029111e 0x2b205cc4c10ff1 0x19ac3fd80350156 0x22b401a867b013a) (w 0x229405c88348157 0xa423f80b99142 0x22ba028c09d00a2 0x212c1128dc30182)))) (q (q (q (w 0x15e4014888f1142 0x1fec055807100a2 0x20d2028c09d0cd6 0x142038c8a11bb2) (w 0x14645680350cf6 0x1e4000809f10fd 0x1fec04780ac813b 0x16c02c866b1146)) (q (w 0x443f8063115a 0x2532047c09d00f2 0x1d644b0807f13ce 0x1e4000887f0b2a) (w 0x228c6d5831680ff 0x443f85951032 0x11fc33d80b8813b 0x17e43b1807f013a))) (q (q (w 0x23c03c8029115a 0x1fe000805110fe 0x6441f38ac9114d 0x229402c838d12c2) (w 0x49c0b78b550af2 0x279c62b805300d2 0x2314000887f17b2 0x17e43c0805b014e)) (q (w 0x21fc03c816f16aa 0x1fc04780510002 0x6743fe88ba80b7 0x3a0c346850505aa) (w 0x315c09380530126 0x1e40148a5f13ce 0x1fc047800110fe 0x2cb4664405380b6))))) (q (q (q (q (w 0x116c06c87b70a8e 0xa4000887f1d06 0x14403c80530386 0x70a029c05b00fe) (w 0x2d540d78b1914be 0x443f80290212 0x14c456400180f2 0x14403f805b0002)) (q (w 0x20dc0a8883a8003 0x14651085f88053 0xd4142803d0001 0x9601288d08003) (w 0xd611c84c303b5 0xe3201ec3470001 0x173c1f3820100d2 0x14e00082430af2))) (q (q (w 0xa444548d651159 0x14c0028bb30932 0x15e42b985d10486 0x19ac3e688a50002) (w 0x16e27a860880a7 0xa3c0ee80f51149 0x22b4451803f11ba 0x16e434b8c711152)) (q (w 0x229203cc0010486 0xfc14781dd1bce 0x17ec2b588a9115a 0x90c29b87a900f2) (w 0x1e4a01fc00100a6 0x70440c82910d72 0x1340fc84ad0512 0x22b445188a50b32)))) (q (q (q (w 0x4121803f1152 0x6ec4da8af4807f 0x22a443088a3114a 0x2eca029c00110fe) (w 0x60202dc00100b6 0x402d8c99019e 0xf9c46e805280b7 0x15e42fd85cf18e2)) (q (w 0xfc59780010486 0x29ea01fc03f0cea 0x26e45c8405398de 0x41c28adb0a6a) (w 0x10a41cc851a80f3 0x212c33c8abd0fa6 0x218445182b30aaa 0x1e34456887f1152))) (q (q (w 0x1ea432e86f30cd6 0x88403c807f8a6e 0x18f203cc697032e 0x2b6c29a8d9d1736) (w 0x40ab838515be 0x8dc01f8078811f 0x23c46e40798002 0x1c4c118407980f2)) (q (w 0x2dbc305851b04b6 0x1dc15385990fa6 0x2294762807f1096 0x22b445488611146) (w 0x1bcc33587cd0f1a 0x237429b89490cba 0x1a5c0cb807f807a 0x1e40008c7111ba)))))))) (q (q (q (q (q (q (q (w 0x11744714079807e 0x27646d808f919e 0x27e45e883f0cd1 0x2744528aaf1151) (w 0x14dc3d48221114e 0xd9c0ab807e813b 0x229c04e89d306d6 0xfc03c88ad0002)) (q (w 0x11744df885080f3 0x304472b87e280ff 0x13e409384611676 0x122448e83e709fe) (w 0x1f4c03b856d0a0a 0x1e3444688d10d92 0x252432e86f30cd6 0x1de3e789d70a6e))) (q (q (w 0x18544ed407f80fe 0x4635836907fa 0x2ae22e8870813b 0x22fa056c86b10ce) (w 0xb34000409f813e 0x30e16880008173 0x206cc2d30001 0xdf400040dd86fe)) (q (w 0x3d611f800081d7 0x2081c2470001 0x1e3c000410f8486 0x4660b28000822f) (w 0x208fc1630001 0x584000412582ae 0x4ce0ae80008263 0x209ac35f0001)))) (q (q (q (w 0x52c000413b82a6 0x5060ac8000827f 0x20a1c14f0001 0xd9c000414986c6) (w 0x5361b280008297 0x20a7c3850001 0xf4118415386d2 0x56616c800082af)) (q (w 0x20adc2370001 0xb74000415d8482 0x58e16b800082c3 0x20b2c3590001) (w 0xe0400041698706 0x5b61ae800082d7 0x25520b9c98b0001 0x26540004175807a))) (q (q (w 0x6064f2800082f3 0x20c4caab0001 0x2644000418f990a 0x65648680008323) (w 0x20cbcc250001 0x1e54000419f979e 0x69e1fe80008347 0x33f20d4c4070001)) (q (w 0x329c00041ad807a 0x70e01e8ad28377 0x20e2c4310001 0x21cc00041c7888e) (w 0x72e63880008393 0x20e7c2f30001 0x374400041d19a4e 0x77e228800083a7))))) (q (q (q (q (w 0x20f1cd230001 0x37bc00041e9890a 0x7d6248800083e7 0x2100c4970001) (w 0xf40a242058932 0x81e38e8000828b 0x2105c3790001 0x255c00040d581aa)) (q (w 0x85e2638000841b 0x2111cea50001 0x1444000422789c6 0x4ae09580008453) (w 0x2115cd370001 0x183c000422f94ea 0x8d65fb80008463 0x211bc5230001))) (q (q (w 0x1584000423998ba 0x8fe4ff80008477 0x2120caff0001 0x323c0004147828e) (w 0x61e0c380008487 0x2123c7150001 0x15cc000424f8aca 0x9662d0800084af)) (q (w 0x212dc3d30001 0x172c000425d924a 0x98618d800084bf 0x2139c7190001) (w 0x26bc00042758bbe 0x9e6634800084ef 0x2141cadb0001 0x178c000428d9bb6)))) (q (q (q (w 0xa662f38000852b 0x214dc8ff0001 0xf436a429f9766 0xae656e8000854f) (w 0x215ec6390001 0x99400042bf951a 0xb062fa800084cb 0x2161cb650001)) (q (w 0xf4393417f82fe 0xb362fd80008593 0x2168c64f0001 0x196c00042d39d7e) (w 0xb5e33b800085ab 0x20cdc19b0001 0x247c00042d998d6 0xb76521800085b7))) (q (q (w 0x2171c8f70001 0x1a1c00042e58bd6 0x7560ea800085db 0x2177c3cf0001) (w 0x8c00042f18952 0xbce18780008047 0x2143c2870001 0x13cc00042ff93e2)) (q (w 0xc265258000860f 0x2187c5430001 0x288c000431795be 0xb2e01e82ca8637) (w 0x294218ec6bb0001 0x250c000431f807a 0x34601e80d08003 0x232201ec03d008d)))))) (q (q (q (q (q (w 0x22fc46988690ea2 0x2524335878d09c2 0xfc2fc87730a6e 0xf9c7498a2c808f) (w 0x19ac3c6856d123a 0x3c02388a50442 0x12ba007c079007e 0x3e41da812709d6)) (q (w 0x220c43288bd15ae 0x197437988a9001e 0x57401f85f90ee6 0xf9c282812a801f) (w 0x1dc2e985c30fa6 0x1ef4335878d00fe 0x2b445480778a6e 0xfc023800f013e))) (q (q (w 0x3e11080790cfe 0x11741f38317115d 0x229c46e88a511d2 0xfc110800f1152) (w 0x12e425983f4801f 0x19ac3c68a691242 0x17e43b985371292 0x3b1430840479676)) (q (w 0x19ac3e685d704a6 0x2dc5f1863480ff 0x6b204fc0ef016a 0x11a056c04300fe) (w 0x237404e812709c2 0x2b5c44140478396 0x222205ac65d0de6 0x2d402380b795ae)))) (q (q (q (w 0x274093865d0de6 0x11e43081cb11ba 0x3be46b89bf10a5 0x2d407780ad00ed) (w 0x3409280470cfe 0x27c32e86f3034a 0x275c04e81271676 0x2a0c43240778f9e)) (q (w 0x27409288a900ee 0xfc03c800f008e 0x4942b6819a80ef 0x229c46e88a5115e) (w 0x3c02380771152 0x19ac29b87fb0f7a 0x11e415e400f807e 0x277a023c2ed022e))) (q (q (w 0x218407c88a3037e 0x181a03bc4e110fe 0x3c03b40798546 0x28d203bc00f165e) (w 0x21841da89db01f2 0x10140168860815b 0x3c5978077001e 0xb60ae848e801f)) (q (w 0xc8203bc04d000a 0x2cec43040b591d6 0x4d40b680b501c2 0x7dc0ad8077024e) (w 0x3cac04740b5809a 0x212c36480ef0676 0x1fec05a8077024a 0xa1411088a90cd6))))) (q (q (q (q (w 0x22fc55788bc80ef 0xa1429b87a9011f 0x22a401f8077118a 0x208c2174077801e) (w 0x1340fb828f0112 0x13404788c4809b 0xa1445485370f52 0x19d401f800f00ee)) (q (w 0x16a4142404d801e 0xa0c0a688af06d6 0x22b446e81251152 0x1dc557815880ef) (w 0x1ea445388a9115a 0x3c02688a50a6e 0x3e0078675007e 0x12ec437898f119d))) (q (q (w 0x13fa01fcb5912fa 0x76c20082a5158e 0x57408780dd0a62 0x1de3568254809b) (w 0x2f8c4468dc70c5d 0x17e43b9803e811f 0x228c4ed8461016b 0x2062077c10f02ba)) (q (w 0x17043f285d101ca 0x88415988a710c2 0x56663683a7021e 0x14dc3de865d0de6) (w 0x66e007812702da 0x694433866910d1 0x2e1c2ec85d100d2 0x3c0ea819b03b6)))) (q (q (q (w 0x2432e86f30442 0x49c0b6815d023e 0x1094420419b821e 0x21841dd891d034a) (w 0x197437982b3114e 0x49c09282210336 0x3be07788a3021e 0xaf423080b51145)) (q (w 0x2d6087857701de 0xa9424d86a91725 0x16d20cdc66103b6 0x66c60186ad00f2) (w 0x5b401f84610d1e 0x1dcc335878d024a 0x2d408f80090bf2 0x7542bb80ef02ba))) (q (q (w 0x21920cdc10f001e 0x1bcc0cd888315ae 0x2d605a81270cba 0x219445e86471039) (w 0x11844b4803f1106 0x45c10b807913b6 0x2d409a816501de 0x228a01fc10f02ba)) (q (w 0x331c1c7407780ee 0x2fb429782d0816b 0x6541448213016a 0x1fac067893f03b6) (w 0xc6c11b829f05b2 0x21fc56b8860816b 0x3740ed40ef8de6 0x49c077865c822f))))))) (q (q (q (q (q (q (w 0x68a0cdc153032b 0x7bc00480570c86 0x24fc0ed82890516 0x19f40cd80d902c2) (w 0xfe00781d5007e 0x22411d80b502fd 0x4940f480850896 0x43c10c88dd0382)) (q (w 0x2b20b0c00f03aa 0x7044528125010a 0x21fc0b0821911ba 0x8ea01fc00f007e) (w 0x2632056c10f016a 0x1a5425884d31636 0x3bc0c481cf0eea 0x231a05ac10f071e))) (q (q (w 0x2c6c5084025804a 0x31bc34a84b109a6 0x47c05a82310292 0x19b40568127024a) (w 0x393c135816104b2 0x2cbc50a81d5021e 0x2872056c03f001e 0x2b1c30f8c7f082e)) (q (w 0x7cc0ed82a50b62 0xeaa05ac14d165e 0x14542d780e50216 0x2d40028d9b04b6) (w 0x123c4ed80cf08ee 0x3960ea8b2f034e 0xa94782830f00ed 0x33c23b80b501ca)))) (q (q (q (w 0x69c04e89db091e 0xfc0078b2f03aa 0xcd435040b5815a 0x24844438009076a) (w 0x1bcc3fb8b3b15ae 0x46408f88610cba 0x3c59780b5024e 0x39205ac0ad007e)) (q (w 0x23740e081250d5a 0x3c01f80ad016a 0xa642bc8306807f 0x2b6087823b045e) (w 0x2416a81f70641 0x524146838f039e 0x47c10287d503a2 0x12fc12180ad0232))) (q (q (w 0x78c24740ad821e 0x14c40ae804d0802 0x3961308288816b 0x2b433a840b016a) (w 0x8740f683208217 0x58c12081618b6a 0x2b40ad815d091e 0x231a0c4c10b0cea)) (q (w 0x7e415b89cb129e 0x62445681530512 0x19d43e789d70216 0x3ac03b4189815a) (w 0x54c0a68f05009a 0x6243ea82a503a2 0x203a0c4c675050a 0x42c23088af0c96))))) (q (q (q (q (w 0x214356856d13b6 0x86446e81c1114a 0xa140c488ad114e 0xfc00780ad0cea) (w 0x1a40d28860810b 0x103c17681f70dce 0x1bcc09288dd024e 0xfc042811f0cba)) (q (w 0x5b40ac8f04815b 0x1bcc09288dd024e 0x21429b87bd0cba 0x3c33a80ad054a) (w 0xa943ea831d007e 0x1dc007803f015a 0x21409288dd015a 0x3e01f8285001e))) (q (q (w 0x229a01fc0c31721 0x21611080779892 0x2232056c5370f7a 0x52a085c88508ba) (w 0x23643e9415986d6 0x68e32082cc8337 0x71205bc0b710d5 0x25fc43041bf9406)) (q (w 0x22b445284bb076a 0x1dda0e5c8a310fe 0x69c0e241d5892a 0x2cbc50a81e9837e) (w 0x22dc1fa88b283df 0x232c5d8888883ef 0x12e425981f70096 0x1dcc3c08a690eda)))) (q (q (q (w 0x17e4379878d0ec6 0x2cbc0f7865d0cd6 0x10c03f81568097 0x1ef4066870d1702) (w 0x14dc597854b0ec6 0x218c34888410bf2 0x21ac4338f2310d2 0x3c0e581ef0096)) (q (w 0xe4416a820c8097 0x3364d1831e80ff 0x21fc45282331141 0x72a025c00f0096) (w 0x20abc00f03de 0x1f7c09389cd056e 0x22c44418b2f15ae 0xf3421b8baa83df))) (q (q (w 0x1e643ee838d0f3a 0x55c45f8df9076a 0x219445e88b101f2 0x3c02588831182) (w 0x7a62bc81e88097 0x22b443f81131149 0x7de238831e8227 0x34457281290f69)) (q (w 0x4b41da856d17f2 0x22cc45a8ed7183a 0x14dc3d487731102 0x1e0432e86f30eda) (w 0x1f43ed40d18bf2 0x30ec5ac87830db2 0x3442358139027a 0x1db43b9866b0f1a)))))) (q (q (q (q (q (w 0x17e43c0865d0de6 0x22f40f788be80fb 0x19fc300886100fa 0x1f3c4eb865d0de6) (w 0x1804068407d965e 0x2db2068cb2f0cfe 0x229c2a0812d03ee 0x197437988af0566)) (q (w 0x34459785370f7a 0x1f603e886110fe 0x15040968df90199 0x219445888bf1396) (w 0x1bcc3de807d1106 0x72c597865d0a6e 0x12e0ab804b001e 0x64c59781231189))) (q (q (w 0x1dcc3c081510aa6 0x3e44bf838d0ec6 0x21841da83f10bf2 0x229c45288a10f32) (w 0x3c0ab804b10fe 0x6fc503831a8097 0xa140078579038a 0x2abc456407d8096)) (q (w 0x1ea445488a7114a 0x28440d40cd8a6e 0x142423387d88143 0x268c36c86cb0ea6) (w 0xfc461d8541157a 0x197437980af0142 0x2972050c66b0f1a 0x26400580a10976)))) (q (q (q (w 0x22b404c81c100b2 0x1f4025800f019a 0x22c402788c480b3 0x3c02c8865117a) (w 0x7d2007c04b050a 0xc7a02cc1db02d2 0x1f61f8856d0832 0x19d400740998a82)) (q (w 0x332c18d400f8096 0x1072025c08d02fe 0x3460d880a19ab2 0x19f400781310096) (w 0x3a1c1ff86b68247 0x36431d81db0be2 0x233a094c28d0292 0x12ec25087a90b16))) (q (q (w 0x22bc3c589090a6e 0x4a43a288a31142 0x332c0e3825d03ba 0x103c0df856b0012) (w 0x12c093813f0282 0x19f4007810f011a 0x3844c6408d8246 0x332c2f781b50b6e)) (q (w 0x198a094c5f90ee6 0xb94456813991b2 0x1e34091867d0252 0x4e2094c00f0cd6) (w 0x216209cc66b0f1a 0x4e445c88d50a1a 0x1e040948127027e 0x3c04681230bf2))))) (q (q (q (q (w 0x12ec481408d9146 0x4e607e82ec8253 0x48c04681291159 0xb8c0e1408d9146) (w 0x3145ec81b10cbe 0x3140d8412985b6 0x55e007808d02a3 0x197c01086270b91)) (q (w 0x6cc09f874502f2 0x4cc0a0827d0116 0x4a40918157027e 0x22010c00f011a) (w 0x5cc32f81c3130a 0xed43b98a371072 0x8445e88c50bf2 0x26a010c00f10fe))) (q (q (w 0x3c14a81310312 0x332c0da408b8042 0x26e053808d8212 0x4cc0a080630011) (w 0x203a04dc09b0247 0x11ac3fc85850d02 0x14dc142856d0f52 0x22f41da88b1117e)) (q (w 0x26c46282290253 0x22e010800f0116 0x18c04dc1790361 0x3c010808b018a) (w 0x8ec578829e8043 0x4c4025c10f0096 0x35641764063801e 0x18c0078131013a)))) (q (q (q (w 0x24f2045c021165e 0x384062c297105e 0x17bc4ed819108c2 0x18c04580031996) (w 0xc2a045c00f0262 0x8841ab89db08c2 0x4c404e89cb05e6 0x22f41da88bf1106)) (q (w 0x8459785f90ee6 0x22e045800f00c6 0x273a0abc1af001d 0x4e40a94189897a) (w 0x55c0708cb30052 0x6242fc877305e6 0x84597800f0116 0x55e0c480288273))) (q (q (w 0x17bc0da80e1165e 0x17e409c87731996 0x4e6045800f0042 0x55e070810102ad) (w 0x5e43b981898d6a 0x3c04581390bf2 0xdda09cc021165e 0x3b407983cd0422)) (q (w 0x1f643b1878101f6 0x17e44e582970ec2 0x7a423587f9117e 0x22f41da88b11106) (w 0x22c09c8b2f01db 0x282045c0210cfe 0x3c09881b100c6 0x5440c4817880c7))))))))) (q (q (q (q (q (q (q (q (w 0x19fc07685f90ee6 0x3c0458063165e 0x3e01086750042 0x86294862109fd) (w 0x18e292847509f9 0x22e0e9863f0309 0xb44166864505e1 0x741448267127e)) (q (w 0xb64241808b02fe 0x43c18d823b046e 0x574023401d801e 0xa3c10781da808f) (w 0x22e16c81c90516 0x54a050c1d510c1 0x15dc02380ed8c86 0x22a079c67d003a))) (q (q (w 0x3cc28180fb80ae 0x15dc02381970012 0x2d62079c67d003a 0x157c2fc84b10ee6) (w 0x14a427f84010826 0x13fa09cc9db08c2 0xf9449941519b8a 0x5fe28288a71152)) (q (w 0xf8c01380e10341 0x27ac58083d70502 0x75c0bf866f0b6a 0x14ac2938a550446) (w 0x1dcc5ac84b102a2 0x15240a6836b0bf2 0x276c230806309c2 0x3c00e80030272)))) (q (q (q (w 0x190c33e80f302b6 0x74079800313b6 0x1a405040278cfa 0xc4ed80ed004e) (w 0x7633e801d01e6 0x9e29b87bd00ed 0x74031c1e90159 0x219c05588688143)) (q (w 0x16d410a86e68157 0x26445340ad9006 0x2c445088a510c2 0x1d8c37080a1053e) (w 0x7a429b87bd0bf2 0x56423d4099803a 0x3b60ef86b28143 0x228443f8af91095))) (q (q (w 0x3ce2fc86e105ca 0x218209cc0d903e5 0x1a401b40f381e6 0x3cc2fc86e10902) (w 0x26409c81db003a 0xa8c42d403782b6 0x4e40ed8861006e 0xb2a01bc15b0132)) (q (w 0x1b9a079c0f9025a 0x3074079806903ba 0x2204076888c81e7 0x17e437080f281db) (w 0x26445480ed0cba 0x7420180370442 0x106a076c15d021e 0x21a44388863101a))))) (q (q (q (q (w 0x22947ae88ae825b 0x19ac3e688a9115a 0x4b40768291114e 0x43c110801d006e) (w 0x1b84079887e806f 0x218415285f90cba 0xdc0ad813903b6 0x2ad41c640ed8132)) (q (w 0x2b403481d510ce 0x21fc3238818815b 0x1a3c23088a510c2 0x76c10b80d90606) (w 0x3b405686ad054a 0x43c0ad8577006e 0xb0201bc099003a 0xb640b481db0c82))) (q (q (w 0x740d1814b02a6 0x2b604c803702a6 0x212c2a788f10229 0x2da06cc8a1114e) (w 0x53c43080d91b06 0x6b205bc5f90dc2 0x106c6b289a304a6 0x150400885d307e2)) (q (w 0x228445288af114e 0x17e4370866b0f9a 0x2dc430887f1152 0x22b400e800f015a) (w 0xdc0a58153056e 0x188c21989588023 0x190427780690582 0x4449f808b0b7e)))) (q (q (q (w 0x26401b82d902a6 0x42c4444011803a 0x2ac435401d910e 0x2663f28818806f) (w 0x1f2055c36b08f5 0x228445288a70086 0x1ef42fc876300ee 0x69404f81e90a6e)) (q (w 0x275c2fc86e11676 0x10e43081e90f9e 0x28ca04fc2b5071d 0x42056c1a515ae) (w 0x640e34011832a 0x3d5458d4017802e 0x6609387f71676 0x2de2fc86e101b5))) (q (q (w 0x76c08d82a30379 0x3ac0bd816b0402 0x55407b856681b3 0x1b401881bc81b7) (w 0x39442588a448063 0x14f41f488a480db 0x101443f80f900da 0xbb403c81da80db)) (q (w 0x1b4430407982b6 0x4600780110cfa 0xb32076ca7310cd 0x8ec2e7825700b6) (w 0x263c394405b821e 0x3d540a88529003a 0x17e43b986e109b2 0x8840d389db08c2)))))) (q (q (q (q (q (w 0x3c2bc805b013a 0x3de2588b5881e7 0x7407980e70341 0x54404e82210a52) (w 0x1dcc4ed846101ee 0x15e402d81a70bf2 0x14a401b800f0022 0x118411080f702a2)) (q (w 0x17e43b989db013a 0x69c2bc800f00b6 0x64007801115b2 0x18c00cc861001e) (w 0x54c15b8a88803b 0x25144fa801d006f 0x10a00ec01903d2 0x6600e81270032))) (q (q (w 0x25143dc80850115 0x4400c8b2e803b 0x149416680da8033 0x10e56c8563043e) (w 0x298c52a8a851025 0xb0c02184d509b2 0x1ef409b81988087 0x10c0f480310a6e)) (q (w 0x3c00880190af2 0x342008c011165e 0x10740d840198262 0x34ac51b404382e6) (w 0x1dcc02dc835115a 0x21fc02180638bf2 0x197c0bc40438022 0x18c43f40858022)))) (q (q (q (w 0x42021c043010a 0x4c40df404b8096 0x10c0088a150096 0x12c00c80108097) (w 0x64154801c8033 0x66021804b165e 0x7609881270c05 0x2cbc008804b0032)) (q (w 0x15e450340118086 0xc6c11d822f0612 0x43c008800f0056 0x47c08c80088033) (w 0x44007802b0087 0x15e4142402b8032 0x64008802b037e 0x1abc58b86368033))) (q (q (w 0x14a427f81511736 0xae0ae89db001e 0xac00880ab0415 0x11e00c8577008e) (w 0x11c002848f0509 0x11e00c801102ba 0x58c5a880fb091d 0x64023822f02a6)) (q (w 0x9c14240478022 0x88402380190022 0x275c0238036804f 0x44013822f0f9e) (w 0x19d400840278032 0x9940e88152806f 0x4433a8026808f 0x1ef40158076804f))))) (q (q (q (q (w 0x6400882850a6e 0x604190402b8442 0x58414082a503b6 0x276c24780c902c6) (w 0x5740ad8011050a 0x7b414085b48097 0x12c03b406382b6 0x14dc3de82210056)) (q (w 0x640088027050a 0x54c65880e48057 0x1f2025c2430296 0x22841f885411346) (w 0x1d8c37088a5114e 0x218429b87bd0bf2 0x12fc023804b00ef 0xa1401880190056))) (q (q (w 0x19d4008800f004e 0x3459d40278022 0x362fc86e1034a 0x4414280190199) (w 0x2a044038a928057 0x64007811f0a52 0x1a4c03b802702da 0xac14280310032)) (q (w 0x262023c011001e 0x2184025c5f90dc2 0x49c08f82ed0d42 0x11c03180270062) (w 0x4400c802b001e 0x384356816080c7 0x18c0768b3b0096 0xac0188285008e)))) (q (q (q (w 0x64007815b026a 0x11e01381270022 0x1b840d28069051d 0x45c0a4404b8bf2) (w 0x1ac40c406384ca 0x18bc5d1844b0146 0x192c3fe861b00d2 0x22bc159800d034a)) (q (w 0x218445288a7115a 0x17e4370812706d6 0x1ef43d4866b0fda 0xa143e789d70a6e) (w 0x12fc03180270292 0x64023802b0062 0x103a006c00f0022 0x3405c8163127e))) (q (q (w 0x9c00880470056 0x574314400d806e 0x3e0a9800d0022 0x3c05c80350611) (w 0xac0068011011a 0x19d400680110246 0x2be4450400d8022 0x212c430800f90fe)) (q (w 0x11ec2fc86e10002 0x5341b5815d091e 0x1e40dc40118476 0x4423d81f30002) (w 0x4611d814d06d6 0x3c4ed84770041 0x1b840ae80011096 0x218423d823b0bf2))))))) (q (q (q (q (q (q (w 0x44071823b06d6 0x22bc17a88a0801f 0x3c0a64019914e 0x16a42a88b88801f) (w 0x34c00088af1152 0x229c10c88dd115a 0x39a40dc40218476 0x600080df036e)) (q (w 0x534000823b0155 0x1fec008800f0042 0x54c00680cb0cd6 0x3e52a84fc8003) (w 0x43c0b2815b00a5 0x43c0b2815b007e 0x22a44ed80188023 0x440004021819e))) (q (q (w 0x123c00c88a88023 0x84087815d0442 0x57408782210022 0x32c00640118002) (w 0xa8c3f540118022 0x3402c84090033 0x4414f82d90636 0x9e2c882888043)) (q (w 0x8dc0ed802b84ce 0x4401082cd05b2 0xa8c2044021801a 0xa7c00280910042) (w 0x44006831b034e 0xafc16c81da8043 0x8400880a1006b 0xb8400c828e8043)))) (q (q (q (w 0x840eb81f10812 0x32c0088001001a 0x1e343994001801a 0x1ba4457884b1146) (w 0x1a44568861183a 0x46779858f0dce 0x228c1dd84bb1079 0x147441e4019915e)) (q (w 0x2234423897d1106 0xa944d640219116 0xb6087802c806f 0x16dc0fe80190629) (w 0x4414086ad0072 0xdac430802101f2 0x76c18080eb067e 0x460ad810f006e))) (q (q (w 0x12c443f896919d9 0x445ea8a551ade 0xb4002824108ee 0x344ed804d08c2) (w 0x21840ae815b0002 0xf040ed4011821e 0x22e2010c15b03e6 0xbe447188d507b6)) (q (w 0xdac430801101d6 0x8401b81db029a 0x34000810f0af6 0x29fc430401182b6) (w 0xe62d583bc8043 0x212c450812f0c05 0x11e2668864807f 0x11a026c6b31101))))) (q (q (q (q (w 0xc54526403f807e 0xefc026803f10de 0x17440fd803912be 0x30c358850505da) (w 0x2d40ed8edd168e 0x884000800d0782 0x594087857b02b6 0x8445740398022)) (q (w 0xdc0ed80c3005a 0x440ad800d0002 0x76a008c10f0072 0x13941e082ed061e) (w 0xc446e81c10d5a 0x43c0ad857b0022 0x76a008c001001a 0x42ee82d90a8a))) (q (q (w 0x3bca010c011001a 0x52c16c893f0d56 0x3400885dd006a 0x3406580010042) (w 0x2372008c1950003 0x49c3018125089e 0x180c0928c548043 0x43c00081270022)) (q (w 0xb63fb88608023 0x4600680110195 0xd645780651141 0x228a01bc0430001) (w 0x92201cc8230ab6 0x3bc3cb80390a52 0xb5c000812704ea 0xe601b800d115a)))) (q (q (q (w 0x8d201fc267013d 0xb5c01c803f056a 0x340928205006e 0x71a01bc0110002) (w 0x164402540398b22 0xdc0df812710c2 0xde00680010022 0x22405b89a10f49)) (q (w 0x240fd828f003e 0x814148866b0f9a 0x49c006811f0232 0xfe01b80110002) (w 0xfc00081270ed9 0xdc2fc87810dc2 0xfc2fc87810ed6 0xde0008127006e))) (q (q (w 0xfe2f4824703b5 0x192c09084dd14f9 0xdac18088af0032 0x48426e896c8033) (w 0xadc17b88a310fe 0x1e3460180190292 0x21840e780ad0dd2 0xb5400b81db115a)) (q (w 0x1ab43ea803f0012 0x47c08c8e4f040a 0x17740008127024a 0x660068011006e) (w 0x6fa01fc2bf007d 0x40088019004e 0x341401c4027801a 0x640df80270d5a)))))) (q (q (q (q (q (w 0x9e01b800d0002 0x1f8437980ad10c1 0x3ac0a482b71016 0x59c34188ad03b6) (w 0xfc01382d703f6 0x49c00c81bf0ad6 0x4401b85dd0002 0x1ab40164019801a)) (q (w 0xdc0008127040a 0x49c00c86030022 0x36411a40198002 0xbbc03f8017056a) (w 0x50c09d820d081e 0x228200bc00d024a 0x15ac33880278086 0xb5c16688af115a))) (q (q (w 0x23740db81b90d1a 0x44000800d002e 0x19401340178032 0x49c106884b115e) (w 0x862fc87810042 0x1e940e0821b0725 0x103c147801f0112 0x5c010800503f6)) (q (w 0x640088001001a 0x7e01881c0802f 0x23743568143081d 0x6400b8031003e) (w 0x3406580110002 0x32000c00d0cf6 0x19cc00040118ce6 0x8c0654001801a)))) (q (q (q (w 0x4006815b002f 0xb3401582348033 0x400c8287057e 0xa1c15f80a1001a) (w 0x32c00680010032 0x76400b4019801a 0x66000800d0032 0x340ad833d0011)) (q (w 0x7e00081410266 0x40068019002e 0xa1a00bc00d0ce6 0x5ac17c40198a8a) (w 0x27415f814b06d6 0xa1c0ad88ad0032 0x34143801f0022 0x3406580170002))) (q (q (w 0x2014000c00d0cf6 0x12ec07c86ce801b 0x32008c8ad10fe 0xf40d2400d8442) (w 0x33ec452887f002f 0x1b8443085b90562 0x1dda00cc0010bf2 0x1d47904017802e)) (q (w 0x1b7c1cb88ef0eae 0x54a00fc1e50a6e 0xb1415d801f0442 0x7946e48313056e) (w 0x3e43e78731114a 0x22a4430800110fe 0x860a780fe803f 0x8e09b88dd0432))))) (q (q (q (q (w 0x1eb2013c00d1411 0x1ec1168e6f1cae 0x28040ed82fb0406 0x229c15981e500c2) (w 0x180443088a510fe 0x9c29b87a90d2e 0x15e4000867d0cfe 0x1b8400b4027803e)) (q (w 0xc9418640178bf2 0x209c000402b8576 0x176c02289ec805b 0xe5c334891d0e4a) (w 0xc41dc89ee8063 0x2804318802b058a 0x21c44e481e51836 0x219c4f9886f10d2))) (q (q (w 0x1cc429b87a9005a 0xae00087cf13ae 0x1ff435184111951 0xc605e82c905d2) (w 0xc40f380151011 0x1b843bb81a50e76 0x275c31887fb0bf2 0x14dc3d4861b0f9e)) (q (w 0x3ad400ac66b0fda 0x2f8c4458dc7110e 0x221442e808f111a 0x643e789d70056) (w 0x1d7a00cc0270002 0x17b42e7802b8866 0x25c41cb82910442 0x210c348403190ce)))) (q (q (q (w 0x10cc6ca8e151082 0xc466f8b830bda 0x6401685f90ec6 0xde0008579003e) (w 0x21ec0a985c71825 0x10cc6ca8459108a 0x337c5c185ed0c3e 0xc401b8313056e)) (q (w 0x17e43e787630e62 0x219c0ed81e50b62 0x15e400082b9005a 0x6600f8019004e) (w 0x219c4e48d0b1401 0x6429b87a9005a 0xa7200cc87f0002 0x25c41cb820904a6))) (q (q (w 0x20430086ed012e 0x79418883130576 0x1f3c398887f01f2 0x6400f88a50002) (w 0xa4444d401990c2 0x2afc1f388e10866 0x24ec5b1822103b6 0xae40008a090bd2)) (q (w 0x14dc36f827a803f 0x6400682d8804f 0x24ec0b68616801b 0x660608a090bd2) (w 0xc643f802d10c1 0x212c0c584ed0295 0x2e241b5850502ee 0x229c45487ff08f6)))))))) (q (q (q (q (q (w 0xc201bc127115a 0x19d401840398cf6 0x10cc246855e807b 0xfe7088ce107ce) (w 0xf6402780f10489 0x33ec45682b11a56 0x10e2fc8763114a 0xe42dc8001007a)) (q (w 0xe4066404590c2 0x203a022c045007a 0x3743754015802a 0x384438f827a808f) (w 0xf9c11085070522 0x24ec50480190182 0x193412540198002 0x6a436582b71306))) (q (q (w 0xf5455e80030016 0x17e44a388ad014e 0xfe294803e8017 0x228411083190295) (w 0x2c451803f1892 0x1d8c09380b30f72 0xe6c1ec89450e76 0x6445382b30bf2)) (q (w 0x22940008579115e 0x662dc80428017 0x6445382b30029 0x2294456800b0c96) (w 0x114018830519f6 0x2e01e80390002 0x218200ac003091d 0x1864457400b8016)))) (q (q (q (w 0x49446e4019915a 0x512011c1370046 0x1241db8b510162 0x110467b874b07ce) (w 0x138446e88a302e2 0x4940104039824e 0xf616181b68043 0x27f201fc00b177e)) (q (w 0x1b8467d88a90072 0x21fc07c85f90ec6 0x4aa01cc0010016 0x2a9429585690056) (w 0xeb423488351096 0x33ec45688af13fa 0x1d8c37080f90002 0x2c33587fb0bf2))) (q (q (w 0x21fc01c8ac5007e 0x44451402b8ce6 0xa5c21b8b0a8023 0x11ac1fb813d09e2) (w 0x1b3c45089fd096a 0x3e467d88ad1152 0x17e43c087730dc2 0x21fc01580398f9e)) (q (w 0x862015c6730002 0x2c01f88dd0042 0x27f401b88ae8043 0x1b8443f80f90042) (w 0x19ac3fd87cd0bf2 0xae01586730002 0x21fc01586730071 0x8c010402b8002))))) (q (q (q (q (w 0x10d440040218016 0x13f43d785050e06 0xc9c23084650b46 0x1ec467680190796) (w 0x297c45184bb12fe 0x19cc45683ad106a 0x248c3b987ed024e 0x8445785f90cd6)) (q (w 0x15f407c800119f6 0x394c03840198c02 0x212c33988ad0022 0x17e43e7812f0ee6) (w 0x1bb467d88a11246 0xac00c80f90002 0x13a2008c00b10fe 0x2c2c5a08473081a))) (q (q (w 0xb1c0004019876e 0x36008800d024e 0x67c12f40118cf6 0xf9c27f8b510a66) (w 0x23740928081071a 0x3144011c579114a 0x4008800b0042 0x2c01080230586)) (q (w 0x36ea010c0010022 0x8e45288a1009e 0x8600680110042 0xcc04a81830151) (w 0x354609800503c6 0x10cc1f384ff16a2 0x864092874b071a 0xae04083b511ba)))) (q (q (q (w 0x40158a5f0079 0x843768011114a 0x3400880230016 0x360a782708017) (w 0x2182008c2ab0c49 0x6c049400b8016 0x228a010c1b1035e 0xb840d440238336)) (q (w 0x8a015c003000a 0x42bf88a904be 0x2c16d85f9128e 0x2c00e80010056) (w 0x88476380268047 0x6d2013ce21053e 0xae00080931966 0x9c00381a9000a))) (q (w 0x2442013c00b0002 0x20d40c68ec5097a 0x5cc019c8a31a56 0x9cc3398009006f) (w 0x305c01940398016 0x19cc00580390067 0x73 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(5,1294451),(6,626472622171607642552354627631),(7,1013430326776103066),(8,8892393620597372166289),(9,12618554794364528435222),(10,8634062599486658633843),(11,32040334496790677473714190),(12,7018540694315882419280781804421130),(14,128653532029043),(15,5132066196709888356065531605188622),(16,716157012812054575),(17,5132043911673155008345532714082336),(18,9298194964218876231712),(19,76473413581723054583709811),(20,103371644061192990199316502),(21,6604650535400831533190),(22,3691249695),(23,534854177456031129846848569479),(24,12215107616),(25,594280740356571460704092086304),(26,12766281925967592267802),(27,72544035688058039636746272),(28,5050914273560779781539107351453728),(29,68009751991583457846370444),(32,1008926173768343578),(35,1139547611030438069),(40,1035947768780881942),(45,1540367427438837815),(47,9335137991967364071457),(48,139104395567159),(54,69521536482416348094537759),(55,4169428061659701960721),(57,8486322008206633984042),(73,648596970684858415),(77,10671472774),(82,128658297274382),(83,1117019163707097185),(87,9150638982044693831712),(93,1117019166458962054),(96,1139543212648317146),(98,4665508872171854953547147637948438),(101,1892466),(107,58830785044494),(113,136355549806624),(116,1135039062526869536),(122,15772000427),(129,15771984011),(130,309521583406466637505262526490),(137,12618689965580972990495),(142,131952066838671),(146,14698127515),(148,70730646958655888694386784),(152,14698143899),(153,10671579275),(159,10671595675),(160,10671579283),(163,100616723710103),(167,16980091037),(169,11946770586),(171,6937153602760115059911896775680097),(175,1058466319626756211),(183,123155772473377),(185,10671562899),(186,1008910230916923488),(188,10671579270),(190,129202213937266),(195,14698381471),(198,12215058455),(199,10671595662),(206,63228093358106),(207,9298240006267967471818),(213,716157013214765191),(221,12617769114),(224,123155906691105),(240,11437526317883373985814),(245,136904298946705),(255,824246153319104646),(259,120406120947827),(273,1135006074090520730),(274,1053968771272802351),(275,1053940179675463727),(277,129207784521867),(284,129204562944139),(286,279803768687289336509740867598),(287,120960977617055),(294,1053936882281431087),(295,1053945678844493871),(303,128657558495279),(305,9150593986733705986141),(308,37783396492986988106031126),(311,74961665939322517894856736),(313,8670789457197181001843),(315,129205234032779),(316,120410617757855),(319,1360112928808026126),(322,1499250),(329,9335137998007966638136),(331,5503500310),(333,846764151456030862),(335,819748601005752435),(336,12655011426748204441625),(339,4206091864026900660242),(342,797231703320035375),(343,131953543487535),(344,86864572973078),(348,132506923581613),(350,8338914725095779025010),(359,12323479010009252757518),(361,139104395952301),(365,16979845277),(366,120408470012063),(367,76171477202666982470475864),(368,819754100241612915),(371,563003285842427921),(373,129207784169611),(382,71032472477069996270444659),(383,10671595670),(391,12147990675),(393,1396146124410372118),(421,8486322026355018293290),(429,139104395993304),(454,6912819214),(459,463901001343385614),(470,66528171450393),(490,53331481591822),(492,25840670990362),(494,12618581872588349693977),(496,1085494517749325969),(511,121510666264714),(514,86871888511009),(527,63228026224662),(529,9298276025714439249980),(555,136904298438801),(575,132506251927705),(583,8634062599486658658419),(591,75263749811297729922900116),(615,139103322177681),(616,9335110970919087186035),(622,136351656902713),(635,7139707791294703826635941063417879),(685,1585333595798110240),(686,53332488683552),(700,15436898419),(703,716157012946329734),(707,10662731543242737508390),(726,5906251798),(729,8892393607402762928297),(731,136354475475033),(764,428),(774,1396214294466838550),(788,100615985512586),(790,886458769066294875691212464150),(814,432),(821,413),(830,136354878374003),(838,139103321661585),(840,53332220182560),(851,1711436585126035516),(867,131952066904210),(871,1896135297608646678),(887,563016480385097808),(899,508963386433069073),(912,1080943082385825830),(920,3449143),(923,3547447),(945,3514703),(953,3514711),(960,3514715),(980,3481959),(999,420),(1007,13651108587333000847410),(1015,119860794843274),(1017,3449191),(1022,563016481593065532),(1041,131956428898385),(1056,53332488618016),(1067,72544035688058038629695535),(1084,871585959134110364018242494496),(1109,30239925518358),(1132,119857237205085),(1157,27506124898062205689487366),(1182,8080367511959618453526),(1187,3514721),(1188,3481935),(1190,123155504037921),(1198,8486322008206566809616),(1202,3449175),(1209,3547439),(1214,1117015865104736310),(1215,48383209693215),(1234,15436701710),(1235,2892111),(1237,1504334232372256782),(1241,120402764980251),(1255,8486484158688436879385),(1259,3449203),(1262,94018915745931),(1264,8486484158686758821927),(1267,100615985512601),(1282,8892393616199057277072),(1290,2040035),(1292,1859767),(1293,116009148301459),(1312,1085497268072218825),(1315,1540350927046377494),(1327,132506252435609),(1335,87421510361227),(1336,15101264077),(1340,1139534415481421978),(1357,4169401060405654667278),(1376,1035951069798907993),(1384,129206173646947),(1431,2039922),(1433,100615985488010),(1434,129207784521837),(1443,1139531664017686696),(1447,1139531664151781490),(1448,986399379404505203),(1450,100615985438855),(1470,13577920662914649423920),(1487,1085496717980950733),(1494,132506990739537),(1510,1139527816330846322),(1516,123155772538913),(1526,132505379938449),(1535,100615985537171),(1543,15435644942),(1547,87421443252359),(1566,100615985512595),(1568,139104932864145),(1606,1058470171877130378),(1623,1135011021960085660),(1625,98416425255046),(1654,1540279456575709215),(1655,1058469622188712090),(1661,10603585551),(1700,123709286916241),(1719,1085491220020134100),(1734,131955691233424),(1749,1504258906900520977),(1764,1396146674501730335),(1800,1504258905357017119),(1808,131951059410991),(1872,120407194837142),(1877,1612345298024587311),(1882,819741997224288271),(1890,16106922065),(1891,9664061455),(1896,1612413468081053743),(1906,1504255606821888014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5e2011c0470045 0x2c01180390066 0x8400540238ce6 0x88403940338002) (w 0x9cc0194039853e 0x9e01180270016 0x4c409f88d91081 0x8c4118857004e)) (q (w 0x19d4339800b0002 0xb840ec824c8047 0x89a013c227053e 0x6c2019c0010056) (w 0xdc2bf403d810e 0x2c01e86730016 0x54c003802a806f 0x2c0398221053e))) (q (q (w 0x401b8e210ce6 0x147108038807f 0x43398037007e 0xdc09880e8806f) (w 0x8e33a80230016 0x20d425e893d07b9 0x228c2fc8773031a 0x5cc004403790fe)) (q (w 0xb6c0b78bd914de 0x2c0d781b10036 0x20d400988a28073 0x17e43b986c702e6) (w 0x9e2009c1af01c2 0x2433980c9134a 0x6c0348013040e 0x4e00581af0362)))) (q (q (q (w 0x5bc5ec8c1702f1 0x2c009803f827e 0x8e07180138046 0x2a6c46287fd02e9) (w 0x9e411f83e70a0a 0x5cc0648bd90b6e 0x61c103836b0012 0x6c400d80690026)) (q (w 0x2c011803f035e 0x16dc07e811c8087 0x4c02187cf0d9e 0xfc0d881af01c2) (w 0x4e45480230016 0xa7c004805d16a1 0x29bc33982248047 0x4011800904e6))) (q (q (w 0x5cc01b40238016 0x22011c00b0046 0x2201bc00b04e6 0x10e005829f13ba) (w 0x8c2db818d1279 0x116005804302e6 0x1574149800d04c5 0x16dc26e804505be)) (q (w 0x10c0b980230026 0x2d1a022c0010016 0x10cc28282d307c2 0x157416f82270066) (w 0x1c022825f0d22 0x5cc01180130b6e 0x19f4000800b0086 0xeb441c40338046))))) (q (q (q (q (w 0x5cc01988c51106 0x8e00580230086 0x2b0425e862d1061 0x197439b80c5127a) (w 0x2812019c7cf0fe6 0xcc07081ab0696 0x2e7c33982210002 0x4c5a885c7142a)) (q (w 0x2c0118005053e 0x7c17082228067 0x6d4156806903ae 0x305c0808ea1140a) (w 0x2d445cf85c70066 0x1414f80f50002 0x2c0098a150046 0x2784173895c803f))) (q (q (w 0x6ac034802504fe 0x1dcc4b98157036a 0x7c06085f90cba 0x4c0008673142a) (w 0x8c002829f0442 0xe5c452401f8016 0x3842db893c804b 0xc01081ab182e)) (q (w 0x7c011800b0002 0x16345d6826e8067 0x406085e9001a 0x16dc16f400d8026) (w 0x10c60b80208087 0x342bc40458006 0x7c01980450182 0x8c009800b0002)))) (q (q (q (w 0x140018001004e 0x207a006c8a30046 0x1d8c33d8ee5071a 0x6d41f380690bf2) (w 0x1408481ab16a2 0x34005815f03fe 0x7e4f38878800b 0x3433a867b014d)) (q (w 0xce50c80c08047 0x6ac2fc8947003e 0x19d400280230212 0x1600680130016) (w 0x7e005815f03fd 0x2ea002c0051145 0x3400a867b0cea 0x56000800504be))) (q (q (w 0x29c011c1291189 0x206a022c67b0cea 0x2bc221881f0fbe 0x19d401187cf13ae) (w 0x1a42fc8763059e 0x6ac11381b5056e 0x19ec02280030212 0x1400a800b0002)) (q (w 0x49c0204005801a 0x2c0028131027e 0x360998008800b 0x11642d5801103b5) (w 0x3d42e382fd061e 0x32416e8bd904f2 0xdc0108cb302e6 0x4c000801f02be)))))) (q (q (q (q (q (w 0x140d781b10036 0x5cc02140118016 0x6c400d8039006e 0x2c3398005035e) (w 0x20c4a640118022 0x4633d8010802b 0xbf42e384590b65 0x2b0200fc2ab04f2)) (q (w 0x76c00f89cf072e 0x3245ec8835061e 0x2ccc004887f02e6 0x8465981530442) (w 0x442bc82b905d6 0x6c03480130002 0x2c00281af0362 0x97c103848e8023))) (q (q (w 0x7e02a829e8027 0x19cc02180fd0012 0x4c0d7801b0072 0x2c00281b10022) (w 0x5400440238002 0x6c0118c3d13ce 0x2c00281af0362 0x1a40088013014a)) (q (w 0xfc00580010362 0x9a002c0050016 0xabc01d4011803e 0x19c33e81d71482) (w 0x54c11180f50b8e 0x7ac6a481af1966 0x3c1d38a7919de 0x57c01b8a1b04f2)))) (q (q (q (w 0x3e0058001000a 0x82009c4c11159 0x2c0af8001001e 0x3e005815f0c52) (w 0x133c25886cf0f9d 0x2c00281af01c2 0x212c28988a0802b 0x12400c401b915e)) (q (w 0x11ac0ce84e9052e 0x1444f08029096e 0x9fc00d84230ce6 0x1d8c3b9878112e6) (w 0x38405885f90cba 0xdac0a98221002a 0x6c40dd8cb300d2 0xdc0078001035e))) (q (q (w 0x291a00ac00b04e6 0x1dcc07088350026 0x30471040138bf2 0x4a00cc57900e6) (w 0x4e00080190ce6 0x1a9a00cc49f1add 0x6428283ff166a 0x14403984b11c42)) (q (w 0x108c3fd86730af2 0x32407080050cd6 0x88c00088af017e 0x54c1b582210026) (w 0x24c01581b50536 0x401b8273002a 0x18a2009c00f0016 0x26aa00ac00b14de))))) (q (q (q (q (w 0x17e43b188191d8e 0x6600080330cf6 0x173402b81470369 0x8e413b8caf04da) (w 0x2c00c80090206 0x24c0da4019802a 0x5400c8007020e 0x2c000800f0026)) (q (w 0x20d41d688ac801f 0x21fc04984570027 0x2c0c7800104e6 0x51a00ac00f000a) (w 0x545ff80090206 0x3e005800f05fe 0x63445082691159 0x5626e8835115e))) (q (q (w 0x2c08680110369 0x89a00cc001001e 0x2c00381af018e 0x1e00780190002) (w 0x303c11283e716a1 0x245378ec70cf6 0x4005800f000e 0x1e0058007187a)) (q (w 0x92007c01310fd 0x2009c87f1d8e 0x1c01e80030042 0xdc00840038016) (w 0x6c40b981af0202 0xc000800b13ce 0x20dc1d688b88007 0x5e400140079102)))) (q (q (q (w 0x1fbc0cf40118016 0x12c42b38a7108b6 0x21c0d980e100a2 0x19cc62085790022) (w 0x1400181310266 0x107c00340198016 0xc09884cf0962 0x21c0d980e116aa)) (q (w 0x2d5400a800b000a 0x2c00181310022 0x1c1c45440078032 0x5643f88a51032) (w 0x15e464682210025 0x4cc00086750ce6 0x1c00580030262 0x2df2007c00f0027))) (q (q (w 0xcc710866b0f9a 0x4c4000800f0cf6 0x4c003800b0006 0x1e0401a884a800f) (w 0x49c003800f8bf2 0x2c0018131027e 0x1e0058003003a 0x446c6802f08bd)) (q (w 0x13441ad8a710ace 0xc0a0813f0d1a 0x3c002800b000e 0xc098813f024e) (w 0x2c001801d0016 0xa12002cb2f0007 0xc06540078006 0x2294150805a8017))))))) (q (q (q (q (q (w 0x47404d400f906a 0x4065800e8023 0x14456887f0006 0x13da007c003050a) (w 0x33ec00b401387aa 0x16e4000887f114a 0x166439040178016 0x5c43040199152)) (q (w 0x8f200bc003050a 0x6e4518ec519f6 0x10d421d83b71215 0x414377897f0b5a) (w 0x2b4200ec4bb01f2 0x3844755822107ce 0x25cc4a487a904fe 0x44c67d87750ee2))) (q (q (w 0x14000887f03ca 0x2184451800b114a 0x2c22b8014803f 0x1c00f847f0002) (w 0xc00b8405001e 0x16642c381cc802b 0x2294456806f03ca 0x44400180011152)) (q (w 0x11fc00a80cb001e 0x21fc00f8549001e 0xc2028171000e 0x5643085b9002e) (w 0xac200bceb501ad 0x19ac3c68cfb0026 0x2fb41f040139142 0x228c00988ac803f)))) (q (q (q (w 0xe344d983d88027 0x220c0008eb50aba 0xb44be800b110a 0x4c0004023800a) (w 0x2212009c023000a 0x4c4438881002e 0x8c00580150002 0x1832003c00710c2)) (q (w 0x15dc45282bd03ca 0x12ec67684610016 0x3e400288ad1146 0x43e789650e62) (w 0x1014092887f002a 0x22a2009c0070006 0x400988a10036 0x7c0ed401790fe))) (q (q (w 0x18402f8b4f179a 0x53c43f81c1002e 0x5e0018007080a 0xadc1538251049d) (w 0x7846e48313064a 0x11b400b88a503ca 0x22b445184bb19da 0x259439880f9000a)) (q (w 0x21fc00a80010f9e 0x10140a780131142 0x228200ac003000e 0x544578013003a) (w 0x21fc00288ad1146 0xc1428861000e 0xc4005806c800f 0xa1443080070006))))) (q (q (q (w 0x5e42bf40078006 0x79400c4013982e 0x2c43f88a5115a 0x305c0b98010802b) (w 0x1400a8007001e 0x5cc00940118002 0x156a00ac007001e 0x22b42218dab134e)) (q (w 0x5445188a51032 0x1600580050002 0x1540a982b71155 0x6bc01081b101c2) (w 0x5bc43f813f03ca 0x2c00a8005114a 0x32002c0070002 0x5cc0d981b10202))) (q (q (w 0x3b44115400d801e 0x1f3c1f380090fe6 0x21fc4528c0f02fa 0x2c00781730006) (w 0x1c00680690002 0x400982248013 0x297c007800702e6 0x14004800b0022)) (w 0x18285001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h43 h55 h59 h61 h80 h95 h96 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3880,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z967 u81 81),(R (R Z1901 u97 97) u103 103),Z2859⟩,⟨⟨(R u39 Z320 39),Z4040,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1156,Z2117,Z3085⟩,⟨Z543,(R u82 Z1331 82),(R Z2327 u125 125),Z3491⟩,⟨Z715,Z1534,Z2598,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z373,(R (R Z4069 u32 32) u96 96),Z373,Z373⟩,Z1212,(R u43 Z2172 43),(R Z3198 u61 61)⟩,⟨Z615,(R Z1388 u95 95),Z2351,Z3543⟩,⟨(R Z746 u47 47),(R u34 Z1723 34),Z2665,Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3938,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,(R u39 Z2019 39),(R u123 Z2953 123)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1247,(R u43 Z2233 43),(R u63 Z3266 63)⟩,⟨Z637,(R Z1443 u96 96),Z2374,Z3596⟩,⟨Z786,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z2722 u55 55) u61 61),Z3809⟩⟩,⟨⟨⟨Z276,(R (R Z3966 u32 32) u96 96),Z276,Z276⟩,(R u82 Z1103 82),Z2064,Z2998⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R Z1285 u81 81),Z2276,Z3337⟩,⟨Z660,(R Z1494 u95 95),(R (R Z2483 u80 80) u111 111),Z3684⟩,⟨Z926,(R u98 Z1840 98),Z2773,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3884,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z981 18),(R u34 Z1910 34),Z2875⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),(R Z3094 u59 59)⟩,⟨Z555,Z1344,Z2331,Z3500⟩,⟨(R Z720 u80 80),Z1546,(R (R Z2619 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,Z1037,(R u39 Z1971 39),Z2920⟩,⟨⟨(R Z401 u80 80),(R (R Z4075 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1224,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3220⟩,⟨Z619,Z1404,Z2358,Z3560⟩,⟨(R Z750 u47 47),(R u98 Z1739 98),Z2678,Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1070 u81 81),Z2026,Z2965⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1256 u17 17),Z2242,(R u63 Z3272 63)⟩,⟨Z646,Z1452,Z2435,Z3632⟩,⟨Z795,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3817⟩⟩,⟨⟨⟨Z300,Z3976,Z300,Z300⟩,(R u82 Z1115 82),Z2074,Z3010⟩,⟨(R u43 Z519 43),(R u18 Z1293 18),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨Z667,(R (R Z1499 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3706⟩,⟨Z937,(R u39 Z1854 39),Z2781,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3896,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R u34 Z1922 34),(R Z2883 u55 55)⟩,⟨⟨(R Z348 u103 103),Z4055,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1182,(R u98 Z2151 98),(R u123 Z3105 123)⟩,⟨Z565,(R Z1366 u59 59),Z2337,Z3524⟩,⟨Z725,(R u63 Z1566 63),(R u123 Z2635 123),Z3760⟩⟩,⟨⟨⟨Z184,Z3923,Z184,Z184⟩,(R Z1044 u17 17),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R Z1232 u96 96),Z2223,(R (R Z3225 u125 125) u128 128)⟩,⟨Z624,(R Z1420 u32 32),Z2363,Z3575⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u39 Z1752 39),Z2691,Z3797⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3955,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z2052,Z2971⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,Z1267,Z2262,Z3321⟩,⟨Z651,(R Z1469 u61 61),Z2452,Z3639⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),Z2753,Z3830⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3980,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1129,Z2083,(R u127 (R u123 Z3045 123) 127)⟩,⟨(R u43 Z525 43),(R u18 Z1306 18),Z2307,Z3465⟩,⟨Z671,Z1508,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3721⟩,⟨Z950,(R u39 Z1866 39),Z2788,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3903 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),(R u98 Z1938 98),Z2901⟩,⟨⟨Z357,Z4061,Z357,Z357⟩,Z1198,(R u98 Z2158 98),Z3194⟩,⟨Z606,(R u123 Z1376 123),Z2343,Z3538⟩,⟨Z735,(R u63 Z1572 63),Z2652,Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3931,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,(R u39 Z2015 39),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z423 1),Z4131,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1236,(R u43 Z2228 43),(R Z3229 u128 128)⟩,⟨Z631,Z1430,Z2368,Z3582⟩,⟨Z779,(R u39 Z1765 39),Z2700,Z3803⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3959,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z2056,(R Z2990 u50 50)⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,Z1274,Z2268,Z3327⟩,⟨Z656,Z1478,(R Z2459 u47 47),Z3670⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),Z2761,Z3835⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4028,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1151 u55 55),Z2109,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u43 Z531 43),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3472⟩,⟨Z687,Z1520,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3733⟩,⟨Z961,(R Z1877 u33 33),Z2799,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R (R Z1904 u97 97) u103 103),Z2871⟩,⟨⟨Z328,Z4041,Z328,Z328⟩,Z1158,(R u34 Z2119 34),Z3087⟩,⟨Z544,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3493⟩,⟨Z717,Z1535,Z2604,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u39 Z1959 39),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z391,(R (R Z4070 u32 32) u96 96),Z391,Z391⟩,Z1214,(R u43 Z2174 43),(R Z3199 u61 61)⟩,⟨(R Z616 u80 80),Z1394,Z2354,Z3547⟩,⟨(R Z747 u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3784⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3939,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R u39 Z2020 39),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,Z2235,(R u63 Z3267 63)⟩,⟨Z638,(R Z1445 u96 96),Z2375,Z3603⟩,⟨Z788,(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z2724 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,(R u82 Z1107 82),(R u43 Z2065 43),Z3003⟩,⟨⟨Z513,Z4167,Z513,Z513⟩,(R Z1286 u81 81),Z2281,Z3339⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3686⟩,⟨Z934,(R u98 Z1841 98),(R Z2776 u50 50),Z3842⟩⟩⟩,⟨⟨⟨⟨Z88,Z3885,Z88,Z88⟩,(R u18 Z983 18),(R u34 Z1911 34),(R Z2880 u55 55)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),(R Z3096 u59 59)⟩,⟨(R Z560 u107 107),Z1355,Z2332,Z3506⟩,⟨(R Z721 u80 80),(R Z1547 u96 96),(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z174,Z3918,Z174,Z174⟩,Z1038,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2922⟩,⟨⟨(R Z403 u80 80),(R (R Z4076 u32 32) u96 96),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1227,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3222⟩,⟨Z620,Z1410,Z2359,Z3561⟩,⟨(R (R Z771 u80 80) u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z3791⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3946 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1071 u81 81),Z2028,Z2966⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1260 u17 17),Z2243,Z3317⟩,⟨Z647,Z1453,Z2446,Z3633⟩,⟨(R Z798 u32 32),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨Z302,Z3977,Z302,Z302⟩,(R u82 Z1119 82),(R u43 Z2076 43),(R Z3013 u114 114)⟩,⟨(R u43 Z521 43),(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨Z668,Z1500,Z2488,Z3716⟩,⟨(R Z940 u17 17),(R u39 Z1855 39),Z2782,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R u98 Z1932 98),(R Z2884 u55 55)⟩,⟨⟨(R Z349 u103 103),Z4056,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1186,(R u98 Z2152 98),Z3111⟩,⟨Z575,(R Z1367 u59 59),Z2339,Z3525⟩,⟨Z726,(R u63 Z1568 63),(R u123 Z2640 123),Z3762⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,(R Z1046 u17 17),Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1233 u96 96),(R u43 Z2224 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z626,Z1423,Z2364,Z3577⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u43 Z1754 43),Z2692,Z3799⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3956,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),Z2053,Z2972⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,Z1268,Z2265,Z3323⟩,⟨Z652,(R Z1470 u61 61),Z2453,Z3641⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),Z2755,Z3831⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4017,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1135,(R Z2089 u33 33),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u43 Z528 43),(R u82 Z1316 82),Z2309,Z3467⟩,⟨Z674,Z1509,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3722⟩,⟨Z951,(R u39 Z1867 39),Z2793,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3908,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u98 Z1942 98),Z2904⟩,⟨⟨Z361,Z4062,Z361,Z361⟩,(R Z1203 u32 32),(R u98 Z2160 98),Z3195⟩,⟨(R Z612 u80 80),(R u123 Z1382 123),Z2344,Z3539⟩,⟨Z736,(R u63 Z1573 63),Z2655,Z3769⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3934,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u39 Z2016 39),Z2947⟩,⟨⟨(R u1 Z424 1),Z4132,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1239,(R u43 Z2229 43),(R u63 Z3236 63)⟩,⟨Z632,Z1436,Z2369,Z3585⟩,⟨Z781,(R u43 Z1766 43),Z2706,Z3805⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3960,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),Z2057,(R Z2991 u50 50)⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,Z1277,Z2269,Z3328⟩,⟨Z657,Z1479,(R Z2460 u47 47),Z3680⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1837 98),Z2762,Z3837⟩⟩,⟨⟨⟨Z317,Z4031,Z317,Z317⟩,(R Z1153 u55 55),(R (R Z2112 u97 97) u107 107),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u43 Z532 43),(R u82 Z1325 82),(R Z2324 u111 111),Z3473⟩,⟨Z703,(R Z1526 u32 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3735⟩,⟨Z962,Z1886,(R Z2802 u114 114),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),Z1905,Z2872⟩,⟨⟨Z329,Z4044,Z329,Z329⟩,Z1161,(R u34 Z2122 34),(R Z3092 u59 59)⟩,⟨Z546,Z1341,Z2329,Z3495⟩,⟨(R Z718 u80 80),Z1536,(R (R Z2615 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R u39 Z1962 39),(R Z2911 u128 128)⟩,⟨⟨Z392,(R (R Z4073 u32 32) u96 96),Z392,Z392⟩,Z1215,(R u43 Z2179 43),(R Z3200 u61 61)⟩,⟨(R Z617 u80 80),Z1398,Z2356,Z3553⟩,⟨(R Z748 u47 47),(R u98 Z1735 98),(R Z2671 u50 50),Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3940,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,(R u39 Z2021 39),Z2958⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,Z2239,(R u63 Z3269 63)⟩,⟨Z643,(R Z1446 u96 96),Z2377,Z3613⟩,⟨Z790,Z1799,(R (R Z2726 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3972,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),(R u43 Z2067 43),Z3004⟩,⟨Z517,Z1288,Z2283,Z3341⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3688⟩,⟨Z935,Z1850,(R Z2778 u50 50),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),(R u34 Z1916 34),(R Z2881 u55 55)⟩,⟨⟨Z340,Z4049,Z340,Z340⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),(R u123 Z3099 123)⟩,⟨(R Z562 u107 107),(R Z1363 u59 59),Z2333,Z3517⟩,⟨(R Z723 u80 80),(R Z1548 u96 96),(R u123 Z2622 123),Z3758⟩⟩,⟨⟨⟨Z175,Z3919,Z175,Z175⟩,Z1039,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2932⟩,⟨⟨(R Z404 u80 80),(R (R Z4077 u32 32) u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1229 u96 96),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3223⟩,⟨Z621,Z1414,Z2361,Z3572⟩,⟨(R (R Z772 u80 80) u111 111),Z1746,Z2680,Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3951,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1072 u81 81),Z2031,Z2968⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,Z2249,Z3318⟩,⟨Z648,Z1455,Z2448,Z3635⟩,⟨(R Z803 u32 32),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3978,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1120 82),(R u43 Z2077 43),(R Z3015 u114 114)⟩,⟨(R u43 Z522 43),(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨Z669,Z1506,Z2499,Z3718⟩,⟨Z948,(R u39 Z1856 39),Z2783,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z2897⟩,⟨⟨(R Z352 u103 103),Z4059,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1189,(R u98 Z2154 98),(R Z3123 u128 128)⟩,⟨Z584,Z1369,Z2341,Z3531⟩,⟨Z729,(R u63 Z1569 63),(R Z2643 u119 119),Z3763⟩⟩,⟨⟨⟨Z187,(R (R Z3925 u32 32) u96 96),Z187,Z187⟩,(R Z1048 u17 17),(R u39 Z2013 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1234 u96 96),(R u43 Z2226 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z628,Z1424,Z2365,Z3578⟩,⟨(R (R Z776 u95 95) u111 111),(R u43 (R u39 Z1763 39) 43),(R Z2697 u114 114),Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3957,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),Z2054,Z2977⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,Z1271,Z2266,Z3324⟩,⟨Z653,(R Z1471 u61 61),(R Z2456 u47 47),Z3661⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2756,Z3832⟩⟩,⟨⟨⟨Z314,(R (R Z4019 u32 32) u96 96),Z314,Z314⟩,Z1140,Z2096,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z529,(R u82 Z1319 82),Z2311,Z3469⟩,⟨Z675,Z1510,Z2525,Z3724⟩,⟨Z952,(R u39 Z1868 39),Z2794,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z362,Z4063,Z362,Z362⟩,(R Z1208 u32 32),(R u98 Z2161 98),Z3196⟩,⟨(R Z613 u80 80),(R u123 Z1383 123),Z2345,Z3540⟩,⟨Z738,(R u34 Z1719 34),Z2656,Z3771⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3936,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1057,(R u39 Z2017 39),Z2948⟩,⟨⟨(R u1 Z426 1),Z4135,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R u43 Z2230 43),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z633,Z1440,Z2370,Z3589⟩,⟨Z782,Z1782,Z2710,Z3806⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3964,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R Z2059 u103 103),Z2992⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,(R Z2270 u107 107),Z3333⟩,⟨Z658,Z1481,Z2472,Z3682⟩,⟨Z917,(R u98 Z1838 98),Z2767,Z3839⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4032,(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1154 u55 55),(R (R Z2114 u97 97) u107 107),(R u123 (R Z3068 u107 107) 123)⟩,⟨Z539,(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3488⟩,⟨Z704,Z1532,Z2594,Z3737⟩,⟨Z963,Z1898,(R Z2804 u114 114),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R u34 Z1906 34),Z2873⟩,⟨⟨Z331,Z4045,Z331,Z331⟩,Z1167,(R u34 Z2125 34),(R Z3093 u59 59)⟩,⟨Z550,Z1342,Z2330,Z3496⟩,⟨(R Z719 u80 80),Z1545,(R (R Z2616 u55 55) u59 59),Z3747⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,Z1032,(R u39 Z1965 39),Z2912⟩,⟨⟨(R Z400 u80 80),(R (R Z4074 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1218,(R u43 Z2185 43),(R Z3201 u61 61)⟩,⟨Z618,Z1403,Z2357,Z3559⟩,⟨(R Z749 u47 47),(R u98 Z1736 98),(R Z2673 u50 50),Z3787⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1069,Z2025,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1254,Z2240,(R u63 Z3270 63)⟩,⟨Z645,Z1447,Z2380,Z3620⟩,⟨Z792,(R u34 Z1800 34),Z2736,Z3816⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3975,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),Z2070,Z3007⟩,⟨Z518,(R u18 Z1290 18),Z2285,Z3445⟩,⟨Z666,(R (R Z1497 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3697⟩,⟨Z936,Z1852,(R Z2779 u50 50),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),(R u34 Z1917 34),(R Z2882 u55 55)⟩,⟨⟨Z343,(R (R Z4050 u32 32) u96 96),Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),(R u123 Z3100 123)⟩,⟨(R Z564 u107 107),(R Z1364 u59 59),Z2335,Z3521⟩,⟨Z724,(R Z1552 u96 96),(R u123 Z2629 123),Z3759⟩⟩,⟨⟨⟨Z176,Z3922,Z176,Z176⟩,Z1043,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z405 u80 80),(R (R Z4078 u32 32) u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1230 u96 96),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z622,(R Z1415 u32 32),Z2362,Z3574⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u43 (R u39 Z1751 39) 43),Z2690,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3952,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1074 u81 81),Z2051,Z2969⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,Z2261,Z3319⟩,⟨Z650,Z1464,Z2450,Z3637⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3828⟩⟩,⟨⟨⟨Z308,Z3979,Z308,Z308⟩,Z1126,(R u43 Z2080 43),(R Z3017 u114 114)⟩,⟨Z524,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨Z670,Z1507,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3719⟩,⟨Z949,Z1860,Z2787,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3902,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z2898⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1192,(R u98 Z2157 98),Z3177⟩,⟨Z595,(R u123 Z1371 123),Z2342,Z3536⟩,⟨Z730,(R u63 Z1571 63),Z2647,Z3764⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3930,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1051,(R u39 Z2014 39),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u43 Z2227 43),(R Z3228 u125 125)⟩,⟨Z630,Z1428,Z2367,Z3579⟩,⟨Z778,(R u43 (R u39 Z1764 39) 43),(R Z2699 u114 114),Z3801⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3958,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),Z2055,Z2978⟩,⟨⟨Z495,Z4161,Z495,Z495⟩,Z1273,Z2267,Z3325⟩,⟨Z654,(R Z1473 u61 61),(R Z2458 u47 47),Z3665⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2757,Z3833⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4024,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1146,Z2097,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u43 Z530 43),(R u82 Z1322 82),Z2320,Z3470⟩,⟨Z681,Z1519,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3725⟩,⟨Z960,Z1872,Z2795,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z363,Z4064,Z363,Z363⟩,Z1211,Z2166,Z3197⟩,⟨(R Z614 u80 80),(R u123 Z1387 123),Z2349,Z3542⟩,⟨Z741,(R u34 Z1720 34),Z2664,Z3773⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,Z1058,(R u39 Z2018 39),(R u123 Z2952 123)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1245,(R u43 Z2231 43),(R u63 Z3265 63)⟩,⟨Z634,(R Z1442 u96 96),Z2371,Z3591⟩,⟨Z784,(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2721 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨Z275,Z3965,Z275,Z275⟩,Z1100,(R Z2060 u103 103),Z2997⟩,⟨⟨(R Z510 u66 66),Z4165,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1282 u81 81),(R Z2273 u107 107),Z3335⟩,⟨Z659,Z1490,(R (R Z2482 u111 111) u128 128),Z3683⟩,⟨Z922,(R u98 Z1839 98),Z2768,Z3840⟩⟩,⟨⟨⟨(R u39 Z319 39),(R (R Z4035 u32 32) u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1155 u55 55),(R Z2115 u97 97),Z3071⟩,⟨Z541,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3489⟩,⟨Z706,Z1533,Z2597,Z3738⟩,⟨(R Z966 u81 81),(R (R Z1900 u97 97) u103 103),(R Z2805 u114 114),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
