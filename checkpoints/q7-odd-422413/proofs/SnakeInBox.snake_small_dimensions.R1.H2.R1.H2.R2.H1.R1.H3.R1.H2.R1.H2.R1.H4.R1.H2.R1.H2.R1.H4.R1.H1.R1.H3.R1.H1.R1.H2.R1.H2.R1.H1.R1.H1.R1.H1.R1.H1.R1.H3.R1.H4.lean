import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416639157) (lf 1990771) (lf 113261912113206)) (node (lf 10268893331) (lf 1459221260487196738) (lf 3318163) (lf 126458467762266)) (node (lf 56628003282983) (lf 1540282755446358086) (lf 3490139) (lf 56628003282983)) (node (lf 11879702671) (lf 1044962122311188646) (lf 128653061865496) (lf 11879702671))) (node (node (lf 13355835527) (lf 11584834534455804051498) (lf 2007157) (lf 12483076154)) (node (lf 32437539397651) (lf 8486466154191170060422) (lf 3178789) (lf 16912449637)) (node (lf 3825541159) (lf 1794139) (lf 3391851) (lf 3825541159)) (node (lf 63225610002451) (lf 59930565173291) (lf 126454307012636) (lf 63225610002451))) (node (node (lf 11745222795) (lf 68723570860061) (lf 66528306077753) (lf 15436636262)) (node (lf 8043618171440365453450) (lf 1679437) (lf 3408183) (lf 138555109113976)) (node (lf 58827831861259) (lf 138553096503452) (lf 3424633) (lf 58827831861259)) (node (lf 4094074931) (lf 68726792478797) (lf 14362632278) (lf 4094074931))) (node (node (lf 12013756563) (lf 4228341807) (lf 139104664527037) (lf 128656685744206)) (node (lf 1400995) (lf 1728595) (lf 3342661) (lf 1400995)) (node (lf 12685025453) (lf 958565) (lf 3473791) (lf 12685025453)) (node (lf 101717107957927) (lf 1974479) (lf 11677491246) (lf 101717107957927)))) (node (node (node (lf 1597575) (lf 16711622839) (lf 1666395641519816754) (lf 15369420854)) (node (lf 12282159251) (lf 1876169) (lf 3449251) (lf 136354072559706)) (node (lf 56628003266567) (lf 14430134423) (lf 3162467) (lf 56628003266567)) (node (lf 792729753094504590) (lf 66527500754985) (lf 138548666662936) (lf 792729753094504590))) (node (node (lf 204807) (lf 103916399648939) (lf 68727597867093) (lf 131953878499386)) (node (lf 50031738707987) (lf 50033081294923) (lf 3326245) (lf 133056342933606)) (node (lf 15637749927) (lf 14698569931) (lf 3375473) (lf 15637749927)) (node (lf 100617462112403) (lf 1630362445917470762) (lf 136349911810076) (lf 100617462112403))) (node (node (lf 13892968591) (lf 16980091067) (lf 1693423836756508728) (lf 16107724912)) (node (lf 846763051944411276) (lf 1941709) (lf 3522871) (lf 846763051944411276)) (node (lf 129205167038635) (lf 1859683) (lf 3539321) (lf 129205167038635)) (node (lf 12685058227) (lf 110016382146554406048989228) (lf 15435874339) (lf 12685058227))) (node (node (lf 46731190542357) (lf 12617973936) (lf 1056863) (lf 138552290541646)) (node (lf 1384611) (lf 63228026216531) (lf 3162451) (lf 1384611)) (node (lf 1433647) (lf 2007269) (lf 10200834072) (lf 1433647)) (node (lf 101167352135846) (lf 1925295) (lf 119858445107246) (lf 101167352135846)))) (node (node (node (lf 1335443) (lf 12416524441) (lf 134706483585203) (lf 133053121708086)) (node (lf 14429642887) (lf 56630687948871) (lf 3383707) (lf 15704342629)) (node (lf 127005875314855) (lf 2040023) (lf 3359079) (lf 127005875314855)) (node (lf 16174686381) (lf 136904835915945) (lf 100066027552796) (lf 16174686381))) (node (node (lf 9597722763) (lf 846779546229620890) (lf 136905641320629) (lf 13825065027)) (node (lf 12550643867) (lf 50033081278475) (lf 3440943) (lf 133056611369066)) (node (lf 1400875) (lf 1794253) (lf 3482023) (lf 1400875)) (node (lf 102816619585683) (lf 15906726059) (lf 12214255651) (lf 102816619585683))) (node (node (lf 1812127763) (lf 139100906021037) (lf 136905574121656) (lf 16644595832)) (node (lf 1261710) (lf 1504253957890457670) (lf 3473723) (lf 1261710)) (node (lf 6862972516324592599178) (lf 106994141370980030466244642) (lf 3391869) (lf 6862972516324592599178)) (node (lf 12685058197) (lf 139104396091597) (lf 16107044899) (lf 12685058197))) (node (node (lf 98966248267922) (lf 1507504) (lf 8658067577) (lf 126458199326806)) (node (lf 1482921) (lf 133605361377491) (lf 3424599) (lf 1482921)) (node (lf 166030416928810) (lf 1612345848116297766) (lf 102264782405656) (lf 166030416928810)) (node (lf 1515577) (lf 1080992568866095278) (lf 128654538260526) (lf 1515577)))) (node (node (node (lf 319495) (lf 1531963) (lf 134156727763122) (lf 13087752250)) (node (lf 1253401) (lf 127008023109831) (lf 3408153) (lf 16241279077)) (node (lf 6715398561535624495238) (lf 2040009) (lf 3506535) (lf 6715398561535624495238)) (node (lf 32439284441139) (lf 8855486620552901755048) (lf 117658213859356) (lf 32439284441139))) (node (node (lf 11476885643) (lf 102816283967642) (lf 1135041812513980596) (lf 14630469699)) (node (lf 12550627467) (lf 129207314768011) (lf 3162419) (lf 136355548954736)) (node (lf 58827831877675) (lf 16980336797) (lf 3506547) (lf 58827831877675)) (node (lf 6863008549520194945170) (lf 1062978719843958954) (lf 1597603) (lf 6863008549520194945170))) (node (node (lf 10403094675) (lf 16980091053) (lf 14020102025498824900668) (lf 119860592590926)) (node (lf 352291) (lf 7583948877) (lf 3350935) (lf 352291)) (node (lf 7315365933) (lf 8929278099347788546210) (lf 3359103) (lf 7315365933)) (node (lf 11437260579666835947558) (lf 9298226494919463764140) (lf 16644333688) (lf 11437260579666835947558))) (node (node (lf 47830433718291) (lf 1630403) (lf 3187075) (lf 136353804124246)) (node (lf 1876149) (lf 1089988771729391762) (lf 3359067) (lf 1876149)) (node (lf 97318524510351) (lf 15504007367) (lf 119856968712216) (lf 97318524510351)) (node (lf 66524279136297) (lf 1657395039200706664) (lf 138550143057966) (lf 66524279136297))))) (node (node (node (node (lf 1138823) (lf 136901614297269) (lf 64329148424243) (lf 117659958689846)) (node (lf 10268893319) (lf 1646787) (lf 3326211) (lf 128657491050586)) (node (lf 56628540153895) (lf 1540282755446358038) (lf 3539291) (lf 56628540153895)) (node (lf 11745452199) (lf 1908841) (lf 131951596797976) (lf 11745452199))) (node (node (lf 11208417415) (lf 11584834534455804051482) (lf 68727597867123) (lf 15369453626)) (node (lf 32437539397643) (lf 1646791) (lf 3195173) (lf 16913309820)) (node (lf 7046897705) (lf 1558297154224275530) (lf 3457387) (lf 7046897705)) (node (lf 92487031301390908245950482) (lf 59930564976683) (lf 128653330300956) (lf 92487031301390908245950482))) (node (node (lf 13892706443) (lf 12685107381) (lf 1693423836756607080) (lf 15704342595)) (node (lf 1286173) (lf 630859) (lf 3424567) (lf 1286173)) (node (lf 102816082665643) (lf 6376087639) (lf 3449251) (lf 102816082665643)) (node (lf 7852171315) (lf 68726792478765) (lf 14630469667) (lf 7852171315))) (node (node (lf 14161240211) (lf 4228309039) (lf 16980549821) (lf 131955220676686)) (node (lf 1466531) (lf 50033618231379) (lf 3440975) (lf 1466531)) (node (lf 11879686285) (lf 1876195) (lf 3506559) (lf 11879686285)) (node (lf 101717107957911) (lf 1974447) (lf 13087653934) (lf 101717107957911)))) (node (node (node (lf 1204363) (lf 136901614297257) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 14429642899) (lf 1876173) (lf 3482023) (lf 138553095848026)) (node (lf 56628540137479) (lf 14430036119) (lf 3260771) (lf 56628540137479)) (node (lf 11879702701) (lf 66528037642281) (lf 10469269532) (lf 11879702701))) (node (node (lf 335897) (lf 103916399648923) (lf 68727597867061) (lf 133053390143546)) (node (lf 50031738707979) (lf 58829174317131) (lf 3326247) (lf 136354877866086)) (node (lf 12416589993) (lf 14698569883) (lf 3408241) (lf 12416589993)) (node (lf 133602945179827) (lf 1630362445917274154) (lf 138548935098396) (lf 133602945179827))) (node (node (lf 927837190347636870) (lf 103916399665309) (lf 16712114409) (lf 16241279043)) (node (lf 10403111055) (lf 1679501) (lf 3211577) (lf 10403111055)) (node (lf 102816082649227) (lf 63229100089443) (lf 3187075) (lf 102816082649227)) (node (lf 16443154611) (lf 139104396091627) (lf 15436374118) (lf 16443154611))) (node (node (lf 10182981059645553156114) (lf 12617973936) (lf 1056831) (lf 119861129461846)) (node (lf 1417379) (lf 50033618214931) (lf 3293523) (lf 1417379)) (node (lf 34637770743847) (lf 1892455) (lf 10939990040) (lf 34637770743847)) (node (lf 101167352135830) (lf 1892559) (lf 11677769774) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 16711622825) (lf 133605898215603) (lf 136351656640566)) (node (lf 14429905047) (lf 47834057990151) (lf 3178773) (lf 15705350250)) (node (lf 100617059360903) (lf 1761433) (lf 3408231) (lf 100617059360903)) (node (lf 16174686377) (lf 136905372803273) (lf 10469531676) (lf 16174686377))) (node (node (lf 10403045515) (lf 103366643826858) (lf 139104664576181) (lf 13826023502)) (node (lf 14698127515) (lf 58829979607051) (lf 3457327) (lf 136355146301546)) (node (lf 32438747504683) (lf 2072795) (lf 3359091) (lf 32438747504683)) (node (lf 133603213631667) (lf 130307900334251) (lf 12215148598) (lf 133603213631667))) (node (node (lf 3422740499) (lf 12685058205) (lf 2072701) (lf 16912449603)) (node (lf 1228942) (lf 13893197967) (lf 3506491) (lf 1228942)) (node (lf 8633859947400709554314) (lf 133606435250403) (lf 3416479) (lf 8633859947400709554314)) (node (lf 16443220149) (lf 139104396091565) (lf 16107462768) (lf 16443220149))) (node (node (lf 98966516703378) (lf 581699) (lf 8658067569) (lf 128657222615126)) (node (lf 1876137) (lf 133605092909203) (lf 3473751) (lf 1876137)) (node (lf 166030416928806) (lf 1612345848116068390) (lf 13087473688) (lf 166030416928806)) (node (lf 31339772813337) (lf 1974385) (lf 131953073193006) (lf 31339772813337)))) (node (node (node (lf 4764917767) (lf 33539064487979) (lf 1099011914909499570) (lf 113262180548666)) (node (lf 1261038683667218452) (lf 127008023044231) (lf 3490073) (lf 16242221170)) (node (lf 8486285992611741450374) (lf 1646745) (lf 3539303) (lf 8486285992611741450374)) (node (lf 63225878454323) (lf 9150634525732254580904) (lf 119857237147676) (lf 63225878454323))) (node (node (lf 13624369291) (lf 1548349) (lf 1135043461982748852) (lf 14631329882)) (node (lf 14698111115) (lf 8043708269824413548682) (lf 3277107) (lf 138554572243056)) (node (lf 32438747488267) (lf 2072781) (lf 3277173) (lf 32438747488267)) (node (lf 8929061901273753084066) (lf 1941613) (lf 13825064995) (lf 8929061901273753084066))) (node (node (lf 10403111059) (lf 16980091037) (lf 1711438235534524476) (lf 13825253454)) (node (lf 417827) (lf 647245) (lf 3547567) (lf 417827)) (node (lf 11879686315) (lf 827491) (lf 3383707) (lf 11879686315)) (node (lf 11437260579666835947542) (lf 9298240007367613317292) (lf 16912769148) (lf 11437260579666835947542))) (node (node (lf 47830433718279) (lf 1663171) (lf 3260675) (lf 138552827412566)) (node (lf 1026919682631073954) (lf 1089990970752647314) (lf 3391835) (lf 1026919682631073954)) (node (lf 11879702699) (lf 15504007335) (lf 10201374744) (lf 11879702699)) (node (lf 66524279136281) (lf 16175177905) (lf 102266795671606) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 12416639145) (lf 63228563054643) (lf 119858981978166)) (node (lf 12282175639) (lf 1679555) (lf 3350935) (lf 131956025983066)) (node (lf 30239724199943) (lf 1540282755446259734) (lf 3318163) (lf 30239724199943)) (node (lf 11745452175) (lf 66528037642343) (lf 133051108442136) (lf 11745452175))) (node (node (lf 13355901063) (lf 11584834534455803985946) (lf 68727329415253) (lf 126456320278586)) (node (lf 50029725442059) (lf 1908937) (lf 3260709) (lf 128658296356966)) (node (lf 11879653543) (lf 1558297154224275482) (lf 3309933) (lf 11879653543)) (node (lf 92487031319405306755432466) (lf 58830516477995) (lf 131951865233436) (lf 92487031319405306755432466))) (node (node (lf 11745222791) (lf 12685107373) (lf 13872528070710125199416) (lf 15705071722)) (node (lf 156134677913626) (lf 893005) (lf 3473719) (lf 156134677913626)) (node (lf 96218878664843) (lf 6376087631) (lf 3473785) (lf 96218878664843)) (node (lf 4094107701) (lf 68727060930637) (lf 14631067738) (lf 4094107701))) (node (node (lf 14161436819) (lf 1432179320012849198) (lf 16980484285) (lf 133054732320846)) (node (lf 1859747) (lf 63227757764691) (lf 3457359) (lf 1859747)) (node (lf 15906250925) (lf 1908965) (lf 3539327) (lf 15906250925)) (node (lf 101717107859607) (lf 1925351) (lf 113261375242286) (lf 101717107859607)))) (node (node (node (lf 1335435) (lf 12416622745) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 118209782145171) (lf 125358017413314) (lf 3514795) (lf 15435874405)) (node (lf 88858040197222780681601030) (lf 118211594469526) (lf 3309923) (lf 88858040197222780681601030)) (node (lf 11879702697) (lf 13282196226605860028456) (lf 10940022812) (lf 11879702697))) (node (node (lf 1138699) (lf 103916399583387) (lf 112434528969722038816768052) (lf 136351925076026)) (node (lf 10537361555) (lf 58829979623499) (lf 3359023) (lf 138553901154406)) (node (lf 15637815465) (lf 14698504347) (lf 3441009) (lf 15637815465)) (node (lf 102816485367955) (lf 1630361895557480490) (lf 11677319203) (lf 102816485367955))) (node (node (lf 1204243) (lf 139100906021045) (lf 16712114361) (lf 16241942642)) (node (lf 10335993998) (lf 1695823) (lf 3359035) (lf 10335993998)) (node (lf 129205167055019) (lf 106993846205060452603936802) (lf 3219847) (lf 129205167055019)) (node (lf 12685090997) (lf 139104127639757) (lf 15704342563) (lf 12685090997))) (node (node (lf 99516339626131) (lf 1540280) (lf 778303) (lf 14362124374)) (node (lf 1482915) (lf 63227757748243) (lf 3359063) (lf 1482915)) (node (lf 1360121175480811558) (lf 57731273482279) (lf 95667712540696) (lf 1360121175480811558)) (node (lf 101167352037526) (lf 1892527) (lf 15369355310) (lf 101167352037526)))) (node (node (node (lf 873787397950750854) (lf 16711622809) (lf 134156727894226) (lf 138550679928886)) (node (lf 118209782145159) (lf 56630687883271) (lf 3293461) (lf 16107044965)) (node (lf 127005875364007) (lf 16711868617) (lf 3424615) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 136905372803241) (lf 13087506460) (lf 1080961229026328744))) (node (node (lf 11476787339) (lf 103366643826842) (lf 139104933028021) (lf 14362001475)) (node (lf 12550627475) (lf 129206509478091) (lf 3506479) (lf 138554169589866)) (node (lf 25841543503883) (lf 1794205) (lf 3391859) (lf 25841543503883)) (node (lf 133602945163411) (lf 15772442795) (lf 12482723875) (lf 133602945163411))) (node (node (lf 5570224147) (lf 16980091061) (lf 70926889558125) (lf 16913031292)) (node (lf 10335993998) (lf 13893165199) (lf 3522875) (lf 10335993998)) (node (lf 1417261) (lf 8634112179769926238370) (lf 3441021) (lf 1417261)) (node (lf 9002857885867424759956) (lf 9298240007368016167116) (lf 16241279011) (lf 9002857885867424759956))) (node (node (lf 1237015) (lf 680003) (lf 8658034801) (lf 131955757547606)) (node (lf 1482925) (lf 133605361344659) (lf 3490135) (lf 1482925)) (node (lf 1360121175480811558) (lf 1612345298024710182) (lf 113259898847256) (lf 1360121175480811558)) (node (lf 66524279136309) (lf 70926084186217) (lf 133052584837166) (lf 66524279136309)))) (node (node (node (lf 10134610055) (lf 33539064422427) (lf 1099011914909499570) (lf 117660227125306)) (node (lf 101165338640532) (lf 7896134315035445444742) (lf 3522841) (lf 16643981413)) (node (lf 8486322021408760414342) (lf 2039961) (lf 3211625) (lf 8486322021408760414342)) (node (lf 32439284424723) (lf 9150666052578913616040) (lf 10469810204) (lf 32439284424723))) (node (node (lf 13624500363) (lf 68723570860085) (lf 2039929) (lf 1876163)) (node (lf 14698373275) (lf 8634004080183119200394) (lf 3309875) (lf 136355683172466)) (node (lf 58827831894059) (lf 1679517) (lf 3375481) (lf 58827831894059)) (node (lf 8929043885775664726162) (lf 68727060930667) (lf 13825761358) (lf 8929043885775664726162))) (node (node (lf 12013723795) (lf 9298010295745849426076) (lf 1711438235534458940) (lf 15369617486)) (node (lf 811043) (lf 925775) (lf 3178821) (lf 811043)) (node (lf 12684992683) (lf 860261) (lf 3408255) (lf 12684992683)) (node (lf 11437260579666835849238) (lf 1974507) (lf 100067235512366) (lf 11437260579666835849238))) (node (node (lf 47832447000599) (lf 1728707) (lf 3285391) (lf 14630559834)) (node (lf 1368103) (lf 1761367) (lf 3440987) (lf 1368103)) (node (lf 97318524477583) (lf 127008828350631) (lf 15369175064) (lf 97318524477583)) (node (lf 66524279021593) (lf 16175145137) (lf 12214362166) (lf 66524279021593))))) (node (node (node (node (lf 1335431) (lf 12416639129) (lf 1666395641519816786) (lf 12214640694)) (node (lf 14429659287) (lf 1679561) (lf 3416479) (lf 133055537627226)) (node (lf 56628540203047) (lf 12617996332616565440534) (lf 3514795) (lf 56628540203047)) (node (lf 11745419407) (lf 62129454243881) (lf 136349643374616) (lf 11745419407))) (node (node (lf 13356032135) (lf 11584834533905444192282) (lf 68727329415221) (lf 128655343566906)) (node (lf 50031738724379) (lf 1663051) (lf 3309861) (lf 131956831289446)) (node (lf 12416524455) (lf 1558297154224209946) (lf 3285391) (lf 12416524455)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 133051376877596) (lf 102816619602099))) (node (node (lf 13892706439) (lf 12685107357) (lf 1693423836756607032) (lf 16107044931)) (node (lf 103914386186389) (lf 1679563) (lf 3506487) (lf 103914386186389)) (node (lf 102815948431499) (lf 6376054863) (lf 3506553) (lf 102815948431499)) (node (lf 12416622771) (lf 68727060930605) (lf 1876131) (lf 12416622771))) (node (node (lf 15944596496403) (lf 12685090993) (lf 139104597409980) (lf 136353267253326)) (node (lf 10773348927599370633250) (lf 63228026200147) (lf 3490127) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 1941733) (lf 85772107743256) (lf 15906349229)) (node (lf 100617327796375) (lf 1925327) (lf 117659421818926) (lf 100617327796375)))) (node (node (node (lf 1597579) (lf 16711622837) (lf 134706483716275) (lf 131953610063926)) (node (lf 12282159239) (lf 1630279) (lf 3547567) (lf 15436914790)) (node (lf 100617059377319) (lf 1761481) (lf 3342691) (lf 100617059377319)) (node (lf 16174686383) (lf 136905372803303) (lf 95667980976156) (lf 16174686383))) (node (node (lf 5033517067) (lf 102816351084699) (lf 139104933028083) (lf 138550948364346)) (node (lf 10537361547) (lf 58829979639883) (lf 3408175) (lf 131957099724906)) (node (lf 15637881001) (lf 120410617757850) (lf 3457393) (lf 15637881001)) (node (lf 133603213615283) (lf 15906726115) (lf 11678277678) (lf 133603213615283))) (node (node (lf 3422724115) (lf 103916399599773) (lf 16712016057) (lf 16643981379)) (node (lf 1261718) (lf 5302214727) (lf 3391803) (lf 1261718)) (node (lf 129205167022219) (lf 106994141352965631956762658) (lf 3375485) (lf 129205167022219)) (node (lf 16443187381) (lf 139104127639725) (lf 15704809578) (lf 16443187381))) (node (node (lf 85772108734610) (lf 1540272) (lf 210015311609918) (lf 15369683030)) (node (lf 1417385) (lf 102158438020455122562727954) (lf 3408215) (lf 1417385)) (node (lf 1360121175480811558) (lf 1612345848116297798) (lf 100065759117336) (lf 1360121175480811558)) (node (lf 100617260679318) (lf 1695919) (lf 126455514972206) (lf 100617260679318)))) (node (node (node (lf 1105927) (lf 9150418326558640242840) (lf 134156727894194) (lf 12482797626)) (node (lf 7896026202252887867526) (lf 113812943986823) (lf 3375385) (lf 16108003440)) (node (lf 127005875298439) (lf 14430052505) (lf 3457383) (lf 127005875298439)) (node (lf 1466419) (lf 132506789159081) (lf 113260167282716) (lf 1466419))) (node (node (lf 13624270987) (lf 103366643761306) (lf 1117027414004498612) (lf 14362894422)) (node (lf 14698111123) (lf 129207314800843) (lf 3522863) (lf 133057014022256)) (node (lf 58827026571307) (lf 16980336845) (lf 3424627) (lf 58827026571307)) (node (lf 133603213598867) (lf 129207851638955) (lf 12483584058) (lf 133603213598867))) (node (node (lf 5570256915) (lf 12684992669) (lf 1711438235534524524) (lf 117661569302606)) (node (lf 319523) (lf 113813011087502) (lf 3309887) (lf 319523)) (node (lf 7315234859) (lf 8929260084949279064226) (lf 3539325) (lf 7315234859)) (node (lf 1499191) (lf 8855504637150434525356) (lf 16241680498) (lf 1499191))) (node (node (lf 30238247673875) (lf 811075) (lf 3162371) (lf 133055269191766)) (node (lf 1876141) (lf 981902380672499858) (lf 3539287) (lf 1876141)) (node (lf 97318524510375) (lf 15638257891) (lf 117657945423896) (lf 97318524510375)) (node (lf 31339772715033) (lf 7584194665) (lf 136351119769646) (lf 31339772715033)))) (node (node (node (lf 11208351879) (lf 32439015923739) (lf 133605831098546) (lf 119859250413626)) (node (lf 1269787) (lf 8486430125394151096454) (lf 3522845) (lf 16644874360)) (node (lf 1384489) (lf 136353804779672) (lf 3359083) (lf 1384489)) (node (lf 63225878470707) (lf 1925227) (lf 15369207836) (lf 63225878470707))) (node (node (lf 112161729912970) (lf 68723570860077) (lf 70926621122665) (lf 15435874371)) (node (lf 120409073868939) (lf 8634058123378647646346) (lf 3359031) (lf 138554706460786)) (node (lf 58827026554891) (lf 2072733) (lf 3408249) (lf 58827026554891)) (node (lf 8929061900174174208146) (lf 62129722712109) (lf 14362001443) (lf 8929061900174174208146))) (node (node (lf 14161207443) (lf 4228341815) (lf 16980549869) (lf 126457662455886)) (node (lf 1368227) (lf 925773) (lf 3293509) (lf 1368227)) (node (lf 15906218155) (lf 893029) (lf 3441023) (lf 15906218155)) (node (lf 11437260579116744491030) (lf 1974503) (lf 102266258800686) (lf 11437260579116744491030))) (node (node (lf 47832446984199) (lf 1859779) (lf 3293443) (lf 15369715802)) (node (lf 30239724216359) (lf 52232641470535) (lf 3473755) (lf 30239724216359)) (node (lf 11879702695) (lf 15503777959) (lf 126454038577176) (lf 11879702695)) (node (lf 11511025036863824265240) (lf 132506990739632) (lf 13087719478) (lf 11511025036863824265240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c2288c55b0a21 0x1b1628a86c38a86 0x14b2363c5430a81 0xa32296c5410a86) (w 0x156c2564317862e 0x1b2e1c284428d93 0x1b36248855908dd 0x14f22acc55b0ab1)) (q (w 0x156c26646cf8a22 0x1b4e24585168da3 0x14f236ac12703d5 0x1b5e23785598ab2) (w 0x41c0b746d98d96 0x1b760d982328db7 0x5ca36fc56308dd 0x9840ba46e1820e))) (q (q (w 0x1b9609e81708dc7 0x1b9e07181b70029 0x128425cc54b0971 0x352374c0e70346) (w 0x73c21d46eb8126 0x112429683f88ddb 0x14b623883bd070a 0x3ea377c1c70371)) (q (w 0x21c06946f1841a 0x1bd602480d08de7 0x1bde31b85c10029 0x1be62ee80490c01) (w 0x16cc37dc0410029 0x153a37ec5dd0bfe 0x14c427246ff8922 0x1c0e0c982708e03)))) (q (q (q (w 0x130a273c50709cd 0x156c27c47058912 0x134e24684d28e0f 0x1402384c553099d) (w 0x171400a44d389a6 0x1c1c2a745c58c76 0x176c32a80148e17 0x18642db80148e1b)) (q (w 0x1c460b0825c8e1f 0x1382389c26d04e2 0x1c562548281090a 0xa322afc55f08dd) (w 0x1c6618d87178676 0x19aa378c2110de1 0x1c6238dc345068e 0x196238ec66f0c6e))) (q (q (w 0x12ca38fc5c50086 0x1c8e0b987218916 0x1812364c6c90a9d 0x19fa392c6030686) (w 0x52393c66f0686 0x1cae14687298b8e 0x1cb605b80bb0029 0xd1c31b85c10cd6)) (q (w 0x156c25f472f868a 0x1cce24684c68e63 0x13b239ac54309e1 0x1cde29e84ed8ab6) (w 0x5239cc48f09ed 0x158239dc5ff0b66 0x11bc259873d8a62 0x27239fc1730967))))) (q (q (q (q (w 0x12da3a0c207010a 0x1d0e0b984b7891e 0x62c137474589ee 0x15423a4c2590e8f) (w 0x10c068474b8aa6 0x1bc23a7c0b90e9b 0x91412486a30bb6 0x1d4e0c580fa8ea3)) (q (w 0x1d5635185db0bf2 0x18242d982450de1 0x62c2ef47578bf6 0x188c2fd86f104c6) (w 0x1d3c00a45b78b6e 0x16ce2ff85b30c02 0x12940d2847d0975 0x1d540c685f888fb))) (q (q (w 0x19bc2e080fa894b 0x1d6626e82808eab 0x1d6e07080e30465 0x1d761b3836908cd) (w 0x3ea378c75b0de2 0x1bc42edc6a30bb6 0x9ba3adc20d0422 0x1214254475f84b2)) (q (w 0x104068448581ce 0x1d8604080ce8953 0x6343a94763816a 0x1d9612482348ea7) (w 0x1d9e02180410bc9 0x1da606f80e303dd 0x2f405c80b50b89 0x2e402080d48ed7)))) (q (q (q (w 0x9e413e830c8edb 0x2e405a80148edf 0x1dce02480d48ee3 0x7ac01980610029) (w 0x1dd604980d3019e 0x88c3bbc7090981 0x10bc20b477983be 0x34404586fa8ef7)) (q (w 0x2dc06746fb819e 0x13ee2a984fa8efb 0x1e06192877f89de 0x1ce626487390609) (w 0x9ba361c6c30985 0x1e1612c87838322 0x1e1e06f80e303d1 0x7a23c4c2790541))) (q (q (w 0x1e1c3a9817f0392 0x16406380728ea7 0x2143a080cf03a2 0x1a0202cc20704da) (w 0x74635480c785d2 0x16be2d785e30029 0x1d063b787690029 0x1e1e31985bd0029)) (q (w 0x1e2e1b183690829 0x158a3c6c0df0235 0x69c11945638a0e 0xda4228478f8486) (w 0x122c297479186ca 0x147e2ad851e8a5f 0x156e120813d0449 0x1e4e07780f5042d)))))) (q (q (q (q (q (w 0x1a0229bc5430a6d 0x153a3cac605020e 0x13023cbc3a70a3e 0x14ca260c5350aa6) (w 0x73412e45338dfe 0x1e6629e84488dff 0x15523cdc6d10a79 0x15062a0845b0912)) (q (w 0x1e76048808b0029 0x8d23cfc36707b1 0x14fa3d0c1c7039a 0x1b0c0ec47a38e96) (w 0x1b0c0ba47a582ea 0x103417f83748f4f 0x8e40ae815285ff 0x152c23b47a9846a))) (q (q (w 0x39c00084a10f57 0x1ebe09b813f0f5b 0x76a3d8c5530a69 0x130623684090982) (w 0x1ca3d9c4af02e9 0x1ed6136809d0486 0x1ede23c84770001 0x1ece26784870f65)) (q (w 0x102a3dcc74b0a55 0x1c840b747bb8846 0x1efe2a984ae8f7b 0x97413547c1899e) (w 0x17da3e2c1930f87 0x89a3e3c62d027a 0x13523e4c46d033e 0x155c3e4848f891e)))) (q (q (q (w 0x1f2e211845a89ab 0xd5a3e6c10706e9 0x153a1abc0e506c6 0x1f4611187cf8da2) (w 0x11623e9c04701a5 0xe143cc47d58776 0x1f661c284488faf 0x3423edc77703b1)) (q (w 0x1b6a3eec039006a 0x17c06747df88da 0x1f8e3df85348fc3 0x8823f2c32b046d) (w 0x14c429147e78eee 0x1fae0cf82228fd3 0x14823f6c13d0755 0x81413547ef8aa6))) (q (q (w 0x1fce24782208fe3 0x762290c7bf0a41 0x1efe0cb84890986 0x7623fac0bd0471) (w 0x9f419747f7820e 0x152c27447f984f6 0x1fee210844689d3 0x122429a851505fd)) (q (w 0x5d425784b1090e 0x12bc0b842ff88da 0x108c3344535890e 0x11c02485ae8ffb) (w 0x8e407087a88fff 0x1f6623487d88f53 0x105a400c3bd08b9 0xbc419748038876))))) (q (q (q (q (w 0x201e2a18514900b 0xa3236ac6d50f19 0xe841fc48098662 0xa321d0c16f06e2) (w 0xc64146480b861e 0x14d629a84ce901b 0xea23dcc7b907f1 0x148c1fc816f06da)) (q (w 0x121c2458529095e 0x133426784d10922 0x11a412083bd044a 0x1522266c13d08da) (w 0x5740c445238e86 0x203e0cb82388a93 0xe823bbc77703b5 0x122c29484b10a2e))) (q (q (w 0x130c26284910912 0x7ec1c281dd097e 0xe86083846d08d2 0x122e234879708b9) (w 0xb5a3cbc7e90755 0xcbc39680cb004a 0xcbc06582d69023 0xcc439582a31027)) (q (w 0x2044003800d0022 0x133626686449023 0x204640882791025 0x97413783e10329) (w 0x3a407580ed0666 0x204e05980bd0e5a 0xf9c32084cd0c91 0x1172266c3eb07c2)))) (q (q (q (w 0x4f41de81710d92 0x1952364c46d08d2 0x18642ca8333099a 0x2f405985af1026) (w 0x124021809f016e 0x204406980cf008e 0x20460838640899b 0x17fc2b983a10ca1)) (q (w 0x1d404980870622 0xf9c3b786410c8a 0x148c3ec481387d6 0x1922291c46d020e) (w 0xfbc2d783e11026 0x4c31d83430c6e 0x1bda409c009001e 0x7ba40ac5c50686))) (q (q (w 0x33c03086d58daa 0x15ac00a48178112 0xe842e7456b8ae6 0x176240cc5cb0ba6) (w 0x204c00a88190622 0xf9c2d7856b0e76 0x1e1c1f583ef07c2 0x24c03a85c5068a)) (q (w 0xb5a40cc08b010e 0x10c068803b0616 0x19741a2867e9037 0x1f240cf8776903b) (w 0x734137477788da 0x3d40ca881f84e2 0x153c22e482181e2 0x772412c4911047))))))) (q (q (q (q (q (q (w 0x41c3ef86c38d86 0x17a43418681027a 0x1a141f183dd07be 0x1f7e1a2846d05ba) (w 0xa0400087ab09b9 0x1a4033802909bb 0x124424b80678136 0x8e40cb81db097e)) (q (w 0x187c3b580d1006a 0x166c34481fb0fbe 0x19f42e186050af2 0xb423683450c72) (w 0x108c20c866480d3 0x76c22381970842 0x124424684bf0a8e 0x7ec03384970936))) (q (q (w 0x15d433385970cd2 0x16ec318865b0c02 0xb0438b833d00d2 0x11a4188830f051a) (w 0x21c049807508da 0x206c40e802d001e 0x4f43bb40699032 0x1794332861b03f6)) (q (w 0x18042ba86670cc2 0x6e40e4826c897f 0xfa41aa47778dde 0x6743d647ab87da) (w 0x74c21d47df8332 0x4ac07d481988c6 0x9bc1368793039e 0xd14344481b9032)))) (q (q (q (w 0x1eac20b48278cce 0x85c0ca81c71053 0x9bc136812b0f26 0x20840e488289057) (w 0x1dc43bb84169053 0xd0237dc6fb0f56 0x1a23b8c249048e 0x1dbc40540698612)) (q (w 0x20be0748014905b 0x18c17d80e90df5 0xc340e682170dda 0x60414f827104de) (w 0x3a63b780cf07da 0x1bee2e283450f0d 0x90422d87cf0441 0x166c211819f027a))) (q (q (w 0x17a430f86830d16 0x11b423486050d0e 0x90426a845a9063 0x165c30d8423027a) (w 0x19942f286610cd2 0xf9441883450c02 0x206c1868419053e 0x4403180b500c2)) (q (w 0x1c5c19e80e90df6 0x11a440e8827105a 0xc4c019809f0ede 0x1a406980cf061e) (w 0x174c0fd852281d3 0x1cec2d785d90b96 0xc3403180150ad6 0xfac1f783e105aa))))) (q (q (q (q (w 0xcc3b7831301d2 0x3a603480d3019e 0x7bc1bf81870f19 0x18c0308205061a) (w 0x1dbc3a087690eea 0xb5606980cf0066 0x1a416a831101d1 0x9b4095821680d3)) (q (w 0xc2406740e984de 0x1e7226ac0690656 0xcbc06780d1006e 0xcc440585c70e5a) (w 0x111c3cd82228df7 0x9043268423033e 0x18643bb81fb0832 0x2f42ff85731036))) (q (q (w 0xcbc0498087013e 0x1dbc32885950caa 0x4c2dc827b0c7a 0x11a419a83330df6) (w 0x1a426a831108da 0x135619580ce80d3 0x1bee30283450c01 0x1cb62ba83450af1)) (q (w 0x111c03b842b0f5d 0x126429f817100ce 0xacc2488487095a 0x1174245854f0aa2) (w 0x197c1f28661077a 0x17942cb86690a46 0x16ec318865b0cc6 0x7ec23684690cb2)))) (q (q (q (w 0x122e16e868480ef 0x47c1a48077068a 0x91411580fb082e 0x2074410882b0476) (w 0x1de0eb872d104e 0x105c11581af01d1 0x1dc1ee83df06aa 0x1de40e81d71036)) (q (w 0x1bec248c1b303dd 0x1c5c19e80c100ee 0x207417d880b0582 0xc44189830f09aa) (w 0x11400f8021061a 0x24406980cf008e 0x140038009002e 0xc7a034c0690006))) (q (q (w 0xd0c32b4077850e 0x2052256c71b0cb2 0x13562568043008e 0xb5a291c2a305ad) (w 0xa8601d85230542 0x13540688813002a 0x1a425683eb0b82 0xf9c16382be8a47)) (q (w 0xc01282d70df7 0x12b440985230e37 0x148e03484d501a6 0xd0c38d82a10b89) (w 0x135406880d30a46 0x1a4256881307d6 0xd2c0cf82fe8543 0x187c20f813d0d0e)))))) (q (q (q (q (q (w 0xd5403180b500c2 0x19ac39388130022 0x1a0408383e70d06 0x1440b87250bd2) (w 0x12b41f782a107d6 0xe0c22842ff80d2 0x7741b881f109ab 0x1c5c26185150872)) (q (w 0x130e25883190912 0xe841a581730d12 0x15e420f88210d0e 0x1d402f808100ba) (w 0x1a0408382ff019e 0x11b42f486850d06 0x204c008835507c2 0x205c392872707ce))) (q (q (w 0xfbc15083eb000a 0x19e217fc069095a 0xe841a581730986 0x15dc20f88210cee) (w 0x1d402f808100ba 0x441aa846d019e 0xf9c33987271026 0x19c408383e10cea)) (q (w 0x1c9417f83430bce 0xa841f58005102e 0xe8603484ad07de 0x19dc0ba87c10f91) (w 0x18430e841f027a 0xe8404f8063016a 0x19cc2f38671020e 0xd5423682ff0686)))) (q (q (q (w 0x1c9c1f388130022 0xfac00288170e4a 0x1a425683ef0542 0xbfe02d80d28543) (w 0xd1c32e43a181a2 0xfa402544c38cde 0xcbc16382d3057a 0x2dc06780d100be)) (q (w 0xa84002800b0026 0x1e1c1a386f68a47 0xdc19680cf003a 0x1c6e03485230542) (w 0x123424d82df00cd 0x123623484490a8e 0x9b224dc1b30471 0x151e0f181ab0e22))) (q (q (w 0x974388c20504d9 0x46c0f4472581f6 0x123208dc0f10402 0x198c136838503e2) (w 0x46c392819102c2 0x196c31885bb06d6 0x198a393c5970b7a 0xf941ef86610d92)) (q (w 0x1d42a387270cbe 0x19a42cb861b0482 0xe141f2865e8a8f 0x198c364848d0cc2) (w 0x7c437f816707fe 0x9042a3827104de 0x15d4333849b0c36 0xc6c18c82a5012e))))) (q (q (q (q (w 0x18c42dd80750986 0xb433485970cb6 0x91411b448d8f0e 0xd424687668a8f) (w 0x741a387870082 0xbe41998335019e 0x148c150871b065e 0x39a246c0690506)) (q (w 0xa0c40646c98e2a 0x5841364715850e 0xd52396c2710e4f 0xb7433a83dd07be) (w 0x10ec39681e3082e 0x1c962e082830e4a 0x6ac41083df0235 0x25c24d87150e4a))) (q (q (w 0x1bdc02080350636 0xbe424685c10cae 0xcbc00e83350666 0x130c29182a1019e) (w 0x46e38d828300d2 0x892246c2dd0ce9 0x19cc29ac13d0a6a 0x179c246846d07ba)) (q (w 0x19ec30e80450482 0x1a432b86f70b32 0x2f405d809f0a46 0x1236150811b0166) (w 0x39c1a8838706e1 0x11e424084a10a1a 0x674000847708fe 0x197c0838199033e)))) (q (q (q (w 0x19840f783e50c02 0x4f409d8133032e 0x133c28a82250446 0x12bc25884870912) (w 0x196c31885bb08da 0x88c3cd87d8870f 0x7c410481970cce 0x41c30081ed03de)) (q (w 0x4f433083e50cbe 0x11b41c3817102e6 0x2f430d80cb013e 0x1142f2801f002e) (w 0xa8405d85230f0e 0x14d43304387868e 0x17941c3866307ba 0x19a430d80450482))) (q (q (w 0x12341a387870b2e 0x2ec04f852308da 0xa8408d80b3017a 0x18ca08dc2a10666) (w 0xcc41468637068e 0xa8403484c30236 0x171c18c88028237 0x5439580e301ca)) (q (w 0x9f417c83330662 0x10c0238821099a 0x46c1f783e105a6 0x46e29182a100d2) (w 0x344196832b0999 0x19ca169c2a10236 0x179a1c3c661068e 0x198a23bc5e5068e)))))))) (q (q (q (q (q (q (q (w 0x1de223cc675068e 0x904301819f020e 0x18743388677011e 0xd1c39785990cf6) (w 0x120603a809f08da 0x197c1f28319097d 0x18040cf8779020e 0x23c041828d0482)) (q (w 0x186c2cb86690cca 0x148c23687870c66 0x2cc05e80bb013e 0x46c069807501a2) (w 0xccc03482d30986 0x121e0b482a10662 0xa341ac82a50701 0x18dc011802507ca))) (q (q (w 0xd1c39784810b82 0x2cc05e80d3090e 0xb4c261811b01a2 0xa84198833300d2) (w 0x106418c881a8903 0x23c041828d0eee 0x1cbc2e08637090f 0x2f40698523068e)) (q (w 0xcc403482d30986 0x46c06882a10656 0x18cc24344898902 0x120424487870b7a) (w 0x34c05e80bb0a46 0xcc403482d30986 0x46c06882a10656 0x1eac3bb841e8903)))) (q (q (q (w 0x16f43198487811e 0x18dc24344898f0e 0x12241a3872f0b82 0x67c3e844878986) (w 0xef4301848988ba 0x187433b808f0482 0xd1c39785990cf6 0x123604f846d08d2)) (q (w 0x9041de84890c01 0x165c3348665011e 0x121c24687870c36 0xf8c1f48479070e) (w 0xccc195848108ee 0x2ec05e80b305a6 0x46c06880d3013e 0x11a403482a10a46))) (q (q (w 0x29c2cc406988da 0x1e9c0ef411b8cd6 0x179c1a185e88543 0xd561b1835485a7) (w 0xcbc402805f012d 0x11a6151829c870f 0x17ca23bc04301a5 0x12062f2847985ba)) (q (w 0x39a243c3e707ba 0xb1c197447d88fa 0x12360d9841e8913 0x12fe2378559088d) (w 0x13ec2ae44cd8846 0x14562378323099f 0x8d21ecc2c907b1 0x209427c4523817a))))) (q (q (q (q (w 0xef41d344f98646 0xbac17184dc8ab3 0x170618d828c8b7b 0x171e0e581d30465) (w 0x14e214cc2990619 0x1c5628084070a0e 0x34238dc1b3082d 0x1ccc27a47258166)) (q (w 0xb42397c1db0e57 0x138e278854309c6 0xa0224dc14f0935 0x4943c644e189c2) (w 0x11bc2b184f489e3 0x158e2ae846e8a87 0x15462a885530ab9 0x157622b855388de))) (q (q (w 0x145e237873d0a2d 0x1cce2f9838506de 0x117227ac50709e9 0x159239ec46f0aa2) (w 0x11bc1138769891e 0x14c427282d08eeb 0x132626d84c889cb 0x14c623781db0aca)) (q (w 0x14c23cdc03701a1 0x1e9e03e879d83f6 0x1cf23e4c2410b1d 0x154422c473d8482) (w 0x904111455188de 0x1f6609782708fa3 0x8ec12082330bbd 0x7ac011878c9007)))) (q (q (q (w 0xb742f2481383d2 0x206e05e85de902b 0xdba40ec3e71029 0x8140f44825870a) (w 0x206e12f881a904f 0xa02094c1290731 0xd2420a428189be 0x107c0e5843a89bf)) (q (w 0x1584237482b882a 0x140628385008ac3 0x11ba05fc0bf065d 0x1b642f945078ed2) (w 0x1cce39985ee8ed3 0x177a3b4c7690bdd 0x141c111482d84be 0x11bc26783248a0f))) (q (q (w 0x2c41238234899f 0x20ce07e83709063 0x20d6067803301a5 0x8e239bc7370601) (w 0x9fc1ab4837813e 0xd56072835486af 0x4620dfc0e3037d 0x9f417b411981be)) (q (w 0x10de1b4843685ef 0xd6221cc3690871 0x9e414e435981ca 0x6f607181bc853b) (w 0x54217dc27d05f5 0x3840a9415181c2 0xaee13d82ba82a7 0x47217cc27d05f1)))))) (q (q (q (q (q (w 0x9e414f411d81be 0x6ee07181ba853f 0x1bb20dcc0e30371 0xda421d46ed86d2) (w 0xafe13d82be8877 0xaf21ebc36707ad 0xd941cc42bd84f6 0xe761b2839c8733)) (q (w 0xf521edc36707b5 0xd941cd43d586ce 0x1bbe07186ee8737 0x1eaa3ffc0430ffd) (w 0x9e423447ab81ca 0x11a6131881a84f3 0xe32365c4750d95 0xd84216438d86ba))) (q (q (w 0x69606d81a4885b 0x4320d1c0db0345 0xd7c1e4410d81ae 0xbbe13a82ee8793) (w 0xd321a7c0dd069d 0x3741a8434d81ba 0x1d5e103875686a3 0x16da3a8c7510eb5)) (q (w 0x38c3bb45b7840e 0x1ba606d86e88eb7 0x1eba3bbc25f0ef1 0x9d42de477981b2) (w 0x1ebe07688288b7b 0x223fc47f0001 0x11ec00044838906 0x11ee25080e68003)))) (q (q (q (w 0x39a250c4a301cd 0x135c13240e7894e 0x11be2b2846e84cb 0x127a24ec4db0939) (w 0x152c284449f89b6 0x12862a684a08947 0x2253c5270a15 0x141424a40018a4e)) (q (w 0x135e28284ea892b 0xa0223fc50508fd 0x136425542818a0a 0x120e26c84828957) (w 0x5206fc0df0029 0x39400a40ed81da 0x386070801481cb 0x52071c0e30029))) (q (q (w 0x172c00a40eb81d6 0x136e2eb801489b3 0x52275c5d30029 0x176400a45058b1a) (w 0x562e780148a13 0x3ea003c00701f5 0x4407d400d801a 0x3ee2dc80fa8023)) (q (w 0xd321a7c277069d 0x9dc1a8434d84ee 0xd3e1ad834e86a3 0xd421a6c35b0699) (w 0x18f4394435186b6 0x149e13f83548a17 0x1eaa1acc36306b1 0xda440c454b86c6))))) (q (q (q (q (w 0x39613f80e48a9b 0x136207dc63d01f5 0x193426d44d98c82 0x13ae32484ea89b7) (w 0x1422282c5950a09 0x191400a45098ca2 0x159612486f0802b 0x156a2c6c2670ea5)) (q (w 0x9ec37d455b84c2 0x172e0e987ae8b73 0x17722e7c7370d95 0x1f422e9c25f0412) (w 0x24c2ee45d7814e 0x78c37745d984be 0x178c1aa84148c7b 0x17b414646f1890e))) (q (q (w 0x19420b46fb8bc6 0x6cc11580e88e53 0x33c19e80c1035e 0xc241898417106a) (w 0x178c1aa872905ee 0x1d4e00f81ee8e6f 0x121c37d87370de1 0x3400380e28de3)) (q (w 0x105439482f68e6f 0x1bc43d5c3110e53 0x1bc624385e306aa 0x1ebe067809f0649) (w 0xb5a3e8c6df0a02 0x13ec2b145b98b72 0x145615785149033 0x116c2ab849f0189)))) (q (q (q (w 0xcf42c78241014e 0xcec41540c58bf2 0x1bec2f183550bda 0xe24364449f890e) (w 0x33c00e80968aaf 0x6cc0db822b01a2 0xcf4396826d04ba 0x10c4188831d089a)) (q (w 0x178c1aa841f085e 0x1bc424f84870df6 0x7a404784f0893f 0x97c2ee827103d6) (w 0x1f2422d44f18bbe 0xe40a947c9867a 0x8d411980f51037 0x20a638b854d0876))) (q (q (w 0x20e6002805f0da9 0x1c5c41486ed09e1 0x1ea241dc5ed0bc6 0xbdc278800b00c6) (w 0x121c41d8311089a 0x13c6378849f0822 0x20a62f185ed1051 0x1c5c41480c50bbd)) (q (w 0x121c2f485ed0bc6 0x1bc424f84110842 0x20e42ee40c58df6 0x1b7c27a830300fa) (w 0x179c16982f70ada 0x13c40628311063a 0x1bc424f82e10822 0xb4e19d85f8818b))))))) (q (q (q (q (q (q (w 0x1bec24fc5f708e2 0x1cb40c9873689e3 0xb24225844d07fe 0x107c0db85ed0bc6) (w 0x10c424385e306aa 0x113438944878df6 0x11cc2f98487067a 0x13c4218842f0bf2)) (q (w 0x64c00844878df6 0x11341ff82f70e5a 0x17b4164844b0622 0x10bc2fc84730be6) (w 0x314243849f0862 0x1bec19886fb0de2 0x112e27284fe818b 0x1582243c3df0be5))) (q (q (w 0x17c42f985590fd2 0x13963858326893f 0x13c612080a708ba 0x9ba378c29309b9) (w 0xb8426f482984ae 0xfac1ef848089bf 0x17c17b4481818a 0x20f624e80669077)) (q (w 0x143a41fc3eb1029 0xd40a948418906 0x8d411c82451087 0x1c2d7484581a2) (w 0x1062423c00d0022 0x14060484985c2 0x6d404481ea9097 0x213e1de84f0909b)))) (q (q (q (w 0x9ba428c29b0619 0x1d2c28948538476 0xc943bf83028a27 0x115c385832290ab) (w 0x17c42f283bd055e 0x9b242bc3e507d6 0x140428c485983e2 0xabc148836f0646)) (q (w 0x83c109884686df 0xa0413245198bda 0x17662ec85de84cb 0xc922e9c5d30bbd) (w 0x216e22d85d70806 0x111a42ec42310ad 0xa0429245418a82 0x1fa427943c98792))) (q (q (w 0xa441a58301074e 0x1542292c2e9055e 0xf143644551877a 0x5840ca485f878e) (w 0x33a430c27104da 0x9b2431c09f00ea 0x91413748658476 0x29c42d48678322)) (q (w 0x20e6032883890b7 0x215c2f782910b9d 0x6522e7c42305d2 0x524136826f0256) (w 0x1f2422d85df0476 0x1b2c1dc853f0e96 0x108c1f285ef06ae 0x17dc2f982c70592))))) (q (q (q (q (w 0x7ec13247c98bea 0xb9c2aa86c7088e 0xef442e84f108ae 0x1f242f883f1055e) (w 0x173c2f383130ada 0xb042f085eb0be6 0x17dc2fa84230bca 0xc8a132c33d0b1e)) (q (w 0x65c40144f18e2a 0xeb4204845b0262 0x1c1c3f485370a9e 0x8da2e7c4ff09fa) (w 0x1f260de87158486 0x22c2d78845006a 0x3442ef80910126 0xc9c04f80a7019e))) (q (q (w 0x13c417485e70b9e 0x17bc2f8834b055e 0x163c13283df07ba 0x17d421185e5067a) (w 0x120437d85e90bee 0xc32132c6fb05a6 0x8418642d3851e 0x200e432845a8b9f)) (q (w 0x158c266874b03e2 0x17dc24085f50846 0x17e419d86fa90af 0x211a132c26510ae) (w 0xef422b48478bda 0x2176170832490af 0xa4c1684865813e 0x21ae219841690d3)))) (q (q (q (w 0xc04182805505dd 0xc0c170841480ab 0x214604a885090db 0x8da437c42310ad) (w 0x7240de48718492 0x21d63e4823890e7 0x1cca43bc06103d5 0x12fa399c5ef0522)) (q (w 0x116c11d826d03e2 0x17e42fb85f50846 0xc0243cc5630e96 0xb84180487b8522) (w 0x17bc1aa82911056 0x179c2f685e307be 0x21e41ee855f0e6a 0xa44182447988f2))) (q (q (w 0x8d40ad881a90f3 0x996187826490fb 0x11e416686fb0662 0xc0a23cc479061e) (w 0xc9404f80cf00ea 0x157c2b1873509f6 0xc3c2f3487f85d2 0x1c5c19985e910fe)) (q (w 0x17d423c85ed0bc6 0x17bc03a887890ff 0xc9c04f83df019e 0x157c2b1873509f6) (w 0xf742f385f1055e 0xccc2f482cd04ca 0x12ac086426588f2 0x143c0fe81fb00f6)))))) (q (q (q (q (q (w 0xd442248373060a 0x17bc39983850522 0x10042fb839f07ca 0x1b1c403873510fe) (w 0x16f2086c5f30abe 0xc9c16c80a5814a 0x17c4157851510d2 0xc6c2f3856d021a)) (q (w 0x158427d8701061e 0x163c2d685eb0ac6 0x120419985e9067e 0x9942f9847910fe) (w 0x9960d981e8821b 0x6fa16cc20904d5 0x11e60f781ed038e 0xb42255c08f022e))) (q (q (w 0xc5414647338522 0x21a610a8270862b 0x80e21a820308a1 0x8cc11b80610379) (w 0x22061f2835690ff 0x220e2af8537080d 0x17a4442c3311019 0x221e08685ed0bc6)) (q (w 0x10e2444c1b103dd 0xba443d488b83a6 0x157a2a1c54310f7 0xf942f7488d8a6e) (w 0x221c18885e70a86 0x17c2447c10d0bea 0x179c174888f0a2a 0x4342fa88870622)))) (q (q (q (w 0x223e05e8236910f 0xee2448c3d308cd 0x91413548938692 0x225e0d98812912b) (w 0x221c44cc3190901 0x90442d410d821a 0x221e096839890b7 0x119a44dc3e70bc9)) (q (w 0x954423489d879e 0x924119489f84b2 0x228e104826c9143 0x1ca2452c2c70519) (w 0x140419348a78842 0x13d443648a98dbe 0x21b63b486df0842 0x6e2455c193108d))) (q (q (w 0x6dc11c48ad8392 0x18c02d8298915f 0x14e627a85388533 0x17da08cc1250231) (w 0x22c6210842f0ed2 0xc02459c2e90605 0x108c3b448b585d2 0x22e604480ce916f)) (q (w 0x8923ebc6cd0fad 0x1f40ee44d389a6 0x109403c84dc9177 0x22d420383030036) (w 0xc742f3856d05d2 0x16b42f085eb0622 0x13d429b82b3055a 0xd2c36f855f093e))))) (q (q (q (q (w 0x17c41f585ef0bea 0x4342f283e107ce 0x6e2f488990bf2 0x1d2c1f0886f0be5) (w 0x17c400d85f70ac6 0x17e408685e507ce 0xc3c4538768855b 0x178c1f5835507c2)) (q (w 0x17dc08685e507ce 0xab42fa84810036 0x221445b85f68037 0x17d400d85ed0bc6) (w 0x17941f085f907d6 0x1ffc06942ad821a 0x179c17a886d00ea 0xc6418785f71056))) (q (q (w 0x178c1f583550bda 0x4342f283e707c2 0x6e15684810036 0x17b4156c3190e2d) (w 0x101e00d82b38bc6 0x178c2f687170035 0x13760cb81e8893f 0xba40fd840d0bba)) (q (w 0xc3c18d85e70ada 0x112407e81f1093e 0x1b1c1a5838506e2 0x17c42f788070a6e) (w 0x17dc1f383eb0abe 0x4342f285f3080e 0x17941f085e90bea 0x1b5c2244407821a)))) (q (q (q (w 0xd544588728893f 0x178c18783e707d6 0x120400d810d0bca 0x4342f283e1080e) (w 0x9b200dc01b0666 0x10cc233410d913e 0xd2c22a84f0880f 0x179c2fa82e90a4a)) (q (w 0x17dc18c83110902 0x17bc2f882af08e2 0x11cc2f983df07ba 0xacc2fc45258036) (w 0x10fc27846d78a4a 0xabc1a582e906de 0xffc0c888aa86df 0x17d4394843308be))) (q (q (w 0xc3c15285e706de 0x17bc2f883550e2e 0x11d42f983df07ba 0x17b42f186d70bee) (w 0x179400d85250bf2 0x123c112436f8bd2 0x13c61f085f2887f 0x6c2fc836f08e6)) (q (w 0x11d427842b38566 0xdbc00d82b30bee 0x11c444285f68567 0x17e21b7c5ed0bc6) (w 0xacc00d836f0666 0xace0b284668037 0x11421b7c1cf08cd 0x3d40ca44f18872))))))))) (q (q (q (q (q (q (q (q (w 0x108c2a0452581e2 0x10a442f46d788d6 0x21b622e87698856 0x11ac1c581fd0891) (w 0x227e053832490df 0x174e2e982450a31 0x1cea453c1630329 0xb7430748ab815a)) (q (w 0x22de16e86009163 0x117245ec14d0471 0xe2c42f48bf8482 0x22ae05788aa9183) (w 0xa32461c14f0471 0x2f419748c5867a 0x44006873a918f 0x5f408c48c98c12))) (q (q (w 0x1c4644119803e 0x22d417487809193 0x232e05880d0916b 0x1e2615180250f11) (w 0x21ea3ccc4ed0f31 0x8ca271c29109c6 0x2d439d487b835e 0x182446448cd8172)) (q (w 0x233e106826c9193 0x6dc11a48d184a6 0x2356129826c91a7 0x235e12b82531191) (w 0x1b3e22486cf06e5 0x64c1fd836f1191 0x219c124826f04da 0x8cc05c815286df)))) (q (q (q (w 0x23240e388d9908a 0xf74137826d0326 0x1fec20b48db90ce 0x1b5c27e86110d8e) (w 0x2f430282af064e 0xf843008845013e 0x17fc1ef83550c1a 0x8ec1b7861507ba)) (q (w 0x23240c9827103e2 0x1fee43388db0486 0x13e428183c11079 0x108420a82e10646) (w 0xe1c30282af0a82 0x6f4373802d006e 0x33c03a805d003a 0x15bc3fd822b01a2))) (q (q (w 0x64c13881f10422 0x91c12185911192 0xd5430a88db0476 0x219c1b786010c1a) (w 0x17fc1f083dd07be 0xb630385b10bfa 0x13e41b7c4df0ab1 0x182c1f58601055e)) (q (w 0x147c3638449070a 0xef4400854f0aaa 0x1d2c43644df88da 0x182c1c284490a7e) (w 0x47c26f860d07ca 0x1d5c01682170c1e 0x17f40b482610bf6 0x184423686070b62))))) (q (q (q (q (w 0xb60e686130846 0xf8c30684df0c1d 0x184401685dd07d2 0x2322016c6130846) (w 0x8ca26fc2450486 0x5c227cc23700c2 0x84446447fb896e 0x1f3c400483d841a)) (q (w 0x5ca3e7c2410ab6 0x67c204486d81fa 0x17400e80e291b7 0xea4290816e91bb) (w 0xdd43a1851a91bf 0x12dc0ba451b820e 0x238e02e80e291c3 0x107c20a81cb0371))) (q (q (w 0x239e1e1845891cb 0xa7a474c08b0ef9 0x23ae186829f8546 0x107a476c2f1083d) (w 0x23be17884150396 0xbc447781b9083d 0x23c60a5887491df 0x88a3dec13d0f79)) (q (w 0x1f0411047db8fb6 0xeaa479c1710f83 0x1c8c26845218a42 0x23de04580ce91eb) (w 0x7aa47cc0bb01a1 0x1e340788127037e 0x67c20548fb88f2 0x23fe098880e91fb)))) (q (q (q (w 0x1a7a480c16f03be 0x67c0ec49038f22 0x9dc1ad87ac920b 0x1eb60c8889486b7) (w 0x241e1ef83dd0a4d 0x23ca445c4631115 0x8414f490988da 0x7c23c429f861a)) (q (w 0x1f040ba48fb91f6 0x242e17c832e8f83 0x243605b805f01a9 0x1bda487c42f0829) (w 0x76a488c08f0112 0xbe405f48ff91fe 0xc00580969227 0x245e48880d4922b))) (q (q (w 0x5bc11080fd09b9 0x238a48cc4b7091e 0x246e0f681e9011e 0x1f0a3d1c7a308b1) (w 0x3c43e1c0ef024a 0x7ac0f4808f0f1a 0x247e03080ce923b 0x34a490c08903d6)) (q (w 0x1f436149238046 0xef422c46c382e6 0x249e1a58408924b 0x7241dc82290371) (w 0x24a61e68467058e 0x119c19482290771 0xec423287e48653 0x1ca422886ef0652)))))) (q (q (q (q (q (w 0x9f41468315054a 0x105c20a80651252 0x9242334315885e 0x3e41b381b90653) (w 0x105c20a8065062a 0xb7430d4315885e 0x12ce259816e8763 0x20223f2c1070e7d)) (q (w 0xc6418887290986 0x130e20a827d07ce 0xa4403e873903bd 0x15f43378263020e) (w 0x2214304868f0cba 0xf9c18e83e9018a 0x130c13e81970632 0x31620a82f1082e))) (q (q (w 0x1eaa261c7f70035 0x1a9a062c3e5018a 0x11ba399c6630e66 0x1c26d47398fe6) (w 0x1a3d5c69b001a 0x1cda3f9c18d0316 0x188a3fbc18d0316 0x1dc2494c0110ec6)) (q (w 0x24b6190892b8516 0x1c0708837064d 0x3ec236800d0e6e 0x844106826f125a) (w 0x34003870e906f 0xef4275492d8c46 0xfa41f1845d002a 0x24ac235800d000e)))) (q (q (q (w 0xc8441b87070a9e 0x1d4413188470476 0x232412f8929125a 0x9bc1068211040e) (w 0x20c020850a906f 0x19fc05e80cf01a2 0x3843fa85c49257 0x24ac0068737000e)) (q (w 0x211c494892d106e 0x232407d826304be 0x20de108820d040e 0x1bf4495c25f0e1d) (w 0x33c06880830082 0x114069492f82d2 0x1cea499c0831263 0x97c302492b9256))) (q (q (w 0x2ec49549358c3e 0x1d82497c92f1266 0x81c4978937816e 0x20b6131882c925f) (w 0x20b43ab82610bb9 0xfb408e4939840e 0xabc427411d8312 0xfa41f1860d0c1e)) (q (w 0x1d5c2c886150df2 0x96412b846d08d6 0x574499811d02d2 0x91449c82070422) (w 0xb7431446f984de 0x97c30d875787c6 0x24cc08e80490df2 0x57449c892f126a))))) (q (q (q (q (w 0x9bc1088207048a 0x24cc00680148df3 0x10408e484f8d26 0xabc3b5492f8296) (w 0x38407187870472 0x213c49980fb125e 0x24a449683e907de 0x20dc131825f108e)) (q (w 0x83410386f91192 0x98c42346f98422 0x24b241bc4df048a 0x62c2ee484f8022) (w 0x81c12f8261107a 0x3340bc84f89253 0x8c2497c081016a 0x3440bc804101c6))) (q (q (w 0x24d649780fb1266 0x8ca49cc2dd0f0d 0x24cc05c80e101c6 0x62c07d892f126a) (w 0x16dc1338211041a 0x1202497c6f91252 0x13e411981bd0636 0x22da49ac84702b6)) (q (w 0x8dc46680830fa6 0x20f40ad88670c1e 0x16dc497893504c6 0x81c37c82671252) (w 0x8da2dbc211041a 0x10dc23346f98172 0xabc2728800907b 0x105a272c46d08d6)))) (q (q (q (w 0x11407649298dda 0x1840f7492f8082 0x1f4c024878c926b 0x18445c493b81a6) (w 0x734119493d83de 0x25060318418927f 0x250e12883cf1079 0x1ae2128c25110fd)) (q (w 0x251e333894585ba 0x180249fc1c7127d 0x49c0c4494987de 0xb7427541278256) (w 0x2146428829e9297 0x105a4a6c2f10181 0xec4314494f8a96 0xb5604982d492a3))) (q (q (w 0x188c4a9c33d1015 0x304187848104c2 0x33c022885105e2 0x1dbc23c87d301a6) (w 0x24c16a80050006 0x255400f80d292ab 0x232216ac2d50126 0x188a496c92d04be)) (q (w 0x255600888c904be 0x22da4abc3eb116d 0x4740c7860f07de 0x2444958039024e) (w 0x177406980d10116 0x24ae12f82d504c2 0x33c03183ed11d5 0x11437e80490116))))))) (q (q (q (q (q (q (w 0xb5413085dd1256 0xbcc47546fd84be 0x18a41f783b09257 0x17ec41683e312b3) (w 0x47237ec6fd05aa 0x8b4137495b824e 0x23de05a88f692bb 0xaf619784890579)) (q (w 0x22c24afc0930e81 0x22c61f7860107c6 0x25861078213000d 0x614068817b12b9) (w 0x238c11949638dfa 0x259449f80fa92cb 0x2e408e82670316 0x34409380910126))) (q (q (w 0x49e37e896301a6 0x1243c383e31295 0x49c020804512c7 0x252a093c6fd11ee) (w 0x98c28c4965831e 0x84c10782091192 0x259e0de82348a33 0x25a6471804b01a9)) (q (w 0x104c062838107e1 0x113422782fb0466 0x34c08c8021061a 0x223c47b80910fa6) (w 0x233413185ae818b 0x56c11b80b9018a 0x82443388f704de 0x1bf40938519048a)))) (q (q (q (w 0x4663d08966818b 0x259e2f482630c09 0x16be2d782630e75 0x24a408b83b50a4d) (w 0x25ae0d984910466 0x119a3fec7fd0cc9 0x85c0ca81cf07f6 0xc3417d84910f26)) (q (w 0x33c010801f017a 0x4ac47b809101a6 0x25be4af85ae92db 0x2e40688035046d) (w 0x54c1ee819492e3 0x25ba4b9c12b02b6 0x924137897112da 0x23dc06281270b6e))) (q (q (w 0x25ac17d496d8dfa 0x16dc49f80e9061a 0x844b688f7018a 0x24406780bd01a6) (w 0x25cc137496b8dfa 0x25ae001812712d6 0x15024b9c30f0901 0x98c3098615005a)) (q (w 0x259c37682fb12e6 0x7c4235830d03de 0x1b5c2fa49758476 0x25d24bbc5f90bee) (w 0x7c05e896b0456 0x24406980cf0042 0x1bf447b80c5024e 0x1084016402192da))))) (q (q (q (q (w 0x11ac30986150a82 0x25ca016c23b03e2 0xe1c4b3802d04c6 0x25c43d08239037a) (w 0xdc4b680c50b6e 0x33c04980d1006a 0x49c010896f0172 0x2152010c6fd11ee)) (q (w 0x98c30840c588da 0xb84174841d0bea 0x183c13185f2870f 0x180c13185e68dfb) (w 0x3141da838690ab 0x245403a885502a6 0x8cc05e8967013e 0x3d40e381cf0f42))) (q (q (w 0x3121c3c0210b6e 0x2374118496b813e 0x237411a423181a2 0x226410b48dd81a2) (w 0x22662db826f0256 0x9bc095815b108d 0x16c44c81bd0466 0xe1c010891511ba)) (q (w 0x119a4b6c5e30b6e 0x16e4300496f885e 0x255a4b9c26305ba 0x25cc37e495784c6) (w 0x98c46680250196 0x219c0ad888f0462 0x17fc137812b1192 0x24541c3896d04c6)))) (q (q (q (w 0x182a118c0210b6e 0xa4430543878696 0x11b4225832692db 0x16f43c083008897) (w 0xa4422582b10552 0x5c30385b108da 0xf7c4ab860e8897 0x2154225860b0bba)) (q (w 0x1814466809f0042 0x8c43e98601017a 0x2584016444b919a 0x18142258249048a) (w 0x112e30488cd017a 0x91428c82490059 0xb622580cf0462 0xedc36b841d0c21))) (q (q (w 0xcbc11c88450a9a 0x17c309802d12ce 0x25c47186150a32 0x7411d8249048a) (w 0x33c06889150462 0x16dc01081f10896 0xf2c0a9402d8bfe 0x73c49f819508ce)) (q (w 0x9bc095889901ea 0x120414383410ee2 0x98c23480b90162 0xba44b543b7805a) (w 0x15b403e83b70bea 0x98c01088550b6e 0xede016846912ce 0x108442283b50839)))))) (q (q (q (q (q (w 0x17c4bb8541115e 0x25c47185f70bf2 0x7411d85d30492 0x33c06889150462) (w 0x178c01081f108d6 0xedc2db802d04c6 0x8c64b888dc805b 0x12a1dbc243106d)) (q (w 0x238c422841d87ce 0x34406785af0026 0x33c00e80d08897 0x146645b86fc88d3) (w 0xedc0c980d10086 0x11a4225802d04e2 0x1e0613188148ba7 0x1bf406880430ba6))) (q (q (w 0x112c01682710326 0xb413683b708d2 0x1f4c3c085188897 0xb7437e44698dfa) (w 0xedc01682710326 0x180413185e48a33 0x120417485f48ba7 0x112c05e896712d6)) (q (w 0xa1e14383408dfb 0x112c05e80b10dfa 0x107c1f583548dfb 0x174c115800907ce) (w 0xba430882e10a32 0x215437e8263018a 0x27c23480750122 0x2d42d780bd12ce)))) (q (q (q (w 0x9c40c9844b0172 0x31612483b7005a 0xd5604180730139 0xb601680c504d9) (w 0x316137822d0311 0x16f21dbc24304d9 0x24fa225c2b10552 0xb742ba446982f6)) (q (w 0x90c234826c8a33 0x15f401180c50fe6 0x114068893301a6 0xb241eb4469805a) (w 0x174e233814d0b5f 0x3ea37ec0b901a1 0x13943c34781831a 0x12941f483ef002a))) (q (q (w 0x5a411d82490486 0x27c136818f09d6 0x1bf413880d10ed6 0x20406644e5805a) (w 0x3362db84e5016a 0x10402489650f0d 0xb42db881584e2 0x160a066c0cd0ec6)) (q (w 0x61411c483785ba 0x238c0674845816a 0x15ac05a88451133 0x3342b9802d0082) (w 0x2d406848af88d2 0x33437e856a919b 0x22bc46688af08d2 0x324165803e819b))))) (q (q (q (q (w 0x25c0938814807f 0x2640168045019e 0xc12093c0d1019a 0x24fc13642cb8e6a) (w 0x1fcc37ec24308d3 0x31240ac0450312 0x108442440c582f6 0x22be16e86ae9093)) (q (w 0x237634282dd0cb1 0x1ca40de87710465 0x205407c83690516 0x34c0488023018a) (w 0xb400480450a96 0x25a062c127017a 0x60406984e50042 0x3140668099005a))) (q (q (w 0x1dc605c8962819b 0x1dc4272895d12b5 0xb409380c5019a 0x33616e865c818b) (w 0xaf2093c8cd0189 0x312272c00b0fc2 0xb60168127108a 0xb4093c05d019d)) (q (w 0x9c2016c0c5016a 0x250446940c58426 0x16be2d784668ee3 0xcac17b47e1839e) (w 0x11441528128902b 0x21161c283f88253 0x9aa466c40f06ad 0xf7c1cd49418492)))) (q (q (q (w 0x84c4a0439b87fe 0x256e157832692af 0x113c09782a50739 0x257609e83a8873b) (w 0x7a24b1c2091129 0x29c45449658412 0x7940c448a984c2 0x9b20a2c14504e2)) (q (w 0xa2410089678b1a 0x62c3af828692d7 0x22e400880ad016e 0x62c0a2475f8512) (w 0x516020800d01a6 0x9c24b9c0df1235 0x24f24bac18d040a 0xabc35a493d8112))) (q (q (w 0x25e63a086f692ef 0x25ee087818d0311 0xdc2299c53308b1 0x96413545138a26) (w 0x1740df497d8316 0x10324bfc1ed03d2 0x14e617488b30a72 0x524c0c21504d9)) (q (w 0x1a4c4b0800d0022 0x238a4c1c213041e 0x261611a82370296 0x23224c3c24704d9) (w 0x20224c4c1930322 0x9fc1ac498b861e 0x152e13f854a86b3 0xf62184c3091075)))))))) (q (q (q (q (q (q (q (w 0x24c48843d986ce 0x229613d88a49077 0x1f2a39bc0110e6d 0x11cc40047cb88e2) (w 0x22ce1a188b29003 0x245a488c9551259 0x3741ad46eb8dd6 0x245e07a894286b7)) (q (w 0x20aa422c4751089 0x14255482b8f16 0x150e1a285428957 0x15023e7c4730f9d) (w 0x1e44094454188d6 0x214600e88508253 0x13921aac0f106a9 0x11d436c44e5816e))) (q (q (w 0x172e07c85ca8db3 0x217a266c4710999 0xd74460485f86be 0x1da61af87689183) (w 0x24622abc35d0aad 0x3ec39b491984c2 0x1dc60db87708e6f 0xd52478c00b11e1)) (q (w 0xd1428a4355800a 0x22d61a188b48a2b 0xf5a1a3c34709c5 0xcb415f44e382be) (w 0x188c427403b8076 0x213e21d8416857f 0xfa2e7c01d0b9d 0x2c129806d015a)))) (q (q (q (w 0x1b61a58370807f 0x1772425c0031095 0x97e12f82611162 0x59c1ff82a50735) (w 0x81410483e3108e 0x984138826f103e 0x95413545dd84be 0x80413548b18402)) (q (w 0x250e1488372925b 0x17da1a3c2af068d 0x25560f882090892 0x26361028201108d) (w 0x263e138826f04ae 0x26460df80050f19 0x264e33482910d59 0x22e24cac01d03d9))) (q (q (w 0x4540944997815a 0x266610482708253 0x4a40f6499b84be 0x267e04480e0933b) (w 0x199a4d0c2dd0cbd 0x152400649a385ba 0x11e404784eb0082 0x9bc40f893d040a)) (q (w 0x97c10c869704e2 0x11427545498bba 0x105a4d2c0d3106a 0x26940f189a78a9a) (w 0x1524138826f127a 0x152c4cd85dd04be 0x34401c81888a93 0x1e6418249a98082))))) (q (q (q (q (w 0x11b42358291070a 0x20ec3c3850909b2 0x1e6612f8075011e 0x9f412c86ed0829) (w 0x11428580e30e6e 0x1e640f7847901a6 0x24f40f882051352 0x864138826f103e)) (q (w 0xfbc1f6899b04be 0x7fa2a4c5490a96 0x1b020ffc4a10996 0xc7a265c6ad070a) (w 0xcc06f87998506 0x1b3a4d4c0cf01a6 0x1dc14646cf88d6 0x1a5c3afc0130ebe))) (q (q (w 0x26b632e875e9357 0x26b4148866f0ebd 0x26a44d583850d9e 0x8040f8811301fa) (w 0x43c49d89470042 0x152413881e5022a 0x1b3e2ee899b04be 0x26a4367868f0ebd)) (q (w 0x8040f280210b6e 0x44c087899b04e2 0x45612f8549022a 0x13a42f2829100a9) (w 0xf142f8875907ce 0x150422e88010852 0x1bec14383210f96 0x8411d85e700ee)))) (q (q (q (w 0x9c4137898f0b6e 0x17842f5825f08da 0x1d2c29e84ed08a6 0x17cc1c284490a7e) (w 0x266c08a85f70bba 0xe9a02ac46b04c2 0x128c270834f0556 0x1b1c437847b090a)) (q (w 0x17942a785550a3e 0x17c41f583bd1002 0x1b5c215842907ca 0x8ec2b681550a82) (w 0x9c413785b7131a 0x17cc12f80550bde 0x17842f585ad0bba 0x9844cd81150bee))) (q (q (w 0x9bc12c898c80ab 0x97c02a85f904e2 0x9c202ac261022a 0x9b202ac05503e2) (w 0x98441f4115931a 0xaae1bd841683cb 0x121a1e2c12512fd 0x25520f2c26103ca)) (q (w 0x121e130825f08d6 0x43413681c91239 0x64c42388d503ca 0x97c02a8191131a) (w 0x149a086c2610432 0x17cc2318729103a 0x25fc13681ed0bb2 0x7940868525024a)))))) (q (q (q (q (q (w 0x864130825f00aa 0x4944bf8481050e 0x97c02a810d0a4a 0x211a274c2610432) (w 0x43429284e90e4e 0x1d9a274c26100aa 0x246c05780d105ba 0x9b40b08847024a)) (q (w 0x14942f985e309d2 0x98412f8055021a 0xb5c0da87fe89d3 0xc9c17082a7083e) (w 0x10dc2c780a7113e 0xef42fc8467067e 0xa8c1f385f10a4e 0x14bc1fc82dd0bca))) (q (q (w 0x14f42a286fb0e0e 0x5941c2848700ee 0x8244c680210bee 0x149427485b704ce) (w 0x15412f846d08d6 0x4342f981e50bde 0x972236c2610bd2 0xccc2928161066a)) (q (w 0x226c2f8448784da 0xccc2fc852d05ba 0x121c0f882090bee 0x97c08685f308da) (w 0x7942f7821900aa 0x44c06f410d84c2 0x24f43c341e59236 0x5f6022804902fa)))) (q (q (q (w 0x34c1d0808f0f0d 0x97c16e817d07de 0x11420bec10d00aa 0xe6418f826183a6) (w 0x634100896b04da 0x11b4066814488db 0xb5404283ef07da 0xfcc12f821901a6)) (q (w 0x4340be818d0082 0xe1435e408580aa 0xe1435941458d52 0x4426c417d8d4a) (w 0x6340c587f3001a 0x11b6347820105ab 0x1c00680110a11 0x80410484878d3e))) (q (q (w 0x352274c12b0316 0x2240c0817f126a 0x152604488768a83 0x2437b883b0edd) (w 0x116c3b4845c8b1f 0x19dc211867a8b5b 0x176605d87288b6f 0x9b22eec2af0759)) (q (w 0x13ac00685e38402 0x5ec4bd8541011e 0x97c34b858d0302 0xf8c04280550316) (w 0xf8c2a089a5021a 0x214086805504be 0x2160c8896280ab 0x3d43c7881b0469))))) (q (q (q (q (w 0x64c3f8410d8486 0x15060d9892884bf 0x179642781110a4d 0x11622f5c4371121) (w 0x11ac1de834b0a26 0x225c09282648a27 0x1a6c21186a28bdf 0x108c3d545f18d3e)) (q (w 0x3400885090e1a 0x8ca2f8c5f1000e 0x19920f0c18903c2 0x19a22fbc6b705ba) (w 0x4407245f985ba 0x1b3e1b18007001a 0x37a393c1a70e6d 0x3ec006875f8022))) (q (q (w 0x1fc60c588948ecf 0x1ffe35d84230d6d 0x90c3c7817704d5 0x84c0c6826a82ef) (w 0x11161c284448f1f 0x105240ec063083d 0xae405f486f85e2 0x21de44083b8817f)) (q (w 0x6cc132802303d5 0x1f8607a87e08047 0xc343b782a30519 0x52436e89168547) (w 0x10dc2d7476f848a 0x224600f89949103 0x144e21183850a25 0x226e44081651079)))) (q (q (q (w 0x7ac0f681110e4d 0x11c42a987ca922f 0xc94424845a926b 0x1b7c36685010a9e) (w 0x24ee1ca84f09093 0x13c24aac54f0b59 0x217a4b1c2130722 0x11cc22d845d084e)) (q (w 0x25ee108827092d7 0x76a4c7c21308a1 0x14cc2044995833e 0x263c10786ce8a67) (w 0x93411a498f88a2 0xe401e8804849b 0x20161f08582807b 0x1e6e05d879b065d))) (q (q (w 0x15f400680110ad5 0x522b5c57d000e 0x1a4c008800d000e 0x4400380e09337) (w 0x814367884e9353 0x1c3c349ab8412 0x26b632e8011001a 0x1544d7c4b70dc9)) (q (w 0x26ce39086e49363 0x26d600d80550bbd 0x15409e85210dc9 0x10243f1816e8a43) (w 0x41c09e87c08fc7 0xf7442384d91336 0x67c02a83e307be 0x1eac12482bf0476))))))) (q (q (q (q (q (q (w 0x1c36787370ef6 0x10f44818011001a 0x1f06136825504b2 0x37c3e081e91191) (w 0x3439b8011000e 0x96407d843d1206 0xffa3e0c26d04aa 0x9b41ca845108c2)) (q (w 0x1142230c7c10326 0xd1c30e47c1885e 0x189c31586250c3e 0x15413185fa936f) (w 0xd941c987169373 0x96413380fb07fe 0xe4e2308213041e 0x11841c9844d08cd))) (q (q (w 0xf4407d880c8727 0x83c1c9836707a6 0x18321c9c4610426 0x24121e8c5fb027a) (w 0x1c26c446180aa 0x1a3c482c00d0022 0x26f612a826c9377 0x11ba3d5c0110f55)) (q (w 0x41c25949bf935e 0x184c08386aa9383 0xbc424482a29387 0x1542398560938b) (w 0x141e02a8506938f 0x21aa3d2c1070f49 0x52436e49c9835e 0x23f617488fc9397)))) (q (q (q (w 0x18344e6c1070d49 0x25724e7c1730dca 0x9f441549d1877a 0x51c36e49d384fe) (w 0xb430d4147848a 0xa5c2dc49d580aa 0x134c1934297808e 0x8c611880ce89a7)) (q (w 0x11061fc844108b1 0xdc22dcc0b10461 0x236a4ebc385020e 0xdc246dc6770b6e) (w 0x1fa41d445178a2e 0x276e02a86cc93b3 0x271a4eec38f08a1 0x11ba4ecc3bd13b2))) (q (q (w 0x1084492443f887e 0x278617b841e93bf 0x11402089370ded 0x11741d1832693c7) (w 0x279612b87548747 0x253c33a89df0ce5 0x277e31b83e307d2 0x27924f3c3e30ce9)) (q (w 0x27a6137881f018a 0x3424f2c25313c9 0x278e04f811b13c6 0x9b40c786370b95) (w 0x6340c58755041a 0x27b616e865693d7 0x11cc034855313bd 0x187402a818f0cea))))) (q (q (q (q (w 0x27be29789c693bf 0x25c146829713d9 0x3440698725015e 0x83c01f8077125e) (w 0x8ec120826d0b32 0x187431b866f13be 0x19d40c6818b0eaa 0x141a4efc9eb031e)) (q (w 0x9044f189eb80d2 0x11cc30e88d10b32 0xa3414b84ac93c7 0x1d404b89150a62) (w 0x24bc03b80d30e4a 0x235401f81f1041e 0x1d5430186370cde 0x7dc212896a807f))) (q (q (w 0x33c03a853108b6 0x141c366809f0a9e 0x11cc02a85bf0c6a 0x1a42cc8241033e) (w 0x1544f18577007e 0x11cc0c6818b0eaa 0x19dc0cf818f0cea 0xfe30e860313be)) (q (w 0x19cc21084730aa1 0xf8c1f4894f0cea 0x18dc137823b00d2 0x109601f861d00aa) (w 0x11cc28388630a61 0x7c403483e30cea 0x67c13782710476 0x180c02a84250cee)))) (q (q (q (w 0x19aa01fc03f0c3a 0x71c3aa4425866a 0x9bc136818d0316 0x6e402e891e8aa3) (w 0xfc2a887258392 0x154627d885c807f 0x141a3f5c0550fd5 0xfa41eb485d833e)) (q (w 0x9b403b81cf08ce 0x62c3aa8255119e 0xfc33d818f031a 0x1ca40cf867692d7) (w 0x8ec301854b0a0e 0xf8c33a847500d2 0xccc08d867908c6 0xfc33d833f0c3a))) (q (q (w 0x1d524b5c96b04de 0x18dc15649df84b2 0xfc33d896b0cde 0x25ae02a8172807f) (w 0x120a1c6c38d06e1 0x414028850f0276 0x26543f5834d0442 0x19dc46d819f08c2)) (q (w 0x14602a85bf0c6a 0x25724f1c3e50ce1 0x7624f8c3c3069e 0x5c23f3c0550fce) (w 0x3fc0ec49f380aa 0x4f44f941f983f2 0x41c02a873e93eb 0x27de0c887548e7f)))))) (q (q (q (w 0x4ec08280ff0fbd 0x27ee0b989f98266 0x19c403a810703bd 0x278a4fec3e5019e) (w 0x83c13649ff820e 0x2794501c7551403 0x27964f481930322 0x20044f4c3df0ce9)) (q (w 0x4f439c4a058ce2 0x87c36d473980aa 0x1541f289fd0ce2 0x27f626484b7013e) (w 0x120c3ef850f13e1 0x5d4083810501fe 0x27f4339813d0e72 0x158c23787ef096e))) (q (q (w 0x1542df866d0c6a 0x1a405480ab0802 0x120e33c84710cd6 0x1d640ba81050f6d) (w 0x19cc1e08429027a 0x12dc4fe845d08b6 0x18d42b1846f0e96 0x11c402a85bf0cda)) (w 0x166405180a100d2 0x120e33c8483066a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(13,95663820357678),(16,14429921343),(17,1094477526137757831),(22,12550848575),(29,128656552321179),(30,1094495120404078731),(31,963872587053916246),(40,2268328391496150371580856751687586150633504296027386470447),(42,516155),(44,1499289),(51,46525008281619256032265559588387078154),(52,95),(54,13208386729564038815782),(59,136353804820632),(66,1121528810917257389),(82,2028466291749516060031442428846086),(95,1058466323049701515),(98,16711549097),(99,8486484121853924925523),(102,15369617521),(111,873790146729820294),(112,873792345753075846),(113,873796743799586950),(114,124804368777350),(115,14905419600110310195234),(116,1116996073896181912),(117,873793445264703622),(118,873797843311214726),(125,107214464712872),(134,8633918500243850543278),(138,846777346937946158),(140,73146948904731627220058258),(141,8043744272225300602907),(142,55012618834602977764950150),(147,12013748371),(148,75264635363083714307678375),(162,9150675058121249792105),(163,1094477526070567051),(168,837765199746654346),(169,1053937981860438154),(187,6899911046516270555303),(190,9150639029324163661929),(209,11289920813158069854226),(210,11289920815357093109778),(220,837769598330101906),(221,1089973376620331187),(222,1089971177462849682),(223,1089973376486105234),(232,8929260079443331440723),(240,465521978879489530049099808910),(242,7158165463547801387146),(252,93696215411453015573782569),(255,247605237042488134778759692312),(257,1139547610493149365),(280,106665245892762),(294,1139513522210095258),(296,76473487157030168680571050),(303,132503769112745),(304,1121523863249158325),(306,1094477526137757862),(316,117661570228358),(320,1824012830304206914),(323,138553096478876),(331,981898531710255239),(332,1040449725315375251),(334,963883583378350214),(335,8486470663288824971407),(336,18740379571080682969284630),(337,1026938926634991766),(341,1099011915244781735),(342,139104932888770),(345,1139544858761240749),(349,981897982156300426),(350,8634062630277010899082),(351,837768498281513018),(357,1896067126008528918),(361,118211594076231),(362,8486529193589360418918),(364,136901815623856),(375,12470512453668838203410),(379,119861130453138),(380,133055269986450),(381,133055538421906),(383,10403078286),(388,14631461015),(394,9335174031210683580598),(395,1026938926232256665),(404,139104597409979),(419,4243233078744281964623),(422,194620672491619),(423,194621209362531),(424,194621209395299),(426,828755250638954631),(427,16242229475),(428,16242262243),(429,29922832695026112912244742),(439,896342341883292443312474710090),(451,8486321992267675230262),(454,891425031574052344718489354278),(457,16980582641),(460,1080992019110232232),(461,9150670557825929183400),(462,16108036281),(464,1204366),(465,63145347830456800377844448818769518618),(472,113262180835386),(475,12550865077),(482,73146875104243433854083241),(484,277331515939669829996165742636),(488,8633913996085943459883),(490,1135039063399416012),(491,1080994218401956012),(492,138554371817644),(493,1135039063399170220),(515,1139544312226742453),(526,1058441579541381254),(530,117658281001046),(534,13724918087124272185396),(539,136355885498548),(540,138554908754100),(541,138555110105268),(543,38689094494810157191872538),(544,7708226811946787259666526789664825),(546,113643749955257346237980728),(549,247615514129579598823825883142),(560,11437499272096421175334),(564,103366643851434),(566,8486335540454650929254),(567,237503102304318),(571,13892763787),(572,8929061901822569136274),(573,14315123789751604543522),(574,2312442300355490579888528234397714),(575,14942159955973048975366),(576,133604085973038),(577,41210997024742198335046981964257419291),(578,15089887040847405711394),(579,1116991675178483832),(580,120410617782426),(581,131956025802831),(582,1094498968359362743),(583,3547451),(584,1094477526070509718),(586,3318037),(589,8966176068551893532811),(590,3547417),(591,4722911475605470429240),(592,14499591230488700059682),(593,3187043),(594,1135006074023149614),(595,3285347),(596,11745312907),(597,1089998115900416135),(598,119861130412127),(601,4722789855322632962086),(603,3547439),(604,3186995),(607,4722911482202540195896),(608,287236849347511855567058911254),(609,767575416430541658444316205106),(612,3547447),(613,9298276032309361516649),(614,4612231017210527072312),(615,4722789871267900538906),(617,232760233178445103569979129882),(618,136905573728361),(619,3318099),(620,1035908187906162790),(621,1089951383434608754),(622,101167352037427),(623,851283146125410358),(624,1837523629186318402),(625,1080994218401956011),(626,128657558978707),(627,3514703),(628,833266548257185912),(629,1080944184179867760),(630,3383639),(632,9298280542513306992820),(634,3514711),(636,103366643761299),(637,3416411),(640,3514715),(642,702641815480746012),(643,4722789854223926706202),(644,1116972981198831736),(645,125903880405126),(648,3383655),(649,2535600816706752625042968336105510),(650,4722848418063056494654),(651,38689463614360109174997030),(652,113259899133976),(653,3800470670434718113839),(655,3383659),(656,486447588594638895),(657,120409141239986),(658,131953543487662),(659,15705358563),(662,4612231016111888195640),(663,3481969),(664,38689094494807957900247062),(665,316950433269082905973854011442),(666,3947882487940049657882),(667,3449203),(668,34760233299147434435690518),(672,76171477315281164759933111),(673,38689869442725882024812606),(675,102815948423322),(676,101167351947411),(677,1859759),(678,16645005501),(680,1878117049399205914),(681,209465555796030),(683,2454431560583041301546289728946210),(684,13356005721448725102666),(685,94905289007684416478355482),(686,4722929496601989464126),(687,230906032537662),(688,233105055793214),(689,228707009282110),(690,1139513522478481561),(693,810742502202212376),(710,1026924631171670191),(711,878302542450212950),(726,7707632599821088302416374888988706),(727,9335151511563211866284),(729,6899902018972895789110),(731,9298249001915302977622),(732,106665245892765),(734,247615514129579597171806781446),(736,125358017364121),(738,981864992377716826),(739,134702725243050),(741,1094506663867031733),(743,118211594018951),(745,626471413208682846405227020459),(747,94905288935628472513347613),(748,9003105606938888724619),(749,1135006073687965820),(750,13355924648408021327914),(753,12617965749),(754,5111781311830583937523975525310631),(757,76473708765689468830515373),(759,73450729886136926427553966),(760,76171477310752275358351477),(763,133057014775922),(764,138552290541681),(798,837771247530205330),(865,26296424225115143391199257),(866,2941231),(867,3449209),(868,247613398103490327562007412770),(869,1693419988130340967),(870,227057741840446),(871,124806650757288),(872,3383611),(873,3481959),(874,8486326530506415587462),(875,4612231017208446681144),(876,4464634545523806421054),(877,11142297325370740170794),(878,1094478076094898346),(879,235304079048766),(880,1360143716475920431),(881,1360119526213369894),(882,1360145915499208751),(883,8965991420966902775942),(884,282280554095039643588122443794),(885,824243403734728790),(886,138555110105273),(887,837771247731761298),(888,16617114724944771795730637837180223498),(889,14429659278),(890,13892968602),(891,963850593868234838),(892,103366643761291),(893,112163609231406),(894,12550840490),(895,9298010295746184970396),(896,3481935),(897,16174743721),(898,3449143),(899,3383643),(900,3416379),(901,3121499),(902,1134987379708313724),(903,837749804301860922),(904,12617965737),(905,1135009373028253852),(906,102816485294234),(907,139103523373250),(908,139103523324057),(909,1099011914909311159),(910,139102583464022),(911,8043438020307035308110),(912,3481903),(913,233650382037030),(914,103916332564659),(915,8412557571359201657000),(916,1099011914909565142),(917,2810167),(918,1507501),(919,12654745688531666354198),(920,3383607),(921,827016490278240978391689519178),(922,3449175),(923,1026919683100868776),(924,38689574254271261716135983),(925,819735405792378934),(926,38690238400127001942253597),(927,4722830405312270753839),(928,7932924192900087103622),(929,238048428548134),(930,188570405298214),(931,12617900205),(932,16979976365),(933,3416445),(934,13892796555),(935,13893066891),(936,842274846687830140),(937,824256598411174023),(938,963869287847886934),(939,102266326081594),(940,1747451636638908482),(941,102266796662930),(942,16980418748),(943,564559297457987292910505246854),(944,10336018579),(945,12550611091),(946,139100771729562),(947,8412526040113757872262),(948,309521584144435491191057088546),(949,102814740168794),(950,102816082477195),(951,9335169523209788121261),(952,1099011912359174291),(953,113811198787734),(954,38689094494809606832078874),(955,18136064257745605194104854),(956,2170465435547780508135207559380998),(957,1139547611231699122),(958,14698070163),(959,2842967),(960,878300895263449260),(961,16174776493),(962,16980517037),(963,927821796849270862),(964,126458200121495),(965,16309330130),(966,1035923583082487942),(967,136901815558313),(968,16711983288),(969,1116994424628682904),(970,8486484158686758821927),(971,1914089222441615402),(972,136353804738712),(973,14698561675),(974,316949223531367832180928749590),(975,1135037413930401964),(976,102816753819802),(977,13909421561056567590972),(978,31132127503573660291424298),(979,316949223531480426020239458329),(980,8633918497494601515146),(981,8929251051358054056050),(982,132503702012077),(983,1558327940751253586),(984,3416435),(985,1418667970636628006),(986,6899911031670984327314),(987,14351864145614343323654),(988,1715941834356523112),(989,13651153631026661179442),(990,15680214381902067785766),(991,15532964688485360787494),(992,1139547611231748280),(993,76169189653278356785127580),(994,623994624443480996675914637468),(995,9150422825756194070571),(996,73146911988722182323912850),(997,1711436585998639164),(998,13208332681418425950255),(999,37783101309035418944249882),(1000,5534599734548322992190),(1001,13892763783),(1002,14020592919508079771708),(1003,38690090848697360352526392),(1004,15637807273),(1005,153522700935649406041897353242),(1006,1400971),(1007,16616688732438838669006218255830958086),(1008,9335133493863080468661),(1009,287236849347363233480283865126),(1010,4722830405312472080431),(1011,18136064262251954405982246),(1012,3481963),(1013,11585073225236054728730),(1014,13355929156954310008879),(1015,3416427),(1016,102816686661805),(1017,1026919682966675591),(1018,120409074057386),(1019,68915929865480813361356946),(1020,14698438810),(1021,238048428548138),(1022,9298248997517256466510),(1023,9298249016208954138736),(1024,1711436585461702716),(1025,1711469022061502580),(1026,113809654939672),(1027,3449191),(1028,125359024046274),(1029,125358755643586),(1030,136904500150466),(1031,102815746965555),(1032,1035935120370294823),(1033,8486331036855090659496),(1034,117661905412242),(1035,1035928531287302278),(1036,190773858123838),(1037,1053937981860438171),(1038,1094498966211616915),(1039,1482928),(1040,16107610286),(1041,1855553423610314812),(1042,13208413754460270772294),(1043,100617260703910),(1044,11812577437),(1045,1135043461848514770),(1046,102266258841655),(1047,873791246241448070),(1048,12550815901),(1049,1612380482799722594),(1050,1228939),(1051,131951596527640),(1052,1035943925054292115),(1053,100615448510550),(1054,9335169527061367193780),(1055,127005270876206),(1056,13097485548602093813766),(1057,1053937981860438159),(1058,1657391190910009447),(1059,810743601982406702),(1060,4929066279031579845472004042358810),(1061,981886983818403975),(1062,133603012305043),(1063,9298276039463032750258),(1064,7933045820878834753671),(1065,1441853),(1066,963870387493060671),(1067,14020102025498824941675),(1068,1540153),(1069,517286693199637728055689100903967705489437),(1070,38689869402176441069002778),(1071,309519165997517728723721584674),(1072,131953744789672),(1073,221207),(1074,1558361479949566043),(1075,16174768301),(1076,16711549081),(1077,1139544311555596466),(1078,166037463482415),(1079,1099011914909573335),(1080,139100771664026),(1081,1089975025887764626),(1082,8929066404872709161106),(1083,1090000867967975594),(1084,12618036868861838090262),(1085,1094478076094881962),(1086,70729097265498520244568235),(1087,8929070911221921120426),(1088,626472622208523650349258932396),(1089,38689906390261073732845630),(1090,136904500273346),(1091,1080992019110232241),(1092,842273746773524627),(1093,16443654333),(1094,203967997657150),(1095,120409141239978),(1096,101167351849095),(1097,1062978718233084003),(1098,102816686669997),(1099,73450729886136926427529384),(1100,873796744336457862),(1101,626472622208523650349258932401),(1102,1139544861915447469),(1103,12765570287405265018909),(1104,139100771729578),(1105,16711647415),(1106,15302484168),(1107,1080961229026295949),(1108,38689094625422242967052317),(1109,819741454247182390),(1110,851282596369686674),(1111,131957099675727),(1112,139100503318704),(1113,1540294300586926102),(1114,517963990765715482),(1115,113261912399926),(1116,12282183827),(1117,93694961032856553415557145),(1118,1058448728716075162),(1119,14020102025498287628317),(1120,2535600816102142132265419658395682),(1121,1058448728715903115),(1122,125357748928669),(1123,120410617757883),(1124,819754099772031030),(1125,12550643854),(1126,134705611301043),(1127,12617949337),(1128,12147990681),(1129,1094478076094660755),(1130,12349513885),(1131,851280396406726710),(1132,8633923006042299809964),(1133,7505115548278825726657081645686839),(1134,131956026753114),(1135,32644945174213613058342950),(1136,1950092726666346534),(1137,873796744135131270),(1138,8966135548799832473746),(1139,114852675792886373519163437),(1140,14698602643),(1141,8486470663288824971398),(1142,1094498968963571890),(1143,73450582456316567458594962),(1144,8929066404873044705419),(1145,2287666513556575477802),(1146,173177242509350),(1147,14429937811),(1148,14698004619),(1149,599232499111764944048062873743),(1150,111829918476942290041921591),(1151,767579347320879183020830318614),(1152,6288294749438710144521720050270230),(1153,15369437304),(1154,8486529193589024817254),(1155,1974499),(1156,3505151622421405884458),(1157,8929210537655118545042),(1158,120410684416142),(1159,1139547611231699154),(1160,6863008549519725232191),(1161,73148092724470733335576715),(1162,963870386017198219),(1163,69823878640316744065187990),(1164,130873009199294454394380330),(1165,873799495061913738),(1166,623991299897477058095354331292),(1167,12013715603),(1168,12349530259),(1169,11208343687),(1170,114852675792886373922201660),(1171,13651113095330943262770),(1172,9298276039463032791218),(1173,73450730012249808406995078),(1174,103366375415984),(1175,873797845257437327),(1176,11745280135),(1177,11745304711),(1178,4612231017210527072316),(1179,14698094739),(1180,927821796849270897),(1181,76171514204273958687506601),(1182,12282282131),(1183,102816753819818),(1184,139100771778736),(1185,13208337187767973437478),(1186,136355548954703),(1187,136355549659256),(1188,100067302817846),(1189,1080944184179867727),(1190,601703846640862854327546560650),(1191,1099011912761753775),(1192,131955221282874),(1193,125358755561629),(1194,8356669707137941755982686930141218),(1195,1139547607473193129),(1196,131953879015482),(1197,12765628835850292420634),(1198,13355929156955920621615),(1199,968374534997622918),(1200,1121521663957368967),(1201,9298280542513239851177),(1202,136901480038566),(1203,1026921882392600751),(1204,62266837853094002950226054),(1205,166030215602214),(1206,8486321976872633163830),(1207,1139547611231781052),(1208,12617998475),(1209,7158165463545855164550),(1210,12282355881),(1211,9298212923638247186507),(1212,6752183951195412414550),(1213,11812544665),(1214,139100570378413),(1215,8929061902373466046630),(1216,16711647385),(1217,1121524962492252266),(1218,58639839069350577686372486),(1219,12550865053),(1220,1085467577835462710),(1221,125359024169154),(1222,833266548055834670),(1223,1121530463204958380),(1224,599232499111751435999570624679),(1225,9298194954321929101383),(1226,93695994050526330485137430),(1227,12282208403),(1228,16711606448),(1229,1053941280395296874),(1230,75264635363083714307678358),(1231,7158160953349493571718),(1232,126457662546022),(1233,136353267253361),(1234,1080960127903875184),(1235,1117026313418809522),(1236,68915929865476964667949194),(1237,76171292586608009307111596),(1238,927840490828922958),(1239,1950117466684743727),(1240,238051448545327),(1241,1914088669665779759),(1242,102266259095598),(1243,599233709661055685143284015162),(1244,102266795712559),(1245,1035926881885814886),(1246,16980050101),(1247,4722848419710981595183),(1248,38689426680319771282890794),(1249,9150620988537844391975),(1250,8966144560948835467414),(1251,1909594969065898043),(1252,1139544311555645621),(1253,8966176069101918019757),(1254,8634112112688173015079),(1255,91282533493058972775047215),(1256,109412398870107956040917039),(1257,138555110088899),(1258,113261912113215),(1259,108203325476538538166509615),(1260,37783101309056862575353898),(1261,227057741840443),(1262,1121530463808970936),(1263,9335016375533220200534),(1264,8966135553199758000274),(1265,129206978396246),(1266,1121528812728983638),(1267,117659489140822),(1268,127007955222614),(1269,576493741612089370),(1270,117661569523798),(1271,1661896989560520763),(1273,166030215602218),(1274,166033436925999),(1275,8892294512816187310166),(1276,2028404386284037923464322595741730),(1277,50180385245267765081998861007537397794),(1279,8670933532246437912615),(1280,16711647413),(1281,9187442422393251102806),(1282,114855848632862103424385084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8924f8c35106e9 0x141c38484b713f6 0x19b431a856308de 0x19e423880550b7e) (w 0xfc2f3867b0906 0x1f6a241c61d0c06 0x1a424147db80aa 0x12b43e986f68907)) (q (w 0x34c01980b3015a 0x77403a84ad819e 0x12c439087050ac2 0x19c44fdc10702e6) (w 0x21642f3805507ca 0x26fa4fec23b0c06 0x19cc0348a0780aa 0x120c120859913fa))) (q (q (w 0x187433d867908e2 0x271a241c03f0bce 0xf7403486750e46 0x46a391c10700aa) (w 0x89433a89e5110a 0x12bc3908709138e 0x279602a86370cde 0x2792371c13d0dc5)) (q (w 0x19cc09e86e300d2 0x27a2371c1070e46 0x4f44f98721138e 0x1b8c33883e50ce6) (w 0x1c8e19e880c8dc7 0x1b8e33d80690dc5 0x279612087230b31 0x19ec31b866f0dc6)))) (q (q (q (w 0x1b442a78a048dc7 0x180c371848293e7 0x120e01f85e70c3a 0x77a371c10712d5) (w 0x1c2438287eb10c6 0x1b8c4fec4af0962 0x19dc0cf8055020e 0x15c1ad46e38c06)) (q (w 0x102c09d813303ea 0x1324110805111b6 0x11bc28387090f62 0x67c02a87390ac6) (w 0x16dc33d84710cee 0x1662028c0ff020a 0x15e05080a9084a 0x14340fa834d0981))) (q (q (w 0x15c3db847f08f6 0x1d4484813b0266 0x19b431a809f019e 0x1f2a02bc19f0b7e) (w 0x1fac050c6d10a9e 0x88202bc67700ae 0x67c02a813d0142 0x1544fe896a8143)) (q (w 0x1420fac677033e 0x7d408280ff00ae 0x180c33b86e30142 0x14633c85b70cf6) (w 0x111a02bc05513f5 0x216423087310a7a 0x19dc23885b70476 0x218c3ba40a18cf6))))) (q (q (q (q (w 0x236c1a6813d0a62 0x19dc0cf8055111a 0xd320fac67b08e2 0x76c26084c51366) (w 0x143c0fa84ad00ea 0x15c05080ff090a 0x8fc11e88590b32 0x16dc028823b0482)) (q (w 0x16fc336867908e2 0x19dc0cf867b00aa 0x7402540518c06 0x179c24186e280af) (w 0x19ca050c03f0c3a 0x7d6050867107ca 0x7d409e89f30441 0x19dc0cf867b00aa))) (q (q (w 0x179c24180a10c06 0x1444f2861d007e 0x18dc337867b0906 0x14601f85e70c3a) (w 0x19ca050c3530629 0x7d602a83e50dca 0xce605583390cd5 0x25721adc25513bd)) (q (w 0xf7c1a78675077e 0xefe23f87df0a1a 0x19b431a85990146 0x67420086710b7e) (w 0x28c19c83be8147 0x27e41f282250ce6 0x16fc3368635033a 0x414338840100aa)))) (q (q (q (w 0x7d433840a381fe 0x67602a846f096e 0x1c14112886303b9 0x15425784b10e12) (w 0xce602a81f582ea 0x1a4301873f13c5 0x4f419c43bf8ce6 0x1c243f780a28673)) (q (w 0x67c33b80550ac6 0xefc19c8069020e 0xf7c33840a38c06 0x19cc19c8107077f) (w 0x28c23a867507ba 0x15447040a38c06 0x102e034846e8673 0x19d423a89ff0672))) (q (q (w 0xce6301805507ba 0x672212c8e10815 0x10940cec10700d2 0x180c051821b00aa) (w 0x9bc10889f6884b 0x85a241c26d119e 0x9bc293812b10d6 0x8ec241826d07be)) (q (w 0xce421284750cea 0x65c33c80a30436 0x28e301819f0cee 0x86e0fd871d0aed) (w 0x179c301861d0146 0x28e33c8051007e 0x1a42b1847513d1 0x1f9c38481070ce2)))))) (q (q (q (q (q (w 0xce630180550442 0xf9433880690e7d 0x19cc1ee867508ea 0x86c3018339027a) (w 0x6740ec421b8c06 0x102a0cec60300aa 0x67602a819d0992 0x4f41ef87a50ce1)) (q (w 0x11d433a83dd0ce6 0x21643018055033a 0x179c30e821b0476 0x28c33c8051007e) (w 0xf941ac8380807f 0x19bc156803e8147 0x88201fc0510c6e 0xd2c4ec4051827a))) (q (q (w 0x73c0e68466833b 0xce61a5840c8437 0x10963e082a5110d 0x80e10182a50731) (w 0xeb2241c1ab10d5 0x12b61a585630fde 0x13060e481cd03d1 0x25fa262c2af0fd9)) (q (w 0xfbc4f6450d821e 0xe3c0c788128aef 0x9d418345b78412 0x12f40d245bf84e6) (w 0xa443e642818502 0x22540ad8546897b 0x344d4466d8e4e 0x1a6c3d546d181f6)))) (q (q (q (w 0x3406f81e88dc7 0x1454321471d800e 0x141a13ac2750c72 0x29c2cb473f832e) (w 0x4444bf47ab8cb2 0xd841ae84428f9b 0xd860a4887e86bb 0x1cda3f3c7271025)) (q (w 0x1cdc38e47ed8396 0x1f1e3e386b28e3b 0xdd2431c1071285 0x4c26c48878522) (w 0xef4331488d801e 0x4428248958cc2 0x13aa46dc00d000e 0x238600680070022))) (q (q (w 0x24260cf82e90819 0x19f42e186390d91 0x1a5432386c88b87 0x2ac23f46398ba2) (w 0x16f418140a98152 0x19f60ad86d088ff 0x17aa4a1c10700d9 0xe4c359495d84b2)) (q (w 0x27824b5c6b50d5e 0x18b24d4c7370022 0x11163128629088a 0x26ce12c82550d9d) (w 0x276612c8255090d 0x277e07a82550b5d 0x19824f1c73713c1 0x1aba372c61b0dca))))) (q (q (q (q (w 0x233a4f2c629027a 0x4438e49e984aa 0xb7435d471d81f6 0x10cc2d749ed8cd2) (w 0x1b3c4f149f381ea 0x1c2e249e38022 0x23824fbc011001a 0xa4435348e18d2e)) (q (w 0x27de33f89f693f7 0x1c9c4fec6d11141 0x99427849ff8eba 0x8140788125025a) (w 0x1c0e1028702940b 0x25fa504c4cd0dc5 0x225422e4a0b8982 0x1c40644a0d8cd2))) (q (q (w 0x326481873680e3 0x15024aec0f512b9 0x283e1ef8897120e 0x24b24e5c2451395) (w 0x9c4754a11832a 0xc32013c1ed061a 0x74c508437f86fe 0xdec427841701ea)) (q (w 0x26aa475c3df03d2 0x209a508c2010e6e 0x26aa2f2c0f10bca 0xdec29349ab8402) (w 0x7ac24882090a82 0x2824243437b8366 0x133435b4a098bb6 0x4f435a4a138d76)))) (q (q (q (w 0x67435c4a158c5e 0x1af435586b30f8e 0x1f320cec62d0d82 0x2143f347cd81e2) (w 0x432042c2090f22 0x284c35c4a17834e 0x814078893a9427 0x3ec003875e9277)) (q (w 0xacc2d7475f801a 0x227612c889c8567 0x8c0704a19886e 0x1b4413e8839040a) (w 0x272c1da8483091a 0x8d401c875d07e2 0x286e12486dd0366 0x287600880df12c9))) (q (q (w 0x96012830b04f1 0x204a50fc1650329 0xf141384a218392 0x204c4c8897e9447) (w 0x189439c86a49323 0x18b439c86b2944b 0x1abc3ff8926944f 0x108c49249278d6e)) (q (w 0x1a9c35686a90d4a 0x28a61de855c924b 0xf940d985e511d5 0x213c0a386ce91d7) (w 0x274c2f2810d01be 0x4360d983e504ca 0x1f9a46dc59f11b5 0x1eb6124875d0f5a))))))) (q (q (q (q (q (q (w 0x1baa3bcc0290ef1 0x1e3400188910182 0x24c01381ed05e2 0x1f12013c84d05fa) (w 0x281c4cd46eb81de 0x200434247c5857e 0x28ae057874c8fcf 0x24c01387c303d9)) (q (w 0x542013c91d0356 0x45c48d41518fba 0x13142cb47c392e6 0x21ba3eec59b0b46) (w 0xf74293891b8dda 0x104e2098380923b 0xcc02582990e81 0x143c6893c8533))) (q (q (w 0x28b601980c08f1b 0x2842517c0cf01a6 0x81410489d301d6 0x2dc45c450b8a16) (w 0x28ce02a849e9463 0x1c3c2758a35870a 0x133251bc4d90a12 0x1424387870d00aa)) (q (w 0xdc0254a3989b6 0x1e0e12b87829477 0x24c067829901a5 0xafc02a8a08947b) (w 0x344018807104ae 0x28fe4cb8a39015e 0x24c3c688fb01a5 0xee163803a9483)))) (q (q (q (w 0x892111c0550445 0x154113422580aa 0x88602a8220844f 0x163a2ebc0550bad) (w 0x1a3c16a458f801e 0x1f860e687e085ab 0x28624aec39312b9 0x3c44b14a1981ea)) (q (w 0x16de1ca85b692c7 0x24ea29ac0550a69 0xf8c4d2493b8726 0x17ae07a85ea934b) (w 0x134a1afc35f0791 0x36c4fc43c980aa 0x1f9613187e489a7 0x273a3bac0550ee9))) (q (q (w 0x36c3ef49cf80aa 0x10fe02a843e81b7 0x13c2150c2630541 0x15442d47df8412) (w 0x11fe1a1847e90b7 0x26522c7c0130b1d 0x98c0fc499580aa 0xd161a2895a83f3)) (q (w 0x5da028c05500a1 0xd0c29c41778402 0xa5e00182968687 0x267a29cc0371225) (w 0x1ff43654913811e 0x1a9a3fec6630cbe 0xaf2493c6b9124e 0x1ffc223495b85f2))))) (q (q (q (q (w 0x56c42147ff8d72 0x91c0688269046e 0x38c11c42698162 0x22e400e85391226) (w 0x2f43fc80d1019e 0x2e424d85e48a73 0x274c0868973112e 0x8e42680230366)) (q (w 0x265c03888a704dd 0x80410280b1048e 0xbec2e7410d840e 0x57e0af86d08937) (w 0x24b244bc73713f9 0x149a453c2550a4a 0x56c0a943af875e 0x24b610089bc9227))) (q (q (w 0x1ce428380a70b45 0x23ec102892092e7 0x23ee04980d31482 0xcc49088910e81) (w 0x267e04980cf01a6 0x96c2338a1f04dd 0xbc40f780c10822 0xcc3a085cf003e)) (q (w 0x81404980cf01a6 0x7f442f4411933e 0x11241fc842b0852 0xccc39441fd8886) (w 0xea40b583708e83 0x4f448c416b8696 0x27e613e8414937b 0x1b324fec2410a69)))) (q (q (q (w 0x14a4288851f02d6 0x1f0a0b5c3bd108a 0x1f34430451f9242 0x290e10083b68f87) (w 0x541a1c34b0685 0xb34021871f09b2 0x28ec43b471f87e2 0x23c068871f07ce)) (q (w 0x65c114822b00ea 0x1c7e49081e903da 0x1c7a0b5c38502d5 0xa321edc3db02d2) (w 0x1dc1ed871f8c9a 0xa321edc539050e 0x4941ed4a3b8caa 0x2184122824701e6))) (q (q (w 0xf6e0b4826d04e2 0x13ac26c852d0a11 0xfc40f187d3002a 0x56c0f889710466) (w 0x8143c6826f032a 0x1332522c16907b6 0x8ec12284870dae 0x21dc4b882ba8daf)) (q (w 0x56c50f8a4507ce 0x14e436b826f032a 0x80410281f100ee 0x28ea36bc16907b6) (w 0x1a6c38f4a3b8d46 0x4341438a3b0dae 0x1dc0b4853907b6 0x1b5e143828c87b7)))))) (q (q (q (q (q (w 0x1c7e3378637130e 0x19bc38f810d0dad 0x14e403b83db0c6e 0x23c14e43db82d2) (w 0x4b414389170702 0x9a412280f30222 0x9b4138886107d6 0x9a61f283590a72)) (q (w 0x43414ec287063d 0x16429c83db04d2 0x5ac00a426982d2 0x14941e243db89b2) (w 0x5a4134827110c2 0x1544db861a878b 0xf6c04787d3099a 0x1ffc4ed853c8daf))) (q (q (w 0x2bc36b471f8c52 0x10c1f846d7932e 0x344067801d07b6 0x1c7c14e89970dae) (w 0x67402c83c503e2 0x28ca1edc26902d2 0xf6c36bc62f0996 0xf140f8871f033a)) (q (w 0xa721edc16904d2 0xf9c15d47ff80b2 0x56c03880af10ee 0x9bc0ca8a1f02c6) (w 0x15426685da82c7 0x58c12b82bf090e 0x1dc1ed87ff132e 0x7c40b4826900b2)))) (q (q (q (w 0x58e1e28201040a 0x5ae312816b0c4d 0x5ac1edc055097d 0x1c7c0ce86d70846) (w 0x74075416b82d2 0x34406788b90daf 0x56c43b832d0572 0x33a38fc195143e)) (q (w 0xae43c680d10dae 0x5740b383b9065a 0xcd438f826f0dfe 0x58c0b5831f0506) (w 0xd5c134816900b2 0x58e1e2820503e2 0x1adc02a8145093d 0x7c40b186bd0c56))) (q (q (w 0x242a0b1c269078a 0x3441f5804b006e 0xdc05d8a38806f 0x5a43e181f10956) (w 0x28fc14340379462 0x12ac02c8037063e 0x1f0c100820503e2 0x15440c403782d2)) (q (w 0x9a401b816282d7 0x58e05385aa806f 0x227a134c52f1089 0x18b4174816b82d6) (w 0xf6c24342b98d12 0x1eba196c2bf0be2 0x13b438388b300ea 0x111c174853d06af))))) (q (q (q (q (w 0x17c424389f70eaa 0xf160f882010dc6 0xba43e583570a9d 0x176c24389f70eaa) (w 0x9b411d82430dc6 0x1c0c4338539078a 0x8040c8832c86af 0x1c0c136826f03e2)) (q (w 0x12a1e2c03706ae 0x8ec49a43db8066 0x176c24382bf00aa 0x1b5e13881610e06) (w 0x34a15cc2b90b51 0xa72383c08f1122 0x16436b871f91aa 0x1b5e01b8357078a))) (q (q (w 0x58436b871f0dc5 0xdc02c870304e2 0x1e0c14e43c5878a 0x1c0c0f88201065a) (w 0xf1401b835700b2 0xa0c3cd80ec878b 0xcd412e831f05f2 0x9b4138870702c2)) (q (w 0xc7a17cca3100b2 0x1b5e0b383ff054a 0x804196819104de 0xd5c1e282f903e2) (w 0xde01b870300b2 0xbe624f84cd0995 0xd5e1228243090d 0xf1612282430dc5)))) (q (q (q (w 0x287238fc253090d 0x3ec0648007001a 0x1e4421e8243140a 0x1f7a3cdc1610412) (w 0x21823d7c0f1025a 0x9c43d787c382d2 0x11423ffc0370412 0x8240e481d30b6e)) (q (w 0x1f7c1c789908b6f 0x1e6c3d787ff0b6e 0xdc10488a304e2 0xa44340403782d2) (w 0x33a1c7c3051166 0x288a1edc0d307b6 0xdc496826d0492 0x27dc174889e8fff))) (q (q (w 0x1542b184fb0666 0xd6c15f86e311b6 0x96412d87ff06b7 0xdc496826d0492) (w 0x57c39388a08fff 0x1d7441e889b079e 0x65450c889a82bf 0x1ffc102826f02d2)) (q (w 0x27da1e7c037125a 0x96c1ad48198666 0x8141e7824904b2 0xd6e01b892d0ffe) (w 0xba44ff816b057d 0xccc19f89f711b6 0x24b438187850dc6 0x10fc053881882d7)))))))) (q (q (q (q (q (q (q (w 0xafc46d899b027a 0x8ec124825b07ba 0x1e14381875502d6 0x5ae01b892d06b6) (w 0x9644bf81250ebd 0x1e4445182710492 0xdc496816b0412 0x1b740ad89aa806f)) (q (w 0x1a3c508416b8366 0xe144fa899b07ca 0x1544e3849f0e42 0x176c24388e1057e) (w 0xd6e10081f1006e 0x18941e7c3eb0761 0x18a431686270a5a 0xf9c1d8475f80aa))) (q (q (w 0x15431786290ebe 0xe2c16f86c88ebf 0x7f416fc42b0852 0x185c2da8629088e) (w 0x15c4316862f0c42 0x16d6366853d0a52 0x127a364c3bd1089 0x190c348844705be)) (q (w 0x26fc35986b50b9a 0x1aba16fc6cd0a7a 0x11bc2da82df1362 0x127c1c289a085bf) (w 0xb6c31c45b59346 0x12fc1c4842b0852 0x1aec3538663093e 0xf941f385b50d72)))) (q (q (q (w 0xd6c0aa875f05be 0x9b40f8820702d6 0x18e601b871104de 0x9bc10081910f89) (w 0x18e41ee8a0f04da 0x18e601b81690e22 0x20022f7c8eb0bdd 0xef4422852b0e96)) (q (w 0x14ae11d862f0c4e 0x1604294853d03f9 0x1b3435a85cd0c86 0xe1429580550e72) (w 0x209c0cb8a27144a 0xdc13385ef024a 0x14ae31c823b02d2 0x1ad42e6864312a9))) (q (q (w 0xec402a87390d9a 0x289c08f852b07d6 0x17bc0928827032e 0x8ec0b4803704ce) (w 0x1ce4357452b8c72 0x16429546918c52 0x49441381970d22 0x18e413385ef0476)) (q (w 0x99c4308169006e 0x18d2295c63902d2 0x16b44d145bf8b7e 0x1cd448c80d90b7e) (w 0x1b342af846f0a9e 0x17e402a811f07ce 0x4940f680750476 0x17bc29583e712a2))))) (q (q (q (q (w 0x5a401b863904ce 0xa44165855e8b5b 0x16b433a86a70cc6 0x7b403a895100aa) (w 0x18e413385ef024a 0x14ac1f283e702d2 0x5a41338861006e 0x9144d542cb8c72)) (q (w 0xfac4a8452b8366 0x18b40f8852d0c4a 0x14ac31386290c5e 0xdc31c82cb04e2) (w 0x7c402a82de8b5b 0x16b4102835b02aa 0x9c410380370a56 0x20aa16fc6390596))) (q (q (w 0xc0441282e10692 0x112429e84ed0a22 0x189430d83850522 0x16d21adc61d0c5a) (w 0x14ac0f8835b00aa 0xf9c31c82cb04e2 0xd6e01b82df07ca 0x1edc17782b11151)) (q (w 0x11ec03c807b09ae 0x10a4182830101ce 0x12fc39a83890856 0xa442af85a5093e) (w 0x198c02a815504ae 0x18a447085830d4e 0x19d432385d10d2a 0xf9c1ad86b90d76)))) (q (q (q (w 0x81c29582df07ca 0x207c13881f1040a 0x18e401b84010596 0x1304155881280f3) (w 0x58415f81ab03a6 0x1c0c507863904e2 0xaae0b4803700f2 0x81c13386d7057d)) (q (w 0x283c31c82ab0402 0x5a401b80790e06 0x266c43684c08557 0x11bc3908919027a) (w 0x58402a823b0ac2 0x1c0c1ee863904e2 0x26aa165c2ab00f2 0x8044cd8739032e))) (q (q (w 0xdc1ee823b0dae 0x81c15580790e06 0x1e631c82cb04ce 0x149c199854d0e51) (w 0xfac1d886908557 0x65c11d82490556 0x9b41388125104e 0xaae01b8079040a)) (q (w 0xccc39c89730d05 0x209c0cb825b0556 0x9b411d8271024a 0x27fa155c079040a) (w 0x92436e826f02b6 0x78c23b42cb925a 0x1e3414b89e101d6 0xccc1e7852707e2)))))) (q (q (q (q (q (w 0x186431482bf051a 0x1dc159836902d2 0x24b415582cb04de 0x1e41368207006e) (w 0x340088a3685bf 0xbac37442ef800e 0x12fc35941c18382 0x7c416f8055140e)) (q (w 0x9bc159842104da 0x65c4d342df80f2 0x26cc15f899b0e72 0xb2c16f823b04b2) (w 0xdc03c892d0556 0x168405386808557 0x46c3d5887905bf 0x1542af85070e6a))) (q (q (w 0x1d44a8823b0666 0x49441381ed032e 0x814136827104b6 0xaac1f283e71436) (w 0x46e0b48079006e 0x198c33386cb0cbd 0xd6c223894486b7 0x227421086cd0a7a)) (q (w 0x254402a8169032a 0x286c136826f03e2 0xdc15583e507ce 0xaae08d816900f2) (w 0x269a1adc3690e81 0x9644d9835b0e6e 0x24b401b811b0556 0xccc4f0411b80f2)))) (q (q (q (w 0x241c1ad87370022 0x24b408d87850e06 0x14ca01bc03700f2 0xef41a580fd09ba) (w 0x1b2a03cc5130846 0x9a42a2411b8f46 0xd6e36482d48557 0x51624f82f90289)) (q (w 0x26ea1d8c83f0be5 0x11642aa86c70d96 0x17c42ed88e1077a 0x8ec12182451336) (w 0xef4211811a879f 0x18bc31586290c4a 0x914423411b8c4e 0x26d223bc9b50486))) (q (q (w 0xf3c1ab44d787c6 0x80419644dd87d2 0xcb60c5818d03e2 0xdc37d8539050d) (w 0x14b447044ed80ee 0x13a4236899b094a 0x9b41f481f10402 0x1374283c18b031a)) (q (w 0x137601b84ed031a 0xdc26e83ed0761 0xfb428343b180b2 0xec4123826d021a) (w 0xfa41e7410d806e 0x8144c6848707da 0x207c1378271048a 0x1ff2086c037021a))))) (q (q (q (q (w 0xec629e82dd07de 0x1b2c29f874b0f95 0x18ac31486250846 0xec21e7c0550c5e) (w 0x1f2c35d43b18d9a 0x1b342a783b10d6e 0xcb4136823b079e 0x43401b89b507da)) (q (w 0x142449788f88763 0x194415c8a310e0e 0x9741d886bd0cf2 0x26d4196826d0316) (w 0x1b6215cc037021a 0x238424385f100aa 0xae412982bf05aa 0x62c0c6832d04da))) (q (q (w 0xdc08689b507da 0x1541f4811a8573 0xcb60a28a128237 0x1aca08dc23b0236) (w 0x1b342a783e91002 0x1b0435c862d00aa 0xdc08689b50236 0x9c40f8826f0476)) (q (w 0x4344da83ed0572 0x11dc08a410d806e 0x135a08ac70307c6 0xdc086811510ce) (w 0x9b40b5826e821b 0x46c29580228237 0x213c0bb82648237 0x46c2a5854102d7)))) (q (q (q (w 0x259c138411b8366 0x18b429681f10c46 0xfa431386290c5e 0x46c4da80550c4a) (w 0x26d41f68037021a 0x99601b810d0236 0xbba15cc3ef0ccd 0x1a3c23683b19052)) (q (w 0x34405d82f6879f 0x6ac49780ed0836 0x974490870703a6 0x9c4136818b0f32) (w 0x46c4da83e90a4e 0x22fa0d5c10d006e 0x18942d0846d8ed2 0x1f5c1c585c90c7e))) (q (q (w 0x6ac0f88449088e 0x46c366854f0a7a 0x22fa23bc265021a 0x18b435985a9077a) (w 0x1b342a783e908ee 0xdc08d89b504ca 0x7c43eb4477821a 0x11dc36086ad0356)) (q (w 0xd6c4cd447784ca 0x9b40c6818b04a6 0x7c41e7435b84e2 0x7c43eb82050402) (w 0x14a401b89b506b6 0x62c38f43cf8d9a 0x1376138826d031a 0x80410284e90761))))))) (q (q (q (q (q (q (w 0xec634f84dd03e2 0x9c413682530949 0xf3c265849f03e2 0x26d41f484770762) (w 0x99408680370236 0x155c1e088be8763 0x1124215842902aa 0x804102844705de)) (q (w 0x14f42d281ab03e2 0x174413286cd0a9e 0x1a9c35d86970c8e 0x26d41f486af0c52) (w 0x1ae408680370236 0x94c47041558762 0x9c4136818d0316 0x99612b87468357))) (q (q (w 0x7c4100820505de 0xec434b81550356 0x43401b811b136a 0x9b407c858c82ab) (w 0xd6a177c20704e2 0x97415f89c70a5e 0xbbc25288e1090e 0x9c4136818d0316)) (q (w 0xfa41f68155040e 0x43401b811b136a 0xf8c2f288128237 0xf7429381b30a82) (w 0x46c01b84d702ab 0x43608d83df021a 0x43208dc83303d1 0x841964207933e)))) (q (q (q (w 0x3aa177c10d03e2 0xb7405c8667008e 0x1e3404980d3019e 0xbbc35c84870ca2) (w 0x4341038201040a 0xd6e01086cc85df 0x23dc14f80bd05f5 0x43404980d3019e)) (q (w 0x149c50b884e8763 0x26ac01143c18366 0xbbc0d983c11396 0x34c02483b08047) (w 0xbbe011810d0126 0x23821d8c2dd0cc1 0x63416a899b0d92 0x6cc0b543cf8316))) (q (q (w 0xfa429382ef0a82 0x49443040238046 0x4944c8416b84e2 0x3c451042ef92fe) (w 0x11de138826d05de 0x129447089ef079d 0x62c0c68169057e 0x24c0bf8478879f)) (q (w 0x8c1e7810d0352 0x6a604981ea82ff 0x8c086847702fe 0x1ae416e82b882ff) (w 0x5fe011847702fe 0x18a431380790c49 0xdca03cc0550c56 0x3f40f3806505a6))))) (q (q (q (q (w 0x6fe0e4897f037e 0x157c40383850352 0x1ada0d4c23b00f2 0x153c49281a9126a) (w 0x1e611d80790d9a 0x157c40381bf0235 0x132c317834b00aa 0x1afc35d86b50d5a)) (q (w 0x276c1de88228237 0x1e435c862d0d66 0x8c135823b0236 0x290203cc17f021a) (w 0x804011810d079e 0x67208dc079040a 0x1e4011811b09d2 0xef415584448237))) (q (q (w 0x18a431386250846 0xcb402a862f0c56 0x5fe03c81f10046 0xef445f88290b51) (w 0x1acc24389db0a9e 0x5fc36086b90c5a 0x1e410082050236 0x26f44da40798046)) (q (w 0x26fc352411b8476 0x26d401087d70c4a 0x7c4011810d079e 0x115a0bfc2070402) (w 0x8ec22e419d8852 0x1ee41de817f04de 0x189a0d4c3bd070a 0x7c401181a9146a)))) (q (q (q (w 0x28d431741a9840e 0x81c0f880230352 0x9bc12b89048353 0x1b342a788bf0b42) (w 0x18943528055077a 0x8c0d486ad0d1e 0x5fc10382050402 0x29c1d1843e82ff)) (q (w 0x1aec120891b0d0a 0x13ec366854f0d5e 0x26d20d4c0550ac6 0x95c137818b13ea) (w 0x11bc25b81a90b4a 0x1abc31488e100aa 0x81c100820502fe 0x1e40118527021a))) (q (q (w 0x5fe45f85a880f3 0x11bc13684dd0235 0x12ca08dc62d00aa 0x26d43e389d106da) (w 0x95c137818b07f2 0x46c1008205090e 0x14bc3f4854f02fe 0x18b402a89c70d9a)) (q (w 0x1b0435c86b3077a 0x1e601180790d56 0x9740e483e91025 0x9c45058161024a) (w 0x46e011807904da 0x9b4396882104b9 0xfa41f3802682ff 0x1e4011810d0236)))))) (q (q (q (q (q (w 0x11141ad853c804f 0x46e0f8862b0846 0x1540d4c1f10659 0x43401180270236) (w 0x1afc02a82f88237 0x8c08d86bb0c5e 0x189208dc02703e2 0x11b20dfc1f10fae)) (q (w 0x153c24f84bf0716 0x172431f85a10d9a 0x840f881bf0fae 0x6fe011810d004e) (w 0x29c42481970bad 0x11bc247898b0d0a 0x1a5c31485a50482 0x274c0138021037e))) (q (q (w 0x27b4011811b021a 0x1432013c07907ce 0xfa4177411b81e2 0x9c136827104a6) (w 0x1f5a0dfc02300f2 0x79e0f886250042 0x8c0f380550289 0x5160df81f1021a)) (q (w 0x9c40d5825305dd 0x1540d4802304da 0x8c01381450c52 0x1f5c34789528047) (w 0x43401081f113a6 0x51434b8952828b 0x4344e98027133e 0xf9c4a340238046)))) (q (q (q (w 0x1f32011c02300f2 0x51c2854027840a 0x254046884f0d9e 0xdec2f28a1711d6) (w 0x1e61f281b307da 0x2f414c82fb10a1 0x24c47b80cf01a6 0x236086802307d6)) (q (w 0x8c04ac4ab1479 0x173a046c08d021a 0x5160198005129a 0xc341be86ed0835) (w 0x25e4179893d036a 0x33c0698033028a 0x1e40bf82fd0126 0xfb4011810d011a))) (q (q (w 0x252c3c341458046 0xe7420981ee828f 0x25e42e781170536 0x265c06780af01a6) (w 0x8c17e8093133e 0xfb40a2808d021a 0x8450440238046 0x219c4cf81f10402)) (q (w 0x236011810d0e06 0x23ea08bc20111a9 0x8c1ef810d011a 0x3c410286ea811b) (w 0x1e3448e8a2c828b 0x24c4cf80cf01a6 0x23401181550e06 0x45c3e2410d821a))))) (q (q (q (q (w 0x26d4381810d0f06 0x8c04683dd02aa 0x8c1f1802307be 0x236102811a8047) (w 0x290c136820502bd 0x436011824904de 0xf9c0a980ef0595 0x1b7450d82350072)) (q (w 0x8c124810d0366 0x27fc10087ac821b 0xb2c124825f0bd6 0x8c124810d04be) (w 0x9bc521889a821b 0x8c08683e90492 0x50c41389fe8237 0x1b74293886b0306))) (q (q (w 0xf8c08d83e90366 0x4360118249021a 0x4344da88fb006d 0x5564d086a68237) (w 0x4344da899f006d 0x8143c6841082bf 0x4344da803702be 0x145a08dc0230236)) (q (w 0x3f41a58055070a 0x266c15f88e1090e 0x9c416a897f0dc6 0x8c4be808d125a) (w 0x46c1f4810d0236 0xda42ec81e482bf 0x6042c680fb01a2 0x120c1368271031a)))) (q (q (q (w 0x57c1f4884d0a4e 0x57e08d802312fa 0x23842438a351375 0x8041028749057e) (w 0x434011815f03e2 0x634138415f8236 0x1f5c0f8899e82ff 0x26ec15f848700aa)) (q (w 0x434496874912ea 0x57e011811b02be 0x234496874911c1 0x1d244ba88e0811b) (w 0x149c0af808d0906 0x434011811b07d2 0x46e4fa86a4811b 0x1c0c49687850f89))) (q (q (w 0x43401189b507ba 0x23604683e3011a 0x9b444d82050595 0x436496824904de) (w 0xda0afc3b10d5d 0x43404689b5012a 0x256011808d07ca 0x1044179837f1279)) (q (w 0x4344da80370126 0x8c04a808d07ca 0x2341ef808d07da 0x2360a186d0806f) (w 0x2562e6864310bd 0x60e05c80b509d5 0x6a605a80b90a11 0x107a0d5c2e90671))))))))) (q (q (q (q (q (q (q (q (w 0x20720dfc1b51072 0x1424d41e580c2 0xc44184882a83cf 0x5460ad8150840f) (w 0xa6603a81f11329 0xc3c34f86510519 0x22dc307429b8622 0x2561de80948557)) (q (w 0x202215cc0bd0461 0x10c28442cb8f16 0xb5604187d285a7 0x18342c8855b0bf5) (w 0xe8404b80d285df 0x9bc3c986fe85f3 0x192414642fb84e2 0x4c47243398d2e))) (q (q (w 0x1f4a1adc27f04fa 0x1f3c307436d8122 0xdce30a860d0b22 0xdee23a84710d75) (w 0x1ad433483450d15 0x58e0b1868a86fb 0x1ae21bfc7e70d05 0x10fa1d8c47108e6)) (q (w 0x1eac09e84710482 0x198433486670b2e 0x9041e443cf80d2 0x127a1fcc069014e) (w 0x16a42b3859103f6 0xabc1fc441180d2 0x166c1de873c87f3 0x1a41d880550d0a)))) (q (q (q (w 0xd1410e88008827 0x1fa4280854f0756 0x1544e386df0d9a 0x87603483bd08e6) (w 0x235220dc53b0859 0x244471442d841e 0x15439f8848888b 0xb8428a445780d2)) (q (w 0x11de0c980c488db 0x87223cc0691381 0x8762d285a3055e 0x115e12080a708ad) (w 0x120e07c8363109d 0x1abc2d289e507f1 0x17431e449b8432 0x20043858344894b))) (q (q (w 0x12ce1bd86c08957 0xf7c1d884570439 0x1a0c1ef8412843b 0xc441f283cf043a) (w 0x1a410c83ed136a 0x6e601b81b8843b 0x1a7c24182f308e2 0xf3e03480f90f16)) (q (w 0x199c2cb847108ad 0xf0c3ee44138cb2 0xf742ab89b50b46 0x1694215842907c6) (w 0x14f40fd8385088e 0x159c2c884110fde 0x16a42d0858b0b26 0xdc22b85630d9a))))) (q (q (q (q (w 0x1046034821900aa 0x1f1c2d483f90d65 0xec423883e307ba 0x104620982190822) (w 0x170c1ee83c30d05 0x10ac21483890d0a 0x22fc22d84490fae 0x18143a5853d03f6)) (q (w 0x90401b85630d9a 0x15e42cd868108e2 0x87416084110d12 0xc4c1e789531016) (w 0x1a410c80550622 0xe2627d8344843b 0x173a1e7c18d0189 0x1a43c385630aa2))) (q (q (w 0x5417085ce8823 0x104e0348345064a 0x5fa22bc3bd0989 0xabc2ac417f8422) (w 0x65c494826c8997 0x89411383490476 0xf8c4da8a15075a 0x1a435a81630432)) (q (w 0x89c1bd8562844f 0x13fc27d848f0fd2 0x1ad41be82af0a06 0x1b04345866900aa) (w 0x18520b1c06902c6 0x1aec01b87d703f6 0xf941ee86ad06f6 0x254c360858902c6)))) (q (q (q (w 0x1a8c02a83110626 0x20aa0b1c069043a 0x87635a852708da 0xabc09e823b0791) (w 0x167c3498467014e 0x1a41b3867f0cba 0x105c17981b8844f 0xd8c3c5869f08ea)) (q (w 0xcec38b833901f2 0x11d433141b980d2 0x11d435744d78cce 0x11d434244dd8d66) (w 0xda414644e98d12 0x1a9a0dcc33b0372 0x9aa276c6ab08ea 0xc3c38b45078a4a))) (q (q (w 0x1e2c23686928a13 0xda4113446d8cba 0x8641f189b50a12 0x58c19f806902c6) (w 0x6e618781b8844f 0x89e0b18219044e 0x86411383dd0371 0x274a0b1c31102c6)) (q (w 0x163c1ad41b98622 0x58e17e821902c6 0x13ec04f84130821 0x158c3b680cf01a6) (w 0x20ac179802d040e 0x154c506422780d2 0x10841b7441180d2 0x158c51485150fde)))))) (q (q (q (q (q (w 0x149c103436f855e 0xd1404f80cf07be 0xf8c416856309f6 0x58c313861b0c3e) (w 0x1a41b7441380d2 0x1c4c2e5826c86df 0x104c314836f0042 0x18b423880230bf6)) (q (w 0x187c30d86270c5e 0x33a209c06902c6 0x1a43e8450b813e 0xe6c3ec83fe8a1b) (w 0x6bc49f81d48737 0x210c00382430b8e 0xe6c0c980d307b6 0x219c189830900de))) (q (q (w 0x20ac14582c905e6 0xa1c1f189070682 0x1e74307406f8826 0x10a404a80690b06) (w 0x153c22e845b0856 0x1ae204ac0690d9a 0x65c04a86b306de 0x1b3c2088419023e)) (q (w 0x208411d82450a9a 0x1d404880e512e2 0xfb44158379061a 0x1e418988f7005a) (w 0xb84184850c812b 0x27c03a88fe83ab 0xc3415783ad03f6 0x1ad42c4861506fa)))) (q (q (q (w 0xd241bc86690d82 0xc4c0ea882b012a 0x13242b187ef09f6 0x1a403c802d08de) (w 0x2561d884b280f3 0x8c113407980f2 0x1e429383f100d2 0x1e6209806f012a)) (q (w 0x1e432c806f0915 0x1f5c0fd857080df 0x1a41f4882d0626 0x18b431286290bf6) (w 0x1e603480950046 0x70c02984290501 0x41c26184bf03ba 0x160c353860f03f6))) (q (q (w 0x132435c86950c8e 0x1f5a029c06908de 0x15d432f860103f6 0x15fa0eac0690cce) (w 0x203a113c1fb13ae 0x1d404881df0352 0xa2e43280ce8503 0xdd41478281061a)) (q (w 0xa060348349076a 0x1a441582070515 0x270c14086aa840f 0x752140c02d0c26) (w 0xfa4200805305ba 0x89c3eb4053805a 0x14c35686bb0c2a 0x201c10383490502))))) (q (q (q (q (w 0x11bc2af84fb0992 0x120416081630ac6 0xb4143834107d2 0x1a418980950046) (w 0xf940b183dd00f2 0x1bc1ee88dd00de 0x1b9c3d440238622 0x844cf89b880a7)) (q (w 0x149c41582e10a2a 0x26d4316847107be 0x58c30d86270c5e 0x16e2010c06907c6) (w 0xc440118021048e 0xf043f286048043 0xf7c34083e30bd2 0x187c345868908e2))) (q (q (w 0xc4403481630042 0x198444a83a88043 0x26e41b7406f8cd2 0x189c3178629136a) (w 0x1e603480950c36 0x1e4016846d12a5 0x1a404a803707da 0x1e601181630042)) (q (w 0x1e40eac67f12a5 0x13fa03cc3110046 0xabc1de832304d2 0x18bc314862d0c4a) (w 0x81e034861b0c4e 0x173435987690d5d 0x145408f845d08b6 0x87413a87370e96)))) (q (q (q (w 0xb423685630822 0x93c2a6884f0e36 0xb8404a823b0496 0x16e403485271056) (w 0x149c41582e1040e 0x8c0b1802100f2 0x86188802303aa 0x8203cc14b01c1)) (q (w 0x1f94312414b87d2 0x8401b83e50bf6 0x58c317862d08e2 0x7560a58069136a) (w 0x8a103c3dd0041 0x7c44c3421d92a6 0x65c2af870503b2 0x17b4241810704c6))) (q (q (w 0xf9410e868f0c12 0x8c0a581d50042 0x860348207012a 0x840d9848312a5) (w 0x8618881d50046 0x8e35381070c1d 0x58c01086230a11 0x75637086a68297)) (q (w 0x133a0ecc82101d1 0x4ac212420780d2 0x9243ae8508843b 0x286a010c0210296) (w 0x22840a683dd07ca 0xc4c074414b8366 0x1054231842f044f 0x18640dc89c9091a))))))) (q (q (q (q (q (q (w 0x58c010827f04fa 0x58e03483008043 0xc920dcc069064d 0x1a4182424b80d2) (w 0x9a60348306849f 0xb4213ac0690605 0x1a4266428180d2 0xb4603485308517)) (q (w 0x1b32179c0690f4d 0x1a425f430180d2 0xc16034855e8607 0x1b7a183c0690ac5) (w 0x1a42b0430980d2 0xc8e0348774861b 0x6a192c06910b5 0x1a4399401b80d2))) (q (q (w 0xdbe03488a8864f 0x220a1bcc069113d 0x1a436c43b180d2 0xf06034855c876b) (w 0xf22208c0691269 0x1a442443c980d2 0xe8e03483a28827 0x12b2214c0690e71)) (q (w 0x1a43f2446d80d2 0x10fe034843e88df 0xcb2240c06910b9 0x1a43eb432d80d2) (w 0x12360348a128907 0xe3a256c0691451 0x1a408a438f80d2 0x127e034849e822b)))) (q (q (q (w 0xa0201bc069006d 0x7d2034c291055e 0x18443158107027a 0x7c4104823b048a) (w 0x11dc138826f0dc6 0xf74358846b103e 0xf8c2fa83df0d52 0xe5410984f083eb)) (q (w 0x1142259c39301e2 0x83c13684bf9116 0x7d41fe81910dc6 0x29c29a41f58966) (w 0x133613f89f88987 0x6a267c4f5049d 0x1cbc13a450d87c6 0x1d14127451188d6))) (q (q (w 0x144e235807d020e 0x3bc09583d907fd 0x113439689a88a2f 0x11dc39483690862) (w 0x14ae18881f5120e 0x10c4226872d0e6d 0x202413e84cd083e 0x1f428844318632)) (q (w 0x82417081971312 0x15f420b83ff03e2 0xd9c3c8878b0cde 0x10c407c836906ca) (w 0xc74295890708ee 0x18220fac1f50622 0x19743ef82910a26 0xd94347866f0afa))))) (q (q (q (q (w 0xffa1b2c39301f2 0x1cb4137844f02ce 0xff425f44318322 0x3ec107881f04da) (w 0xc641b288090862 0x12cc1ef83e10622 0x6c0fa8401063a 0x92a1b2c46b07c6)) (q (w 0x11cc2ed43fd89f6 0x84c107843191c2 0x924107887e8967 0x1d7404644bf9282) (w 0x9244ab84bf041e 0xfb41cc408d9282 0x12fe124879a8733 0x33c06980330a3d))) (q (q (w 0x9e41c045118412 0x20426d42798722 0x834371451f8106 0x134c0ee452b8422) (w 0x14c605c88c28a5b 0x21da299c74b060d 0x4f419143cd879a 0xad615a83cc8647)) (q (w 0x37a1e6c7530da9 0x7b40f581130362 0x14e61f482bc81bf 0xea13cc11104f1) (w 0x81a01dc2d707ce 0x5c400d42d785d2 0x14fe395824e8a77 0x6a15dc2c70575)))) (q (q (q (w 0x27c12542c782e6 0x24fc43f454189f6 0x15460cf86288a8b 0x1f8a2a9c5010689) (w 0x15562358107033e 0x55e0ac81570449 0x14d20acc701064d 0xddc29345578476)) (q (w 0x156e27382808ab3 0x19122aec5270e51 0x11bc2fd455f87ba 0x92a2b0c9cf0c4a) (w 0x14bc186456385d2 0x163623986688a5f 0x43222cc53308b1 0xadc197458f9146))) (q (q (w 0x16b63cb830c856f 0x9822dac31b1189 0x9143aa4261839a 0x1fa418645b98486) (w 0xef423984588b7f 0xb741f5865688b3 0xc1c1c486568b87 0x2e433586f705aa)) (q (w 0x24022e5c09f111e 0x19ea2e6c4b70992 0x11bc239826d0492 0x173e2f38603007e) (w 0x173c2ecc5c30ce1 0x179603281bc8b9f 0x233433982bb0771 0xca42e580830fa6)))))) (q (q (q (q (q (w 0x56c0b286f71142 0x25c411884750b86 0x19e413782b90ec6 0x215431b82150ea2) (w 0xfc12484530b9e 0x277c1d984168573 0x71c10d893f039e 0xfc12483f301d2)) (q (w 0x114e3fd840a8577 0x11d415d85450262 0xae42e788550cf2 0xae62f3803f0492) (w 0x56c0b2896f0a89 0x83c3aa826f0577 0xfc12482b90426 0x1efc11942b98b9e))) (q (q (w 0x180c2f381730962 0x173c01f81f110aa 0x179c42a84528b87 0x172e15c867b08e6) (w 0x179c30181070bb1 0x170e2e581310b86 0x21542ec84730905 0x19e415c867b03e2)) (q (w 0x170c13385b9018a 0xae62bb85cf007e 0x7ec181457793ce 0x172e21c89dc8b87) (w 0x14f22e7c46f0ce1 0xf7c2e745d98602 0xae433a86030bce 0x16e450145cf8aee)))) (q (q (q (w 0x11c433c886708ee 0x1e841e5881a8b73 0x9b42f4c21b127e 0x19ec124895d0aee) (w 0xae433a803f0b72 0xe408c45eb8b9e 0x64c0a9826b0016 0x20f43aa887f0796)) (q (w 0xe4c4ae82490bd6 0x15dc2e785b90cf6 0x46615c8675007e 0xfc1e5c24904dd) (w 0x1d5415c86750326 0x19d4433803e8aef 0x1dc440a45cf8572 0x6bc219824d0832))) (q (q (w 0x46412485cf0aee 0xabc2d64119807e 0xcac03182f6849b 0x15de3a1840a8657) (w 0x46433d85b90815 0x98c01f82b90cea 0x98c0b9403f8c06 0xfc25b8603020e)) (q (w 0xfe15c8675077e 0x19d401f83e30bcd 0xb42fd403f8572 0x4ac33e411980aa) (w 0x6e215cc26f04da 0x133c18443bf814e 0xf022d6c291099f 0x16f40b143c18846))))) (q (q (q (q (w 0xee01d80d08b73 0x16f61f580d30f12 0x34c2de830b0075 0x13f439a824e8077) (w 0x1a1418881b90cea 0x192438b8809012a 0x4241ba430b8d2e 0x1a9c2f983510b7b)) (q (w 0x1d641f283e90946 0xb0c171844b09ba 0x13ec140824b068a 0x13cc27787010da6) (w 0x1744323824f116a 0x4fc2ee45cf8d2a 0x179e25187b7069e 0xeac1a7813f1081))) (q (q (w 0x179c3ac82c5074e 0x9d445982e305d6 0x1abc2f987e90e6a 0xf941f684ff09fa) (w 0xa4416786a70372 0xccc27485cf0526 0xc3c18c8675012a 0xb1634a85d10c8e)) (q (w 0xb8c17585e70eb1 0x1fa439a82751166 0x13fc27e86af0be6 0x1a9c0dc83e507da) (w 0x191c1498291059e 0x224a149c6950ba2 0x42427583750072 0x1a9c2f9844b002e)))) (q (q (q (w 0x13ec1f283e90496 0x13cc27786af0da6 0xa4c185824f055e 0xb0416483110cea) (w 0x229414680950d0a 0x27c16287171012 0x34c068866300ea 0x1a542e8803b0742)) (q (w 0x25201cc6970c92 0x1a5c324833f0e46 0x202418c80948213 0xb3e34b86490666) (w 0x192418885090129 0x7ec36143a78d2e 0x13ac40b860f020e 0xa5c02185f30d4e))) (q (q (w 0x160c35c83ef07d6 0x149c0f289a48757 0x30227ec0cf07e2 0xfa40a583cd036a) (w 0xa4445a86b709fa 0x20d4331868506d6 0x212c025414b819e 0x1a9c1f283ed021a)) (q (w 0x20d4067860f0296 0x198c162807500fa 0x19d4167846b0756 0xab40848039074e) (w 0x192438b831b0b06 0x924118410d8d2e 0x43404f80a70c52 0x1a1408485a50c92)))))))) (q (q (q (q (q (q (w 0xf9c029410d859e 0x114448a888b0096 0x3140c0812d0f36 0x90c12288e10966) (w 0x7404a86490462 0x27f4357414b819e 0x6061f783e70be6 0xee422583490b79)) (q (w 0xfa409886a70be6 0x1abc112824b07ca 0xabc24786d309f6 0xc2c27b84f309de) (w 0x6043318293049e 0x52c31480a70482 0x1a542e880cf00ea 0xe9c33a86850b4a))) (q (q (w 0xa1c45286bb0072 0xd0416482c10d2e 0x25418e8109059e 0xfa41ed414b821a) (w 0x13fc1f68158836b 0x126c15783450be6 0x42433181b50d5e 0xe9c33a82cf0d0a)) (q (w 0x1694314884b0302 0x56604f82cf0212 0x1c0403e82930501 0xd1428884ff0c1e) (w 0x192435783f1055e 0x112c1fe41818cc6 0x1f4127830b09de 0x22d435b84910c1e)))) (q (q (q (w 0x6041f286a70522 0x114023801f0cc6 0x32c0ac8183002e 0x1a542e8814b013e) (w 0xe41d386750d0a 0xd0416082870d76 0xc742c18109059e 0x220200bc10d012a)) (q (w 0x74c094401f8fc2 0x4362df83ac8073 0x52e298814f0f91 0x5660b3846507b1) (w 0x228c0c0c79b04e1 0x1cac4ca41b58412 0x7d435e424b849e 0xa4e23984710d6e))) (q (q (w 0xb1613681c70571 0x9b2167c14f0df1 0xfac025430b8a8a 0x17141a1888d07da) (w 0x136c03a81970ff2 0x32c0d880e30366 0xfa420e43419076 0xd060d88341002a)) (q (w 0xd0e068822b04d9 0xd061a083a783c6 0x195a042c93b0109 0x1994330865f0356) (w 0x23c1a043b98cb2 0x16b40e882748683 0x172c1f1808483a3 0xe4c0d981e3034e))))) (q (q (q (q (w 0xd0402183a6810b 0x2e40f1866c8087 0x26141f843a78682 0x21400781b50492) (w 0xc1d382790172 0x24c0d983590682 0xe0f180430f22 0x53c16788710301)) (q (w 0xd0405c81e30006 0x824481871c8007 0x8744bf4043887a 0x1f41274085824a) (w 0x12417f86f48127 0xfbc0eb89d4829f 0x98c01685de8303 0x6060c081d700aa))) (q (q (w 0xcc451822b0e1d 0x8242a480551122 0xdc10481eb01a6 0x16dc292403388d6) (w 0x1c3c15680af0e26 0x228c13884bf0c32 0x1542a48033011e 0xdc104843d1206)) (q (w 0x1d34387403388d6 0x9240da41b38c36 0x2240d981b59146 0x11ac01b8055011e) (w 0x46401980cf0066 0x6044a440338302 0xfbc01941818066 0x61c44487868367)))) (q (q (q (w 0x1fcc0f04187808a 0x7bc11781a70456 0x35405a87870226 0x197431980df030e) (w 0x60401980550c36 0x186c019876d0366 0x12a206ac0550366 0x15430d80df8172)) (q (w 0x35404780890f0e 0xce0d980330302 0x7ac3f8810f0e4d 0x1164330408983da) (w 0xfa41f786630cd2 0x62c4be826b0476 0x43c21081cb0192 0xcc0f681eb133a))) (q (q (w 0x23e01b8209087a 0xdc104818b04e1 0x26b40e988a28193 0xdc104810f0252) (w 0xa941cc40c98192 0x6343fb81cb08a2 0x17431982090f22 0x324138803712ca)) (q (w 0xfbc04780370412 0x3f42bb801a811f 0x35621782b28193 0x1ad2094c53308b5) (w 0x1084094862f0852 0x4b41f384510f82 0x9c4430823b1416 0x3244b281971146)))))) (q (q (q (q (q (w 0x32600d80370412 0x4b43e0872304b9 0x21840b58a0b02c2 0x18cc10487911146) (w 0xdc019808f0192 0x23c01b89990a4a 0x238423a8486811f 0x814087816a8193)) (q (w 0x1f0409682708253 0x814078812912fe 0x6062c686628253 0x42423986550e45) (w 0x3c404781290e26 0x25fa084c20501e6 0x118c1f583e70aba 0x4a613683330a12))) (q (q (w 0x8140788271024a 0x11d407980950ca2 0xfbc0b58128830f 0x135c04a81870c92) (w 0x3c407982050212 0xccc2744109811e 0x24b43a484868253 0xec1d5867482d7)) (q (w 0x1c6419987170a12 0x61e04a86970c92 0x6fc01d829705a5 0x149c1998717086e) (w 0x5ac13783eb0566 0x11d434f89d90ca2 0x2541f3892d030e 0x424047803309ae)))) (q (q (q (w 0x218401c84c082d7 0x61e1f788608073 0x5ac104810910c1 0x26b421a89de834f) (w 0xfa41f7820912fa 0x69e0b58109034e 0x8240d381870301 0x23e047810902d6)) (q (w 0x121c084c4710bb5 0x61e1f0808e82d7 0x26b20d3c2930d7d 0x23c3818785125a) (w 0x11c433341b3830e 0x26b20e5c037037f 0x228c13885b70322 0x19a40e582090e06))) (q (q (w 0x23e0c3808f0366 0x43c08981770ecd 0x1fc4044800303d2 0x135a001c2090f22) (w 0x23c001803707de 0x3243b7858e8007 0x2544538249040a 0x254124826d006e)) (q (w 0x6d4001808f006e 0x6d40474003811e 0x90c08483568113 0x43e0b585e30213) (w 0x43c49683e11359 0x23c01b870310ce 0x942001c0890006 0x138c1eb808981ea))))) (q (q (q (q (w 0x43e12a89f2811f 0x672089c2630db5 0x924084417788e2 0x61e01986e48213) (w 0x17a2097c12f0a2d 0x58415d419d81ea 0x23e04783d48367 0x52a0e5c4730959)) (q (w 0xdec196414b8016 0x78623a81fc83af 0x82c0f680250701 0x961c8811107d6) (w 0x120a088c4b30129 0x98c23c41e388ea 0x7ae23883c083d3 0x1a0ebc43d03ad))) (q (q (w 0x10620f7c211041a 0x7f612482350656 0xffa102c23f11cd 0x2884389420b872e) (w 0x84413383fe8423 0x5141ef8159054a 0x5aa108c037012a 0x9b413782010322)) (q (w 0x5141088251812a 0x1a8c1468335028b 0x25423886550662 0x942108c0370666) (w 0xdc04a825184be 0x64c105425d8666 0x56412285db04bf 0xa341088a1704ba)))) (w 0xcc423886a30caa 0x84601b8333012a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1499214),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,16107184240),(13,11677450286),(15,626472622208523650349258973356),(16,133605294268622),(17,8855473083357954695207),(18,1121523315976364201),(19,1089998115900416169),(22,12550848575),(25,639039),(27,16644497536),(28,75264487559447543635419304),(29,1695886),(30,1094495120404078731),(31,14362787926),(33,1121496924610199720),(40,11585037196439035723823),(41,601709588411321238805166506118),(42,516155),(43,927837190884548746),(44,1499289),(51,46525008281619256032265559588387078154),(52,12322906983029065572431),(54,13208386729564038815782),(55,896344759624742151614636867626),(56,56826155056903920744022156),(59,136353804820632),(60,7158178969948368552070),(66,42041886280970012701146392644845707433),(68,9335142475223409205418),(70,76473745659147929032982703),(71,73148867591322213893497014),(73,1540278906014588953),(74,138555110064257),(80,9335174031210683621558),(81,1089998668676251814),(82,2028466291749516060031442428846086),(84,122407096840672632358789126),(95,1058466323049701515),(98,16711549097),(99,8486484121853924925523),(100,9150666023438097121409),(102,15369617521),(106,76473745663680669208248497),(109,2028404386284037923462673126735878),(111,12550791307),(112,873792345753075846),(113,873796743799586950),(114,124804368777350),(115,14905419600110310195234),(116,1116996073896181912),(117,873793445264703622),(118,873797843311214726),(125,107214464712872),(132,9150436343705391923329),(134,4722848421910810181674),(135,1139544312495554741),(136,1135039059909247105),(137,1360143716006092842),(138,132503433478190),(139,12282405021),(140,12214329398),(141,11142887389284056653871),(142,55012618834602977764950150),(147,12013748371),(148,1139547061273763930),(151,1135039612953501865),(162,41875712501564384123164697404170797185),(163,1080977170065604742),(165,8929282580404407320715),(167,13892968595),(168,102266461077675),(169,1053937981860438154),(170,131956832059494),(171,1414190210337841178),(172,15906717885),(175,131957100494954),(177,188022327492678),(181,9298276004824792498305),(187,1711436585998581845),(190,9150639029324163661929),(191,11745435801),(192,1135039061318180942),(193,1080966725309087856),(195,11142887376095554420783),(206,9335137971623983227054),(209,11289920813158069854226),(210,11289920815357093109778),(211,138554706501746),(212,1116995522328051832),(213,111829881547431942942285874),(217,76473745411448850015985837),(218,16711639223),(220,190221619118106),(221,1089973376620331187),(222,1089971177462849682),(223,1117005965943611470),(224,18943527406226800704871739053606010920),(229,563013732679901246),(232,6937183316949163393808912387391510),(234,91282754853949374382661679),(235,76171255940843675956265016),(236,9150666027836814770328),(240,7627097172625338603273428587003929),(241,544997684231520312),(242,133605830647955),(243,1089990971020664967),(244,576517380843626538),(245,563016481593196606),(247,1026922431410020487),(250,136905371951218),(252,11437526291494759424041),(254,9335151513211137122482),(255,247605237042488134778759692312),(257,76473745650164369345388712),(258,114852675792886373519155245),(259,576510785585922074),(261,1085497266058690729),(264,9150639023281547886713),(269,139104060121269),(270,76473745663680668939722921),(272,1414163272303001642),(273,1414163272303001626),(274,1414163272302936090),(275,1117010917705826484),(280,106665245892762),(293,34759827362673827502284822),(294,38689611206323248063561770),(295,188022327394326),(296,9298276038360971010177),(303,132506990485673),(304,136904768463029),(306,11745468573),(308,1540278906820018198),(314,188022327492630),(320,183623744045126),(323,138553096478876),(325,563016481592819768),(332,11437814574651831443511),(333,14430077048),(334,9298276025718331900056),(335,8486470663288824971407),(336,2029367053930761338902),(337,1026938926634991766),(341,131955221250102),(342,139104932888770),(345,9335151511563211866289),(346,9335142501613366255786),(347,1058466323049865370),(348,125356943507627),(350,8634062630277010899082),(351,837768498281513018),(354,125356943499435),(355,166037933244454),(357,1094495120068772034),(360,4722645736836559159318),(362,13892788359),(363,4722884446860410863642),(364,136901815623856),(367,8486484144393913065499),(375,6369256027706776000641441565368346),(377,38690090731581227435180057),(379,119861130453138),(380,963870386017124486),(381,76171477058551796005568664),(384,27717009470),(385,576527280542040120),(386,28186771518),(387,27918336062),(388,28723642430),(389,1089974476467519658),(390,28455206974),(394,9335174031210683580598),(395,1026938926232256665),(401,4722848400468722704410),(402,7708172398800220013494626989596701),(403,100954161410918088182521930),(404,139104597409979),(405,14363025563),(412,131955087179888),(417,102816686694542),(418,1558304301049831450),(419,4243233078744281964623),(422,194620672491619),(423,194621209362531),(424,194621209395299),(426,828755250638954631),(427,1116996623987441784),(429,133603750527158),(430,206716776947813),(431,33853944816845430664478764),(432,73148682903179255057121453),(434,136905372688513),(438,14430101639),(439,4722776351121625964573),(441,5111761502067953694259276987883546),(444,1558295504352665629),(446,104581381609640746623664154),(447,114856808354507320143331388),(451,8486321992267675230262),(452,1878059874593136666),(454,891425031574052344718489354278),(455,103371644061172647355605014),(457,16980582641),(461,1117025214578360496),(462,16108036281),(464,1204366),(465,7708172342585058639871938595741722),(471,15906685155),(472,4722888963654916128830),(474,544999334170386494),(475,12550865077),(476,7505090787060779112545627602010162),(479,1558295503815794717),(482,1089975026223218802),(484,3357640720776872411162),(485,16980074672),(487,16711540905),(488,8633913996085943459883),(493,113261375832198),(508,37782879876059936313393181),(515,1139544312226742453),(517,28992077886),(520,563016481592819772),(521,601692661014597147454255628314),(525,14757935755252007075892),(530,76473745663680668939780273),(534,16711590045),(536,9298239976027773534337),(539,136355885498548),(540,138554908754100),(541,138555110105268),(543,576493741612023834),(544,7708226811946787259666526789664825),(546,968380584526274698),(549,247615514129579598823825883142),(553,70372905312298),(555,896306371543924372040243961903),(560,11437499272096421175334),(564,103366643851434),(566,38689869460746876731506730),(567,70375656841263),(571,16712081577),(573,14315123789751604543522),(574,2312442300355490579888528234397714),(575,6936831699963000833038843805515782),(576,4722884429816101527578),(578,15089887040847405711394),(579,1116991675178483832),(580,120410617782426),(581,131956025802831),(582,76171477310785256679784504),(583,3547451),(586,3318037),(590,3547417),(591,576527279736733752),(592,14499591230488700059682),(593,3187043),(594,102266997989527),(595,3285347),(596,11745312907),(597,37783101309053013278031898),(603,3547439),(604,3186995),(606,108202661326189092844003375),(609,3948013092329243402269),(610,109411771653779054783848495),(612,3547447),(613,109412398870107956041179215),(614,16376553667),(615,576508585757360150),(617,247607957310063223079140941863),(618,136905573728361),(619,1117024662808698958),(620,1035908187906162790),(621,1089951383434608754),(622,1117024664687747178),(623,851283146125410358),(624,1837523629186318402),(626,128657558978707),(627,3514703),(629,1080944184179867760),(630,1117024664419311718),(632,9298280542513306992820),(634,3514711),(636,103366643761299),(637,3416411),(640,3514715),(642,702641815480746012),(643,1080967277011443886),(644,139103523496130),(645,1228827),(646,16173744174),(649,38991658103702629231484953),(650,4722848418063056494654),(652,113259899133976),(653,3800470670434718113839),(655,1089955232597753970),(656,486447588594638895),(657,120409141239986),(658,131953543487662),(659,15705358563),(661,1089972826193207410),(662,421966751670703562382599568316308165845014),(663,24764219454),(666,481918149437284378),(667,3449203),(668,8080619773467974385802),(669,166037933244458),(671,170979897163798),(672,229258577010770),(673,38689869442725882024812606),(674,8929070911222122463402),(675,102815948423322),(677,1859759),(678,16645005501),(680,8855274888140710928435),(681,1932103070121582618),(682,2616718075720597477497947719852074),(683,851239157404917786),(684,15705383139),(685,235850546364486),(687,16174833770),(688,91282533493061179851931695),(689,1558308699096408090),(690,1139513522478481561),(693,810742502202212376),(726,4722830401465322291222),(727,9335151511563211866284),(729,6899902018972895789110),(730,125357345972377),(731,9187564020133684224177),(732,6936831699963000833058635820122118),(736,125358017364121),(737,4722911482200392654873),(739,134702725243050),(742,1072112596985082730095722151958),(745,626471413208682846405227020459),(747,11585118278274758623261),(748,25301090366),(749,1135006073687965820),(750,13355924648408021327914),(754,1089987120515678387),(763,133057014775922),(764,138552290541681),(866,2941231),(867,3449209),(872,1026919682631098536),(873,3481959),(883,8965991420966902775942),(887,837771247731761298),(888,16617114724944771795730637837180223498),(889,14429659278),(894,12550840490),(896,3481935),(897,16174735529),(898,3449143),(900,3416379),(902,1134987379708313724),(903,837749804301860922),(905,1135009373028253852),(906,102816485294234),(907,139103523373250),(908,139103523324057),(912,3481903),(913,136904500068509),(914,103916332564659),(916,1099011914909565142),(917,2810167),(918,1507501),(920,3383607),(922,3449175),(923,1026919683100868776),(925,819735405792378934),(932,16979976365),(933,3416445),(935,13893066891),(939,102266326081594),(940,1747451636638908482),(941,102266796662930),(942,16980418748),(944,10336018579),(945,12550611091),(946,139100771729562),(949,102814740168794),(953,113811198787734),(955,18136064257745605194104854),(956,2170465435547780508135207559438354),(957,1139547611231699122),(958,14698070163),(959,2842967),(960,878300895263449260),(961,16174653597),(962,16980517037),(963,927821796849270862),(967,136901815558313),(968,16711983288),(970,8486484158686758821927),(975,1135037413930401964),(978,31132127503573660291424298),(980,8633918497494601515146),(983,9298280542510018601129),(984,3416435),(985,1418667970636628006),(986,6899911031670984327314),(987,14351864145614343323654),(989,13651153631026661179442),(990,15680214381902067785766),(992,1139547611231748280),(993,131953744740399),(995,9150639005139001606187),(1001,13892763783),(1002,14020592919508079771708),(1005,18136064262251954405949466),(1012,3481963),(1013,11585073225236054728730),(1014,1103507265045233832),(1015,3416427),(1018,120409074057386),(1019,68915929865480813361356946),(1020,14698438810),(1024,1711436585461702716),(1025,1711469022061502580),(1026,113809654939672),(1027,3449191),(1028,125359024046274),(1029,125358755643586),(1030,136904500150466),(1032,1035935120370294823),(1036,1139509673315336282),(1039,1482928),(1040,16107610286),(1042,13208413754460270772294),(1045,1135043461848514770),(1046,102266258841655),(1047,873791246241448070),(1048,12550815901),(1051,131951596527640),(1058,1657391190910009447),(1061,981886983818403975),(1063,9298276039463032750258),(1065,1441853),(1067,14020102025498824941675),(1068,1540153),(1072,131953744789672),(1073,108202698242195238399959087),(1075,16174768301),(1076,16711549081),(1079,1099011914909573335),(1081,1089975025887764626),(1082,8929066404872709161106),(1085,1094478076094881962),(1086,70729097265498520244568235),(1087,8929070911221921120426),(1090,136904500273346),(1091,13208332681419566997542),(1093,16443654333),(1095,120409141239978),(1098,8855491110951476633678),(1099,9335079424828491792552),(1100,873796744336457862),(1101,626472622208523650349258932401),(1104,139100771729578),(1105,16711647415),(1109,819741454247182390),(1110,851282596369686674),(1111,131957099675727),(1112,139100503318704),(1113,1540294300586926102),(1115,113261912399926),(1117,93694961032856553415557145),(1118,1058448728716075162),(1119,14020102025498287628317),(1120,2535600816102142132265419658395682),(1123,120410617757883),(1124,819754099772031030),(1125,12550643854),(1127,12617949337),(1128,12147990681),(1129,1094478076094660755),(1130,12349513885),(1131,851280396406726710),(1132,8633923006042299809964),(1133,810742502202245148),(1135,32644945174213613058342950),(1136,1080962878159519856),(1137,873796744135131270),(1138,8966135548799832473746),(1140,14698602643),(1142,1094498968963571890),(1143,73450582456316567458594962),(1144,8929066404873044705419),(1145,2287666513556575477802),(1146,173177242509350),(1147,14429937811),(1150,111829918476942290041921591),(1156,111829881506892948957519927),(1158,120410684416142),(1159,1139547611231699154),(1160,6863008549519725232191),(1161,1053939631262097546),(1162,963870386017198219),(1167,12013715603),(1169,11208343687),(1171,7505115550093248009750285254524978),(1172,9298276039463032791218),(1173,73450730012249808406995078),(1174,16980041909),(1176,11745280135),(1177,11745304711),(1179,14698094739),(1180,927821796849270897),(1184,139100771778736),(1185,108203104088588605979025455),(1189,1080944184179867727),(1191,1099011912761753775),(1192,131955221282874),(1193,125358755561629),(1195,1139547607473193129),(1196,131953879015482),(1197,599233709255209296722970951818),(1198,139104463233197),(1199,968374534997622918),(1200,1121521663957368967),(1201,1135044011537260713),(1202,136901480038566),(1204,62266837853094002950226054),(1205,1053910490579599466),(1206,8486321976872633163830),(1207,1139547611231781052),(1211,9298212923638247186507),(1213,11812544665),(1214,139100570378413),(1216,16711647385),(1217,1121524962492252266),(1220,1085467577835462710),(1221,125359024169154),(1223,1121530463204958380),(1224,599232499111769452597506064552),(1225,9298194954321929101383),(1227,12282208403),(1228,16711606448),(1229,1053941280395296874),(1231,14429913271),(1232,126457662546022),(1233,136353267253361),(1238,927840490828922958),(1239,1950117466684743727),(1241,139103456174248),(1245,1035926881885814886),(1250,8966144560948835467414),(1254,8634112112688173015079),(1264,8966135553199758000274),(1265,73450656238788712510881960),(1266,8855491099955487432747),(1268,16980025497),(1269,576493741612089370),(1272,108211921663782136048042022),(1274,166033436925999),(1275,981883686357368922),(1277,8855473044873370263623),(1280,16711647413),(1290,9298212957725321977899),(1292,1139547061408850093),(1295,1080994214576505000),(1301,13892821131),(1302,8043618171440365453455),(1303,981886983818363026),(1304,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9441ab815904bd 0x1944198869f051a 0xdc19980950422 0x1a7c328828d028a) (w 0x25419883350422 0x2541f180370666 0x2541ee80370666 0x5a0a2c0370666)) (q (w 0x11c4345421185ba 0xb7400142518d12 0x1e0c143839a84bb 0x64413781670f0a) (w 0x18b4238862e82cf 0x59e0a2816684bf 0x80402c899f0539 0x1c0c0a2803702d6))) (q (q (w 0xe24257420182ce 0x29c4cd827993ea 0x225a149c2bf07ba 0xa4c14bc2490eba) (w 0x80449689f711b6 0x59c08a8703028a 0x9e400142018006 0x80408b89f7022a)) (q (w 0x5160b38703028a 0x12c12d803100e1 0x33c01b801d02d6 0x27c02c899701a2) (w 0xafc1ee899b028a 0x4540b48003059a 0x59c3818201022e 0xa5c0b580368063)))) (q (q (q (w 0x59c10081170062 0x226c13740318e06 0x11d42d2405984b2 0x11d431640718b52) (w 0x84401b41158c52 0x212018c0030062 0xde07880310412 0x8241c887c1004d)) (q (w 0x10c01840278062 0xde01380368087 0x1692042c25d002d 0x80a08bc5ab08e6) (w 0x51601880f107da 0x9c40b080390085 0xe601888a30412 0x19d435380550b59))) (q (q (w 0x103c012825d0c52 0x1ebc4b2812d08a2 0x9c409281ed00ea 0x6d401c83110412) (w 0x9600180850062 0x264201cc9990061 0xdc101804312fa 0x6d40188209084a)) (q (w 0xe601880250072 0x2182042c1b50061 0x21401b80310412 0x5140214125804a) (w 0x21401b812512fa 0xde01280310412 0x250412c80270085 0xe401b82d91162))))) (q (q (q (q (w 0x960188209004a 0x10a013c18b0f01 0x11dc13881610b6e 0x9401882091146) (w 0xc64bb868a804b 0x9a201bc29102c5 0x198a01cc1df0e56 0x9401f404393f6)) (q (w 0x182c03e857e810b 0x1702092c03704ea 0x20920a2c33b01e6 0x1c5a0b1c2910696) (w 0x59e19f859f0b2a 0x6d6012825b01d1 0x1a9a0f6c7010619 0x1adc34286af0356))) (q (q (w 0x58c34042018cea 0x80e34486830cd6 0x1642104c0250059 0xde212ec1fb004a) (w 0x9a617488b30efe 0x159a149c0051255 0x83c1db425d84ba 0x48c0908370854b)) (q (w 0xaee1a981e48243 0xb3e313834b0c49 0x21d2169c3870c19 0x201c25e42d98016) (w 0xa040f48305074a 0x21ea0f6c29103da 0x134c21f42ff8486 0x8744ab432d93d6)))) (q (q (q (w 0x10bc0fe82ff0e6e 0xd0621188fc83fb 0x21121a9c4f504e9 0xc5a1abc3bd0a5e) (w 0xb942cd85990662 0x143c1a683b105ce 0x7141e388c1090a 0x16542cf841103d6)) (q (w 0x11d42c9858b0b3a 0x48c12e84230396 0xed423a84470886 0x16a423a85d90846) (w 0x21bc2a682368247 0x10620e2c2f111ca 0x33a0f5c8ad0a9a 0x1d5c019425d810e))) (q (q (w 0x20b408c42e580aa 0xb41728025005a 0x9141b042e5804a 0x836012852b041a) (w 0x34404880b909b5 0x79c26d42e781a6 0x33c05e80b9062f 0x21d21a6c8f705ce)) (q (w 0x32c00e84db006a 0x9447b82e7069a 0xb6601282d88197 0xb9e02a82090c55) (w 0x7b40d382490615 0x1aa433280cb0cee 0xf741ef83e10d62 0x9430885f505ce)))))) (q (q (q (q (q (w 0x8bc11482308617 0x141a117c64d0616 0x9443981bd038e 0x2d4093422f845e) (w 0x4b4278422f845e 0xc2e173840a8463 0x34428f803505b1 0x8343da42d9819e)) (q (w 0xb6405c851f0162 0x244c137420d8ec6 0xd521a6c22f0466 0xd3412283c50a56) (w 0x2c405c84db041a 0x2106c76305b2 0x69425d8171026a 0x774027801908fa))) (q (q (w 0x13240e1838b0136 0x170c24f84b7093a 0x32c33b840b05e6 0xb9c34c864b0baa) (w 0x1af40fd85f50432 0x8342c280250c22 0x258c1ce88608003 0x4c407e88a10146)) (q (w 0x1aa4147817102e6 0x102c23784cf096e 0x8bc012861105ce 0x406586770bea) (w 0x32c33b40018d6e 0x94308800100fa 0xae2000c20d0b0a 0x2284124804f9402)))) (q (q (q (w 0x11d423986bd0d7e 0x1adc117869b0002 0x1af415686be8003 0x193434d847508e6) (w 0x3f61f080008147 0x1f417383df03a1 0x32c33b80250c22 0xb9c33283050e6a)) (q (w 0x4106858501fa 0x3f61e285228197 0xe5c1ff83dd0f3d 0x411780fd0326) (w 0x1a6c32688090662 0x32c00088670666 0x25741ee88d88197 0x406581a70492))) (q (q (w 0x29c13c4001845e 0xf8433286870b4e 0x32e31581a7067e 0x17d406583dd0d61) (w 0x28c35b40cb8002 0x26bc18540a38196 0x27c06840cb85ce 0x32e065862a81fb)) (q (w 0x1a6c03e85b50b09 0x4d601286110c9a 0xb440d2c23b10b1 0x5c40b984d3065a) (w 0xc5a0e1c40b096e 0x34c33b80ad015e 0x70c03a8135019e 0x9430886990c96))))) (q (q (q (q (w 0x39a09ac62b05ce 0x3fc16880a903e6 0x5cc099821f020a 0x161420584b702e2) (w 0x1754515851f0153 0x184417386990c96 0x27c0678075004a 0xbf42da891481ff)) (q (w 0x2a20e8c64d0d36 0x12c0e88677010e 0x33c03a801d01fe 0x175409a809f01fa) (w 0x184417386990c96 0x18ac0518687004a 0x5ca054c5f50002 0x1afc12080fd865a))) (q (q (w 0x9430886990c96 0x1a1c31585a7014e 0x3fe173840b096e 0x8ec33b832d1175) (w 0x1af4074880b03f6 0x1c6415682b50b0a 0x192c1f0852501fe 0x1844326869b0d32)) (q (w 0x17d406586b1004a 0x18ac05485a7014e 0x102c26486870002 0x3f2065c2e70146) (w 0x1a64325826f0476 0x169c05380250c22 0x102c25b86870c56 0x54406540fd85ce)))) (q (q (q (w 0x17d400080a301fa 0x212c1ed40cb8152 0x32c0e18075019e 0x192c05485a7014e) (w 0x9430882e70d32 0x405186870c56 0xc6c40440a38bea 0x32e34d864d0153)) (q (w 0x1f4179852d08a5 0x192c198880b0cee 0x69c20584c90d32 0x1934173862b0666) (w 0x184435e81fb0d36 0x28c0658585004a 0x1a6c44285f50002 0x12a2000c0a30c9a))) (q (q (w 0x7ec0ee40a3815e 0x83c130826c815f 0x3f61f180008197 0x3f42fb83ef0001) (w 0x3f61f385748003 0x3fe2b9857d0a11 0xcc2c0847106ad 0x15d440283110b0e)) (q (w 0xfac07f85890afe 0xb7407ec0fd0aea 0x4d41ee8582826b 0x3f41ef883682a3) (w 0x4d609a8582834f 0x10240cf819b03fd 0x201c29b82050242 0x108c18083050a9e))))))) (q (q (q (q (q (q (w 0x1c5c2c484710516 0x15ec2b480010696 0x161c2bf85730afa 0x11c4401412180aa) (w 0x153c18181f10b0e 0x15c402a84710602 0x8202ac3110b0e 0x154210819b90de)) (q (w 0x48429382cd0b12 0x160407e81a70ae2 0x1c5c188830f02a2 0x1562be8573061e) (w 0x15bc0c7846f0ad9 0x8ec3ea4121804a 0xe0c090826b07fe 0x14f42a781f10886))) (q (q (w 0x15fc10483010606 0x11c402a8135034e 0xc442c380ff0b12 0x108c0cd800080ab) (w 0x3fc2c480550842 0xb340a881a70a4e 0x156188858701fa 0x131207ec34b0995)) (q (w 0x8ec3f484670776 0xabc1a283c909fe 0x23b400040ff827a 0xbfc21985d28243) (w 0x63c0c6818b052e 0x16ba09ac2490796 0x5460c7824907d2 0xa5c0a8817b0b8d)))) (q (q (q (w 0xf8c00f4151831a 0x9ac0468545029a 0x4d4124802502a2 0x7c0a18088803f) (w 0x3a200fc025026a 0x94136826f0366 0xc0a044c0f50492 0x170419c865108ea)) (q (w 0x59423384210636 0x219c04481f10366 0xcec016826d04de 0xb6124875d004a) (w 0x28418a83b303f9 0x94217896f0b5e 0xe4c01682490eba 0x71c50f8940811b))) (q (q (w 0x13c11940a181e2 0x21fa09ac2490eba 0x1d74012814d8572 0xca409a80a10492) (w 0xadc4b440a18726 0x28421a814c826b 0x7c124875d004a 0x940ec408d811a)) (q (w 0x23400f82490143 0x9b40ce80e8829b 0x7c1248025029a 0x1f4307408d811a) (w 0xf84300414d8b06 0x2342b2826c82a3 0xfa016c249005a 0x904188877700fa))))) (q (q (q (q (w 0x41c39185a3014e 0x1a0c1ef85810d4a 0x25ac0cf8885063a 0x94306843d03ea) (w 0x23635786930c8a 0x41c148853f03b9 0xfc03e83df0d4a 0x7ec1f085090cc2)) (q (w 0x1914012860d08d6 0x1c642c041658d26 0x1f1c2388a1502ca 0x19140b48627011a) (w 0xb20b2c6af0d26 0x5ee34986450a12 0x219c4cd8983076d 0x1ad423886b308ee))) (q (q (w 0x596357816502f6 0x11cc26e82ad0d69 0x1914349816507e6 0x34448a805682cb) (w 0x25a02bc025019e 0x15c42583db00b6 0xcfc2e0805b804a 0xf8428483330676)) (q (w 0x188c30c8169022a 0x188c1568165027a 0x5ee0b2813d0c32 0x4ac14b83130111) (w 0x9b41378545035e 0x5ec124802d1142 0x1942044c131004a 0x5aa0bdc65508e2)))) (q (q (q (w 0x11a20cdc0f901e6 0xe6c0c9816b0212 0x5ec0cd880b0592 0xc44187809510ce) (w 0x9c20cec0890262 0x1bf40b58193025e 0x1732097c09510ce 0x22cc27b84ef0a82)) (q (w 0x41c1b289f705d2 0xf7c2b589bb00fa 0x11ac0fa84771312 0x11cc00b41a7804a) (w 0x12c439a847e835f 0x11ac2898173052a 0x1a84356810700fa 0x6ce0128615007e))) (q (q (w 0x6cc1f582dd0301 0x203440482c10d16 0x6bc32a86bb0b12 0x1cb40d3843101e6) (w 0x59409f80d904e2 0xc6418e8025007e 0x4c4044819d025e 0xd1427d8498835f)) (q (w 0xfac04f818100ce 0x151c03e85ab0582 0x1a2c39183df101a 0x195430a85db0b12) (w 0x9435086530d46 0x74610981f1063a 0x74423983df002d 0xfc0b2813f01b2)))))) (q (q (q (q (q (w 0x2240ce812f004a 0x125a00bc1af0262 0x45c03381dd0e62 0x183c2c1814d0046) (w 0x9423586950c8e 0x45e43381a680cf 0x364160833d00ce 0x9401f8165027e)) (q (w 0x2240ce812f063a 0x19e0d781f10262 0xfc03381170671 0x4bc18c831d004a) (w 0x19e0988089033a 0x1a2c40682c10365 0x11cc35186550b12 0x4fc06c801700ce))) (q (q (w 0x674097831d02ca 0xb2a00bc1310112 0x151411b84cd0656 0xc640128267002e) (w 0x67409781af089a 0x44200bc1310112 0x9bc122815907fe 0x4bc0d7844f002e)) (q (w 0x4bc15281310112 0x19a200bc0890262 0x11cc3074067837e 0x22ca08bc0250c2a) (w 0x1de2097c4c709ea 0x77c0f981f70342 0x11ac03e812f03ba 0x41c09e86170c42)))) (q (q (q (w 0x4bc18e8570825f 0x186431188850c3e 0x4f4312825f03ea 0x4fe188803e825f) (w 0x11cc31483df025e 0x5c1e88a1504be 0x59409e80250112 0x19542398648802f)) (q (w 0x183c23a86128113 0xd2c1c6412f804a 0x44c362894282cb 0x1fb20d0c4d5033b) (w 0x1e944dd41a786d2 0x7c40e3898907be 0x65c00b802508d6 0x184a0d7c1910326))) (q (q (w 0x9b20d9c61508e2 0x11cc2c441af835e 0x7461888094837f 0x94252891f0ddd) (w 0x38c023803a83b3 0xee11b80610172 0xdf40ed84730299 0x12bc25884fb0e0a)) (q (w 0x224235803b02e2 0x27c01281d1007e 0x56c0ec888f046e 0x260413681f10222) (w 0x5c0cb8117012a 0x94113403b835e 0xc440164061805a 0x71c0ec8061035f))))) (q (q (q (q (w 0xee137803b04da 0x18635684730d4d 0x9c4218824503b1 0x71e04a81c9018a) (w 0x92439241d18076 0xec01281d103b3 0xec01281d883a3 0x724391871283b3)) (q (w 0x15c023809683b7 0xc4418e80cf0686 0x2540b48025036e 0x7cc09381bc83e7) (w 0x10c407981db0456 0x5840ec80950112 0x72401281d104ce 0x8ac09341d18076))) (q (q (w 0x1004093c1bb037a 0xec0e4802503ea 0x91439241bb83a2 0xec0e4802502d6) (w 0x19441541db8376 0xf7c2938025115a 0x6ce01281b283e7 0x25c1f081c50041)) (q (w 0x25ec06780d1003a 0x7cc114822b036e 0xf7c293803b004a 0x49c0dd81d103b6) (w 0x49e01d81c9004a 0x7d41ef81a11375 0x26240b5899b034e 0x49c13381610326)))) (q (q (q (w 0xec0e48017004a 0x44a01dc1d903a2 0x67c11084d10e42 0x58623587b2824f) (w 0x5ae09389290001 0x9c443481b304be 0x149c11d803b002e 0x5ac0d941a186d6)) (q (w 0xdac293803b002e 0x18141fc815082d7 0x185446b88850b22 0x23409386090bfe) (w 0x940b581f50426 0x49e11d83f3002e 0x95c1f0831100b5 0x188c1098885057e))) (q (q (w 0x734093825f0c32 0x49e13881a102d2 0x1c140ee807d027d 0x5d4012846b0962) (w 0x84c26f856b020e 0x914012846b042a 0x49c13881f10486 0x79c14e416b802e)) (q (w 0xf6c06780d3017a 0x12c438281dd00ea 0x25ec1f0892902ea 0x5ac0d98109020e) (w 0x91c122827103e2 0x11ac1b58527024e 0x42601d801702d2 0x49e35684710d55)))))))) (q (q (q (q (q (q (q (w 0xf7c4dd416b87be 0x914121816b08ee 0xffc1ca89ba8343 0x13142d083bb04ae) (w 0x207c1f0865f07f2 0x1a0411084d10fd2 0x19043528885033e 0x1a3c35686250c16)) (q (w 0x5c01281f507be 0x5ac08481a10476 0x14d2084c26f0212 0x9b411d825305be) (w 0x26ec10786a50c4a 0x190444281910326 0xedc1ef868f0212 0x64c0b5c9bb041e))) (q (q (w 0x68608483df0322 0x94c2fd84c30b21 0x1e54136823b0486 0x18344c48885041e) (w 0x68408386090bfe 0x68601283df0212 0xeb430282af02a1 0x17fc30682d3110a)) (q (w 0x5460fa80250c12 0x260c04683b70c4d 0x17744fb408d9336 0x69e1b282a5135a) (w 0x176c15f84550aa9 0xe0c1f081a70196 0x7d41a5819d0752 0x11ac0b784af0fde)))) (q (q (q (w 0x1fbc0a8808d02d6 0xf7c0d0816f095e 0x6440c983f308d6 0x1aca046c0170212) (w 0xfa065c6b508e2 0xd2c14880010042 0xc8415785dd0502 0x107c0004151804a)) (q (w 0x12f4170834b02d7 0xcc4405803f006e 0xf84033815104a2 0x1fbc39a880709ce) (w 0x44c25784b1096a 0xec0128527024e 0x66c0d9817b002e 0x23406581090322))) (q (q (w 0xf84319406787be 0x1424016805a811b 0x2340b485c107c2 0x19c19f83330676) (w 0x2341f0865c811b 0x41c1a588de811b 0x30406840cb88d6 0x1c006804b0183)) (q (w 0xb413781910022 0x101c199833f0042 0x2062084c75d02d2 0x266c15f8521055e) (w 0xb341fd81088227 0x4261378067011a 0x186407fc0a701fd 0x18ec2ca81531142))))) (q (q (q (q (w 0xec0b4800f0c8a 0x1424093c08d00ce 0xcfc467805b08be 0xec46c8113059a) (w 0xd9c1dd83d302d2 0x19c1998067011a 0x10dc10d826c80b7 0x16c033839308ce)) (q (w 0x3fc4fb405b8212 0xafc46d83330a9a 0x96c12c82551336 0x19c1c9805b0492) (w 0x82c38b405b811a 0xccc2a68159024e 0x64c07980ef0726 0x9bc033825b00b6))) (q (q (w 0x228202dc05b0326 0x354000406790fa 0x3be10884d6811b 0x85c02c835b0e31) (w 0x4ac02d80250192 0x19c13681cf089a 0x5a43ae826f0566 0x9b202cc05b0076)) (q (w 0x1aba033c05b0222 0x25207fc6b508e6 0x16c02c826d089a 0x44e02d82108213) (w 0x118406583f50c51 0x105c083800100da 0x6041f5852700c2 0x9b40f881090226)))) (q (q (q (w 0x201c033815b0466 0x11ac0b884b10e0a 0x3fc08b803b002e 0x166137805b00b2) (w 0x1841f581130301 0x19e02d8117020e 0xc4036c4730d09 0x5aa018c0ff055e)) (q (w 0x32e1708349080a 0x2184410841f0461 0xc40c083eb0a4e 0x9d417080cb075a) (w 0x45c01d81690542 0x1cd425787ef01fe 0x12c40128311007e 0x9c400b846b02ea))) (q (q (w 0xc6404487911012 0xc602d809500ce 0x940a6807d037d 0x7c401840cb822e) (w 0xc4401f80cb03ba 0x16c08b8095004a 0x11ac0ba84b10e0a 0x25418e8067002e)) (q (w 0x15643e0403180b6 0x67c47940678ef6 0x11ac0b840cb8002 0x29c19986048213) (w 0x8840cf8591004a 0x44e0008025044a 0x424257870912a2 0xec00b821300ce)))))) (q (q (q (q (q (w 0x96c124823b00b6 0x19e1f580590062 0x26cc464877b0195 0x942358067057e) (w 0x92411d803b002e 0x164018825504b2 0x32e00b810880cf 0x18941d483f51285)) (q (w 0x18a431385fb059e 0x1c243f788070226 0x406584af0962 0x9403385270ef6) (w 0x8ec02d803b002e 0x164018825b0492 0xee0538128802f 0x1c401d853509b9))) (q (q (w 0xc4124811504b6 0x16c00b80590476 0x3cc07b80c8802f 0x954064403181f2) (w 0x8440c0405984b2 0x3cc07b843080b7 0xe84060406781f2 0x18a4239862e8183)) (q (w 0xa4417480388193 0x18ec09f846b00fa 0x18cc199819f020e 0xf9c04480010c82) (w 0x1d6c1ee841f07ca 0x9f413f80170c32 0xe601285ff0026 0xe41ee81af0111)))) (q (q (q (w 0x1a2a01cc573002e 0xf9c02d406d80da 0xd8c156405b802e 0xab2065c025062a) (w 0x1e42084c05b0072 0x67c05387db03e2 0xa5c15f81070476 0x1d7433f868f02ce)) (q (w 0xa2407980f70c12 0x32c000810901f2 0x5c012805b07ca 0xccc033405b8072) (w 0xf7401c805b110a 0xf7400b4039802e 0x32e01c809500b7 0x9ba084c4750b05))) (q (q (w 0x16c292411384aa 0x44e065811302d2 0x194423a855f0c91 0xf9400b4127873e) (w 0x44c02c80e88253 0x44e02d80250072 0x5c08983dd0129 0x4242c341138072)) (q (w 0x1a7401480da8213 0x1c140ee81fb0c9e 0x4bc083811f08d6 0x5ca06dc1330276) (w 0x41c06d84b108d6 0x58411240db825e 0x13b4083877701b6 0xec11d812f0252))))) (q (q (q (q (w 0x940748249022a 0x44c07881b500e2 0x28ba06dc0cb0072 0xf9c14f829305e2) (w 0x447a87ea8257 0x1f401f80d30256 0x45401d80db00ea 0x11ac074823b0492)) (q (w 0x13b40838017004a 0x6d4038812f0252 0xe408980f10196 0x5c01c83dd0212) (w 0xc438c80948073 0x5e00b81270072 0x5a018c19312f5 0x5e01c831d00b6))) (q (q (w 0xe61f783e301dd 0xee23580170036 0x16e23580170a19 0x11ac00b87490035) (w 0x27dc134816680e3 0xc6401f833300fa 0xa5c15f88c90622 0x35410780010ad6)) (q (w 0x2604038826f04da 0x5c00d878f004a 0xfa401d839308d6 0x1c623580170036) (w 0x11ac00b83e90035 0x1643c882ac812b 0x63c0c68267004e 0x95423580170036)))) (q (q (q (w 0x65c4a7402780e2 0x123c3f582230002 0x27dc05383450a06 0x236c11d84630666) (w 0x2544cd80fb04b6 0x5c00d83ef135a 0x1c412c825508d6 0x16401380c480b3)) (q (w 0x11ac00b801b0072 0x16c062812e804f 0x9401388c9031a 0x96423580170036) (w 0x6a013c07104aa 0xe4c235801712b2 0xe60388249004e 0x9c01c83e30229))) (q (q (w 0x5c00d80710492 0x213c000402788d6 0x16620b80008073 0x842038c31d0075) (w 0x11ac00b801b031e 0x6c0c780490302 0x256013846b002e 0x34417c88091095)) (q (w 0x90c1888319012a 0x10c408888d504da 0x6340c5808900ce 0x5c00d8025031e) (w 0x1c401d802708d6 0x624491811c80e3 0x5c00d80c5004a 0x92a04ac03b08d6))))))) (q (q (q (q (q (q (w 0x107c03080010522 0x22c01f83ed0a96 0x71c08b807500be 0x940f883ef0302) (w 0x3ac13782450192 0x44404a80450082 0x11ac00b801b04e2 0x2064c0270112)) (q (w 0x107c03080ff068e 0xfc1f683e90a96 0x2dc031806d0622 0x10407580c9019e) (w 0x6040888095008a 0x9bc0e383ef04e2 0x5c00d80250112 0x1c401d802708d6))) (q (q (w 0x11ac00b801b07c6 0x34c48a80c080c3 0xc7401282530486 0x57413740638076) (w 0x9c02d82710222 0x2ec254405b80c2 0x9b4198806280db 0x1840c686d102f2)) (q (w 0x224406818b0222 0x63c01d831100ce 0x11ac00b801b00b6 0x5f43574017804e) (w 0xee1788000804f 0x202dc4330001 0x10640004061882a 0x19e200843880c7)))) (q (q (q (w 0x6f2038c6e70001 0x10bc00040898802 0x2ee00b8448812b 0x1172060c2f50001) (w 0x5c22d40c9802e 0x35600b82d08197 0xc0206dc01705e5 0x5c18140ef802e)) (q (w 0x3ee00b840a81e3 0xc1a07fc0170609 0x5c1844109802e 0x44e00b830c8223) (w 0xc9208ac0170a29 0x1ca40004117802e 0x49e00b8542823b 0x23c2094c8ef0001))) (q (q (w 0x1004445412b8802 0x4ce00b836e825f 0x209dc8d30001 0x25bc000413f8ef6) (w 0x566200896282a3 0x27aa01ec03d0001 0x104c000415b802e 0x2714000415d802e)) (q (w 0x5ae00b83a282c3 0x11b20b7c9e10001 0x5c1ae4171802e 0x5e600b846e82eb) (w 0x21fa0bdc017087d 0x5c240417d8802 0x62620081d68303 0x22fa0c6c4010919))))) (q (q (q (q (w 0x100450c4191802e 0x66e20089268327 0x20cec40103cd 0x8400041a183ca) (w 0x69e00b81e88043 0x20d7c017040d 0x14c00041b386b6 0x6d610e800080a7)) (q (w 0x256a0dbc01705ad 0x278c00041bb8802 0x6fe2008544837b 0x20e2c0170ac1) (w 0x5c2d641c7921e 0x43600b810c8393 0x52a0e6c0170499 0x1004047414b8802))) (q (q (w 0x73e20083b8811f 0x8020e8c40110e9 0x5c19141d78802 0x76e00b885683b3) (w 0x20eec0170b85 0x7ac00041e58576 0x7a600b81ec83cf 0x17920e1c0170385)) (q (w 0x20ac00041eb8802 0x5e00b844083db 0x34a000c10f0001 0x51a087c0450122) (w 0x344020804911ee 0x442020c3e3021e 0x27c024c2e50aa6 0x1e1c1f480150ed6)))) (q (q (q (w 0x2d408780b907de 0xec15e40418082 0x7d64af873a83e7 0x29c120816b0449) (w 0x7de21080ca82d7 0x73630681cd0c01 0x189c31289430bf5 0x7fe0cf81d883fb)) (q (w 0x806031842101e1 0x1422102c0a7036d 0x1042103c5ff0c12 0x18540d2c28b034a) (w 0x4641888613040e 0x436098810c840f 0x181401682050bf5 0x81c01f81190b22))) (q (q (w 0x17fc442420b8666 0x13d445986050c12 0x81c01f81190222 0x181428581b6841b) (w 0x83403a880d0662 0x81c01f85ff0c12 0x69430942078232 0x82c30a8207034b)) (q (w 0x18242da42078232 0x1cd407f420b8bfe 0x69430a420d9166 0x17fc304833f0e46) (w 0x1820d2c2070232 0x91c09d420785c2 0x33c2d98075041a 0xcc46580b1008e)))))) (q (q (q (q (q (w 0x2ac0ad4047859a 0x124c25c87b70346 0x26c215802900d6 0x125c2fe85b101e2) (w 0xfdc00b402981de 0x23544c4860f03c2 0x16c401481f104e2 0x14f429480c30bfa)) (q (w 0x26a014c0ef0a9e 0x39c0f8849500d6 0x8ec11e823f04da 0x9d417182eb0052) (w 0x16c4303820d0056 0x13d407784970186 0x1f4c45540298222 0x184c0148075019e))) (q (q (w 0xb34019803f0ade 0xa419f86148053 0xa601f80470bf6 0x254c01483350c09) (w 0xa02014c5ff0c12 0x139c27a80370896 0xa440e4811100f6 0x181c4a982e5007e)) (q (w 0x15bc2ff86090b62 0x18041f2860b0c0a 0x25b401f402b8052 0xb74307895307be) (w 0xabc08884e70502 0x181401581190c1a 0xa430085ff0c12 0x1824391820b066a)))) (q (q (q (w 0x27c0c040298bfe 0xce36981128057 0x582023c3e70041 0x4a409081a100ba) (w 0x17fc304898a80d7 0x26e05c812a80f7 0x9b2055c2dd11c1 0x1c4a061c025037e)) (q (w 0x2442073c26d03a6 0x3dc07980f90412 0x4661f7801a81e3 0x26ec01281790c11) (w 0x3e407b80f307be 0x26ea090c3e30bda 0x3cc07c83eb02f2 0x464012860901ee))) (q (q (w 0x1a5c066802501e2 0x67c3dd40cd8242 0x3ce09e81a681e3 0x1c6207bc0cd0519) (w 0x33440540f9819a 0x4a6066880c8243 0x420adc0cd0b81 0x3340064011819a)) (q (w 0x1e0668006801b 0x1fda0c0c0cd0559 0x3344b041a1819a 0x6fe06682a28347) (w 0x1c8a0b0c0cd02c1 0x33436841d3819a 0x826066895283c3 0x16d20dec0cd0379))))) (q (q (q (q (w 0x33415c420b819a 0x7be06681ee841f 0xb12054c0cd0151 0x3344424211819a) (w 0x13e066804e8427 0x1aa10ac0cd0a11 0x3344c5406b819a 0x2be03e80ae819b)) (q (w 0x7c4136823b002d 0x9dc0198374802f 0x146a019c10704e6 0x18fc1f185e104c6) (w 0x86613b827307be 0x191a019c2630065 0xfac318821905ba 0xce2f080330c7e))) (q (q (w 0xca10dc2dd0c61 0x864323821b07de 0xcc01285fc8067 0x84c19a82fa8067) (w 0x2ea10cc18f004a 0x221c2e440bb870a 0x44206ec0d701ba 0xcc378421b85ca)) (q (w 0x13e41a5810c843b 0x14ea086c2e50276 0x7dc031421f85ca 0x1224009812883ef) (w 0x3ba094c0c1016e 0x304100422185ca 0x160c0fd82e50d72 0x2dc067808100ba)))) (q (q (q (w 0x9430781290d72 0x2c05b85388103 0x4c002896900ca 0x462060c0b70016) (w 0x1abc353817113ca 0xcbc1538081056e 0xfac17280b700ca 0x14740b240c18182)) (q (w 0x56425086a70046 0x32c35c83c3084e 0x5f411d84110192 0x17444708153023e) (w 0x6c077854f0d2a 0x44c36986af0d76 0xfac353402385ca 0x2c0118245021a))) (q (q (w 0x2dc15b86af0102 0x238c04783290ee6 0x1224002800b0026 0x6b419782a70362) (w 0x19405b82b70182 0x1c8410f40238102 0x4c09a408f8226 0x19400582bd000a)) (q (w 0x8c15e83e9016e 0x8e05b80650016 0x44a060c05f0ef9 0x23a086c2e50f7a) (w 0x6c4f2808f85ca 0xb9405b80c1056e 0xb94084411f87de 0x4bc01187a88213))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c0b88131111e 0xa9c357800b07d6 0xadc1f7811f065e 0xb9404080b70182) (w 0x2041998066823f 0x2dc11a81ad0046 0x4c40b4821e8253 0xb9408987210fea)) (q (w 0x6c45e82bc826b 0x2dc08f800b026a 0x8a05bc0c105ca 0x20409480b7025e) (w 0x36c10986b88047 0x160c00988e90cea 0x28c4307819f126e 0xb9404080230c52))) (q (q (w 0x20600980f88047 0x112c251810b13e1 0x8740f286a70eb2 0xd1415882a90d5e) (w 0xb8c28086d30372 0x8140d781110226 0x13433183130cea 0x27c34286950ba2)) (q (w 0x8c00281830c52 0x183c3b080ad0b4a 0x2de1728033004a 0x27c0bd83e713c9) (w 0xb9400d86290482 0x2dc0a780f90d76 0x169400281830026 0x6da056c761015a)))) (q (q (q (w 0xb940ea40b785ca 0xb9407d84b70232 0x304012860e8183 0xd3c2ee40c187d6) (w 0x8743ac81410946 0xb8c1f286af05b6 0x93c13a81c90086 0x198c34a85d11166)) (q (w 0x44c3f4811109ea 0x53417280330d0a 0xcec0c640db8cea 0x48435c81fb0042) (w 0x160c00982e50622 0x183c01180c1015a 0x2b402680db004a 0x13601280230182))) (q (q (w 0x2b61728107015d 0x17c09d823b03ed 0x2d43b286bb019e 0x13d4459804d0c52) (w 0x19d407781110a9e 0x1a1406788f700ea 0x13431480b50046 0x4c002889905ca)) (q (w 0x13431480b50016 0x2e1728172800b 0x77a026c2e502d9 0xb9406a405f85ca) (w 0x35617280fa8183 0x44a06dc2e501fd 0xb9408a40ef85ca 0x3fe01984e081f7))))) (q (q (q (q (w 0x49a088c0330f6d 0xb9400d411385ca 0x456019835e8037 0x57208cc2e50821) (w 0xb940c4411f85ca 0x49e17281e28243 0x6ba094c2e50395 0xb940e4412f85ca)) (q (w 0x4ee17281dc826b 0x48a0a7c2e503d1 0xb940e1412385ca 0xb9416340338066) (w 0x596172820c82bb 0x2ba0b6c2e50399 0x65c06040af85ca 0x3a601280e882e3))) (q (q (w 0xbe20b9c0250eb5 0x9417d4189804a 0x86c2018352831b 0x7ec03e813b0182) (w 0x3bc390800a8277 0x6be2108206835b 0x32611f81570191 0x20c41238211046d)) (q (w 0x7ec2ba41b18162 0x44423d41b78cce 0x23e098808e8223 0x2cc0bd82410a09) (w 0xccc38687f9013e 0x9f4463870f0262 0x86a059c0e104f6 0x16e2098c2910ab6)))) (q (q (q (w 0x10c049417b80fe 0x154430741c38b06 0x72e3fc84448393 0xa6a0e6c1fb024d) (w 0x48c2d241d5850a 0x38c01c41238b56 0x1e54005403981ca 0x38e24280fe8017)) (q (w 0x1fd207fc1790035 0x3b401c41cb8396 0x27a43c2899a8073 0x50c00d41dd8062) (w 0x1814089860a8287 0xfa400d41138c02 0x5941c7865883bf 0x44c06d807d0e6a))) (q (q (w 0x964046826e8227 0xae11d802a811b 0x4243d881c903ad 0x35425b815c82cb) (w 0x36406b804c82bb 0x35e0ba869c809b 0x6a06cc3e30035 0xf0c1d4417587da)) (q (w 0x82c2bf41398272 0x5ac2cb41c98b42 0x108c34441d78cc2 0x75a0f1c4090d16) (w 0x75e3a584fb0e12 0x9940f2c17f1375 0x5fc4d641e991a2 0x7160e2801a83ef)))))) (q (q (q (q (q (w 0x197c33381b70175 0x2bc31640bb8cc6 0x6320dbc1070ae2 0x734316418d831e) (w 0x63e31286290ae2 0x73632c81d70cd1 0x9b20ebc3ef0035 0x27c11d80cf0532)) (q (w 0x1460cf81ff00a2 0x1d4136802b019d 0x67c230805f03e2 0x941f781c483ff) (w 0xf9c100c0d5096e 0x71c0328172840b 0xfac1024065827e 0x16440538372827f))) (q (q (w 0x13ac4998582838f 0x41c0ff40238046 0x7fa102c4d90e1e 0x1324012861f0f2a) (w 0x24240f1420781aa 0xac0dd41e3833e 0x1b43a485af09ca 0x109c0a081108057)) (q (w 0xac334806f0272 0x1024206842105da 0x40c08581cf0036 0x67c02881ff0696) (w 0x186c32f865b0b76 0x14dc06a848f0992 0x21408487ef01b6 0x16c04380e88057)))) (q (q (q (w 0x18c19b81bf03ce 0x9401d88e902e6 0x21e4f481f680b7 0x312081c9e903c9) (w 0xebc0a889b3036a 0x2344c740c580ca 0x19404a80c506ee 0x236079801a80cb)) (q (w 0x27a41f182bf1376 0x186a04ac7850062 0x28b437940c5839a 0x2044086410b84ba) (w 0x4461f7801b07d6 0x26ea09cc13d01b1 0x7fc0838641028a 0xfa41f3801b12a2))) (q (q (w 0x64c4f480d50992 0x49c3248214827b 0x50609e805503f6 0x8520a2c1d50429) (w 0x5060a281410c82 0x88429e81250175 0x13d410382e9004a 0xf9c00d83330436)) (q (w 0x4f40a0808507d2 0x4f402d8046827b 0x40e3a4810280b7 0x4f401281b301f1) (w 0x35c0bd8134827b 0x122c09882c30562 0x37404280bb0522 0x13d429e88070176))))) (q (q (q (q (w 0x21410d822101b6 0x6422581b881bb 0x14042648125015e 0x197c10d80d509ea) (w 0x15fc355868105be 0x37431285c90d1a 0xf9c199833f027a 0x66012805b010a)) (q (w 0xb5400780130409 0x27340ff405b81f2 0x35424784c900a2 0x132402d818f00a3) (w 0x16e1f7801b01aa 0x2be30c81110c89 0x3a410a84630239 0x16c00080af01f2))) (q (q (w 0x42a02dc5270666 0x58c24340818102 0x1d240bf80871336 0x1444a840af8206) (w 0x2140b280af0036 0x201c4f4833f0102 0xccc02d802501b6 0x2be1a286a48103)) (q (w 0x1894316838503f9 0x201c01280510c52 0xefc0b340dd81b6 0x18ec3198645055e) (w 0x492081c2830c32 0x59405d820305d2 0x2040818215010a 0x86c28084f50666)))) (q (q (q (w 0x36c40382210a7a 0x82040c05b004a 0x40e02d80810666 0x1d240bf80ab010d) (w 0x6b4083811a810f 0x12dc043801b12a2 0x24c2c0408781aa 0x24c03485788157)) (q (w 0x2ba034c2910156 0x1a4049c68105be 0x21404380bb031e 0x419f83330206) (w 0x140429e805b0102 0x86c11084e709ea 0xfa407f40198032 0x6cc10281de80b7))) (q (q (w 0x604004800f0026 0x1a601280d50992 0x19140cf81ab0109 0x1864320863b03aa) (w 0x14dc03283330302 0x6421e806901b6 0x186c1c288628033 0x19631486250c5a)) (q (w 0x1a605d82dd0385 0x16e02d83e702a9 0x18b436081170d11 0x31c07886ac8103) (w 0x8a043c6250d56 0x26403689331272 0x8040aa893701fe 0x1b408789388047))))))) (q (q (q (q (q (q (w 0x3740cf801b0336 0x149c03588e912a2 0x9410080db0a6e 0x1ac034808480d7) (w 0x88429e821b09ea 0x1a0a011c0230402 0x189c35986b50682 0x58c0f1862c80d7)) (q (w 0x594035802b0696 0x49a015c085004a 0x17e400bc3bd002e 0x1ae110854f0a52) (w 0x13ac0b580a30b49 0x1431486850d76 0x1403589a2800b 0x86c280893302be))) (q (q (w 0x8842a780d5091e 0x9c431866080d7 0x6c0328107021a 0x8c06d880700d6) (w 0x9e1008313010a 0x115c2d081e90035 0x197c35286ad02d6 0x9c31286a70d02)) (q (w 0x354247821b0a02 0x4243f782210a9e 0x482013c0230402 0x824091808103f6) (w 0x123c10d850100aa 0x156110854f01aa 0x154042802b010d 0x80406d8537100e)))) (q (q (q (w 0x82015c0270046 0x8e01580230402 0x88429e820100d1 0x13d40118085004e) (w 0x5c32240238436 0x192432886410caa 0x884294854f0046 0xca011c01900b6)) (q (w 0x15c00d807d013e 0x11340734027810a 0x149c272817300b2 0xce1f7815c8057) (w 0x1a94356816b0b41 0xcc08387950c4a 0x940e983ef0036 0x354247821b0a02))) (q (q (w 0x84c02d82210a9e 0x168c2eb86828067 0xef40c840558d6a 0x344425818880cb) (w 0x11416e800480d3 0x74c06288af00d2 0xc7418881790036 0x354247821b0a02)) (q (w 0x16c08482210a9e 0x26ea002c0330426 0x6c2168265079e 0x1ab40b584570b42) (w 0x1a9c340865f0d4a 0x84c01980050c4a 0x354247821b0a02 0x4243f782210a9e))))) (q (q (q (q (w 0xb74319400580b6 0x1914079801b07de 0x1430c86490c82 0x1600c802300b6) (w 0x4d404a807d0ae1 0x160200cc61b0c4e 0x774011c6b3015a 0x354264801901e6)) (q (w 0x24a00cc3e30036 0x64312865f067e 0xf84042821b0a02 0x141ee82150666) (w 0xf8c04686448033 0xce30c864107ba 0x1200cc0050032 0x8640e2405b87ba))) (q (q (w 0x9406a84b70152 0x1ae0a7862680d3 0x32415482e30229 0x29c09983790322) (w 0x43435a85a30d06 0x41c189808500d6 0x82c1f180c50036 0x86c280810907e6)) (q (w 0x8842a780d5091e 0x712040c06907c2 0x35425b8209031a 0x4340114087804a) (w 0x3542648107036e 0x204043808501b2 0x8241f180268047 0x5ac0e485a10132)))) (q (q (q (w 0x1a3435286ad0d02 0x153c03480230c4a 0x3541108501091e 0x1402d83e10436) (w 0x6600280330032 0x106a011c06b0c49 0x66425380cb05c6 0x1541a8824106f2)) (q (w 0x12f435a85a30d06 0x8c04980f300a2 0x123c2a78807018a 0x424280801b010a) (w 0xc4406a822101b6 0xf84109821b07c6 0xe4c21e83dd03a6 0x1600280190066))) (q (q (w 0x11400d401987ca 0x9e0b4804a8047 0x6a019c16902a5 0x62c00d4045830a) (w 0x1460b481948097 0x6a02ac12b0035 0x24cc00d405b8342 0x1ae254801a80d3)) (q (w 0x14a040c1690f51 0x5a4050405382d2 0x15e0b48056810b 0x6a03cc0790035) (w 0x37c00d40418082 0x23604d801a810f 0x23a00fc01f0035 0x24c400d408f82d2)))))) (q (q (q (q (q (w 0x1b6036801a8127 0x1200dc3cf0035 0x2664a8809587d6 0x26e06a84b7030d) (w 0x25404d89f5115d 0x5d404c80d5096e 0x141ef8019000a 0x183c1f388b6800b)) (q (w 0x661ee8005004a 0x22da04ac0250349 0x14012860f03ae 0x3a405385568133) (w 0x17fc19980f90c0a 0x9430680290b22 0x6404a80010132 0x601280050bf6))) (q (q (w 0x183c00080650c29 0x183401485910bf6 0x9400c82210a9e 0x55c0e04001800a) (w 0x5b401b81d90a6a 0xf440868101014e 0xccc06c803f0c0a 0x17fc30385fb042a)) (q (w 0x13d430680290b22 0x180406a848f0436 0x15a01bc005004a 0x181404f80a900f6) (w 0x185406c816b05de 0x25400083e1006e 0x3542a78501091e 0x6430682210436)))) (q (q (q (w 0xa42c885ff0bf6 0x601280050c16 0x9400085ff0301 0x29c2554037800a) (w 0x254300802b0c0a 0xa42c885fb0482 0x183430780370c2a 0x401280050032)) (q (w 0x75c0e386048057 0x17ec01b802b0426 0x9400280290bfe 0x1812015c0190002) (w 0x180430a813907f2 0xac1f083930426 0x17ec00080190c1a 0x1401485910bfe))) (q (q (w 0x4fc45b4001804a 0xf7c01280050c1e 0x41402f40018002 0x7ac15e400580fe) (w 0x438a823900aa 0xa612180008033 0x2015c1490001 0x2f4000403780e2)) (q (w 0x17e05c800080ab 0x2032c22b0001 0x2d400040718162 0x256119800080ff) (w 0x204cc2390001 0x924000409b8286 0x28e12280008143 0x2053c22d0001))))) (q (q (q (q (w 0x1dac00040ab8b66 0x2be3b18000815b 0x2058c5470001 0x223c00040b590ce) (w 0x2ee47b80008173 0x205ec0bf0001 0x60c00040bf8352 0x31e0d88000818b)) (q (w 0x2040c0810001 0x5f4000405380a6 0x32e0a580008193 0x206ec8c70001) (w 0xb400040df83a2 0x39e1528000805b 0x203cc0790001 0x21c00040418082))) (q (q (w 0x2360468000810f 0x2074c74f0001 0x7c00040c38186 0x60e58000803f) (w 0x252078c03b03d9 0x80c34240f38476 0x1243c340f98cb2 0x1fc02f809f015a)) (q (w 0x40601488ce81ff 0x16e032805b04dd 0x26c073801b03c1 0x6ec022890c8137) (w 0x1040eb8019057a 0x660ef808d00aa 0x24c07f807f0029 0xba413a8075019e)))) (q (q (q (w 0xfc04381d701f2 0x3bc369821b09ea 0x36400c804103be 0x139401181468033) (w 0x77c02a806d01a2 0x8c04b404583ae 0x1b602080cf01a2 0x262022c0d90089)) (q (w 0xc7c01b80af00f2 0x34406382870046 0x8e020801f010e 0x2bc034806b028d) (w 0x11400c802280d7 0x3b441781bc8047 0x104034807981d6 0xa72034c07f00be))) (q (q (w 0x640348041003e 0x660118071008a 0x26c03680b10021 0x6403580e70036) (w 0x176a008c0d903ae 0x266c47089ad01fa 0x9ba011c9f71376 0x8e01180a30096)) (q (w 0x1fa4011805b02dd 0x6c06c81d701de 0x1fc020801f01ce 0x640ef852700aa) (w 0x460ba80250022 0x4200cc1f102e1 0x20042ed401b811e 0x19c228401f9336)))))))) (q (q (q (q (q (q (w 0x11607080de8047 0x344067801d004d 0x22407a8032804f 0x112019c08101be) (w 0x17404040458196 0xcc01a80de8097 0x6e00d80988067 0x18142bc813b0d11)) (q (w 0x11402e801a806b 0x33c068801d004a 0x33c04580328037 0x6c008802501a2) (w 0x25c48a804a80b7 0x94008801b00b6 0x6e06780d1003a 0x2bc02280250065))) (q (q (w 0x33c068801d0036 0x5200dc011004a 0x5603f805f01fe 0x15e2019c2150059) (w 0xc4401f81130ac6 0x11610d8501004a 0x6c02a809f07ca 0x28c02780c88097)) (q (w 0x27c0228159000e 0x94025801501ce 0x11600d80550066 0x3b410b83dd0f85) (w 0x1fc02f8011105e 0x12e02280250036 0x16e048819d01a5 0x3da02ec055063e)))) (q (q (q (w 0x174025406780ee 0x1c402a8033050e 0x19a025c0450036 0xcc0228071050e) (w 0x5402d801b00aa 0x11600d80550096 0x8ec08c404b863a 0x38438680bf0192)) (q (w 0x9400d807f00be 0x12c01980450202 0x28c01580c88067 0x20c039809d03de) (w 0x6c03f80710066 0xae0228101004a 0x7bc051820f0185 0x540418073013a))) (q (q (w 0x1c402281010056 0xf9c00ac01b00fe 0xce1f080148057 0x2840c083e10109) (w 0x13a022c0150022 0x144429404b814e 0x3ac41780c5003e 0x8842a7807f00be)) (q (w 0x8a00fc01b0022 0x1c138812d01ce 0x7c06480a30346 0x39c012801507ce) (w 0x541f0801b0096 0x158c01a4023808a 0x1f4c2808091007e 0xac014801f0436))))) (q (q (q (q (w 0x8c0128033010a 0x15404f8011008a 0xfa00fc0150036 0x2b40128313016e) (w 0x27c00a801f05aa 0x2cc00040158036 0x2ec0b080bd0122 0x7ca000c0550076)) (q (w 0x6e02a80b9007a 0x7e0a6807d0a31 0x600a8001008d 0x4402a83e700ad) (w 0x2840784023853a 0x47a00dc0150036 0x2164060402981e6 0x264c014819700ca))) (q (q (w 0x154025800b049e 0x7c39a8721013e 0xfc06d80ef00ae 0xf9c1ee8311005a) (w 0x54012801107ca 0x4402a8056803f 0x14a015c31107d6 0x33c0688915003a)) (q (w 0x7601280150022 0x6613680190129 0xce2ba80490af1 0x1941be802906fd) (w 0xcc03e80190476 0x7404f804b02be 0x4242a784fb0056 0xc44016803f0442)))) (q (q (q (w 0x5401283df07d6 0xcc2c04029803e 0x6403a807d0fa6 0x12c0b78065006e) (w 0x27c02f805500fe 0x149c188803f003a 0x54012801f0052 0xfac06680208033)) (q (w 0x6c010401f802a 0xe200dc527002a 0x6c074821506da 0x5405d801f0002) (w 0x15414e40018032 0x31c011401b803a 0x64000801f805a 0x401680c70036))) (q (q (w 0xfac15540018032 0x66012800107be 0x54000807b0041 0xdb4055401b804a) (w 0x9405d801b059a 0xf74306401b8002 0x181416e82af0c1e 0x4402b80550262)) (q (w 0x6c01f80190c16 0x8600080250c02 0x27c09481af025d 0x149c00e86050c1e) (w 0xf9c10983e10c1a 0xb430a8019002a 0x8401280010036 0x7e00d801f003b)))))) (q (q (q (q (w 0x183c294854f002d 0x7c30683e10442 0x1854010801d0c26 0x64305801b005a) (w 0x1e2000c0250002 0x5e00a805f00aa 0xaaa00cc0a90001 0x10ac071401b804a)) (q (w 0x7e40ed8177026e 0x16ec330889500de 0x132416e86670cd2 0x4243a587ef01aa) (w 0x4406d86c701ae 0x65c1f2815b0582 0x10ec030834900c6 0xb417b831d0202))) (q (q (w 0x5418980af0032 0x3ea00ec01b0002 0x1abc3318345014a 0x742e886850b4a) (w 0x18c0cb801b000a 0x86c280803f07ca 0x40421d80d50992 0x1b1c06b80af05ee)) (q (w 0xc74012801101b6 0xc4c016815b0582 0x400a80c70032 0x140bc89a0800b) (w 0xbc0bd401b8022 0x10c19381a7049e 0x139c026801b0d4e 0x1b1c06b821b09ea)))) (q (q (q (w 0x2c0ad82c101b6 0xfc06a84b70032 0xc7400280250626 0x9415580110002) (w 0x1c00b8026800b 0x1401880b5001a 0xc4c05781010022 0x153402c40058002)) (q (w 0xdc07080e5012a 0xc7400282d501d2 0x600a8001015e 0x9f400040058012) (w 0x260078000800f 0x2005c0130001 0x252c319400d84f6 0x2400080050016))) (q (q (w 0x4c40ba8640801f 0x1902008c63b055e 0x3c0fa83df02f2 0x1400580090002) (w 0x4c41ef8640800b 0x18ec15780050c6e 0x18cc1ee864501ba 0x340038001001e)) (q (w 0x18dc06e8010800b 0xf7432280050082 0x1c000800f0c66 0x1e1668005801a) (w 0x17fa004c3eb0009 0x2432081790006 0x12000c0070002 0x103ae))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h79 h95 h96 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1421 96),Z2912,Z4038⟩,⟨(R u79 Z539 79),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3326,Z4127⟩,⟨Z924,(R (R Z2191 u44 44) u59 59),Z3739,Z924⟩,⟨(R u119 Z1165 119),(R Z2644 u123 123),Z3935,(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1469 u61 61),Z2965,Z4057⟩,⟨Z624,Z1796,Z3488,Z4151⟩,⟨(R u18 Z972 18),Z2276,Z3803,(R u18 Z972 18)⟩,⟨Z1251,Z2707,Z3955,Z1251⟩⟩,⟨⟨(R u79 Z340 79),Z1510,Z3086,Z4092⟩,⟨Z669,Z1905,Z3574,Z4167⟩,⟨Z1043,(R u110 (R Z2380 u106 106) 110),Z3860,Z1043⟩,⟨(R u18 Z1293 18),Z2761,Z3996,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u63 Z1568 63),Z3221,Z4109⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,Z3641,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2561 18) 34),Z3884,(R u82 Z1113 82)⟩,⟨Z1369,(R u127 (R u119 Z2840 119) 127),Z4020,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1427 96),(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨(R u79 Z550 79),(R u98 Z1737 98),Z3333,Z4131⟩,⟨Z936,(R u108 Z2200 108),Z3765,Z936⟩,⟨(R Z1176 u95 95),Z2656,Z3939,(R Z1176 u95 95)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1478,Z2977,Z4061⟩,⟨Z637,Z1854,Z3496,Z4155⟩,⟨(R u82 Z1000 82),(R u110 Z2307 110),Z3826,(R u82 Z1000 82)⟩,⟨Z1264,(R (R Z2722 u55 55) u61 61),Z3959,Z1264⟩⟩,⟨⟨(R u79 Z346 79),(R u96 Z1530 96),(R (R Z3096 u44 44) u59 59),Z4096⟩,⟨(R Z718 u80 80),(R u110 (R u98 Z1948 98) 110),Z3579,(R Z718 u80 80)⟩,⟨Z1058,Z2488,Z3864,Z1058⟩,⟨(R u82 Z1319 82),Z2776,Z4005,(R u82 Z1319 82)⟩⟩,⟨⟨Z472,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u63 Z3235 63),Z4113⟩,⟨(R u82 Z901 82),Z2076,Z3697,(R u82 Z901 82)⟩,⟨Z1129,(R u98 (R u82 Z2587 82) 98),Z3920,Z1129⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2847 119) 127),Z4024,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1437 96),Z2948,Z4047⟩,⟨(R u79 Z556 79),Z1763,Z3341,Z4143⟩,⟨Z952,(R u112 (R u108 Z2255 108) 112),Z3784,Z952⟩,⟨(R u96 Z1223 96),Z2682,Z3944,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1494 u95 95),Z2995,Z4079⟩,⟨(R u79 Z647 79),Z1867,Z3539,Z4159⟩,⟨Z1023,(R u112 (R u110 Z2357 110) 112),Z3830,Z1023⟩,⟨Z1273,(R u119 Z2730 119),Z3983,Z1273⟩⟩,⟨⟨(R u1 Z417 1),Z1535,(R (R Z3119 u123 123) u128 128),Z4100⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z1984 u7 7) u55 55),Z3594,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1070,Z2513,Z3874,Z1070⟩,⟨(R u82 Z1331 82),Z2793,Z4009,(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u106 106),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z3265 63),Z4118⟩,⟨(R u82 Z907 82),Z2102,Z3719,(R u82 Z907 82)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R (R Z2616 u55 55) u59 59),Z3924,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨Z1394,(R u119 Z2855 119),Z4029,Z1394⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1447,(R (R Z2961 u123 123) u125 125),Z4052⟩,⟨Z565,Z1789,Z3433,Z4147⟩,⟨Z964,(R u112 (R u108 Z2266 108) 112),Z3791,Z964⟩,⟨Z1236,Z2696,Z3950,Z1236⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),(R Z3016 u106 106),Z4083⟩,⟨(R u79 Z658 79),Z1898,Z3553,Z4163⟩,⟨Z1032,(R u110 Z2365 110),Z3840,Z1032⟩,⟨Z1282,(R Z2751 u125 125),Z3992,Z1282⟩⟩,⟨⟨(R u65 Z437 65),(R u96 Z1541 96),(R Z3199 u61 61),Z4104⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2014 40),Z3613,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1094 18),Z2539,Z3880,(R u18 Z1094 18)⟩,⟨(R Z1363 u59 59),Z2804,Z4014,(R Z1363 u59 59)⟩⟩,⟨⟨Z516,(R u98 (R u65 Z1689 65) 98),Z3318,Z4122⟩,⟨(R u82 Z914 82),(R Z2114 u106 106),Z3733,(R u82 Z914 82)⟩,⟨Z1158,(R u119 Z2632 119),Z3930,Z1158⟩,⟨Z1403,(R (R Z2881 u24 24) u55 55),Z4033,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1424,Z2922,Z4039⟩,⟨(R u79 Z543 79),(R u98 Z1730 98),Z3327,Z4128⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),Z3741,Z926⟩,⟨(R u119 Z1168 119),Z2647,Z3936,(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1470 u61 61),Z2966,Z4058⟩,⟨Z626,(R u108 (R u98 Z1827 98) 108),Z3489,Z4152⟩,⟨(R u18 Z985 18),(R (R Z2297 u46 46) u61 61),Z3806,(R u18 Z985 18)⟩,⟨Z1259,Z2710,Z3956,Z1259⟩⟩,⟨⟨(R u79 Z341 79),(R u96 Z1527 96),(R (R Z3092 u44 44) u59 59),Z4093⟩,⟨Z671,(R u40 (R u34 Z1906 34) 40),Z3575,Z671⟩,⟨Z1051,(R u63 Z2394 63),Z3861,Z1051⟩,⟨(R u18 Z1297 18),Z2762,Z3997,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u63 Z1571 63),(R u110 Z3222 110),Z4110⟩,⟨(R u82 (R u65 Z864 65) 82),Z2065,Z3683,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1114 82),(R u98 (R u82 Z2577 82) 98),Z3885,(R u82 Z1114 82)⟩,⟨Z1370,(R u127 (R u119 Z2841 119) 127),Z4021,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1429,(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u79 Z551 79),(R u98 Z1740 98),Z3335,Z4132⟩,⟨Z937,(R u108 Z2205 108),Z3771,Z937⟩,⟨(R u96 Z1210 96),Z2665,Z3941,(R u96 Z1210 96)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1479,Z2978,Z4062⟩,⟨Z638,Z1855,Z3506,Z4156⟩,⟨(R u82 Z1007 82),(R u110 Z2309 110),Z3827,(R u82 Z1007 82)⟩,⟨Z1265,(R (R Z2724 u55 55) u61 61),Z3960,Z1265⟩⟩,⟨⟨(R Z349 u72 72),Z1532,(R u108 Z3111 108),Z4097⟩,⟨(R u79 Z761 79),(R u110 (R u98 Z1949 98) 110),Z3582,(R u79 Z761 79)⟩,⟨Z1063,Z2499,Z3866,Z1063⟩,⟨(R u82 Z1323 82),Z2781,Z4006,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z484 u2 2),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z3236 63),Z4114⟩,⟨(R u82 Z902 82),Z2077,Z3704,(R u82 Z902 82)⟩,⟨Z1140,Z2594,Z3921,Z1140⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2849 119) 127),Z4026,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1438 96),Z2958,Z4048⟩,⟨(R u79 Z557 79),Z1764,Z3412,Z4144⟩,⟨Z960,(R u112 (R u108 Z2256 108) 112),Z3786,Z960⟩,⟨(R u96 Z1226 96),Z2690,Z3947,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1495 u95 95) u125 125),Z2998,Z4080⟩,⟨(R u79 Z648 79),Z1872,Z3540,Z4160⟩,⟨Z1025,(R u112 (R u110 Z2358 110) 112),Z3833,Z1025⟩,⟨Z1274,Z2733,Z3984,Z1274⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1538 96),Z3177,Z4101⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u119 Z2000 119),Z3595,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1072,Z2525,Z3875,Z1072⟩,⟨(R u82 Z1332 82),Z2794,Z4010,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R u34 (R u1 Z1663 1) 34),(R u63 Z3266 63),Z4119⟩,⟨(R u82 Z909 82),Z2106,Z3721,(R u82 Z909 82)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R Z2619 u55 55) u59 59),Z3927,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨Z1397,Z2859,Z4030,Z1397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1452,(R Z2962 u123 123),Z4053⟩,⟨(R (R Z588 u16 16) u44 44),Z1792,Z3437,Z4148⟩,⟨Z966,(R u112 (R u108 Z2267 108) 112),Z3792,Z966⟩,⟨Z1242,Z2697,Z3951,Z1242⟩⟩,⟨⟨(R u65 Z238 65),Z1500,(R Z3017 u106 106),Z4084⟩,⟨(R u79 Z659 79),Z1900,Z3559,Z4164⟩,⟨Z1037,(R u112 (R u110 Z2369 110) 112),Z3847,Z1037⟩,⟨Z1283,Z2753,Z3993,Z1283⟩⟩,⟨⟨(R u65 Z443 65),(R u96 Z1542 96),(R (R Z3200 u46 46) u61 61),Z4106⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2015 8) 40),Z3620,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2551 18) 34),Z3881,(R u82 Z1103 82)⟩,⟨(R Z1364 u59 59),Z2805,Z4016,(R Z1364 u59 59)⟩⟩,⟨⟨Z521,(R u98 (R u65 Z1692 65) 98),Z3323,Z4123⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2115 u106 106),Z3735,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u119 Z1159 119),(R u119 Z2633 119),Z3932,(R u119 Z1159 119)⟩,⟨Z1404,(R u119 Z2889 119),Z4034,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1425 96),Z2932,Z4040⟩,⟨(R u79 Z544 79),(R u98 Z1731 98),Z3328,Z4129⟩,⟨Z934,(R (R Z2195 u44 44) u59 59),Z3756,Z934⟩,⟨(R u119 Z1171 119),Z2652,Z3937,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1471 u61 61),Z2971,Z4059⟩,⟨Z627,(R u108 (R u98 Z1839 98) 108),Z3493,Z4153⟩,⟨(R u82 Z997 82),(R (R Z2299 u46 46) u61 61),Z3816,(R u82 Z997 82)⟩,⟨Z1260,Z2719,Z3957,Z1260⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1528 96),(R Z3093 u59 59),Z4094⟩,⟨(R (R (R Z695 u6 6) u16 16) u46 46),(R u40 (R u34 Z1917 34) 40),Z3577,(R (R (R Z695 u6 6) u16 16) u46 46)⟩,⟨Z1052,(R u63 Z2396 63),Z3862,Z1052⟩,⟨(R u18 Z1299 18),Z2767,Z3998,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1574 u15 15) u32 32),(R u110 Z3223 110),Z4111⟩,⟨(R u82 (R u65 Z866 65) 82),Z2067,Z3684,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2583 82) 98),Z3886,(R u82 Z1115 82)⟩,⟨Z1375,(R u127 (R u119 Z2843 119) 127),Z4022,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1432 96),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z554,(R (R u98 (R Z1745 u66 66) 98) u106 106),Z3337,Z4141⟩,⟨Z938,(R (R Z2222 u111 111) u123 123),Z3773,Z938⟩,⟨(R u96 Z1213 96),(R Z2673 u36 36),Z3942,(R u96 Z1213 96)⟩⟩,⟨⟨Z194,Z1481,Z2989,Z4063⟩,⟨(R u79 Z645 79),Z1860,Z3536,Z4157⟩,⟨(R u82 Z1009 82),(R u110 Z2311 110),Z3828,(R u82 Z1009 82)⟩,⟨Z1267,(R (R Z2726 u55 55) u61 61),Z3981,Z1267⟩⟩,⟨⟨Z406,Z1533,(R u108 Z3113 108),Z4098⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1958,Z3589,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1064,Z2511,Z3868,Z1064⟩,⟨(R u82 Z1325 82),Z2787,Z4007,(R u82 Z1325 82)⟩⟩,⟨⟨Z491,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z3246 63),Z4116⟩,⟨(R u82 Z903 82),Z2080,Z3716,(R u82 Z903 82)⟩,⟨(R (R Z1150 u7 7) u24 24),Z2598,Z3922,(R (R Z1150 u7 7) u24 24)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2850 119) 127),Z4027,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1439 96),(R (R Z2959 u123 123) u125 125),Z4049⟩,⟨Z558,Z1766,Z3418,Z4145⟩,⟨Z961,(R u108 Z2257 108),Z3787,Z961⟩,⟨(R Z1231 u72 72),Z2691,Z3948,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1496 u95 95) u125 125),Z3004,Z4081⟩,⟨(R u79 Z656 79),Z1881,Z3542,Z4161⟩,⟨Z1026,(R u112 (R u110 Z2359 110) 112),Z3835,Z1026⟩,⟨Z1277,(R u119 Z2739 119),Z3985,Z1277⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1539 96),Z3188,Z4102⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u119 Z2003 119),Z3596,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1076,Z2537,Z3876,Z1076⟩,⟨Z1337,Z2800,Z4011,Z1337⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1668 1) 34),(R u63 Z3269 63),Z4120⟩,⟨(R u82 Z910 82),Z2109,Z3722,(R u82 Z910 82)⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2620 u55 55) u59 59),Z3928,(R (R Z1155 u7 7) u55 55)⟩,⟨Z1398,Z2870,Z4031,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1455,(R Z2963 u125 125),Z4054⟩,⟨(R (R Z612 u68 68) u80 80),Z1794,Z3439,Z4149⟩,⟨Z967,(R u112 (R u108 Z2268 108) 112),Z3794,Z967⟩,⟨Z1247,Z2699,Z3953,Z1247⟩⟩,⟨⟨(R u65 Z239 65),Z1507,Z3071,Z4090⟩,⟨(R u79 Z660 79),Z1901,Z3560,Z4165⟩,⟨Z1038,(R u112 (R u110 Z2370 110) 112),Z3858,Z1038⟩,⟨Z1285,Z2755,Z3994,Z1285⟩⟩,⟨⟨(R u65 Z446 65),Z1551,(R (R Z3201 u46 46) u61 61),Z4107⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2021 8) 40),Z3632,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2557 18) 34),Z3882,(R u82 Z1107 82)⟩,⟨(R Z1366 u59 59),(R u127 (R u119 Z2834 119) 127),Z4017,(R Z1366 u59 59)⟩⟩,⟨⟨Z522,(R u98 (R u65 Z1694 65) 98),Z3324,Z4125⟩,⟨Z917,Z2170,Z3737,Z917⟩,⟨Z1161,Z2636,Z3933,Z1161⟩,⟨Z1414,(R u119 Z2892 119),Z4036,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1426 96),(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨(R u79 Z545 79),(R u98 Z1735 98),Z3331,Z4130⟩,⟨Z935,(R Z2196 u59 59),Z3763,Z935⟩,⟨(R u119 Z1174 119),Z2654,Z3938,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1473 u61 61),Z2972,Z4060⟩,⟨Z628,Z1852,Z3495,Z4154⟩,⟨(R u82 Z998 82),(R (R Z2300 u46 46) u61 61),Z3823,(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),Z3958,Z1262⟩⟩,⟨⟨(R u79 Z344 79),(R u96 Z1529 96),(R (R Z3094 u44 44) u59 59),Z4095⟩,⟨Z703,(R u110 (R u98 Z1936 98) 110),Z3578,Z703⟩,⟨Z1057,(R u63 Z2399 63),Z3863,Z1057⟩,⟨(R u82 Z1316 82),Z2768,Z4004,(R u82 Z1316 82)⟩⟩,⟨⟨Z460,(R u96 Z1643 96),(R (R Z3225 u125 125) u128 128),Z4112⟩,⟨(R u18 (R Z900 u2 2) 18),Z2070,Z3686,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2586 82) 98),Z3918,(R u82 Z1120 82)⟩,⟨Z1381,(R u127 (R u119 Z2846 119) 127),Z4023,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1433 96),Z2947,Z4046⟩,⟨(R u79 Z555 79),Z1746,Z3339,Z4142⟩,⟨Z948,(R u112 (R u108 Z2254 108) 112),Z3774,Z948⟩,⟨(R u96 Z1217 96),Z2678,Z3943,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1490,Z2992,Z4064⟩,⟨(R u79 Z646 79),Z1866,Z3538,Z4158⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),Z3829,(R u82 Z1011 82)⟩,⟨Z1268,(R u119 Z2727 119),Z3982,Z1268⟩⟩,⟨⟨(R u1 Z414 1),Z1534,(R u108 Z3117 108),Z4099⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 Z1959 40),Z3591,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1069,Z2512,Z3873,Z1069⟩,⟨(R u82 Z1329 82),Z2788,Z4008,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4117⟩,⟨(R u82 Z906 82),Z2089,Z3718,(R u82 Z906 82)⟩,⟨(R (R Z1151 u24 24) u55 55),(R (R Z2615 u55 55) u59 59),Z3923,(R (R Z1151 u24 24) u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2852 119) 127),Z4028,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1444,(R (R Z2960 u123 123) u125 125),Z4051⟩,⟨Z562,Z1779,Z3432,Z4146⟩,⟨Z963,(R u108 Z2258 108),Z3789,Z963⟩,⟨Z1235,Z2692,Z3949,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1497 u95 95) u125 125),(R Z3015 u106 106),Z4082⟩,⟨(R u79 Z657 79),Z1892,Z3543,Z4162⟩,⟨Z1027,(R u110 Z2363 110),Z3837,Z1027⟩,⟨Z1280,Z2745,Z3986,Z1280⟩⟩,⟨⟨(R u1 Z424 1),(R u96 Z1540 96),(R (R Z3198 u46 46) u61 61),Z4103⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2006 u104 104) u111 111),Z3611,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1083 18),Z2538,Z3879,(R u18 Z1083 18)⟩,⟨Z1341,Z2802,Z4012,Z1341⟩⟩,⟨⟨Z515,(R u34 (R u1 Z1669 1) 34),Z3317,Z4121⟩,⟨(R u82 Z912 82),(R Z2112 u106 106),Z3724,(R u82 Z912 82)⟩,⟨Z1156,(R u119 Z2621 119),Z3929,Z1156⟩,⟨Z1402,(R u40 Z2871 40),Z4032,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1464,(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨Z618,Z1795,Z3458,Z4150⟩,⟨Z970,(R u108 (R Z2273 u106 106) 108),Z3801,Z970⟩,⟨Z1248,Z2700,Z3954,Z1248⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1509,Z3082,Z4091⟩,⟨Z664,Z1903,Z3572,Z4166⟩,⟨Z1039,(R u112 (R u110 Z2371 110) 112),Z3859,Z1039⟩,⟨Z1286,Z2757,Z3995,Z1286⟩⟩,⟨⟨(R u65 Z447 65),(R u63 Z1566 63),(R u110 Z3220 110),Z4108⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u8 Z2027 8) 40),Z3639,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2560 18) 34),Z3883,(R u82 Z1109 82)⟩,⟨(R Z1367 u59 59),(R u127 (R u119 Z2837 119) 127),Z4018,(R Z1367 u59 59)⟩⟩,⟨⟨Z532,(R u98 (R u65 Z1695 65) 98),Z3325,Z4126⟩,⟨Z922,Z2181,Z3738,Z922⟩,⟨(R u119 Z1162 119),(R u119 Z2639 119),Z3934,(R u119 Z1162 119)⟩,⟨(R Z1415 u32 32),(R (R Z2911 u104 104) u128 128),Z4037,(R Z1415 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
