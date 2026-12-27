import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8707709976289488486540) (lf 15906611405) (lf 13724936101522781667380)) (node (lf 96216999387275) (lf 133602945179827) (lf 119311441649815) (lf 3326245)) (node (lf 101715631349909) (lf 136902151184565) (lf 139103053766813) (lf 119857237147676)) (node (lf 10847144907794660253702) (lf 35738154893360) (lf 130857723248810) (lf 10847144907794660253702))) (node (node (lf 10134610055) (lf 1450033) (lf 7583965201) (lf 2039929)) (node (lf 7674566190327676371080) (lf 7852236853) (lf 8120901717) (lf 3342661)) (node (lf 10404368996933625331722) (lf 32438948806682) (lf 23757373539) (lf 105564793733166)) (node (lf 3288670247) (lf 14228750536) (lf 139104396091565) (lf 3288670247))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 133605361377491) (lf 1121530463204868280)) (node (lf 14161207443) (lf 30790016876566) (lf 51133398278171) (lf 3252619)) (node (lf 51131384569869) (lf 68723570860077) (lf 8781695141208057757862) (lf 117660629778496)) (node (lf 32438747504683) (lf 5973286921) (lf 62129386946608) (lf 32438747504683))) (node (node (lf 11476885643) (lf 8855301943827497320616) (lf 16443449557) (lf 1949918)) (node (lf 10256777027746147745798) (lf 66524279136281) (lf 990912328639266970) (lf 85772107743256)) (node (lf 106113677893785) (lf 139100906021021) (lf 136905372803241) (lf 131956831289446)) (node (lf 4094009387) (lf 14698520779) (lf 134706483716307) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 216198623455920142) (lf 5369315398) (lf 136905641320629)) (node (lf 95667176464522) (lf 102816619585683) (lf 122609976533143) (lf 3326251)) (node (lf 119309428072601) (lf 136902151184537) (lf 995415378645057692) (lf 138548935098396)) (node (lf 100616656707719) (lf 106115557171377) (lf 1941613) (lf 100616656707719))) (node (node (lf 13355901063) (lf 62125695688745) (lf 114912656949392) (lf 66528238960696)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 8120901657) (lf 3162451)) (node (lf 120407060603019) (lf 102816351084699) (lf 57731273482279) (lf 105565330604086)) (node (lf 11879653543) (lf 6912794631) (lf 1974511) (lf 11879653543))) (node (node (lf 900812294652559497) (lf 132503030849705) (lf 981902380739747986) (lf 68727262249020)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 122610379350227) (lf 85771570872336)) (node (lf 103914386186389) (lf 68723839311917) (lf 66528037642343) (lf 136352327729216)) (node (lf 102816082665643) (lf 13490512009) (lf 1085498367919587536) (lf 102816082665643))) (node (node (lf 112710479093899) (lf 8855301943827363070096) (lf 16443416725) (lf 3293443)) (node (lf 118207768879239) (lf 66524816023577) (lf 6241869901) (lf 105563317338136)) (node (lf 105563922071704) (lf 139101174472877) (lf 1080992019110232232) (lf 138554572243056)) (node (lf 7315267629) (lf 1679437) (lf 134156727894226) (lf 7315267629)))) (node (node (node (lf 1543626759) (lf 25841342136334) (lf 663629) (lf 139104933028053)) (node (lf 360314359609671692) (lf 837769598330101906) (lf 999917878962077846) (lf 3277117)) (node (lf 7969822186296669536392) (lf 9150449853405433594008) (lf 14967062742) (lf 1572928)) (node (lf 127005875364007) (lf 106115490054320) (lf 1639378441399271468) (lf 127005875364007))) (node (node (lf 22541129293831) (lf 35737416605713) (lf 63228026200147) (lf 136905641238713)) (node (lf 5570256915) (lf 12685058197) (lf 119311441666201) (lf 3309923)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 56631426072614) (lf 136351656640566)) (node (lf 12416589993) (lf 127007083520135) (lf 1958063) (lf 12416589993))) (node (node (lf 5033517067) (lf 106114751766673) (lf 6241853525) (lf 139104664527037)) (node (lf 954848893111279762) (lf 100617260679318) (lf 121510733439131) (lf 102264245534736)) (node (lf 121508719763613) (lf 106115557187765) (lf 66528037642281) (lf 131955757547606)) (node (lf 11611234443) (lf 15638143177) (lf 1085498367650955440) (lf 11611234443))) (node (node (lf 918828891648401546) (lf 63225878454323) (lf 48384350765126) (lf 3293449)) (node (lf 819738705199775878) (lf 136901614297269) (lf 8389369941) (lf 131951596797976)) (node (lf 1417385) (lf 7084401006900703232156) (lf 16040960203) (lf 1417385)) (node (lf 11611234445) (lf 7315529805) (lf 2007157) (lf 11611234445)))) (node (node (node (lf 9597689991) (lf 1071953480082866342) (lf 663569) (lf 1135043461982863540)) (node (lf 97317584773257) (lf 3825639475) (lf 5973401673) (lf 3195205)) (node (lf 32437539397651) (lf 1531963) (lf 753752) (lf 1966192)) (node (lf 1035927981531660455) (lf 178126521466952) (lf 16980484301) (lf 1035927981531660455))) (node (node (lf 92918464454791) (lf 62125695639569) (lf 12470512453668838203410) (lf 136905574121656)) (node (lf 12013707411) (lf 1499191) (lf 1117012018962530504) (lf 3309933)) (node (lf 981886983751221386) (lf 35738222026781) (lf 128108608413863) (lf 126456320278586)) (node (lf 15637881001) (lf 1646665) (lf 62129454063665) (lf 15637881001))) (node (node (lf 13624254603) (lf 132504104607913) (lf 14832804051) (lf 139104597409980)) (node (lf 30238247673875) (lf 35737953558569) (lf 122610245001371) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 132506789404841) (lf 126458467762266)) (node (lf 12550758539) (lf 1663051) (lf 63779392733266) (lf 12550758539))) (node (node (lf 1140973575) (lf 63225878437907) (lf 119311441748167) (lf 3195173)) (node (lf 48932092846103) (lf 101717107875993) (lf 8389369885) (lf 100066027552796)) (node (lf 1368103) (lf 9298010295745849426076) (lf 16040878251) (lf 1368103)) (node (lf 15906250925) (lf 15906480331) (lf 68727329415221) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 14832738445) (lf 13724936103172250435636)) (node (lf 96216999387271) (lf 102816485367955) (lf 122609976631495) (lf 3162407)) (node (lf 119307817394325) (lf 136901614280857) (lf 139103053717661) (lf 126454307012636)) (node (lf 100617059377319) (lf 4362567736) (lf 130857723052202) (lf 100617059377319))) (node (node (lf 11208351879) (lf 35737416622125) (lf 132505178579089) (lf 66528305946681)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 5973385241) (lf 3211591)) (node (lf 102814874558611) (lf 103916399648939) (lf 23757471843) (lf 117659421818926)) (node (lf 3825606697) (lf 1630279) (lf 132507057627309) (lf 3825606697))) (node (node (lf 110512261177481) (lf 132503030849709) (lf 120410953375891) (lf 2072701)) (node (lf 12013756563) (lf 30239925518358) (lf 50583642456138) (lf 3187075)) (node (lf 88521223397525) (lf 68723570860061) (lf 1071984270166769830) (lf 119859653066816)) (node (lf 32438747488267) (lf 14027399367) (lf 132507192074449) (lf 32438747488267))) (node (node (lf 13624369291) (lf 8855234388183685070992) (lf 14564368533) (lf 3162371)) (node (lf 100615582834835) (lf 66524816023605) (lf 999919527894007962) (lf 1245208)) (node (lf 106113677893777) (lf 106115557138589) (lf 132506789159081) (lf 136354877866086)) (node (lf 3020251149) (lf 13758980235) (lf 134706483716275) (lf 3020251149)))) (node (node (node (lf 1105927) (lf 26391433527334) (lf 5369315342) (lf 139104664576213)) (node (lf 95667176464518) (lf 133603213631667) (lf 999917878962176198) (lf 3211569)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1135028616763703452) (lf 1425454)) (node (lf 127005875314855) (lf 106115557105825) (lf 68727060930637) (lf 127005875314855))) (node (node (lf 13356032135) (lf 35737416622097) (lf 131955422757008) (lf 66528238829624)) (node (lf 1812127763) (lf 12685090997) (lf 136903762043093) (lf 3244381)) (node (lf 120409073885339) (lf 103366643826858) (lf 57181517660230) (lf 117659958689846)) (node (lf 12416524455) (lf 12027736550504451858438) (lf 16175194343) (lf 12416524455))) (node (node (lf 2885804043) (lf 106114751783057) (lf 1089988771796639890) (lf 68727262117948)) (node (lf 86321931657363) (lf 101167352135846) (lf 122610379350219) (lf 1179664)) (node (lf 121506572230805) (lf 68723839311901) (lf 66527500755017) (lf 138551351017536)) (node (lf 11745468587) (lf 14564335817) (lf 1085498367919587504) (lf 11745468587))) (node (node (lf 95118293082253) (lf 1466419) (lf 1761367) (lf 3326211)) (node (lf 118209782161559) (lf 66524279021593) (lf 8389369947) (lf 117657945423896)) (node (lf 105563922071696) (lf 139101174472861) (lf 1117020816129196200) (lf 138554706460786)) (node (lf 7315365933) (lf 5436448843) (lf 134156727894194) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 97318524510375) (lf 7583965261) (lf 139104933028021)) (node (lf 360314359609671688) (lf 1089971177462849682) (lf 999917328870719638) (lf 3326269)) (node (lf 7969822190145161576584) (lf 9150418326558640242840) (lf 6241853521) (lf 1753174)) (node (lf 127005338427527) (lf 106115490054304) (lf 16980517101) (lf 127005338427527))) (node (node (lf 9740205143287027277830) (lf 62126769446957) (lf 63228026216531) (lf 136905641107641)) (node (lf 5570453523) (lf 16443220149) (lf 136903762043033) (lf 3342691)) (node (lf 981870491076804746) (lf 102816283967642) (lf 131407277777123) (lf 138550679928886)) (node (lf 11879653513) (lf 127008023044231) (lf 16040911023) (lf 11879653513))) (node (node (lf 9597722763) (lf 132504104607917) (lf 7852466261) (lf 139104664395965)) (node (lf 954862087250813074) (lf 1515577) (lf 121510733373595) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 13282196222757367775272) (lf 133055269191766)) (node (lf 102816082649227) (lf 14564270217) (lf 1085497268139327664) (lf 102816082649227))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 48384350765078) (lf 3162391)) (node (lf 963853893275631750) (lf 106115288719529) (lf 6241820701) (lf 136349643374616)) (node (lf 1482921) (lf 9298023808194401697964) (lf 16040960171) (lf 1482921)) (node (lf 15906218155) (lf 7315628109) (lf 68727597867123) (lf 15906218155)))) (node (node (node (lf 10134560903) (lf 1071953480082866318) (lf 7583965201) (lf 1117027414004367540)) (node (lf 114909770817673) (lf 4094074931) (lf 8120901719) (lf 3227973)) (node (lf 32437539397643) (lf 32989308665898) (lf 753744) (lf 1982578)) (node (lf 1035923583082487942) (lf 1679561) (lf 16980484269) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 133605092925651) (lf 136905573990584)) (node (lf 14161191059) (lf 31339772796967) (lf 977398781112287384) (lf 3285391)) (node (lf 1286173) (lf 68723839311931) (lf 131407143526567) (lf 131953878499386)) (node (lf 15637749897) (lf 5973286983) (lf 62129655578704) (lf 15637749897))) (node (node (lf 10403045515) (lf 132503030800529) (lf 16443416787) (lf 139104597278908)) (node (lf 47832447000599) (lf 35737953558553) (lf 999920078253867210) (lf 131951059927056)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 136904835915977) (lf 131956025983066)) (node (lf 837765199746654346) (lf 6107537483) (lf 63779392733234) (lf 837765199746654346))) (node (node (lf 3154255887) (lf 11289920815357093109778) (lf 119311441748119) (lf 3227941)) (node (lf 88520954929301) (lf 136901614297257) (lf 105181121517887267174711324) (lf 102265050841116)) (node (lf 56628003282983) (lf 9298023808193998979228) (lf 16040681643) (lf 56628003282983)) (node (lf 12684992653) (lf 13758980237) (lf 68727597867093) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 15906480269) (lf 139104933028083)) (node (lf 783705509597364358) (lf 133603213615283) (lf 122609976631447) (lf 3162411)) (node (lf 101715094446217) (lf 106115288604825) (lf 139103053652125) (lf 131951865233436)) (node (lf 96218610196615) (lf 4362567728) (lf 129757540335786) (lf 96218610196615))) (node (node (lf 13355835527) (lf 62125695688749) (lf 132505178546321) (lf 66527500640313)) (node (lf 7674638256168252850316) (lf 12685058227) (lf 8120901705) (lf 3162443)) (node (lf 120407060603027) (lf 103916399648923) (lf 16309346531) (lf 131953073193006)) (node (lf 7046897705) (lf 5839069255) (lf 139104127393965) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 106114751783081) (lf 133605092909203) (lf 68727329235005)) (node (lf 14161240211) (lf 101717107957927) (lf 50583642456090) (lf 3219847)) (node (lf 103914654638235) (lf 35738221977629) (lf 1071983720075411622) (lf 126456722931776)) (node (lf 1342097980676988938) (lf 14564270279) (lf 132507057856721) (lf 1342097980676988938))) (node (node (lf 13624500363) (lf 8855301943827497320592) (lf 16443482325) (lf 3187075)) (node (lf 118207768879251) (lf 35737953443865) (lf 1810525) (lf 100065759117336)) (node (lf 106113677861009) (lf 139101174472885) (lf 136904835670185) (lf 138553901154406)) (node (lf 7315234859) (lf 14698504331) (lf 134706483585203) (lf 7315234859)))) (node (node (node (lf 1006706695) (lf 26391433527310) (lf 5369282574) (lf 139104664576181)) (node (lf 95667109314694) (lf 133602945163411) (lf 999917878962176150) (lf 3277107)) (node (lf 7969714099905612644488) (lf 7084382990303170461848) (lf 1135028616763637916) (lf 1490998)) (node (lf 127004935774343) (lf 106115288670369) (lf 68727060930605) (lf 127004935774343))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 131955422724240) (lf 66527433523256)) (node (lf 3422740499) (lf 12416622741) (lf 119311441764505) (lf 3318163)) (node (lf 120409073868947) (lf 103366643826842) (lf 57181517660198) (lf 126456051843126)) (node (lf 11342766217) (lf 127008023060679) (lf 16175194287) (lf 11342766217))) (node (node (lf 5033287691) (lf 132504104607919) (lf 1089990970819895442) (lf 68726725247036)) (node (lf 99516339658901) (lf 101167352135830) (lf 122610379350171) (lf 95667175669776)) (node (lf 121508719730843) (lf 95507501207548606221221916) (lf 66527500754985) (lf 119861129461846)) (node (lf 102815948431499) (lf 15638077641) (lf 8892402629997261095088) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 32439284441139) (lf 48934106587207) (lf 3350935)) (node (lf 118209782145171) (lf 106115288719541) (lf 6241869853) (lf 119856968712216)) (node (lf 105563922038928) (lf 139100905971869) (lf 1117024664621220008) (lf 138555109113976)) (node (lf 11879686315) (lf 6241755211) (lf 134156727763122) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 97318524510351) (lf 663625) (lf 136905641074869)) (node (lf 88520417992841) (lf 1089973376486105234) (lf 1777753) (lf 3350935)) (node (lf 7969822190145161560200) (lf 9150449853405433495704) (lf 6174736464) (lf 1785946)) (node (lf 127005875298439) (lf 106115489988768) (lf 16175177933) (lf 127005875298439))) (node (node (lf 9740205152083657170950) (lf 35737416572945) (lf 63228026183699) (lf 136904835801273)) (node (lf 10134659219) (lf 16443154581) (lf 136903762026649) (lf 3309929)) (node (lf 981886983818403986) (lf 1548349) (lf 128108608643271) (lf 105565599039546)) (node (lf 15637815465) (lf 117661167575174) (lf 1974385) (lf 15637815465))) (node (node (lf 10403029131) (lf 132503030833297) (lf 7852499029) (lf 139104127525053)) (node (lf 954862087519248530) (lf 35737953558581) (lf 122610245066955) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 136905372803303) (lf 136353804124246)) (node (lf 12550791339) (lf 15638012041) (lf 1990771) (lf 12550791339))) (node (node (lf 1171471) (lf 63225878470707) (lf 48384350666774) (lf 3162395)) (node (lf 963870385950048390) (lf 106115288719513) (lf 8389369933) (lf 138548666662936)) (node (lf 1482925) (lf 9298023808194401697948) (lf 15906660523) (lf 1482925)) (node (lf 12685025453) (lf 14027432139) (lf 66528306159701) (lf 12685025453)))) (node (node (node (lf 11208302727) (lf 1071953480082833550) (lf 7583965261) (lf 1135041812513849524)) (node (lf 114910844690577) (lf 4094107701) (lf 5973401625) (lf 3260741)) (node (lf 50031738724379) (lf 32989308665882) (lf 720976) (lf 2031736)) (node (lf 1035927981128999046) (lf 1745097) (lf 15906480301) (lf 1035927981128999046))) (node (node (lf 110512261111943) (lf 91882494582086001678942224) (lf 118211795902611) (lf 1121530463204868280)) (node (lf 10403111059) (lf 30790016974886) (lf 1117012018828214424) (lf 3277173)) (node (lf 51129237069837) (lf 33539064504349) (lf 1071984270166999238) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 5973352521) (lf 62129655578672) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 132504104607889) (lf 14295916693) (lf 139104060407996)) (node (lf 47832446984211) (lf 66524816023607) (lf 999920078253867162) (lf 136349106503696)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 136904835915945) (lf 136354072559706)) (node (lf 1417261) (lf 6107521035) (lf 63779392602162) (lf 1417261))) (node (node (lf 3154239499) (lf 102816619602099) (lf 122610110881991) (lf 3260709)) (node (lf 119307280507029) (lf 136901614297241) (lf 139103053766869) (lf 105563585773596)) (node (lf 56628540153895) (lf 1581121) (lf 15235375275) (lf 56628540153895)) (node (lf 15906349229) (lf 14832771277) (lf 68727597867061) (lf 15906349229))))) (node (node (node (node (lf 1204363) (lf 25841409253391) (lf 8707854109071898132620) (lf 136905641320661)) (node (lf 79174434898054) (lf 133602810945683) (lf 118211661586583) (lf 3244331)) (node (lf 101715631349897) (lf 136902151184553) (lf 1135028616763703500) (lf 136349911810076)) (node (lf 127005338443943) (lf 4362534960) (lf 130857051963562) (lf 127005338443943))) (node (node (lf 11208417415) (lf 35737416622121) (lf 131955422757064) (lf 66528238960728)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 5973286937) (lf 3195211)) (node (lf 102814874558603) (lf 103916399583387) (lf 16242229475) (lf 102266795671606)) (node (lf 3837174995301750325256) (lf 6912925767) (lf 1135039063399170220) (lf 3837174995301750325256))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 133605361344659) (lf 68727262249052)) (node (lf 14161436819) (lf 101717107957911) (lf 50583642390554) (lf 83572547584016)) (node (lf 121506840682651) (lf 68723839311925) (lf 1908841) (lf 131954281152576)) (node (lf 1342104577746755594) (lf 15638012103) (lf 132507057856689) (lf 1342104577746755594))) (node (node (lf 7453250302387237781643) (lf 8855301943827497287824) (lf 14832803989) (lf 3285391)) (node (lf 100615582834823) (lf 66524816023593) (lf 6241869909) (lf 102264782405656)) (node (lf 88521156264080) (lf 106115557073053) (lf 1117024664621465768) (lf 136355548954736)) (node (lf 4094042157) (lf 119860459298954) (lf 133605898215603) (lf 4094042157)))) (node (node (node (lf 2617319431) (lf 26391433494542) (lf 1712209) (lf 134706483601589)) (node (lf 360297316978098184) (lf 133603213598867) (lf 972895731106496662) (lf 3309875)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 14967070935) (lf 1523770)) (node (lf 100617059360903) (lf 869298094524989600) (lf 1639371844329504812) (lf 100617059360903))) (node (node (lf 13745036271623) (lf 62125695688721) (lf 1728595) (lf 136905641238745)) (node (lf 5570224147) (lf 16443187381) (lf 136903762043081) (lf 3162467)) (node (lf 120409073868939) (lf 103366643761306) (lf 57181517430822) (lf 131953610063926)) (node (lf 15637749927) (lf 118210990497927) (lf 1958119) (lf 15637749927))) (node (node (lf 2885902347) (lf 132503030849681) (lf 1744981) (lf 139104664527069)) (node (lf 117108525703317) (lf 101167352037526) (lf 121510733439179) (lf 100065222246416)) (node (lf 121506840682645) (lf 95509714816837451367415836) (lf 66528037642313) (lf 126458199326806)) (node (lf 12550774955) (lf 14027399305) (lf 1085498367919390896) (lf 12550774955))) (node (node (lf 774704907479523466) (lf 63225610018867) (lf 48934106488855) (lf 3211529)) (node (lf 118209782145159) (lf 101717107974297) (lf 68725718605853) (lf 126454038577176)) (node (lf 160532187676712) (lf 139100905906333) (lf 16040960227) (lf 160532187676712)) (node (lf 12684992683) (lf 6241787981) (lf 133605831098546) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 792729753094504590) (lf 925777) (lf 139104664330421)) (node (lf 114910844559501) (lf 1482805) (lf 5973401685) (lf 3178821)) (node (lf 1269787) (lf 9150449853405299277976) (lf 6174736464) (lf 1884262)) (node (lf 819750800968704134) (lf 106115221553312) (lf 16175177901) (lf 819750800968704134))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 12470404365078758055954) (lf 136905574121688)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 136903761928345) (lf 3244397)) (node (lf 981886983818403978) (lf 35738222026805) (lf 128108608643239) (lf 119859250413626)) (node (lf 12416524425) (lf 126457260597382) (lf 62129722695761) (lf 12416524425))) (node (node (lf 11476770955) (lf 106114751733905) (lf 14564368595) (lf 139104597410012)) (node (lf 1237015) (lf 66524279136309) (lf 122610245066907) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 132506789404873) (lf 138552827412566)) (node (lf 11745452171) (lf 8560262142083443769480) (lf 64329148424243) (lf 11745452171))) (node (node (lf 1140973579) (lf 63225610002451) (lf 122610110882003) (lf 3178789)) (node (lf 1253401) (lf 136902151184567) (lf 6241755165) (lf 1277980)) (node (lf 12081004712) (lf 9298023808194401632412) (lf 15906463915) (lf 12081004712)) (node (lf 11879686285) (lf 14832738507) (lf 66528306159669) (lf 11879686285)))) (node (node (node (lf 13355786375) (lf 1071952929991475342) (lf 7583965257) (lf 1135043461982617780)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 66526426882073) (lf 3293509)) (node (lf 50031738707987) (lf 32989308600346) (lf 1859683) (lf 2064508)) (node (lf 1384489) (lf 1745101) (lf 139104396091597) (lf 1384489))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 133605361361107) (lf 136904768684216)) (node (lf 12013723795) (lf 30790016974870) (lf 1794139) (lf 3309941)) (node (lf 51131384569883) (lf 33539064438813) (lf 1071984270166999206) (lf 138550948364346)) (node (lf 1400875) (lf 7047159881) (lf 62129655382064) (lf 1400875))) (node (node (lf 13624270987) (lf 7084346957107568115856) (lf 14832836821) (lf 1958111)) (node (lf 47832446984199) (lf 66524279136297) (lf 999920078253801626) (lf 138548129792016)) (node (lf 88521223381137) (lf 139100906021037) (lf 136905372803273) (lf 138553095848026)) (node (lf 3288703019) (lf 1486237360156401674) (lf 63228495937586) (lf 3288703019))) (node (node (lf 3154239495) (lf 100617462112403) (lf 122610110881943) (lf 3309861)) (node (lf 119307817394327) (lf 106115288703129) (lf 139103053766861) (lf 117658213859356)) (node (lf 56628540203047) (lf 35738222010417) (lf 130857723248842) (lf 56628540203047)) (node (lf 15906218125) (lf 15906513101) (lf 13724918087124272185396) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c86117823b0e41 0x1c84366822d0da5 0x1c8620b84088d9b 0x1bba3b7c3cb0741) (w 0x1dce2a487718952 0x1dd63b384a90de1 0x1d8a3bbc05d0109 0x45c19647718ee2)) (q (w 0x1dee292853c8ef3 0x189a3bec4b10741 0x1084365477f8a92 0xb323c1c7190f03) (w 0x6bc2b647858356 0x1a6c36086b68f0f 0x87a2c8c3990b22 0x5fc105478983aa))) (q (q (w 0x39c0c782ce8f17 0x1e3e2f0857e8f1b 0x1c3a3c8c22d070d 0x12423c9c70b03aa) (w 0x18942e0479581d2 0x1e661c3851d0f2f 0xaf23cdc28f0011 0xcec1c0479d85ba)) (q (w 0x1e86157861e8f3f 0x1e8e01583ad0335 0x160a3d2c3c3076d 0x165c3d3c21b00be) (w 0x1de23d4c1cb0486 0xa8c1484779866a 0x7bc0f986588f57 0x1ebe2c985c88f5b)))) (q (q (q (w 0x17b23d8c4b30c7d 0x164c2bf47b38c0a 0x1ede17f81768f6b 0x1ee6388836b0e3d) (w 0x223ddc259072d 0x22092c1250252 0x1ef60918129824e 0x1a041cc866d0d41)) (q (w 0x19740fc83948f7f 0xc143db47c186d2 0x1df6256877c8f87 0x122a3e2c1910431) (w 0x1c09a47c78882 0x8fc1ca4135826e 0xe823e4c369026f 0x126c38e47cb89fe))) (q (q (w 0x1f3e259863a8f9b 0x5da3e8c1af02ed 0x8fc0bb47d3848a 0x9ec333868c8fab) (w 0x1a5c1cc46678cfa 0x1f5e18281768d1b 0x19b60b7866d0d01 0x18ea340c05b043d)) (q (w 0x4bc19747d98c0a 0x1f5612287d48fb7 0xd4c1c881ed0655 0x18fc30487d08fbb) (w 0xd5c19647d18c76 0xcb4030832a8fbf 0x1f8e0ea82188fc3 0xe423f2c1d50b05))))) (q (q (q (q (w 0x14942c047e7849a 0x1fae2cf85ce8fd3 0xda43f6c2530729 0x1f5415282ca8fdf) (w 0x16cc2a147f18322 0x64410f47f38322 0xcec19c87088feb 0x1fe61a583848fef)) (q (w 0xcba3fdc5490a5d 0x1a0632f81d30d02 0x17423fec2a701a9 0x10f424647a58f4a) (w 0x6bc2e8443d895a 0x172c1e6856a8fff 0x9f419548018b9e 0xa24166480386a2))) (q (q (w 0xf442e8480581c6 0x7f42c148078796 0xffc2d3480983de 0xc540b983109017) (w 0x5c40ba83128623 0x20361158386862b 0x203e02b805d013d 0x20460b88175061d)) (q (w 0xde2409c1ab0331 0xaac19648158556 0x1b0c33148178546 0x206e254862a9033) (w 0x207638f85f30e39 0x198e33286630001 0x1772332c5f10c91 0xb74379481f8be6)))) (q (q (q (w 0xb84371482185b6 0x206e170881a9047 0x161a412c17f0a61 0x1922413c06100c6) (w 0xf3421448298b12 0x161a415c5cb0b9e 0xe1a416c05d00be 0x164c2c0482f85ba)) (q (w 0x20ce0d981129063 0x20d62f883350cb5 0x1c4241bc5930cad 0x13f43e5483985ba) (w 0xcba41dc4db0f97 0x17c432d483d89a2 0x4b426e483f89ca 0x7bc0fa821a9083))) (q (q (w 0x195c159861a9087 0xd9432d48458cba 0x212613a831c908f 0x1972425c45b0895) (w 0xf4c0de484d8b12 0x21462ab85c8909f 0x1972429c17f0579 0x1b0c354485588ca)) (q (w 0x1a9636186a48d53 0x16fa42bc3570cb5 0xf1c0de48598442 0x8ac36d41bd8792) (w 0x1c96101822d0e4a 0x138a42dc2e10e91 0xd0c37e485d8882 0x218622f83a090bf)))))) (q (q (q (q (q (w 0x15aa431c17504d1 0x21962e485cf036a 0xe82433c171062d 0xabc30e486988b2) (w 0x992435c6370c7e 0x15a2132c26702e2 0x99e31b863b0372 0x66a436c1b50c7d)) (q (w 0xb44437c2cd0356 0xe5c155839490e3 0x440c869690e7 0x6c418946978732) (w 0x17aa40cc3950726 0xa2c16848758a3e 0x21e6145833290ef 0x5ba43dc353065d))) (q (q (w 0x7d41c947bf8f7e 0x118432b487d872e 0x10e02183a090ff 0x1432440c3c50769) (w 0x1472285c50b073e 0x1df43ca450d8842 0x221623285e89107 0x221e2b284af0c6d)) (q (w 0x222631b81b90c75 0x28a333c66702dd 0x1fa2445c3fd0806 0x3bc00447e98b5e) (w 0xfdc26e488d81da 0xa2c2f7488f89c6 0x224e13f82cc9123 0x130a44ac5f30c55)))) (q (q (q (w 0xf7434b489789d6 0xf0c2a143db87b6 0x14942f44697879a 0x226e0fe86569133) (w 0xe0a44ec1fd02ed 0x179430d489f8696 0x9642e548a18552 0x22962aa85d09147)) (q (w 0x1742453c1610725 0x18b411088a98a8e 0xcaa455c2e9070e 0x18b2456c2a90566) (w 0x11a457c5490952 0x22c605480a50032 0x187a459c28b0bd5 0x5da45ac1770b36))) (q (q (w 0x105c2dd48b78b2e 0x22ee06d84749173 0x14fa45ec1d910f1 0x105428e48bf8ab2) (w 0x230e25f85109183 0x11d2462c4e50a31 0x13e428c48c7874e 0x232e0f981da9193)) (q (w 0xb3a466c3b7091d 0x1462467c18905f2 0xd5445348d189d6 0x1a86350839891a7) (w 0xf9a46ac36b114d 0x63445f48d7873e 0x14aa0c6c1770b4e 0xcec1c1452b8a92))))) (q (q (q (q (w 0x2366207851a917f 0x1e6a46dc5491171 0xedc24548dd83b2 0x23861a1831c91bf) (w 0x238e24580290919 0xa416748df91be 0x17c432348e58056 0x23a620b85be91cf)) (q (w 0x146a475c4950a31 0x9c0cd48ed882e 0x23c616582cd11df 0xb2c166817311dd) (w 0x23ce22d826691df 0xb3a47ac3a708e1 0x6ac31f48f78362 0x14fa47cc55d0a7e))) (q (q (w 0x17aa47dc55d0316 0xe6247ec6090502 0x16bc330469b8d36 0x2406181817691ff) (w 0xed2481c4170a29 0x241629e853f0056 0x1e1e29e87870a89 0x1452483c5550c6d)) (q (w 0x195a484c41709d6 0xf642c1490b8c0a 0x18cc166490d837e 0x2446275851a921f) (w 0x15a2489c4e511d5 0xa042f64915835e 0x1a7c1cc49178c12 0x24661f084da8d3f)))) (q (q (q (w 0x17a42f782a90c3d 0x7a60f485909237 0x198248ec4230b9d 0x4bc271491f8b52) (w 0x21962d488649243 0x195a491c40f0a39 0x1941f3492589fa 0x5da493c5810afe)) (q (w 0x146a494c25b04aa 0xd54196492b89ca 0x24be1d38720925b 0x24c619181ef03b5) (w 0xc6a499c3d90e41 0x15542e449358676 0x24e616d8386926f 0x24ee16680270595))) (q (q (w 0x18ea49ec06307cd 0x2e43fe493f85ee 0x2176287885c8ffb 0x233a21ec0e50879) (w 0x16b43d448cf81ce 0xe261c487f08f53 0x23f8c49d1175 0x19ac00046698cd2)) (q (w 0x19ae33b816e8003 0x5ba33bc67902dd 0x19f40b746798cf6 0x5be33f816e8cf7) (w 0xe6233ec6990731 0x1b0c35743998d3a 0x19ce36186728cff 0x1a0a33ac6c30ce9))))))) (q (q (q (q (q (q (w 0x1b0c34246838d86 0x1a6636286a68d0b 0x19f233bc6c50ced 0x1b0433c467d8d8a) (w 0x1a6e360869a8cf3 0xe6233dc6bb0cf5 0x1ab433843998d76 0x19a635686688ce3)) (q (w 0x1a2234ec6ad0d3d 0x1a5434946898d2a 0x634a80008d27 0xa4234ac45b1141) (w 0xecc224469f832a 0x2382353c0c70012 0xb1c3d546ad823a 0x1aee20085ce8d5f))) (q (q (w 0x21c2360c3bd0f7d 0x4ca361c0050182 0x1312362c32d00c2 0x1a3a3bcc64b0ef2) (w 0x1164442468f8cd2 0x17ac22d85ee910b 0x22ee2d586609143 0x1932470c3490cd9)) (q (w 0xe524a0c34309de 0x304224494386ce 0x251e0638448928b 0xe124a4c61f0bd9) (w 0x10bc2f6494b8442 0x21d61358874929b 0xf6a4a7c3570cb9 0xc1c0bb4435886a)))) (q (q (q (w 0x175c26249518602 0x2162356c64b0d5a 0x7cc2d349538b12 0x36c23949558b0e) (w 0x2566011800892af 0x1ad24adc2e10c55 0x164c49346b58d3a 0x163c34e86b892bb)) (q (w 0x220f5c1eb0d73 0x136c26e80bd00c6 0x224afc48d11c6 0x162c3df496181d2) (w 0x7d413147bf8b1a 0xe4a4b1c3970726 0xd4c1ca4965866a 0xaac0bb496784a6))) (q (q (w 0x25ae308865692d3 0x172a4b6c42f0919 0x17c431d496f8b2e 0x13bc08e86ac92e3) (w 0x1b0e06386c28d5b 0x229a4b9c2b30cb9 0x94249497585ea 0x25e61fb857e92ef)) (q (w 0xe824bdc1f502ed 0x177a4bec5030a0a 0x117c43f497f8a3e 0x17040d1862890ff) (w 0x1adc2c749818aa2 0x1ade154832c8b1f 0x260e13a851f0bb5 0xe524c2c42f0989))))) (q (q (q (q (w 0xe6c493498784ba 0xf1c1e185c89313 0x173c1e685ca9317 0x1e561d98794931b) (w 0x17423bdc5af0ef5 0x149448d498f84ba 0x264e292857e9323 0xa7c30049958b5e)) (q (w 0x10ec2f446018c5a 0x180431349978c16 0xa0430685ea8c03 0x266e0c582ce9333) (w 0x26761f783ed0811 0x102402680110001 0x2bc21c4011881a 0x1472057c47108ea))) (q (q (w 0x1aac27d4439882e 0x2cc21b44fb8d36 0x15fa21bc5db0bb2 0xe5a2ecc59507c2) (w 0x1aae0b1869b84ba 0x1034204804d07bd 0x1ebe2d487ae809b 0x16ec2e083f303d1)) (q (w 0x11044af499f8a92 0x143c48f495f8a1e 0x4bc1f284de9343 0x4bc1f284e09347) (w 0x269e3fe8110934b 0x14fa4d4c3d90815 0xcba4d5c545078e 0x162432b49ad86ae)))) (q (q (q (w 0x187c3d088ee935f 0x26c62c9865c91df 0x16a42c9878f106d 0x264c1fb89268f1f) (w 0xa9414949b38a4a 0x26de199832f136b 0x1eba4dcc98b0915 0x26e44ddc3cb07a2)) (q (w 0x17aa4dcc5a90b26 0x19624dec60d050a 0x49c19749bf8bc2 0x224e1c1d91383) (w 0x249a4e2c0e901ca 0xcec1c249bf937e 0xf9c0038448938f 0x272e311864a9393))) (q (q (w 0x1efc17382370701 0x193432585fd0bf6 0x15fc0e785a68bf7 0x73c19749cd8b0e) (w 0x16ea4e8c353139f 0x1772209c4130b16 0x155c29349d3885e 0x164c2d487af124e)) (q (w 0x275e14582ca93ab 0x44c08a80b501a9 0x18ac41a838293b3 0x276e27c851a906b) (w 0x1a1e33c86870389 0x277602686a50d19 0x1ad42a943ed87da 0x1ad617b83908aa7)))))) (q (q (q (q (q (w 0x65a4efc25d0b9d 0x278629f853d0056 0xb4c4f1c4950c75 0xe824f2c3830a32) (w 0x12ac1d049e78abe 0x125c28a49e9895e 0xf1448249eb89e2 0x12d41d049ed8a7a)) (q (w 0xc241cb49ef896e 0x117c1fe876e93e3 0xe742af886a8edf 0x27ce30e863a90d7) (w 0x27d62cd88090cb9 0xe824fbc30b02ed 0x125421c49f98b32 0x27f6184863e93f7))) (q (q (w 0x27fe2c4836b0cb9 0x28062cd835f0cb9 0x280e309835b0cb5 0xa4a502c50f0cc1) (w 0xcac503c32f0186 0x282e2d785269413 0xb3c22d8539091d 0xbf4075863f0c76)) (q (w 0x283e178863a941b 0xcb2508c35d139d 0x1872509c35904fa 0xdbc32e4a158566) (w 0x139446c4a178b36 0x286e17d81769433 0x157450ec2fb0c7d 0x172c0d8863e943f)))) (q (q (q (w 0x28862c985a90ac2 0x5da511c03f0225 0x147c2c04a258c26 0x28a61b78176944f) (w 0x2202218c4310869 0x243c2f544358052 0x28ae20785ce921f 0xcaa507c609141d)) (q (w 0x28be1458a2d839e 0x242a518c8f913c1 0xfe426d4a338f96 0x13fc4854a358802) (w 0x143c51a89e8946f 0xff41d04a358882 0x28ee145832c9473 0x28f630482850bd9))) (q (q (w 0x28d64f48a35146d 0x242c32c83610a11 0x168432c4a378c0a 0x17a44a385ea947f) (w 0x29061a98390928f 0x1ab2521c28b11e1 0x6d42b446ad8686 0x291e2ca83a0948b)) (q (w 0x1a2a524c5f10c95 0xe8211ec23d0cee 0x15540cd467788b6 0x18441d0468b8ac2) (w 0x29362cd86589497 0x293e2cb82550b9d 0xe824abc49d12ad 0xcb24b5c7cb12d6))))) (q (q (q (q (w 0x12e2528c2a90566 0x12e62c989bb10fe 0x1422529c5f30c95 0x8dc3364a55873a) (w 0x5f429642338466 0x58c1c9417d8a9a 0x295e17b83928a9b 0x17fe34e86bf0bfd)) (q (w 0x145252cc3f710c1 0x9443e14a5b881e 0x29761ab8393072a 0xa8615084530bfd) (w 0x123252fc12f1179 0x17a2530c44501da 0x299621d8a638c0e 0xa8632682a10c8d))) (q (q (w 0x164c4dd887f0741 0x228e2ac88a290ff 0x21a24ddc2870bd9 0x1a7435f486987ee) (w 0x299e24d851c8d7f 0x29a629e83d10f0d 0x21161cf859f1089 0x29ae2ae830b0c7d)) (q (w 0xe1a536c2e30cd9 0x16e628e862d0b72 0xcb2537c43308e5 0x9ac1654a718f36) (w 0x29d6309863a94e7 0x18da53bc6130cb5 0x18fa53cc6570ede 0x18bc2e44a7b860e)))) (q (q (q (w 0xe4253ec59f0cae 0x118430e4a7f8442 0x1312541c6391503 0x151c2e04a85823a) (w 0x1e1e2928786950f 0x2a2601380c10011 0xcca545c2e90e61 0x1840044a8d83aa)) (q (w 0x2a4625488d0951f 0x1cc2549c5250b0d 0x15443df4a958952 0x75c10d4a978a9e) (w 0x2a6254dc0811533 0xe0a54cc081049e 0xd1c1c14a9d85d2 0xa7c3254a9f85c6))) (q (q (w 0x19aa550c3470706 0x1462551c223044e 0x108c3f54aa589da 0x88c113816e8fd7) (w 0xcbc1528332954f 0x2aae095832e9553 0x2ab623084570bd1 0xcba557c0830439)) (q (w 0x14945564ab183aa 0x2ad6152865a9567 0x251255bc1870a7d 0xa14195445788ae) (w 0x16041fc83e6928b 0x1afc3004ab98b0e 0x1afe18283968c03 0xbfc1c94abb84ae)))))))) (q (q (q (q (q (q (q (w 0x250e1288942957b 0x2afe1b3836302ed 0x2a40dd83d51161 0x2b0e0d7819c9583) (w 0x25564c9852512a9 0x27b4562c3d10741 0x2b1e29285af1566 0x2b2614286090bd5)) (q (w 0xcaa565c1870431 0x1bda566c32f0186 0x1f2c26e4acf8686 0x2b4e2c485be95a3) (w 0x2b560b882431001 0x137256bc3f50851 0xdea56cc3a108be 0x2256dc1f5054a))) (q (q (w 0x116451c4add817e 0xa42271c4e309be 0x28e62f785e90552 0x124c24683c5076d) (w 0x2b8622085ee95bf 0x11042f482a90bdd 0x2b8c14885ee95c7 0x223c56c4ae38882)) (q (w 0x2b960c882ce95b3 0x14f42a281af032d 0x2b9e19c83848a7b 0x15fa574c4010b4d) (w 0x44a465c5871196 0x15a431c4aeb803e 0x2bbe200850895db 0x19aa578c65b0cb2)))) (q (q (q (w 0x9d415e46858d0a 0x2bd61298a4095e7 0x2bde1e883c70921 0x232a102c2050635) (w 0x194c50a4af98b52 0x137c20085848ca7 0x7f42d34a1587c2 0x8c012854495f7)) (q (w 0x12341d68ad895fb 0x151c2de4aff8926 0xc6c0bc8a729603 0x103c4544a738416) (w 0x291e4038a469607 0x18e2582c5390335 0xa42562c7ab158a 0xfdc15285850646))) (q (q (w 0x2c1e2cc86570cb2 0x196426783230b09 0x195441e44cf8cae 0x161c32f84de907b) (w 0x15c426a86609613 0x196c1928b088ae3 0x132432d483d907a 0x20f42b983230cc2)) (q (w 0x18e43d584cf0ae2 0xe844f483d1128e 0x17ac2f480c7160e 0x1962267caad0c0a) (w 0xa8c0bb859b06be 0x133c31d88890f56 0x18142f585e9018e 0x16041fc8586899f))))) (q (q (q (q (w 0x198423b8946907b 0x2ab42f4857b07c2 0x2c1e116820c8af7 0x1032584c8b90e31) (w 0x2c361d38b0b8832 0x1ec3654b0f80f6 0x2c4e2c48b089623 0x5a258ac5470afe)) (q (w 0x137c03689470966 0x2ab444580a3014e 0x1d2a036c0751622 0x125458387431212) (w 0x1032484c85d0e87 0x231426f4b07874e 0x1b424a8909128e 0xe842b481bb036a))) (q (q (w 0x1702484caad07a2 0x106c2e04b17882e 0x2426484870a9633 0x1d8458dc17f0421) (w 0x1c2c03689090e5e 0x6d40dd8aad0742 0x2c5432f83d10ad2 0xca419183910af6)) (q (w 0x18d426781bf03aa 0xa440da8aad0742 0x31c1e8856902e6 0x1d6a036c5eb0bd2) (w 0xe122bdc76911a2 0x10e42bd4635845a 0x12542678a150af7 0xf441d0883d0cbe)))) (q (q (q (w 0x12542bd4909955a 0x2324382457b899e 0x16142c488b90ed2 0x133c2bd83e10256) (w 0x31c0b98291092a 0x1b448485eb0bd2 0xf4455683a10ad2 0x73c2c2406d8a8e)) (q (w 0x12ec18581770b3a 0x15ee151839b07c2 0x242606387ab0742 0x1c8a47ac49511e9) (w 0x1c8e47a872b10a6 0x255c377472b85a6 0x1cac47ac74f0e5a 0x9ac26a86610b62))) (q (q (w 0x214c385472b885e 0x16c439188f492af 0x242425b872b139a 0x9ac26784410af6) (w 0x1eac1698aad085e 0x17a4063806d0c72 0x10e4397457b8bd6 0x1cae21c87608e47)) (q (w 0x16c4391c72312ae 0x15ec4a384770cc2 0x9ac036863905a6 0x2ab424a85eb0bd2) (w 0x16242a38b0880db 0x251c26a899513da 0x17a447f85af08ee 0xffc213457b955a)))))) (q (q (q (q (q (w 0x11dc4a384d50afe 0xf2c55685e90cbe 0x5cc194829091eb 0xffc2b484e30b0a) (w 0x2424213863907c2 0x17a422083cb018e 0x1b447a8aad0bd6 0xb4c39143298af6)) (q (w 0x255a271c49504d6 0x1d84378874705b6 0xe4403a87430e5e 0x18e448a81b5005a) (w 0x73c0bb803909c6 0x133c56488dd0646 0x19842d885eb04d6 0x17a423c847b0966))) (q (q (w 0xfd42c281bf085a 0xca44a3842707fe 0x1b41e588f5155a 0x5cc57640398af6) (w 0x1c2a194c2910f56 0x19842d883290072 0x15ec03683cb11ea 0xe62f585e9018e)) (q (w 0x159440381b10c71 0x2b240e781770742 0x176426a8ac50b0e 0x247c2d48477128e) (w 0x17a40638aad0072 0x165c2c040398bd6 0x24f4197406d8b52 0x16040fe85870653)))) (q (q (q (w 0x73c41e83a1087e 0x1eac44482a302ee 0xe42f580c70c76 0xed429e44798bd2) (w 0x1c5a271c3e70006 0x15ee3898719125e 0x15c62f48571128d 0xca2391c8970e29)) (q (w 0x11e41ce85710882 0x20f42c3858103fa 0xa8c0bb87ab039e 0x31c01c88890c76) (w 0x1c32194c5eb0bd2 0x9ac06b82d3057e 0x1b42d7826715ee 0xa8c0bb87ab039e))) (q (q (w 0x17a406388890c76 0x197c01c86370bd6 0xf642bd44798652 0x1c4444f86f68ae3) (w 0x2c4c2c2457b8e3e 0xca42d784790ae2 0x151c0bb81cf00da 0x222431b87ab0546)) (q (w 0x17a406380390c76 0x2bec19740398bd6 0x161a23cc83d0b02 0x75c10f45719266) (w 0x13944a747438b62 0x16cc0ce489f8b12 0x256247ac21b042e 0x242610d821900b6))))) (q (q (q (q (w 0x724497c32f159a 0x1964232861a927b 0x16024e6c65d12b3 0x90c4844a1583f2) (w 0x39c1684ac58b5a 0x22843d04aed831e 0x16b410c4af78bd6 0x2c2620c851a95f7)) (q (w 0x2c5619981ef0659 0x1d0258ec9ab0769 0x14fa58fc745074e 0xaac1954b218a4a) (w 0x6c40d582189647 0x166c4ac8a00964b 0xd7c504495986be 0x2ca622c8448964f))) (q (q (w 0x87a42ac8550c35 0x16b456a4b2b8396 0x1602596c5a115ab 0x16c40e58b2f8b36) (w 0x2c8e1518b229663 0x1c2230cc8550c31 0x1b8242ac4eb09da 0x1bb2599c7070952)) (q (w 0x1bea376c75d0952 0x164c2e5475d89da 0x2cde2228ade966b 0x147259cc18f05a1) (w 0x16c455c4b3b8832 0x2cfe2d78542967b 0x215438084f90ebd 0x1d7e30286588e03)))) (q (q (q (w 0x2c8a5a0c3510725 0x75459e4b4383aa 0x1e262d88788967b 0x25325a2c1d50b0d) (w 0xf44427494d8be2 0x2d1e0ea8acc909f 0xe5a5a4c1d51649 0x2d0c1c94b4b860e)) (q (w 0x12a42864b4386a2 0x123447180f0969b 0x2bf40c9821c969f 0x2abe0c28aae96a3) (w 0x7240e9800902ee 0x20c040800896a7 0x2d4e5a9821b16ab 0xffc1e685c5084d))) (q (q (w 0x84013821c8b8b 0x28a25acc65f16af 0x1c7c37b865d0c26 0x5da514c4eb09da) (w 0x2d6456e4b5b83e6 0x5da5aec2cf0596 0x2d861248b5f8486 0x25f41fe87cb0a11)) (q (w 0x19743d68b6388ca 0x24f25b2c1ef03e6 0x2d9e0fe81f90b62 0x24525b4c1cb00d9) (w 0x245631c863b07a2 0x68c14e83ef0d81 0x192432385bb03ce 0x3c01a46c18b7a))))))) (q (q (q (q (q (q (w 0x19c40b7400f8782 0x24404981e3001e 0x10ac1cd842c801f 0x78e1cf8428806b) (w 0x22b41e0c0610659 0x862215c2a90566 0x10b632f81f303f2 0x149a338c5490b79)) (q (w 0xd845554b6b8bc6 0x2dbe1ab839096db 0x25ce2c98973106d 0x1972428c5ab10a1) (w 0x172a5b1c65916c6 0x173a5b8c5550b56 0x16a44c64b738b52 0x168450c865c96eb))) (q (q (w 0x28640fa8b749433 0x16a44fa4a198b42 0x28642148ad707fa 0x2de6276851a96ef) (w 0x2b44098c0630261 0x1b8c287843d09b6 0x147424d84a90e26 0x13f432b845b0e3a)) (q (w 0xe845bc871512d6 0xdbc37b8b770846 0x103c50c8b6306be 0x16ac2b5443d8b42) (w 0x196227ec5cf0ba6 0x164c2b5c61306b6 0x28843b787ae9433 0xc1c5b74ad18ac2)))) (q (q (q (w 0x2dee3f886e296ef 0x172a5bec22b0d95 0xcd41c282210b52 0x158456885930cba) (w 0x2e0612c8b6e96ff 0x20dc3198b7f0e22 0x28640bb8a2115a2 0x28662c986588c67)) (q (w 0x190630986410556 0x2b4637b83390705 0xc04388883712fa 0x18ec2af861305a6) (w 0x28840bb86130c82 0x20da319c6330e1e 0x2a9437b462f8c5e 0x1f2c4be86418e2a))) (q (q (w 0x18cc24a855f0c5e 0x288624a851c8c5f 0x18bc31987af081e 0x18ce21283a08c5f) (w 0x196a5bfc35b1431 0x13ac38a4b8386da 0xf441e2877a970b 0x16644998992970f)) (q (w 0x14942d78ab31236 0xa4400388ca9267 0x23740bb818b030e 0x16bc2f485ef0c12) (w 0xcd40ad4b898a4a 0x1c57c4b8b8dee 0x14fc0c581870522 0x7cc46e81770ab2))))) (q (q (q (q (w 0x16bc4ca858712aa 0x208c3144af98a4a 0x12fc1f389330222 0x14942f485f10746) (w 0x143c57f49338e3a 0x1c64499871515ff 0x15640dc81bb076a 0x61c29f89ab0a8e)) (q (w 0x14942d7817703b6 0xe7c48d493380ca 0x2bfc4d983e70cba 0x72c4f083c7076a) (w 0x1c34499817103de 0xa3406180b9017e 0x16bc00280c7050e 0x24ce03285770a4a))) (q (q (w 0x156432e897b0b9d 0x2e3e0dc82ce971b 0x18341488b8d0ada 0xfd4353891b128e) (w 0x15dc4d983e7073e 0xecc48280290056 0x19449980090762 0x2b3a353c5af0a4a)) (q (w 0x45c18d8acf82b6 0x5dc0f881ef0642 0x182c148871f171e 0x10fc2f4860f08d2) (w 0x1a9c1f083a1110a 0xec40158029120a 0x1c3c49980090766 0x1940df85250b5e)))) (q (q (q (w 0x4445bd46a784d6 0x2b1c21f85e908d2 0xe8c29283e10742 0x108453349338e26) (w 0xfec05186cb16f7 0x1c6449983e707ea 0x24142ac81b9036a 0x7c01481770e26)) (q (w 0x1c341d983b115fa 0xa14145879b039e 0x1c7429285af0d4e 0x1422446a780ca) (w 0x11140044933876a 0xf844994b8d8766 0x111c0044b918742 0x2e441cd83b1124e))) (q (q (w 0x1a9c2f788a1171a 0x14942d7857700ca 0x2e4e1f280088d4f 0x27264e48b95888e) (w 0x164c2b8c5710e31 0xeb41d889c91236 0x20f42c083a3073a 0x2e5e29285af0d4e)) (q (w 0x30c05f8aff0769 0x1b42b64aff800a 0xecc0c6890502e2 0x183c3058aff0012) (w 0x16041f2843f0bd2 0x20f45cb83a11142 0x2bfe29285af0d4e 0x191c32484ef1715)))))) (q (q (q (q (q (w 0x17a438f85f108d2 0x18c1da843b132e 0x1c541f3800300b2 0x2e5c1d0888515fe) (w 0x1a9c2c0883d0b12 0x2be2353c5250b5e 0x10ec4cb85e90c1e 0x2be6292839f1142)) (q (w 0x27841408af70599 0x14fa57bc1730ada 0x17ac148818b171e 0x121c57b861f02ee) (w 0xe842ca85991236 0x75c0ec83b515f2 0x26540f98003000e 0x14942d786a70b0e))) (q (q (w 0x2be44fc891a890f 0x265429283b3171a 0x166448d4af78d4e 0x24ce29283a11266) (w 0x171c142821d03b5 0x26540f98955031a 0xe7c2d78afd0b0e 0x11c22e3c5251142)) (q (w 0x117408886e3093e 0x15b42f481b9085e 0x2acc2e385930c16 0x14e400f80291266) (w 0x2bdc3898905076a 0xe8c29285af090e 0x117635389950e3a 0x17a4307860b0319)))) (q (q (q (w 0x16ea0c6c39f087e 0x6d405186cb0836 0x10141ff87190ada 0x7c0c683a10bb2) (w 0x24141da854715fa 0x161c4ca81f30b12 0x117429285af0d4e 0x21740308af6831b)) (q (w 0x1a9c2c3845d031a 0x28a0c6c5250b5e 0x8441058b110442 0x1b2c5888b0a88bb) (w 0x117438544878146 0x6fc41681d700ae 0xf241e186a70b0e 0x16bc0c689ab02f2))) (q (q (w 0x193c27045c78a4a 0x17a42f7891b0186 0x127c4ad485d888e 0x2a2405d81110dc6) (w 0x1c34465828f0bde 0x5dc0d5818b030e 0x161c4ca81f30c1a 0x24ce2f885250b5e)) (q (w 0x127c4ad82cd0e19 0x2a2405d81110dc6 0x24cc48d87a1018e 0x2442e89470be2) (w 0xf244d587130b8e 0xe741e283ad0762 0x1c743538995031a 0x5da0c6c5250b5e))))) (q (q (q (q (w 0x161c0f985c791f2 0xf141d889c9132a 0x181c29285af0736 0x2d6a353c18d0c12) (w 0x241441e89950aba 0x2e3435383a11722 0x182430385250b5e 0xac5c446a7831a)) (q (w 0x7cc0bb855d0a7e 0x63429285af132a 0x24ce146800890bb 0x278629f89e10056) (w 0x24dc38c83a30e41 0x21741ec83f507f2 0x181c2d783a1107a 0xfe6292818d0c12))) (q (q (w 0x191c32484e5159d 0x16042c481ff03fa 0x16bc0b889e10396 0x2e438785c70a4a) (w 0xec4004879b0186 0x17bc1fc83c50ab6 0x16bc2f886090d4e 0xfe638f818d0a4a)) (q (w 0x17ac2d782810651 0x135446b45c78a4a 0x2cac47f88cb1722 0x1a9e29285e90b5e) (w 0x5dc353828b0071 0xac482855d0b8e 0x31c00483b115fa 0xfe42f485eb171a)))) (q (q (q (w 0xec60c685250b5e 0x5dc2cd87ad0fd1 0x133c2f5828111f6 0xfe629285af0c0a) (w 0x5dc0e8806d0ae1 0xec41d1828111f6 0x14942d7818d07f2 0x28c45b381768ae3)) (q (w 0xe841e2855b11f2 0xa4446e8581107a 0x14942d786070c12 0xfe41d880070006) (w 0x15c41948571031a 0xca60c685250b5e 0x1c2c0d481ad090d 0x75c02b81771016))) (q (q (w 0xeb44e4448783e6 0x16bc2c3883d0742 0x6341fc83b10006 0x149419488a10bde) (w 0x20b41d184868ae3 0x157429f8065132a 0xec42b881d102ee 0xca42f5860907f2)) (q (w 0x121e2d78525031a 0x16541d0880711f1 0x157429f81a9090e 0x1940e8899502ee) (w 0x17ac45086090ae2 0x6341fc83b10652 0xe820c6c5250b5e 0x2552194c5950aae))))))))) (q (q (q (q (q (q (q (q (w 0x1834194856d0736 0x17ac45086090763 0x265429e81770502 0xc03281d703a2) (w 0x14942d78545035e 0x220e8c18d0ef6 0x17ac0ed80c70326 0x121e3048ac90bd2)) (q (w 0xa14004819303b5 0x15c62f485eb018e 0x121c2b8860f0761 0x6bc0f9857702ee) (w 0x1dec29285af0a8a 0x18a21d8c1d1031a 0x1c740ca870d05c2 0xfd41fd845c8b8f))) (q (q (w 0x1b8a22ec5570742 0x117453485c70222 0x1c2c29e8afd003a 0x6fc0bc877b0a8e) (w 0xad42f883b11326 0x183c48d8a89059a 0x15c415482af0c1a 0x15140e88175090e)) (q (w 0x117629285af031a 0x11740c98b950e45 0x183448d871f085e 0x5d424385710c1e) (w 0x7440c685250a8a 0x16bc1d8899307b2 0x121e34f800888bb 0x28a42614571818e)))) (q (q (q (w 0xe8443483e10e2a 0x17ac450861f0ab6 0xf640e8842f0ae2 0x190c0e783b11326) (w 0x15140d7845d02ee 0x6343bd85250b5e 0x14146853c8ae3 0x1972243c545090e)) (q (w 0x26242b645c789ca 0x15c438f86050762 0x121c2f784470bd6 0x5dc0e781d10396) (w 0x16bc2a281af08ba 0x1a7e0c6877b0a4a 0x82a21ec43d0b9d 0x2bf405186cb045e))) (q (q (w 0x1a7c1e683d50012 0x181421e87190ada 0x17ac2f785710e3e 0x72c0e7870b090e) (w 0x11740bb81ed03e2 0x5e40df81d10762 0x14942d78545035e 0xaf20e8c18d0ef6)) (q (w 0x9c08886e305c2 0x15140bc82030a7a 0x28c36543b18e1a 0x16f42dd82210836) (w 0x64c004882d00b2 0xa8c15383b10e16 0x18342f5826b0502 0x29a40bb83cd07aa))))) (q (q (q (q (w 0x166c38e87190ada 0x6bc2a383f90b26 0x161c0c6877b0a8a 0x14940e885810b12) (w 0x2d9c14843b18b5e 0x83a1fcc1750322 0x28c3658b11045e 0x15140bc8487105a)) (q (w 0x1c2c2d78525031a 0x1b2c11785bc88bb 0xa2c29e8afd0146 0x17ac1fc870b08ba) (w 0xe741e683d50c3e 0x15140d785470ada 0x1c642c4818d0ef6 0x169c0ff81f902ea))) (q (q (w 0x7442c083b1107a 0x225a1fcc5af0a4a 0x1c54217858707b2 0xe8430385e9087e) (w 0x20f40c6877b0ab6 0xfe429285af03a2 0x56a1fcc3b10e3e 0x64c004805900c6)) (q (w 0x1c544a086f709c6 0x17a4387843b087e 0xa0414282a5054e 0x5dc44288a10c1e) (w 0xfe42ab806d0652 0x15140d783b10e3e 0x161c41e818d0ef6 0x14940e885810b12)))) (q (q (q (w 0xa1c45043b18b5e 0x6bc036832902ee 0x16040c6877b0a8a 0xec42d7852503a2) (w 0xe74303878687f3 0x156c1d0445d8b5e 0x5dc2cd845d1236 0x6bc06382870bd2)) (q (w 0x16040c6877b0a8a 0x14942d781d1107a 0x169a143c3f90762 0x156c45a81750c1a) (w 0xa1c2f588a10742 0x7442c0883d07f2 0x6343bd8545035e 0x1c720c6c5af0a4a))) (q (q (w 0x125424d81d18c7e 0xdd40ba8376850f 0xdde17b8a4086eb 0x15b21d8c11d098d) (w 0xbdc31f43f9879a 0x126c24e86f288bb 0x138e25486ea890f 0xa522abc4a90dc5)) (q (w 0x15c615485e5018e 0x121e24384e30ea9 0x237a271c2a90595 0x19822dec48b078e) (w 0xda41c8469f8b62 0x17410c46a7847e 0xb2c05f829480bb 0x126c38946eb859e)))))) (q (q (q (q (q (w 0x1bdc21089da8e47 0x1e1e0b281610d96 0x44a405c0eb0e25 0x1e9a42ec03b01d2) (w 0x17410e47a783ae 0x225e202807080bb 0x55c0ae865d00aa 0x834486840a916b)) (q (w 0x1c2c3658b110832 0x235e12981769197 0x63438d48fb84b2 0x291a4a0c717121b) (w 0x255631f863908c2 0x26260da81af0439 0x121a4c9c23b0b7d 0x8324e4c4950c7e))) (q (q (w 0x13ac35283df00a2 0x162c4f585150d1a 0x102c20683a50b7e 0xe942a94051882e) (w 0x154e0ea88ac87bf 0x240c272884d0b7d 0x19724f0c4170d4b 0x105c3974a298b32)) (q (w 0x185630a83a09463 0x944523c25702ed 0xc0c066811494d3 0x11ec22b4a8993de) (w 0x11ee232865288af 0x1762329c50f0f8d 0x16c43f245d98b52 0x1f962d589368f8f)))) (q (q (q (w 0x2492451c5ab1145 0x16cc56549258c16 0x2b2e2d48b34926f 0x2562567c0ef1671) (w 0x16c43d3495982ea 0xf7e1d383de8f4f 0x22a506c4ab1419 0x26ca044c0890006)) (q (w 0xe6c4ea408b8b5e 0x228430f85ea9367 0x25de010897693ab 0x1b7a3fac5b30fe9) (w 0x10643644af78832 0x2bfe176839095f3 0x5da585c4190d95 0x2ce61798b3585da))) (q (q (w 0xf9a5c4c3a70a5d 0x60c4004b8b87ea 0x8725c6c5ad0322 0xb3a5c7c05d010e) (w 0x64448a4b918042 0x26ac2b64b95859e 0x72c10c4b978a7e 0x2e6e1b281769733)) (q (w 0x16042bf806503b5 0x24e03c809280cb 0xb325cec18f0011 0x1d0a5cfc6390552) (w 0x20f42d347438322 0x2c742a24ba18b02 0x2dfe1578b7e963b 0x4ca21ec5a10879))))) (q (q (q (q (w 0x72c57d4ba3817a 0x11e1ea8046974b 0x5da039c40500e5 0x2b525d3c35306a2) (w 0x94c1bb4ad58b2e 0x2ea605e832c86ef 0xb325d5c5931399 0x202c3714bad81d6)) (q (w 0x2ebe2ba85ca9017 0x1bda5d8c5a10cb9 0x186451f4bb382c6 0x7cc1954bb58b42) (w 0x290c0d489d6976f 0x2ee613e81769487 0x2ac25ddc23f1481 0x19ec3484bbd8256))) (q (q (w 0x1a4640e871a8cf7 0xc1c5dfc2450721 0xcbc03181329783 0x15243144bc3959a) (w 0x7542d8892e978b 0x17a25e4c24b178f 0x11044714bcb8882 0xd4c1a88a46979b)) (q (w 0x1602523c393072e 0x1f840994bcf8a4e 0x24861f2892097a3 0x2ee25e9c35d1385) (w 0x2f56199832f06ba 0x282e2c18a0b0b09 0x2f5e12882571771 0xcca5ecc28b0655)))) (q (q (q (w 0x9c1664bdb817a 0xb325eec28b13ae 0x2f7e01381891772 0x123424983c510c1) (w 0x73c5ec895890c3 0xf1425e495986a6 0x2f8e2698bc297c3 0x282a5f2c4011415)) (q (w 0x39c0884be797c6 0x2fae26c858697d3 0x18725c8c0231721 0x161a5f6c28b04fa) (w 0x16c44164bef8b62 0x3ac3714bf18f12 0x285650a8ba097e7 0x225fac22f0d95))) (q (q (w 0x3b41664bf783b2 0x2fee0c882ca97f3 0x192a5fec18b1639 0x16024a6c4c5129a) (w 0x2a0c22e48299052 0x24225ffc5611507 0x13e446c4909825a 0xd5437b83570e3e)) (q (w 0x173c2c4864c9803 0x1c7c27c83351802 0x9641aa86f706ae 0x16a41a9835102ee) (w 0x300e27c88ec9803 0xd5437b83570e3e 0x18fa600cc010e32 0xb02602c6391502))))))) (q (q (q (q (q (q (w 0xafa603c2e101b6 0xbc450d4c0984ea 0x302e1ad832c9437 0x196a606c30d0c75) (w 0x197c5a8489b9136 0xbe40c182ce96a3 0x30461798176981f 0x304e12c85611595)) (q (w 0x59a60ac27f0595 0x286260bc2cf01ce 0xe441298c13144a 0x20c62d48830944b) (w 0x30661b2836902ed 0x18e2512cc13144a 0xd5c1954c138c0a 0x30761ab86589837))) (q (q (w 0x2b2a60fc9511449 0x94c51286590c62 0x18c62c98c1f06d2 0x1c260fc4a90a31) (w 0x30860ae815700aa 0xe4a611c11d0ded 0x5fc3b14c2586ca 0x218426e4c278e62)) (q (w 0x21862878441111e 0x223e1e383d10ca5 0xf0e1e183cb0ca5 0x1e7429685f110e9) (w 0x73c59743cb8c52 0x21d61af8a2e8ca7 0x160a597c1bf0415 0x2f7c1674c2987c2)))) (q (q (q (w 0x2ac13982c29857 0x30b620285a68157 0x2253dc55d14f5 0x9c159842b1752) (w 0xaa415782cb059a 0x14642f889e2985f 0x1d1a618c4f90c96 0x982366c7250d9a)) (q (w 0x98605280a10366 0x17b2392c24b0729 0x2fc2464c338516 0x30de1288394986b) (w 0x1a72433c17510cd 0xd1c4704c3989e2 0x30ae0738c2a91c3 0x5da025c04b038d))) (q (q (w 0x1a820e3c241048e 0x161a61dc4f509e2 0x12c1074c3d87ca 0x1294460404b8416) (w 0x30e627a8c389183 0x6560ca80e7059d 0x60261fc5d50dd5 0x105c3cc4015802a)) (q (w 0x14fc4c48b968303 0x310e1a0866c9883 0xb5e16f82d70cd9 0x14b2622c1230011) (w 0x7643ed4c4782fe 0x16461f985908fb7 0x26ac2a28afd0769 0x312627c86fe876b))))) (q (q (q (q (w 0x30ec4e5c9cb0a31 0x2a7c1c188c10cda 0x272e4e583829183 0x163a54fc5550c71) (w 0x1654614458f8cf2 0x30a611d8b188cf3 0x312e37f84f91611 0x5da626c1a90339)) (q (w 0xd9c3eb4c4f86ce 0xd8c17f88a68faf 0x1824180863a98a3 0xa9415187e698a7) (w 0x315e2ac8aca98ab 0x168432e898d12f9 0x171e2c485c698b3 0x2b0a62dc59913dd))) (q (q (w 0x27bc31f4c5d8046 0x274e2f889d298bf 0x2b2a630c6050cb5 0x23642e74c638372) (w 0xe42c4866498cb 0x148c29846658fd2 0x19fc33980e1002e 0x2bcc13682731546)) (q (w 0x5e0bf82bd0582 0xc72070c423124d 0x82a055c2730156 0x9b649a879f0576) (w 0x173c40384010741 0xaee292866484e7 0xe4a332c4a50a29 0x149426746738602)))) (q (q (q (w 0x16ac34b8850926b 0x14842fb85da98cf 0xa42634c6b102de 0x69458b4c6b818e) (w 0x31be2c98b7298db 0x2c72139c45f04e5 0x88c4604c718a4a 0x31d60e5858298e7)) (q (w 0x31de0f681f90b05 0x173c2e885a313cd 0x18ce21186328b47 0xa0447849e78b46) (w 0x279652489e498f3 0xb2c02e8b5715b9 0x1962524c19115ca 0x9246314c7b8556))) (q (q (w 0x31ee1578c7a98c7 0x225aec05d16b9 0xf445224c7d81c6 0x25f2522c7d91826) (w 0x1f646098c6107a2 0x320619a838498ff 0xe1a641c1790a5d 0x23ac31f4c8585a6)) (q (w 0x156c25b863e990f 0xaac1654c8985fa 0x6e42e54c8b854a 0x25564aa85ca991b) (w 0xbdc2aa824d11e1 0x324616e8382991f 0x44213dc68f04f5 0x11ac288468f803a)))))) (q (q (q (q (q (w 0x225e44b815a9927 0xb5416c823102dd 0x2cea64ac383070a 0x8ac4174c978f9a) (w 0x27060e989c09933 0x5da64bcc970d95 0x7c40ad4c9b8392 0x1bda5eac35d17aa)) (q (w 0x327e24d8c9d9192 0xcb419981ef06f5 0x1c7464f871e9943 0x325c651c15f193f) (w 0x1a741f8864c994b 0x1442553c2d5154e 0x1c0428c4ca7825e 0x32ae0f9832e9953))) (q (q (w 0x15842e84cad83fa 0x112e22584e0995f 0x32c616c8235070d 0x30ec61c88e11929) (w 0x106428e851b0932 0x57c64ac6cb1962 0x19ec1a74cb38e1a 0x19ee659871e869f)) (q (w 0xb3c0d78bd51771 0x18ec31c80ff0206 0x2f540bb410385fa 0x15c0ad4bd5919e) (w 0x10cc2624cb3865e 0x1c545ee84eb0e36 0x45c093812b0012 0x149c4144cb5900a)))) (q (q (q (w 0xd7419181770aba 0x2f540048cb3066a 0x2fb454080cf0c7e 0xa2c13e81030be2) (w 0x18fa081c2fd100a 0xd7407f8177035e 0xcb416682cb06b2 0x19ec17e8cb50206)) (q (w 0x160a081c71f194a 0x178c2c3459d8b3a 0x20a61a589e48cf7 0x25525eac3a71049) (w 0x32de12d8cb38ac2 0x1bdc1a584f913c9 0x32ee0fe85809973 0x32f62f285e70071))) (q (q (w 0x2ac2414c8290ded 0x20a46524cbf854a 0x13e437b4ca58206 0x40e0818ca51983) (w 0x32960fe81f516e1 0xe961d2849908e9 0x2fa2081c1030e3d 0x2fb42348009006e)) (q (w 0x2fa617e88050c76 0x279a661ccc113c9 0x73c2ce4cc584aa 0x40e0818710998f) (w 0x3304664cb090d95 0x5940b08ccb8e3e 0x146424d86dc999b 0x2be45334ccf9612))))) (q (q (q (q (w 0x2bdc5334cd18e0e 0x333c66884f90eda 0x334624d8518999f 0x1b62659c2591965) (w 0x27f43c185550832 0x334e28d8519092a 0x21ea623c523188d 0x5da66aca4103da)) (q (w 0x108428d4cd78856 0x40a66dc71919b3 0x15742a14103999a 0x1c4464a871e99bb) (w 0x337c0af882899bf 0x1c4438f810309ca 0x334438e4cdf8e1a 0x40c2728cdf19a3))) (q (q (w 0x5440a3832c99bf 0x338e2328bec99c3 0x139417e88eb0c75 0x33440818cdf19c6) (w 0x328a66fc10309ca 0x337c670816b1972 0x3334081871f0e22 0x328e1e884ba8207)) (q (w 0x333631d863908be 0x192a66fc5650741 0x90410d4ce589d6 0x208454586e499cf) (w 0x208442d86e89517 0x216e06d86e29043 0x872674c1cf00d9 0x872675c2470306)))) (q (q (q (w 0xa4a676c18311ee 0x48c0a38a0318c2 0xc0c31d4cef86c2 0x1c2679c61319e3) (w 0x1c065815b0b32 0x318432e829303e6 0x1ff405f811099eb 0x22243ec86110526)) (q (w 0x5dc679803f0616 0xc2c0884cf799e6 0x22240bb4cf9807e 0x177267ec60519f7) (w 0x1c5438d8cff8866 0x1972680c63b0be2 0x157c4be83a10b3e 0x340e31d863f0c22))) (q (q (w 0x5da682c17f041d 0x2eda683c2f905de 0x30bc32c4bb786be 0x341c1664d0986b6) (w 0x342e2f8862a9a0f 0x33d41964d0d8cb2 0xd840958a0319eb 0x343e0b58b6d0a02)) (q (w 0x18142c48b010c71 0x226c266832e9603 0x2c02688c35f03e6 0x7cc5034b01845a) (w 0x27bc67b4a0782ea 0x344a68ac5991a27 0x1d7c485835f09fe 0x273e1af89ce9a27)))))))) (q (q (q (q (q (q (q (w 0x345e32e84cd0659 0x197c2b0825b0b95 0x42458087189a33 0x18146888cf70c5e) (w 0xd7c503410982be 0x4260af81091a2a 0x1254503c4390e31 0x273c67b862f1603)) (q (w 0x15ac6898293025a 0x426385815f0212 0x1c64474c22d11d1 0x16245db862f1a23) (w 0x34562a382869a27 0x18bc68dc6350e31 0x345c19a835f1a3b 0x343c38881091a26))) (q (q (w 0x197c081846b0a22 0xd7c65541098e16 0x347e24a88889957 0x2ec2690c40f18dd) (w 0x12dc3e54d2386be 0x1b3a692ca0319e6 0x1382693c6dd05ba 0x197434a8d298aee)) (q (w 0xd84095865b065a 0x1c6234acb6d0a02 0x34b616e8d2b8f22 0x1462697c71d0e1a) (w 0x34c6315883f907e 0x34be38585931a5d 0xb7468683351921 0x34bc38e870d0936)))) (q (q (q (w 0x197c08181090e22 0x19744258d288213 0xd84095865b18c2 0x292a5b6cb6d0a02) (w 0x18fc31d81770aca 0x1664525c9ef19e6 0x2b72686c2fd0b36 0x4445dc80e7039a)) (q (w 0xe8431f80410aca 0xcbc06a82fd13de 0x345c26684ff08ca 0x20145b6865d0cb2) (w 0x345e2b5846b05fa 0x197c694c3e50b05 0x34ce68c81769a5f 0xcd41af86350e32))) (q (q (w 0x1c2c686856b1a2e 0x30ae17e8c2a9a1b 0x2db40b58d0d0e21 0x144408482fd100a) (w 0x343632f810308d6 0x5dc1458cab1399 0x2e440514cab865a 0xe742138009006e)) (q (w 0x16940fc8bd90c36 0x5d40f98d2303fe 0x186e32e865b100a 0x2f7e1678bdf0011) (w 0x2f7c68bc0e70011 0x2014266812f0c36 0x32ac4678bf68c37 0x186c197832d04fa))))) (q (q (q (q (w 0x24ec004461b900a 0x34d6097832517bf 0x62c69bc8c70e2d 0x35c38e81770936) (w 0x34e614589d7059a 0x62c2938b930b0d 0x197c1678177119e 0xc8c1ad835f100a)) (q (w 0x34bc2c98d1a9a77 0xc8c69d80e70012 0x201432f8103066a 0x24ec5fb83329a77) (w 0xd6c69a8d391a76 0x40c385861b06be 0x5ac38888050cbe 0x197c0818d0d0d2a))) (q (q (w 0x280230dc1091926 0x32ae6558177099a 0x32ac69ac35f02ed 0x324c30d82f905de) (w 0x197c08181091a1a 0x18742f28a2c8213 0x11400f848f08b6 0x5c40ba811107aa)) (q (w 0x1444259863b0f62 0x48c0a1851112c2 0x5ac095835d024e 0x44405b80d4824f) (w 0x35222dc39d0082 0xa4a30dc0b708d2 0xcac5668bc30cf6 0x14d4247461d8cbe)))) (q (q (q (w 0x26c04c85cf0ad2 0x5d432f845b0222 0x314072815f02e2 0x7f403185810266) (w 0x197c0e7861d1012 0x18ec0ba815f0c36 0x49c28884b30f62 0x49e28787128137)) (q (w 0x1b5a04dc1090136 0x284222dc6df09d6 0x1c6229ac16b0136 0x11a43fe461b91da) (w 0x173c5b580e08cf7 0x197c30d82550aaa 0x1c04259863b0f62 0x32b4093815f0a22))) (q (q (w 0x26c29a815f1942 0x146a04dc1750212 0x113c2d140e18f06 0x105420888e10d42) (w 0x88411386df081e 0xe1c40683830a36 0x1c2c07087110cbe 0x14d65c2871e889f)) (q (w 0x13940ad45a3889e 0x4ac197844f03e2 0x404169835d0b46 0x1da2227c16b0136) (w 0x4ca2d1c7050696 0x2b344b0c0a300b6 0x168c2e781f303fe 0x146c19a8221081e)))))) (q (q (q (q (q (w 0x197c1c18791070e 0x20a6414871e9423 0x28aa508ca110e21 0xe1c28d85a30442) (w 0x32b432f83830f22 0x1c2c389850f1422 0x1c4c28787010e22 0xb4c083844f02be)) (q (w 0x1ada04dc1090136 0x14d4664410786b2 0x1ade18189f6889f 0x49e0848127089d) (w 0x1407280c51199 0x29440bb49f78266 0x157c2aa8cd713ee 0x1ec431d861b0ac2))) (q (q (w 0x144438086b70966 0x1d5c1a58c3093ef 0x143c3a086ff0d6e 0x26c093815f13ee) (w 0x3264365409b8212 0x49e388870d0e3a 0x1c7437b834b1395 0x1c0438889f78e3e)) (q (w 0x49c0af87130a1e 0x26e38581090136 0x284604d8d0f0a21 0xcba1a7c1e1069d) (w 0x1ec2515c36119ea 0x5dc2cc830b19be 0x18445158cef176e 0x3324272865b0cba)))) (q (q (q (w 0x12cc679816b06c2 0x1c2a508c09b1422 0xb8c1a74127824e 0x20341c2820d05ce) (w 0x49e5088126869f 0x166c0e7861d0cb1 0x39405b8cf88c3b 0x1f84196813302ee)) (q (w 0x12cc679850f19ee 0x12cc679850f0c3a 0x1c6431a8710901b 0x5dc18587b10ac2) (w 0x33cc406833506be 0x20360af87130966 0x13ce27b84f30d41 0xe0c35083450cd9))) (q (q (w 0x89c25084a50822 0x20bc698851b0446 0x1c5437b82dd09da 0x1c2c287870d0e3a) (w 0x324438e43458e22 0xcd43888a118e1a 0x20343898345868a 0x1c2c04d812702be)) (q (w 0x1a3c0cd409b8212 0x6bc2598a0d019e 0xbf43d880eb059e 0x5ac31d8bed024f) (w 0x4243898bad0966 0x1442347c09b05fa 0xbf4402816b16da 0x14e46818568901b))))) (q (q (q (q (w 0xd84226848f0f46 0xa2c16781af024e 0x12cc07587b102d6 0x1a3c406850f175a) (w 0x1a3e04d82fd100a 0x123a084c1090e25 0x66c5068539089a 0x6bc33d8111006e)) (q (w 0x1ec4145863b059e 0x143c5d684b301d6 0x2014347815f0212 0x113a347c09b05fa) (w 0x8ac1a7444f8a1e 0x4ec58883190d96 0x113c38e870b0c86 0x1c44084816b0d1e))) (q (q (w 0x143c38089f6869f 0x203646c85d0889f 0x3ac14588751a0d 0x96c3ff82ce93ef) (w 0x341a3ffc65f05f2 0xd7c5da4a0d9772 0x1c643ff8a0d02ea 0x27dc28d840f082e)) (q (w 0x113c38a86f709da 0x424075850f0d1e 0x1c441a7815f0136 0x834007820e8137) (w 0xe1428e83371962 0x330c38f400f8456 0x18ba1a7c7f70213 0x8b438c844f887a)))) (q (q (q (w 0xe14347c65f0442 0x28ae04d870e93ef 0x171a516c26b0639 0xe144c9851b066a) (w 0x271c38f45c78842 0xd3a528cb7d1327 0x2ec21a7ca5102be 0x1c643178a5186de)) (q (w 0x1b2c34785010b8e 0x28ac1a7851102d6 0x95421e45c78e16 0x18d438c8b7d8c5e) (w 0x171c0af86f70672 0x1c2c32f8a2b069e 0x97e0da825e869f 0x171e389834f192d))) (q (q (w 0x57c515cae70ded 0x171e04d870f0b8e 0x10542798a6d0705 0x126c279c51d0a32) (w 0x57c37b871d0672 0x88c11582270d96 0x1c4c385870f0b8e 0x18fa1a7c34f0136)) (q (w 0xb2c49d80ff0d16 0x1c422e3c2fd059a 0x263456b434f869e 0x197c2c9858318de) (w 0x5e416982ce94db 0xeda5c2c20f070e 0x3dc00745398a72 0x1e8c29c400f8832))))))) (q (q (q (q (q (q (w 0x15c414a848f000a 0x18ec5d687d9035e 0x3ac17e82cf0f62 0x12cc679800f0e1a) (w 0x1c2c11589c70e3e 0x8ac5c2400f8e1e 0x1c74417870d01d6 0x1b2c588822b001e)) (q (w 0x3e1a7809b0e16 0x33cc38c8929089d 0x13b432f882911da 0x143c25987150dee) (w 0xb4c5168bac889f 0xce42278a110706 0x3c0af86f71846 0x143c04d870f0e2a))) (q (q (w 0x18fa007c711069e 0xfc40f5409b8aaa 0x28220f5c6470c96 0xd3e49a8177039e) (w 0x144c1f8ca870c7d 0x33cc1a7444f892a 0x100c4f7434f94d6 0x41c0ab81530c76)) (q (w 0x41e066830306b2 0x13a428d83eb098d 0x167c1ff826087d7 0x27bc51985a5080a) (w 0x23c21ffc7d9096e 0x1409944059772 0x73c2c045398006 0x42c23187fc8f47)))) (q (q (q (w 0x2ee460544638226 0xcd44a5482982ee 0xccc0d4880e9297 0x54a407c28b13ae) (w 0x7c61ae832f03e2 0x2e1619689c30f35 0x34d25d8c8e11875 0xaa40bb4c0b86b6)) (q (w 0xb3c00e84629863 0x173a231c0e71276 0x4e264bc98d15ae 0x80209cc003000a) (w 0x185431d4c99866a 0x2a2654489ef0082 0x25be32f825512dd 0xdb454485050cb5))) (q (q (w 0x18fa650c3030c26 0x32ae4f783a10abe 0x1722658c5610c7d 0x97e32f85cf04be) (w 0x44a66bc0cd0215 0x32241ea88f10592 0x18fc31d86110742 0x1972644c2fd13de)) (q (w 0x16961b785050b4a 0x1baa525c2fd1495 0x33be31f87d9035e 0x22d6066836d1169) (w 0x304a67accef02ed 0xb341678295035e 0x24034815501fa 0xbf467a8177119e))))) (q (q (q (q (w 0x6b408540698a0a 0x32c0718177059e 0x31fc375406980d2 0x5c41b785a51912) (w 0x335a07ec2fd02ea 0x233c1678177003a 0xbf40344cd781ce 0x1a465088b480d3)) (q (w 0x3f45258cd7024a 0x1baa034c50105fa 0x18fc31d868b0c0e 0x197c0ba89e7096a) (w 0xc1db40fd85fa 0x2ee2092c3e7091e 0x288a345c5cf195a 0x164c68448b585f2))) (q (q (w 0xa2c6834a239756 0x74582848e9497 0xb3c0898571035e 0xbf43d88bad0c76) (w 0x2eb2582c0eb0966 0x1faa5d5c2ef0502 0xbe44cd47eb8cbe 0x2f7e3f08bde9337)) (q (w 0x2ff2527c65f149d 0x1df25fec65f0a4a 0x2fb431d4ca18846 0x18ec5f68bac99af) (w 0x49e25982fd024e 0x3ac45a8ca10ffd 0x166c1f385828fff 0x143c32f85a5039e)))) (q (q (q (w 0x147c5f5832e9943 0xe9c1058531037e 0x197c0c6871702fe 0xc2c01f810a97d7) (w 0x73c06580bf02ee 0x41c196832f0526 0x1fe437b41078256 0x1c4c3868beb020e)) (q (w 0x33d6185895497d7 0x1c3438f8beb1929 0x1c2c28887130e1e 0x20bc38e4beb801e) (w 0x2fae5f5870d192b 0x344a1dac65f0769 0x4b4630865d0526 0x2fc0854cf7899a))) (q (q (w 0xfc1ff82930172 0xcb44e781770616 0x2c4464a8d2519ee 0xffe03a870b0e2a) (w 0x2824e7c65f1571 0x3c1ff40a18806 0x2ae60df820c87ff 0x32546928cf7065e)) (q (w 0x33ca67bc70d0e2a 0x33da62dc56b18b6 0x230c385870d07fe 0x27bc6798cfa87ff) (w 0x18143af859b0b32 0x2fac1ff870e99ef 0x240e78c2a87ff 0x1bdc65a89c3065e)))))) (q (q (q (q (q (w 0x2014389871f0ff2 0x233c5dc47f985fa 0xcbc14481cf0012 0x270c288812b065a) (w 0x1c7424d88c90dee 0x1fe63fc87130e3e 0x17c432c84010cb5 0x340421989ef0bba)) (q (w 0xa2c38d826b0e2a 0x2fae17e880517be 0x2db423187db0011 0x1c4c17e880517d6) (w 0x341c0738c7c88c7 0x2f64517828b03b2 0x2db668489cc8fb7 0x2db42c485931a21))) (q (q (w 0x1fe423187db16db 0x1fe65178a4a88c7 0x1c3c00784630e15 0x6fc51343ff87fe) (w 0x197c0bf820b0a5a 0x289e58b871888c7 0x162423187170aaa 0x18ec2a385f10c8e)) (q (w 0x143c38f85350f62 0x5fc38b44638966 0x9ac0c68a4b857a 0x5dc0e7832b1412) (w 0x118c16983030616 0x118e3868c950e1a 0x282438b81bf0f15 0x12cc67b8c5b069e)))) (q (q (q (w 0x1054332434f8e1a 0x131c21884c48ccb 0x118c1a78c948863 0x2eb21a7c70f0e1a) (w 0x49c31d810f0cf6 0x49e07584b305fa 0x6b464485a502ed 0x2eb408982cf0cf6)) (q (w 0xbf4679863b021e 0x1e8a231c0eb0966 0xbe42ed81770a3e 0xb44167826b04fa) (w 0x45c21847a38cbe 0x83c0df807f065e 0x16243d181790416 0x1c744688647094a))) (q (q (w 0x14d438f8127103a 0x1c543ed871b01d6 0x118c5b644318a1e 0x1c3c1a787db0862) (w 0xd3e007870b07fe 0x2b244b78cf502ed 0x14c4297851f0a8e 0x63438b817f074e)) (q (w 0x41c65c43ff8cbe 0x41e38f870d07fe 0x18ea185c30b1961 0x10c618183ff8c12) (w 0x118e32f85951239 0x3c38581070a21 0x30ec52d41078e26 0x1c5c2a3854b0ba2))))) (q (q (q (q (w 0x17f40c6862d0cda 0x197c44a862b0e36 0x1c6411382230442 0x1c7424d871f045a) (w 0x1e8e38e82dd0a97 0x1b2c3868713020e 0x1c2c11687190456 0x10945b141078442)) (q (w 0x1b2c0838c6f0b26 0x8b4110870f0e32 0x41e385834f0456 0x2036110865f1019) (w 0x18b248ec17f1711 0x20324b7c2dd0936 0xf345b1480d89d6 0xf365658c6f0b26))) (q (q (w 0x2fa2460c37f1181 0x2f7c671884b134a 0xbf44f788050c76 0x296e460854a9097) (w 0x118c288884b0e3a 0x1c64365871f0fb6 0x8b411087130e1e 0x212e113822b0446)) (q (w 0x43a564c8c11129 0x27bc655863b08d2 0x212c1a74b1785fa 0x288a425c1070e16) (w 0x1c3c38c868f0fb6 0x1c2c083884b045a 0x17c46784107869e 0x16242cb864702ee)))) (q (q (q (w 0x5fc296851f124e 0x197c2aa85610e2e 0x311c38b452d8a8e 0x1c6c551818d0cfe) (w 0xb74314881d0bfa 0x20342a3852d0e3a 0x1c7c29a84630efa 0x1b2c11687190442)) (q (w 0x1c3428787150456 0x8b438c8221079a 0x18a43ed86909097 0x1c7440688c10a8e) (w 0x283421e871f024e 0x1c5442580eb0ffe 0x143c38787190d96 0x88c1158227020e))) (q (q (w 0x197c1a78221045a 0x2c32083c00f0e16 0x5da1a7c6cb1622 0x424348c35d06b2) (w 0x118c19a89ef0616 0x8b438c822b0d96 0x1e8c64082210e16 0x1c4c387870d1902)) (q (w 0x4523d1c1070e16 0x1ca3edc3a1019e 0x173c05480a700a6 0x32043478a1080e7) (w 0xfc2425c3350e16 0xfc620b8903092a 0x1e8e3d1884b020d 0x12cc08488890d21)))))))))) (q (q (q (w 0x1c5438f8ce50be2 0xcd450883350a1e 0xd844fb83449097 0x1c3c38583351096) (w 0x330a1a2c1070f46 0x1e8e38f833506ba 0x41c425c3351a35 0x2fb416548c18e16)) (q (w 0x255431c84b50352 0xbf432f85610616 0xd1408386911182 0x232461789e29183) (w 0x1c7c46086f706f6 0x41c1a282fd0f46 0x230664e871e8f47 0x244078ac90e35))) (q (w 0x233c01f8805196a 0x1b2c64f869105f2 0x3204111822b044e 0x1c4c38f871d0936) (w 0x41c007870b0f46 0x7a3868a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,1004408281698148505),(8,1842016232757452818),(10,10847144907794660253719),(11,2089301134510100675844090339123224),(26,16107839632),(28,1121530463943147702),(33,954875282531164297),(35,1049431082355728518),(37,10994520703100713795622),(38,1486237360424845382),(40,37783101223482419254255630),(46,1071953480082833547),(50,8781713152855103619244),(52,5132066190058988373586321666711705),(54,132506319167658),(57,4888650036809389061763909698068616),(68,11678122127),(69,1094504467327066330),(73,360314359609622535),(77,1121528813870317752),(80,66800826302568819349110920),(85,270248416926547987),(87,102158438020457321854566470),(112,16107307100),(126,338961284970065640823979287196915287072902),(129,9298230972676071170135),(131,67404698840012278683148346),(132,1135044005764538428),(146,4665494015986939928317479913848982),(147,623997043365044894657701740697),(148,842259452384133254),(152,914332989407846546),(154,119859250954395),(155,869298093920985248),(156,119859250946183),(183,222104838832168),(190,544992186337779753),(192,66528037314608),(198,1990887),(202,1040432681274515591),(222,7416487435123968778406),(227,98967926202513),(232,127557845844088),(241,117112015749264),(244,4575283468823941414961),(245,37783212012036003763724360),(248,6899861494274374975636),(258,2213875028714240466983),(281,1842034374364004401),(286,33851841631294956146851856),(303,596758433787095266784433242256),(304,4868293345967603203088656224075916),(306,1080969475564880016),(307,9187577558973267247304),(310,37781330205429361757511722),(313,8892402621749917253808),(317,34456525915544701164929030),(323,127555697582167),(336,309521281802277595749064212552),(349,75264598429062069857787964),(363,1842038771873669164),(389,1121528812863299737),(392,1116998273120780440),(394,1116994424628682904),(404,1085497817962438868),(418,67404698812990680918925370),(423,79171750125615),(442,1135012671898730652),(443,9187564022332975931565),(452,8523265060698026549423),(460,220457719136328),(466,5839069206),(472,414381198463688733),(474,8523413698179507732623),(480,846779546229629067),(481,1094495120404390089),(485,601675432936124829964601581606),(486,139104395690160),(493,3357685765020355543046),(495,36271648796553706417479720),(501,6107537434),(502,28110846098319750229196870),(504,1121497469869064240),(508,1117024664621293736),(511,1121529912375050421),(514,69520134538887693346373800),(521,68727060889677),(533,134702725243019),(534,1067475718978773158),(536,1121529912375025817),(538,119311374540951),(539,102158511920029105136517204),(540,925784),(542,1139543212849234093),(549,599229478014840648822615654546),(551,9187307273167441698864),(555,119861331779735),(557,1135026962529230864),(558,1121523865061171383),(561,1085490119501545617),(572,76171182144857987270131866),(573,134706416558269),(579,136353804386393),(604,1139547061341593814),(615,1139547611231699126),(625,1103483076057931942),(633,36573252963066469496979485),(637,37480131907821365445066780),(638,74962293209714411527602344),(645,138553297944732),(646,7584022545),(661,544997684231815238),(662,2776770848137063260184411388539897473340465199),(666,16913219677),(668,119857237680263),(670,71939609680754869359984774),(677,623996741428287471337918046255),(678,869298094524833937),(681,134702725243055),(683,10201538649),(693,1139547610761617589),(696,134704335896755),(701,138551351279672),(711,4132561606655254822952),(712,4575283473772280610860),(718,1071969424813433002),(721,9298239962829606625341),(722,139101979648157),(732,544997683224911928),(734,8597218688323234226386),(738,15906709713),(739,75264524425910794151272601),(748,132506319544525),(765,37783396483980339681173564),(767,36272091640008665385730100),(768,307045703955143722258691358792),(778,1121531011081502901),(780,9150688575525389566132),(781,1966172),(782,5132001816874787883903462355083420),(791,139104932995244),(792,139104932995265),(793,132505379938449),(794,62126769537071),(800,14631010392),(809,1139541562776576173),(817,213856219643910),(818,8120926281),(819,34456525915544702910005266),(820,222652312666118),(821,213308745809960),(822,224853617901608),(824,544997684567400496),(825,1121502422705283232),(826,3186971),(827,134704336044232),(828,1085498366778515626),(829,134702188167317),(830,216059672625224),(831,3187043),(832,8228094636420488282251),(833,3186983),(834,164380478373928),(835,1918668573440794230794),(836,3350827),(837,4888650036809794939683573912109210),(838,213310893555784),(839,9335174020204157345839),(840,103916399558813),(841,3350845),(842,1139547059864952989),(843,1071983718934585510),(844,3219787),(845,1085473625417711761),(846,222656742391880),(847,1818799),(848,224306009833544),(850,9334899240155291975728),(851,1139516820946280621),(852,3187027),(853,1085473625417687185),(854,563013181447299101),(855,837771247530205330),(858,1121502422705299632),(859,136901614207129),(860,4132561611054912176172),(861,8892402621749313249456),(863,869291496448458905),(864,309520072839564499569540235321),(865,1035943925054292115),(866,65893393987040003142942866),(870,8855301942176215605295),(885,8929061902373466046630),(886,1117012564556595289),(896,138553096110173),(912,7583907910),(913,14362288217),(914,869298093920878737),(917,131956831207512),(929,1040432130981740683),(942,837755298839748666),(943,1139547611231781052),(951,14832836817),(952,1117019161626460249),(953,8486186887577791701081),(954,1117024659184681049),(955,783720353071489158),(956,56523849670887885788373074),(957,133606233923782),(958,119311441690777),(959,544999334170386520),(960,9664602193),(961,16107307089),(962,824256599686439062),(963,869283249037222001),(964,102816082608270),(965,463901001410535466),(966,828762948495417479),(967,9335147008512400974026),(968,62126769504303),(969,11476090926),(970,8523395679932774555783),(971,4464621021529240969264),(972,544997682688041008),(973,1094477525801844870),(974,544971292731129894),(975,562985691509096496),(976,1135043461982617785),(977,5111719406062357967813075746168890),(978,72846562326922064265871494),(979,129754184671371),(980,132502896615563),(981,837771247731761298),(982,139104596893867),(983,139104396050640),(984,1121523864993988761),(985,1139547611231568050),(986,1139543212849643722),(987,869296444452176025),(988,103914385932352),(989,1085473625417785504),(990,102814874558598),(991,37783101318056363772248104),(992,1139531664957218976),(993,106115288629401),(994,8781690611216795689130),(995,129755929600175),(996,1139516820342284448),(997,139103053766856),(998,16643727447),(999,1121530462063755417),(1000,9187573042176412975271),(1001,869293696008708268),(1002,106114953126063),(1003,7121294494498366398617),(1004,1139547611231617208),(1005,534851759567611004631056064648),(1006,869297544769192109),(1007,1139516821147631770),(1008,103366643826827),(1009,1071959527463968934),(1010,1121528814205984976),(1011,1085473625686343855),(1012,133606502359210),(1013,9335137991416534663313),(1014,1085473625686253728),(1015,1139543209829310624),(1016,47833453879321),(1017,1044962120432017583),(1018,1040432130981970062),(1019,1134992872366907451),(1020,8965964399369407111318),(1021,544997684231585830),(1022,116560246309013),(1023,596754504482921011424254959761),(1024,74962293218737005958398120),(1025,869297544702107818),(1026,842274297670213779),(1027,1085498366644265136),(1028,130855441244333),(1029,100615448084504),(1030,8892375601245489684529),(1032,1116998273120780461),(1033,1035929631336022183),(1034,9298010295746184970396),(1035,102816753819802),(1036,74960522106096258303393944),(1037,66528238559257),(1038,138555109056627),(1039,563016481592983602),(1040,1116998270905163831),(1041,83571004350519),(1042,463924642386993199),(1043,130857051578507),(1044,9334894775044209442970),(1045,8892402629995381784720),(1046,130857051480203),(1047,66524816007216),(1048,139104396001450),(1049,65288783458239154064924822),(1050,9335043359741414219832),(1051,139104597450972),(1052,105561236906039),(1053,9335052420824927125704),(1054,130857051988138),(1055,139100838338648),(1056,8191345281055680061587),(1057,1071960626908471438),(1058,9335169527061703000269),(1059,1139544860908855477),(1060,517946946456313882),(1061,131954079440943),(1062,139102986403949),(1063,8006792252681929171110),(1064,1085497268072218825),(1065,463901551636135983),(1066,138548934844507),(1067,1139544860908855483),(1068,97314363244624),(1069,83568722632727),(1070,65289927187896921448718471),(1071,7084252354570109820987),(1072,1094495120403939478),(1073,8855301946026721869968),(1074,9150670557827942711496),(1075,1116998273120706712),(1076,121510196502728),(1077,9298280542513911234761),(1078,1121515066820534441),(1079,69519986937908557633470598),(1080,8486326530506415587462),(1081,106115020226720),(1082,1139544308938367149),(1083,1094477526070509718),(1084,1094477526070542490),(1085,869297544030929050),(1086,106115221528736),(1087,139104395927756),(1088,119311374540934),(1089,8191322754810400415879),(1090,133605831188693),(1091,1121530462063894697),(1092,136905573990569),(1093,8154384215269987958920),(1094,118209782145162),(1095,1094502817254269129),(1096,1094498968359362743),(1097,828762948898046099),(1098,563016481593032760),(1099,4807475826508591366795195292188810),(1100,134156727935186),(1101,139104597278893),(1102,130304812941480),(1103,1139516821147066461),(1104,133605831123122),(1105,1085497268072095913),(1106,9187564047074940551344),(1107,869298094524833945),(1108,1085498366040080489),(1109,72846562218775742375272473),(1110,134702725243050),(1111,544997684231471129),(1112,515043509127709532471063355532),(1113,1099011914909311159),(1114,65288746528717261354746001),(1115,132507057422504),(1116,7584186472),(1117,16175128798),(1118,1094477526070411403),(1119,68723839295544),(1120,16912711768),(1121,14967029851),(1122,1810520),(1123,56630755123222),(1124,8389328925),(1125,1071986465364377648),(1126,69521204589670402100478086),(1127,100616656593031),(1128,8389353560),(1129,869297544769020057),(1130,1139516820946133145),(1131,1085473625149415592),(1132,1712220),(1133,66528037666919),(1134,1094477525802115206),(1135,8486502191785355919560),(1136,1842040971433844776),(1137,999917878962176135),(1138,109413756493959),(1139,134698563895388),(1140,62129655259183),(1141,1777756),(1142,925788),(1143,623996742240588306150480822446),(1144,8486331036855090659496),(1145,75264487744112722557165768),(1146,55012618834602977764950150),(1147,824256049930616982),(1148,9187550532427432263849),(1149,132504104632497),(1150,1121529913046130869),(1151,1892574),(1152,1121498023584923801),(1153,7584055384),(1154,8781695141208057888968),(1155,1121530463808970968),(1156,71939166783244619765596315),(1157,1139547611231781084),(1158,1892466),(1159,75264598406563314047271062),(1160,8389353552),(1161,1810649),(1162,9187577558973266985127),(1163,1121529911972389045),(1164,999920078253867213),(1165,9298276039463033012434),(1166,468430991934283823),(1167,1974494),(1168,999919527893885067),(1169,1712216),(1170,1139544312226996437),(1171,1071986468854644940),(1172,132503232192657),(1173,1810512),(1174,869297544366366874),(1175,8781496958631842013354),(1176,851278747542053002),(1177,1094475326778589318),(1178,1139547611231740086),(1179,1040428282691272873),(1180,35737819283481),(1181,101167352135815),(1182,8781496958631842013357),(1183,1121530462130938039),(1184,933990),(1185,869289846577012881),(1186,1094478076094881962),(1187,9003105606939157643476),(1188,76171477315273469722001586),(1189,12685025345),(1190,73448811145479500027363354),(1191,1139540462862344379),(1192,136902151184556),(1193,130304007086160),(1194,9187564047075007463600),(1195,783682963769843762),(1196,9335169500120043937965),(1197,544999332492271641),(1198,9335137999664281501900),(1199,1094495670428696791),(1200,4422080329850899015947756206391432),(1201,72542670448848202592682128),(1202,106115221422141),(1203,1085473625619144864),(1204,103916265373864),(1205,9335174027361318961352),(1206,999917878961684563),(1207,544992735355478071),(1208,136903694680181),(1209,139104395952309),(1210,869298094457725081),(1211,999917328870269063),(1212,1071986468854669517),(1213,103915929870504),(1214,139103053611165),(1215,124802287943730),(1216,544999334170198057),(1217,1022380894805516343),(1218,116004651491354),(1219,1085473625686147217),(1220,1071984816164249742),(1221,1085498367919333575),(1222,1085498367919333552),(1223,8892402627796627103889),(1224,9298276039463368556754),(1225,138542827659312),(1226,133606502359242),(1227,1139544311555875029),(1228,1139544311555612853),(1229,1040432130579177622),(1230,6241755206),(1231,307045703918245733260423987272),(1232,16175030487),(1233,999920078253678731),(1234,990912328639144075),(1235,534854176828931903333271257224),(1236,13623754766),(1237,1071983720075436198),(1238,1139516821147566234),(1239,139104597278829),(1240,139104395952316),(1241,9335142504912639361225),(1242,1089975025887764626),(1243,8929066404872709161106),(1244,9335137990867450216649),(1245,1099011913835520147),(1246,1139544311555645621),(1247,626471110903657156280055333052),(1248,846779546028187787),(1249,103366643654795),(1250,118207768879242),(1251,68723839295536),(1252,1044952773643403353),(1253,563016480049340476),(1254,9335169527061367193780),(1255,1017936125963354250),(1256,106115422855322),(1257,134704335314994),(1258,9298276039463032750258),(1259,1094477526137757862),(1260,534854176828936409132123234440),(1261,8389263389),(1262,3320792279621984387142),(1263,8892402629995650359441),(1264,1139514067401769008),(1266,1121465032866537532),(1267,75264524673627465488638097),(1268,136903762043084),(1269,68725315903568),(1270,8781695141208057913558),(1271,136903761952921),(1272,1121502421899804825),(1273,76171514204260216671240372),(1274,1139541562374045869),(1276,139104127451336),(1277,1777777),(1278,1121523865061171353),(1279,1139531664957087853),(1280,139102986395821),(1281,1139547609687875765),(1282,15973703895),(1283,1966168),(1284,8929070911221921120426),(1285,133056746307754),(1286,6899906536868456636566),(1287,1121529912375042229),(1288,136351656190012),(1289,842273747780214938),(1290,9298240007917234692266),(1291,139102986281117),(1292,139104597450940),(1293,136901614297260),(1294,1121523865061089449),(1295,1121523315305275561),(1296,1777744),(1298,1139547611097211064),(1299,16106979376),(1300,139102986543292),(1301,85766269526064),(1302,98410317701146),(1303,1094478076094898349),(1304,131953609809974),(1305,9335174031210750632136),(1306,9335174031209609765079),(1307,626472924476854018960980017339),(1308,8966135548799832473746),(1309,1094478076094898330),(1310,1121529911972421813),(1311,1139544862318100653),(1312,869297544769175725),(1313,73450729886136926427553966),(1314,76473745663680668939780273),(1315,869297544769044625),(1316,8781690611767021273263),(1317,1035858704312188975),(1318,139104597016749),(1319,1085490119702847633),(1320,1139543211641249949),(1321,563016481593065532),(1322,995415378108162204),(1323,1121502422705299616),(1324,121510599155912),(1325,343045836447462166760501541491327830949928),(1326,9334921798840191492241),(1327,1094495118525128843),(1328,8966117537701804040339),(1329,1121529913046376658),(1330,1121529913046393045),(1331,8120885328),(1332,106114953126033),(1333,1121523315305160857),(1334,9335137991414588457104),(1335,517963990832963606),(1336,8965964399367460831366),(1337,55617339480852336189235242),(1338,1139547609419415733),(1339,1139547609687883957),(1340,9335174031760506552529),(1341,1121523315305357481),(1342,626472924403076050965243756749),(1343,106115490054193),(1344,1135041812513890484),(1345,623997044361371742119478616244),(1346,414381199000559645),(1347,128100688592944),(1348,616555801570136781616810500241),(1349,1116992773347090489),(1350,102816284008602),(1351,94018647244934),(1352,68727597654041),(1353,1094505566838538410),(1354,1116992769119141913),(1355,37783396483989687744757812),(1356,1085498363825234059),(1357,1071953480082661515),(1358,66524816048153),(1359,1121530463808970936),(1360,68725651284021),(1361,1747432393037717551),(1362,6107627549),(1363,170156471286343733020393344753404897271855),(1364,102816485294234),(1365,986391685037899933),(1366,133605831155925),(1367,8781442908838773792903),(1368,103366643802266),(1369,133606166700245),(1370,1139544860908757171),(1371,8781695141208057569449),(1372,94011465785358),(1373,869287647553724561),(1374,869298094323531929),(1375,106115557032093),(1376,70427603630808318149271692),(1377,1049465169229701254),(1378,8892118868581959295122),(1379,1094501717608415436),(1381,139104396050608),(1382,103366643761299),(1383,968374537145409671),(1384,85766269526072),(1385,130299711848496),(1386,1117025214175502509),(1387,114912589840528),(1388,8191340776356541169818),(1389,9298023808193931911324),(1390,98416425255046),(1391,8486502191235264069766),(1392,1094498968963571890),(1393,73450582456316567458594962),(1394,1040432681274695830),(1395,35738087718941),(1396,1135039063399309484),(1397,65289336892081614470955143),(1398,824256600088977543),(1399,1067474622353146012),(1400,9335151499467107565724),(1401,517946396499173414),(1402,1085473625619234989),(1403,138548129792081),(1404,85771571306524),(1405,1085464278964977830),(1406,1071983720074961031),(1407,869298094457921712),(1408,1966297),(1409,1085498363892015185),(1410,75263565208732508915761305),(1411,56630687957006),(1412,753681),(1413,1179729),(1415,56630687686673),(1416,9664061455),(1417,16108068968),(1418,102816283992218),(1419,75264524520489134165532822),(1420,62129386684433),(1421,463901001343385614),(1422,8781690634858845749382),(1423,1035945574924869696),(1424,1094505566905884838),(1425,102816753819818),(1426,1071958427885191337),(1427,76473487157030168680571050),(1428,995415378779332754),(1429,1071952930192801934),(1430,9335169526511208620205),(1431,94011465785382),(1432,139103388950701),(1433,1116978479696125980),(1434,869296445190406312),(1435,73450730043779953600913542),(1436,106115288719532),(1437,720913),(1438,1017933375103950986),(1439,127558852591782),(1440,869297544769216672),(1441,869297544567840928),(1442,1071980969685639343),(1443,103366643802259),(1444,1071959528067948713),(1445,1121502421899878560),(1446,66528036986897),(1447,67103352950441142543122578),(1448,8523413698176957669511),(1449,71937986160098704962502801),(1450,96217066512527),(1451,1071953480082710663),(1452,1004399485672153223),(1453,130304208887976),(1454,71939314343690258917744806),(1455,1085466478122492072),(1456,132503232192687),(1457,1139540462124204220),(1458,1139525618113028267),(1459,130304678682797),(1460,132506319184045),(1461,134705611301043),(1463,1139516821147680944),(1464,1121528814205984944),(1465,132506990543024),(1466,132506990485680),(1467,9335174003719671251113),(1468,6107562013),(1469,66528037494801),(1470,1139547611097579665),(1471,1139543209426755765),(1472,9335137974922652352681),(1473,1139544860908757149),(1474,8965964399367662289030),(1475,133606166700233),(1477,119860794843274),(1478,74962293209700666021634215),(1479,8781442908838572458118),(1480,101167351849095),(1481,120410147537030),(1482,75264635363083714307678358),(1483,74962256325246109491724454),(1484,1071953480082890918),(1485,1139516821281800360),(1486,824254950284607626),(1487,9187523484988258820246),(1488,9298240007917234651306),(1489,981870491076845706),(1490,1085464278965002406),(1491,106115557187752),(1492,846779546229465235),(1493,1094492919233421465),(1494,968375087236792473),(1495,8892402627797902033067),(1496,4612104892779514535976),(1497,106113677795356),(1498,76473708765689468830515373),(1499,1139541010403442861),(1500,842273747646120104),(1501,869297544769167533),(1502,986391685037940893),(1503,869298094524981417),(1504,1121502422705234089),(1505,8043694750228364476572),(1506,544999334170386488),(1507,103366643810479),(1508,869298094726307985),(1509,1099011914909573335),(1510,8966117539351138852999),(1511,1090001967546941610),(1512,65893393987040002136301714),(1513,102815948316811),(1514,463924643527843887),(1515,7121285486199533084817),(1516,1094478076094898346),(1517,842270998262898835),(1518,1094477526137757831),(1519,6936818046012461826194),(1520,1117012018828206232),(1521,66800641758581733673107611),(1522,1089992619617501354),(1523,599234313791788976297798238363),(1526,9298262511619103187123),(1527,124258371362986),(1528,1017916331868340363),(1529,118209782145048),(1530,79172420902959),(1531,102815814008966),(1532,968375087236792467),(1533,1040432681274720431),(1534,73450766941771153106346118),(1535,5111783787408689352836095596200105),(1536,12953559227),(1537,8389533725),(1538,9298280542513306992820),(1539,544983387358937113),(1540,517946396499173398),(1541,139100906021032),(1542,616567892008974100318041473176),(1543,824254950418882710),(1544,869296445190471852),(1545,1139547611231748280),(1546,828762948898177171),(1547,55617339958289979032076423),(1548,139101174472872),(1549,1139516821147631786),(1550,1139544861982597307),(1551,8120926233),(1552,544755279439118145865691332752),(1553,85768014356507),(1554,1139516820946329760),(1555,9150620988537844391975),(1556,62129386823697),(1558,1135039063398908045),(1560,134702188298408),(1561,1099011913835569335),(1562,8191327264458147258515),(1563,869298093786661009),(1564,222659493994568),(1565,224308761436232),(1566,1071980970826350731),(1567,6863017558368784269427),(1568,614090803816416128956676489358),(1569,15089999635786899030056),(1570,842259452384067718),(1572,963856090553622614),(1573,963856090553565201),(1574,1035927981732978822),(1575,869298644012302493),(1576,106115020071065),(1577,1121529912375124149),(1578,1085473625216540847),(1579,1139543212379472041),(1580,76473450493228900523810973),(1582,1049465169229701263),(1583,1121523864255791257),(1584,1139547611231649980),(1585,1139543209292456105),(1586,1085498367919128668),(1587,1085497268072161446),(1588,122105972411113419953242152),(1589,950361788171845811),(1590,62126232567849),(1591,139104395854000),(1592,8966189603542111928454),(1593,37783396267789963837693992),(1594,1071986467243679917),(1595,130855441146029),(1596,73450729872625577655386280),(1597,139104060121269),(1598,824242854582894726),(1599,9335174031207529119901),(1600,12684107824),(1601,91816201084998),(1602,12415672368),(1603,136904768421980),(1605,103916131229862),(1606,8892402629994106716329),(1607,616566985941803192001534238888),(1608,66524816048183),(1609,14967062615),(1611,8892402629995314675856),(1612,8707655931444491026493),(1613,842272098110234792),(1616,76472786306858905593159818),(1617,1049458024551973016),(1618,1121528813870096557),(1619,1004420377198420107),(1620,138553096110168),(1621,9187564032779477254297),(1622,130304678666394),(1623,9187564047073396785321),(1625,9187564047072390217897),(1627,9187564047071786115217),(1629,1071980968813109418),(1630,1121529912039489715),(1631,842272648134516890),(1632,10470006877),(1634,9187564047073665196177),(1635,1071969424813547693),(1636,1179740),(1637,16912711824),(1638,9187577548526832779416),(1639,1135043456009371735),(1640,16643752023),(1641,9187347827557743247452),(1642,869297544769151130),(1643,623997043402050974995499638963),(1644,7584055313),(1645,16106881041),(1646,9187550532425552830630),(1647,1121524414548639913),(1648,995398333932773533),(1650,68727262109756),(1651,8781438404139701903502),(1652,132506319282349),(1653,8781474434036165386382),(1654,8781474434036165427342),(1655,626472923480504640305651679401),(1657,1139547609419391129),(1659,1139547611231387801),(1661,1121530462130831532),(1662,9335174031209408135340),(1663,522480784801194034),(1666,463901001410535438),(1668,1139540460647669941),(1669,134698295296056),(1674,101162116915287),(1675,824242854582960266),(1676,9187564045974891733137),(1678,9335173992166610927663),(1679,136905573605465),(1680,139104395591761),(1681,1139543211641364653),(1683,9150404794861318774800),(1684,1071986468384489611),(1685,131945757868079),(1686,1080930435384926255),(1687,1062972122304168075),(1688,1139514067938639928),(1689,75264524664626313816277137),(1691,126449743486998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c01f892300e5 0x884116822b0e32 0x347438e849b070a 0xcd432f871302ee) (w 0x1e8c1af836106b6 0x1c3c083800f0e16 0x14d44e5871c80e7 0x143c19a81270e3e)) (q (w 0x6b44758112824f 0x283427682f9059e 0x49c1b0835f0dee 0x143c075870f0e2a) (w 0xd14083800f00e6 0x14bc68a847480e7 0x19ac33180df0026 0x1e7c0e182d905aa))) (q (q (w 0x5fc0558d050416 0x10cc09040138676 0x9d442485df0162 0x19fc33a871b0a42) (w 0xb5438b866b0576 0x4c0df81c305b2 0xcec386826d0f3e 0x1394067815c8027)) (q (w 0x1b2c4f289e700d6 0x884116822b0e32 0x77445f82d30026 0x1c7c19d87130cbe) (w 0x704009406b8276 0x2a22009c70d04da 0x25542b0817708c6 0x8b411587190d96)))) (q (q (q (w 0x4ec32f80130442 0x1ac055c6b70e3e 0x152c3cf406b8e26 0x1ac058c71d05ba) (w 0x1ae38f870d0e26 0x1ac66089e51421 0x289a035c71f0676 0x18fc30885471956)) (q (w 0x285a067c9ef0c76 0x23a2083c5110a02 0x141432e81218b12 0x1c6435b868f019e) (w 0x1a3c51581070c5e 0x1404685865a819f 0x1c3424d82dd0a22 0xb74568871d0e26))) (q (q (w 0x1c3403580cf0e3a 0x1ae039800f0e16 0x25c2067c65f196d 0x16242ca864913de) (w 0x49e4c98072820f 0x2a2407380fd02ed 0x41c2318d19162e 0x8b411587190d96)) (q (w 0xcec08481270442 0xc6403582fd0e3e 0x41e007870b00e6 0x145432684110b1d) (w 0x88c1138a5a8213 0x49e38f871d1326 0x1cc389870b020e 0x28ac0348510820f))))) (q (q (q (q (w 0x1c62034c3190d1e 0x14444f085011362 0x1bdc034871d0936 0x22a431341c395ce) (w 0x196c28e85f1081e 0x8b438c851909ca 0x126c32f81c30442 0x17020e1c0690e3a)) (q (w 0xaee20b826d8a92 0x1c4c00781c30e15 0x1ae083806b00e6 0x4e1c082d30025) (w 0x172c38b85471239 0x4c1168719194a 0x197c05581f503fa 0x1c4c19a83750276))) (q (q (w 0x2c4386871f0632 0x4e38f87130e1a 0x2a2407380fd06e5 0x1c643658463162e) (w 0xe14110822d0456 0x1c2c009812705fa 0xdd419a8713001e 0x4e03580730632)) (q (w 0x2ae1b981fb02a9 0x1942f889830e35 0x13942c486571216 0x18bc38c83f111d2) (w 0x1bdc1c0836f05a6 0xcd418c865f15ce 0x1cc035870d0d1e 0x4c034870b0026)))) (q (q (q (w 0x1a6007870b00e6 0x8b42a38acb0e31 0xb741c0896f0442 0x1f6a058c71d0e1a) (w 0xfc2c984b9131a 0x1bdc1b6817705f2 0x1b2c21e87eb09e6 0x88c11582270e32)) (q (w 0x197c6408221045a 0xcd4058871d0936 0x1c4c007870b00d2 0x192009c01300d6) (w 0x1a632f858103de 0x1ae13a820515e5 0x2c62f48c6b0bd5 0xb7400b806b1281))) (q (q (w 0x200429b8c8a802f 0x5c38687ff02ee 0x10f42c98acb00d2 0x1a3c38c86cb0e3a) (w 0x197c110822d0456 0xcd4235831901ee 0x1422035c335070a 0x19744c6846512fa)) (q (w 0x1fac2c9865f0cb2 0x8b411587190d96 0x95446540fd8442 0x197c317859318b2) (w 0x176c28f8926820f 0x196432e85f10a0a 0x41c38c88e90b12 0x1c3467b871b04ea)))))) (q (q (q (q (q (w 0x143c18c865f160a 0x24a430689b2820f 0x232c4be898d084a 0x197c2c986590cba) (w 0x49c0c08718824f 0x2b9c37b81070e3a 0x1ae287806b01fa 0x143c582852d0e19)) (q (w 0x1ffc40040fd8efa 0x5c38d870d031a 0x108c07e871d103a 0x1c64365880d0b9e) (w 0x197c110822d0456 0x1624235831901ee 0x1c7c19d8ce50c9a 0x5e28787150a6a))) (q (q (w 0x42438681c114e5 0x188c16e82e70bf6 0xa7c3e7871d0cca 0x17c400b879f05a6) (w 0x1c7c29a833b19ca 0x4c287871500d6 0x3e039800f0e16 0x1a42bf83f70cb9)) (q (w 0x4e32f89270cbe 0x18e2007c00f0e21 0x178c31c40178c12 0x1ce265865c80d7) (w 0x4c32f857f00d2 0x3f60f681768027 0x2c1c38b4107836a 0x4260b28b110f06)))) (q (q (q (w 0x5da093c3691769 0x13b41d8415586a6 0x14720e1c6f70e1e 0x1c7428784190e46) (w 0xd1638a82058d96 0xdd636a8c4b0ead 0xe4c1cb82591831 0x30643f681768763)) (q (w 0xec61d8830505fe 0x83c211cbf50e31 0xa9415985ea88c7 0x121423b810e89e7) (w 0x14b61a88abc8a2b 0x152e07589a71759 0x163e0b9817504c5 0x2afa2fdc1650d35))) (q (q (w 0xe5c2fd8ccb04b2 0x188e00783930762 0xd94335ca69072d 0x1a3e00786758726) (w 0x1a6e38982870a39 0x1a6c2878b790e29 0x6d446a87830dee 0x188c3478963072e)) (q (w 0x16fc3b0468f801e 0x6fc2c18b3f0b12 0x103410683d90746 0x1ec32f8b0f0816) (w 0xfc454b871c8d37 0x33044f5864d0b82 0xcd41f8c71f0e32 0x105c38c4723852e))))) (q (q (q (q (w 0x1c4c62887230f3f 0x162c24d83de8e47 0x27ac2df85c100a2 0x1a6c36f86db081a) (w 0x6d40d487831622 0x1c8c0bb819f1576 0x8841c981f50e26 0x188c007870b072e)) (q (w 0x21243b540518d1e 0x160c2c4864d0e66 0xc7c26381bf07b2 0x1c54387865f1846) (w 0xac438085150bda 0xcd462882b3054a 0x1d821efc50f0726 0x16242df872f1a0a))) (q (q (w 0xe8c0df8b3f0b06 0x102c206820d07b2 0x10363c18b110cbe 0x5dc55d81b50352) (w 0xe4c0fa805107be 0x3c38583970442 0x1382028c68f0c46 0x20dc42280610bc2)) (q (w 0x7bc3e5842903b6 0x31bc1c8898d0afa 0x4c318865f14da 0x65c34b43df8b26) (w 0x149c0ed88510006 0x132c3e5860d0b06 0x94c32e865902ee 0x197c1ef838b04b2)))) (q (q (q (w 0xc7a009c5930026 0x1c3c1a284299846 0x29b41c881bf066a 0x2ae42c146238c62) (w 0x5dc30b850907ee 0x964129865d0cb2 0x4c31182210716 0x1c2c588865f0b26)) (q (w 0x165c64b88088027 0xd3c66946178cbe 0x5841a2871f1982 0x12fc389870b02ca) (w 0x3322311c00f0a22 0x188c287868f8e02 0x1440b081650026 0x29ac0bb4013801e))) (q (q (w 0x4241a2851d092a 0xd941b481650f06 0x188e28884bf0e26 0x1c2a117c22f1631) (w 0xe4402880130c46 0x13b437b4623801e 0x143c34bc51b0e2a 0x1e0c0b086230db7)) (q (w 0x3c02881650026 0x29ec2cd82628c47 0x147427284950cba 0x12fc08483450a36) (w 0x1e0c38585110e26 0x1b6c007838b02ca 0x3c0b2878302c2 0x42602880130c46))))))) (q (q (q (q (q (q (w 0xacc1bc89a91011 0xd1428e84950c76 0x2c4432f8511097e 0x1c62311c7830db6) (w 0xd1428d851d089e 0x1b6c3c18511097e 0x188c1c882210f06 0x5940b080130212)) (q (w 0x4e007870b00a2 0x29b4637898d16c9 0xec40b2838d02ee 0xbfc182865f0b26) (w 0xe5417f87d680a3 0x1c6c27c8a528213 0xec638f86f70e3a 0x7bc03688010a4a))) (q (q (w 0xc2408488150b2e 0xe5419a865f060a 0xde2227c16504ba 0xbfc1ca86170212) (w 0x1bdc1a183b08213 0x276c39f43b18e3e 0x2b5c4ca83b10df6 0x173c4c68801081e)) (q (w 0x197c18287c30b2e 0xc24227810902c2 0x23ec007801300a2 0x146007801305fe) (w 0x27c1fa8041084d 0xe744a44041814a 0xf9c213852709aa 0x2a41fc83f5167e)))) (q (q (q (w 0x8c00c80250522 0x10402f808d000a 0x7f40fd880900d2 0x5941ca8c1902ee) (w 0x14417f83050cbe 0x10600780130612 0x1974052c4e501c1 0xf640e183448213)) (q (w 0x197c0bb83671012 0xd1425f86968387 0x70c1ca81610f06 0x14417f83050082) (w 0x10600780130612 0x2c440e1c7830815 0x98c63b83d90e16 0xc1402882ff14d2))) (q (q (w 0x197c020800f0026 0x14b44b381768027 0xe52020c1651576 0x32ca028c35502c2) (w 0x30041c843b18cbe 0x102e549880087f3 0x73c2cb8a091786 0x113e32f817706a6)) (q (w 0x165c26c840b1411 0x197c0bb89d1039e 0xc1417f844f1802 0x102e02883f90612) (w 0x19640bb8ab91159 0x2c4411083570b26 0x104205825904a6 0x113e007870b0026))))) (q (q (q (q (w 0x40c347850f06e9 0x234c2278c010726 0x3c00980410cbe 0x3c20582530f86) (w 0x13645e140418026 0x98c4e881cf18ee 0x30041c9839102ca 0x4c007865f11a6)) (q (w 0x159c20643758082 0x94450487e91026 0x8843e181cf03f2 0xc2417f8c0100a2) (w 0x1c2c009804106ea 0x5940704051801e 0x2f0c3808c77072a 0x73c17f865f0c3a))) (q (q (w 0x1d5446d874e8817 0xe542c481030ea2 0x280463b8a930b06 0x102c28784cd09b2) (w 0x1edc4e881cf1412 0xc2417f8c0100a2 0x4c007865f06ea 0x59455d40518082)) (q (w 0x3c600801285ff 0xe44110840c8027 0x1b2c5bd871286eb 0x143c205c7190e3a) (w 0x6d40d48374881b 0xc1417f80130722 0x3c385804100a2 0x25ec30b81768027)))) (q (q (q (w 0x171c1a24041854a 0x2eb428884bf072e 0x4c17a85fb0082 0x2c441074051801e) (w 0x88417a85fb068b 0x104165817900a2 0x4c38582f50bf6 0x105c1f84041801e)) (q (w 0x4c17a87190e26 0xa5c6288221001e 0xcd40078b9b02ee 0x5da028c1f50082) (w 0x7d40288bad054a 0x146007801305ea 0x2c44645817908c5 0x70a1bac70b02ca))) (q (q (w 0x24ec63e41c382ca 0x305c56e43f1859a 0xf640e1444f859e 0x197c1ba81771012) (w 0xe5c0b28b110082 0x4c17a870b00a2 0x5e41a24041801e 0x1c2c28880eb059e)) (q (w 0xe44110839302ca 0x3c00982f50082 0x6fc0bc820880a3 0x132c15485830596) (w 0x164c32e865902ee 0x94c110870b0cbe 0x5e410741c38722 0x70c0b28cca8413)))))) (q (q (q (q (q (w 0xe4c0b28b11114e 0x3c00982f50082 0x113a0e1c0510e16 0x7e469783f10412) (w 0x1440e1826303da 0xe440b282211622 0x1c2c0208393114e 0x106007801305ea)) (q (w 0x2b2c028c7830d2d 0x6bc1cb816106f2 0x144407582cf0352 0xbfc0b8817305ea) (w 0x70e00780130082 0x1e0c365869b0e25 0x88412c81b50352 0xbfc17a8161072e))) (q (q (w 0x33bc20542098a1e 0xd160b982cf01fe 0x5e41bacb1108c5 0x5c41bc850f068a) (w 0xbd41cb83df02e6 0x70c104837905fe 0x5c400780130e16 0x1c721a2c04102e6)) (q (w 0xaee38c87170576 0x6a43758bfd1826 0xd141108259036a 0x70c287820906f2) (w 0x233c0b8817305ea 0x3c009870b0082 0x2ff44fe82ba8387 0xb3c37580eb01fe)))) (q (q (q (w 0x88412c81b50352 0xbd40e183930722 0x4c02088cf02e6 0xe742a541c3801e) (w 0x20f42e8877d15ae 0xe441918ba10b0e 0x6bc0d6852716de 0xb3c4cd828b0352)) (q (w 0x5c432f80eb175a 0x82617a88d305fe 0x1d5445e8a530ea5 0x241d884f9025e) (w 0xe5c08186ff0eae 0x2014467865f04b2 0x82428882f511a6 0x19a081c357066a))) (q (q (w 0x4bc0ec8d2f185a 0x5c41ab81030012 0x201410485111726 0x1442033c8cf05ea) (w 0xb3c07f89fd081a 0xe4412c81b50352 0x70c10480670726 0xbd402082ff0112)) (q (w 0xcb2007c00f0026 0x3fc167401397a2 0x19e55f83928083 0x196a081c2530721) (w 0x82630981c3999a 0xe4c12882571669 0xb3215dc163072a 0x2f5c19687e11746))))) (q (q (q (q (w 0xd161c8839302ce 0x59a1d8c5931145 0xf7e1c9839104ba 0x20da206c25918dd) (w 0x1f2c1d085270c16 0x109462b859300d2 0xe5c0b387eb081a 0xb345d48bde881b)) (q (w 0x2bba227c39117ae 0x24fc32d86590956 0x94412b81770c26 0x143c1c9839102ce) (w 0x25640bb452d85ee 0xda42548d308a97 0xbdc17981770e3a 0x159e37182d305da))) (q (q (w 0x3c37184a90d49 0x1c7429682088b8f 0x94412b81770b8e 0x1c640b38221082e) (w 0x3c1ef83930722 0x281c47d840c8413 0x30641b28c010a22 0x1c7425485670412)) (q (w 0x1036101800f0dc6 0x10342878aa50e29 0x1bdc371871d0952 0x33ba206c203001e) (w 0x30642068a251602 0x159c1048c0106ca 0x30da104c203001e 0x94c415440d82c6)))) (q (q (q (w 0x197c2d2840d0b42 0x12a439e452d86d6 0x14b40fc81088acf 0x12a4363410986d6) (w 0x146428d84190dba 0x1b2c28687188b4b 0x103429684a90b8f 0xbdc17981770e3a)) (q (w 0x1b8c104836b05da 0x5da296c203001e 0xe441c981630212 0x2d3438e410986d6) (w 0x185e167847f0c7e 0x6d430b89c90a19 0x23ec38c81090352 0x1b2c1c8800f0dc6))) (q (q (w 0x4261b5839302c6 0x18c438e84a90a39 0x1b2c20c81090b1e 0x14b41c9839102c6) (w 0x3c371820906d6 0xbc453a41098406 0x42608487108413 0x14b60bb840d0d95)) (q (w 0x116c206c40d02ed 0x12fc28e85190832 0x1bd4254876c8c2f 0x13ac15d85a48c3b) (w 0x80c00786170c3a 0x32a2311c2f705da 0x159c373468f897e 0x70435c864c8acf)))))))) (q (q (q (q (q (q (q (w 0xc7c1de841708a6 0xd0c28d83eb19ca 0x2ccc30e85671846 0x12fc3808203001e) (w 0xbdc31183bd8d1e 0x147420c852c87d7 0x143c376452d85da 0x31243ab4623890e)) (q (w 0x1c7a347c7010a1e 0x14b446046979982 0x80c00783eb0c46 0x13ac57b43eb85ee) (w 0x1692296c51d0a32 0x1a6e296861d09d6 0x323a352c203001e 0x24fc22e82531862))) (q (q (w 0x1b6e29a851a8d73 0x125435c86e78f06 0x1bfe35284bf0a5a 0x1c4c391c50f0e29) (w 0x1b5c28786d48e9f 0x2c2c28e47538832 0x1d5e24e8b3a8eab 0x3c3a786e30d96)) (q (w 0xe4c0b186ff0406 0x1c123b5c3eb0722 0x23b23d1c76909f2 0x1ede38f87191982) (w 0x3c1f5876b07be 0x1a9431143eb8406 0x80c007849508ba 0x95c12c81b50b8e)))) (q (q (q (w 0xfae1f582f30722 0x14440958a1302ed 0x188a3b5c75308d6 0x1dac28e84950d72) (w 0x324c3a746b984a6 0x1ae41318cd50256 0x113c101800f02ce 0x113e1c8839307d6)) (q (w 0x12fc37f81630689 0xfac101800f089e 0x1a2a1a2c3910726 0x4ac19688d70cbe) (w 0x1d4c2358ccf0a22 0x103c17b82ed0b8e 0x9440bb444f8a3a 0x113c20686968d17))) (q (q (w 0x80c00786230a32 0xd1417b82ed07d6 0x146430b8854881b 0x2b340238960889f) (w 0x32b40f981ff0a72 0x103c4c785cf02ee 0x23b428d87750d16 0x1a6c22782bb10aa)) (q (w 0x3c32f840d097e 0xbdc17683eb0406 0x2a4438e4047868a 0x3c311851c8577) (w 0x3c3c1869b0406 0x6d44eb8a830406 0xe4412b82590352 0xfac023817305e6))))) (q (q (q (q (w 0xe7c2d38064808f 0x2a7c2ad847f0976 0x23c449f86390a6e 0xa941598c8b059a) (w 0x31921a2c65f02ea 0x197c38f87b71982 0x11c0fe81f506ce 0x80c007834502ee)) (q (w 0x188c4604345808e 0xef61de8203001e 0xef21f5c04706c6 0xd141f5817706ce) (w 0xd160238ba7008e 0xbdc0aa8abf0779 0x556023834505da 0x2d2a1a2c259195d))) (q (q (w 0xd121dec25702c6 0x197c28e85c7081e 0x13821a2c155077a 0x8bc3ad43eb9352) (w 0x15c43c183eb0dae 0x2d2c1658151028a 0x151c0da81af0ac2 0xd1424a893f08ba)) (q (w 0x2c44023835505e6 0x1b9a1a2c155077a 0x14b424a845d0ac2 0x5541de8345097e) (w 0xfae0b18396868b 0xbcc3aa840d84ae 0x3c1a2862302aa 0x10341a286a50406)))) (q (q (q (w 0xde21a2c15505e6 0x5cc1a2840d9802 0x11e023815502e2 0x146428d84170ee9) (w 0xd1617987ba82ab 0x1c42227cc8b0dd5 0x34a023c109008e 0x4260a9815908ce)) (q (w 0x15320a9c251071d 0x226c5cd415986d6 0x224225dc60518c2 0x11c47f452d8af2) (w 0x1154300453786fa 0x49e0ba812688ab 0x1962d4859300c9 0x153645d81270a4e))) (q (q (w 0x23c2300c353145d 0x51c1ef461797ae 0x5dc17689730726 0x18c40938bb9065a) (w 0x11c48f43df86ae 0xac56f468b86fa 0x246a352c2cf0926 0x95c0b346b9955a)) (q (w 0x116c3768b3a8dcf 0x141a22dc5a50d36 0x58c4a1469b87fa 0x1bfe20b87a28ddb) (w 0xdde17b83770809 0x200c1a883c10011 0xf444f943c184fa 0x9f45418569073a)))))) (q (q (q (q (q (w 0x2ffa3a7c2f711e2 0x40a3a9c2f302e6 0xbcc5c0410386d2 0xda452643df87be) (w 0x12345f084928eab 0x1e8e30289148ed7 0xa523dbc5490c59 0x1414a47d78552)) (q (w 0x1bac0d7819b11e2 0x1bae22e863b0c26 0x223edc75d0e6d 0x5dc36182f317ba) (w 0x18042bc89991122 0x2f64145832d00c2 0x95c30b46c386ae 0x28040a389d08c2f))) (q (q (w 0x23c45eb8bb902ce 0x1ad452b845d036a 0x2ee23f5c35705ee 0x2dbc16682cf0352) (w 0x200e46887148fff 0x2afa406c68b140d 0x203e355898705e6 0x205652b83bd157d)) (q (w 0x1554478857111bd 0x186c2b8c5610abe 0x1c7417b845d0c76 0x125424e87130952) (w 0x80c1be8047101a 0x20560b188149057 0x1bdc40a84230b81 0x151c38f882b09f2)))) (q (q (q (w 0x18ec2b88719082e 0x12a438e82f708ba 0x203424a849d0e26 0x15c6101837d008e) (w 0x2036478828102ed 0x289438c89fb0fb1 0x27ec375482b85ee 0x289438c85371056)) (q (w 0x20ae2b8820305ee 0x1dfc20e841f08a9 0x11562a4851d0a32 0x1c642ea84a90c86) (w 0xdf40238571123e 0x20ac38e85370e2e 0x228e101854c908b 0x5bc11289af0ce1))) (q (q (w 0x17d42fb82eb0d3a 0x1dfc20f862d0be2 0xfbc45187190a92 0x11c28e851909ca) (w 0x1c6c254857106fa 0x1c7429b8717108a 0x2f454742259056 0x3004196832b059a)) (q (w 0x1c62175c28b17ba 0x9f436588fb0842 0xe4c1c8832d02c6 0x13e437b8c010256) (w 0x234428c851d0e2a 0xdde3a9837687df 0x1d3c0da8c010d69 0x12a438e845d06ee))))) (q (q (q (q (w 0xbac29b83ef092a 0xdde38f82250406 0x22541f7ca2f0e35 0x5dc38e83530952) (w 0xb4c17682f705e6 0xdde112871f06ee 0x2dbc28686170d95 0xddc17583df0e32)) (q (w 0x14dc10180f7044a 0x12a43f5871c87bf 0x80c29b83df092a 0x3de1bb822501ee) (w 0xbb417b82f30a95 0x3de112837701ee 0x2202112cc51189d 0x98a1bbc0290902))) (q (q (w 0x89445343df83f2 0x107e0718892844b 0x58411281b513e1 0x8be2a4822e8a97) (w 0x15c60b28c510cd5 0x21f412b8c7906f1 0x2c1a1bcc393072e 0x1c4c38c84211622)) (q (w 0x27c43d886cb04b2 0x584112854b102a 0x8bc2b886ca844b 0x89438e891f0e32) (w 0x3dc371837d008e 0x2032112c5370e2e 0x17c40fa8639036a 0x1e1c3258393072e)))) (q (q (q (w 0x1c3c37b834309f2 0x8bc1bc86ca8a97 0x1c642a5871d0f0e 0x1b8c10182250d16) (w 0x14dc38b871f01ee 0x17c4475893e86f3 0xd0c529864b0e3a 0x1c6c11286f709f2)) (q (w 0x896387871f06f2 0x69c107800d0065 0x19bc0b7817b0452 0x18a433e869d0bfa) (w 0x1284252822f0826 0x14dc37785490c5a 0x1bcc169868b0de2 0xbb40bb81dd05ee))) (q (q (w 0x89417a86f505e6 0x25d4371400d81ee 0xce00680f706d6 0x27c20bdc0f70dc5) (w 0x1f6452287a30082 0x1f2c25d404185ea 0x14cc25a84b3128e 0x1814020855d0ab6)) (q (w 0x10617a8c130fb2 0x42c12b80370335 0x1ff40288165072e 0xb3c352843b0882) (w 0xbd410180eb175a 0x2894020866080a3 0x144389404185ea 0x1c6422a871d0936))))))) (q (q (q (q (q (q (w 0x1754020871d123e 0x34321837d008e 0x14dc38b817b0066 0x289458086ea8067) (w 0xcc2a6804185ea 0x11c006817b0a6e 0x19d2028c20306fa 0x8bc38e41a782ca)) (q (w 0x14438b87190082 0x69c36585370066 0x80c006817b05ea 0xd540b0838e801b) (w 0x1061a981528067 0x26b2028caf50809 0xf7c0f6894f17ce 0x13e43458cda82a7))) (q (q (w 0xbd438f88d30dee 0x1b2c00680f70dc6 0x23c40ca83c082f7 0xe3c12b8bd702ee) (w 0x5940208c01100a 0x964028404185ea 0x5da028cb6f1176 0x54e2c7835702a6)) (q (w 0xe4c22e80ff0ffd 0x1ffa0d3c2f506ae 0x6d40d3840b01d6 0x234c028815302e2) (w 0xbac020817b16de 0x3dc00686e305ea 0x361be80470406 0x106378849d0ea1)))) (q (q (q (w 0x14636484210e09 0x1b7207bc3670fd9 0x7fc616415380f6 0x69e2878bcc82f7) (w 0x2a4a0eec2030d99 0x197c67642258b5e 0x49e31881268453 0x2ea2175c2f1173d)) (q (w 0x16cc5244379817e 0x101632f8b5c8783 0x2ed2205cbd31941 0xbec677441382ea) (w 0x11760b28a4688ab 0xcba25ac2f71505 0x5cc22a44bb97c6 0x78e1ce81e288ab))) (q (q (w 0x1ffa299c2ed1849 0x4ac49645379822 0x15361d387168a97 0x4a643d8acd0251) (w 0x15c616581a911e1 0x12d22c7c3551555 0x2c1a25ac173036a 0x1d8c0a9841b8836)) (q (w 0x7f45d045f58dba 0x1c0c08e87588bef 0x60c2d887e28c2f 0x19ae14480088c97) (w 0x5da337c5b10b01 0xd14385824d10e6 0x4de1b38136868b 0x2c62338c69f0e15))))) (q (q (q (q (w 0x3433846758a92 0xc8419f81c48ce3 0xd9c11f8390867f 0x1a2e3df86c086cf) (w 0x25b2352c00d0e15 0x270c00446c1892a 0x192e122864a8d93 0x1c7438b86750d95)) (q (w 0x1d540bb46758e32 0x1bae21186748d9b 0x1b2a378c36515fd 0x126c3a846f38a1a) (w 0x9141cb474f8ece 0x1d4e35381768ea3 0x2fe23d1cc230e29 0x84c5d047eb8512))) (q (q (w 0x1ff60c1805c8fdb 0x21da3ffc1911731 0x21c2402c28b10de 0x602406c28901da) (w 0xd7c4144181845a 0x12a421c4815865e 0x20540e688289057 0x20a65378714902b)) (q (w 0x1c42422c66b0659 0x60638586710302 0x32e065815f0215 0x30f20c0c1810e31) (w 0x21c62d8886f83ae 0x17b20c0c69f0301 0xd84422487d8876 0x6060c0871c908b)))) (q (q (q (w 0x1b0628c86c10989 0x602440c5b11535 0x20340044893923e 0x1ff612487fc901b) (w 0x19441881ef0825 0x228e1fb83e680cb 0x16b412481830431 0x22a61548ab4914f)) (q (w 0xf161e283c90221 0x10e2b1804307ad 0xf263a584f90df9 0x1b02456c16d1841) (w 0x3142f746c189d6 0x117c46f40c38186 0x230644285069177 0x87410f81b11935))) (q (q (w 0x235e01584909197 0x21f246dc1d30665 0x11142f7487d8c16 0x1c4a48ec28d11d3) (w 0x30a4397485b90b6 0x15544f649238d9e 0x25060bc8af29277 0x12424a1c8210e51)) (q (w 0x2a724a3c0250042 0x78c34d49598676 0x1c744ac86e28d37 0xcec50849618e22) (w 0xd8c33949638e22 0x2536516894c92db 0x25be1cd839d0a0d 0x1c744e3822718e5)))))) (q (q (q (q (q (w 0x20c49949718676 0x149420088c09267 0x139466448c18116 0x25ee5d5817692eb) (w 0x57c07588b515aa 0x25c44b089630e16 0x105455085fe82bf 0x234428d84530822)) (q (w 0x158445b445399ca 0x17fe2d485d10b9e 0x13940af862108a5 0x25d419d850b0baa) (w 0x3c330415f9182 0x57e0af871088a7 0x1c5235dc3fd0d75 0x25441ff415f82be))) (q (q (w 0x310a45ac25311f6 0x148c326870d02fa 0x17f40b08589101e 0x1b8c43286cb0cfe) (w 0x1064350868d03d6 0x1284254840f0822 0x1c5c2da88d10a36 0x21920bec71d0cca)) (q (w 0x5f20f5c3fd0802 0x25bc28585d509ca 0x78a0bec8c102be 0xc044a885ff0dda) (w 0x1aec28384650c76 0x57c285817d116a 0x2ce43f3417d8b52 0x1c2c56a834502a2)))) (q (q (q (w 0x1aea2fec50b001a 0x5da33fc3f718ee 0x964129838d07fe 0x23321c6c5a90d76) (w 0x2b021ffc005017e 0x9740b185d313e2 0x174e201840107fa 0xa443558c510b49)) (q (w 0x11942f683ff0f56 0x17f40f5850708b2 0x23044b7850b09ca 0x277a2d2c31902be) (w 0x106415086d70b12 0x14642078411082a 0x16a42d286210a36 0x1754272815f02fa))) (q (q (w 0x5f62b08a1c82bf 0x1eaa0afc15f0e3d 0x17b449f863b07fe 0x2532150c45908ca) (w 0xf6a08ec343023a 0x2fc35743a98752 0x169617e8bac87b7 0x108c682800d0e19)) (q (w 0x2d2a006cb110e2e 0x24aa2fec30710da 0x57c310c719082e 0x1aae476876882bf) (w 0x1d420afc91302bd 0x4dc0bb86af860a 0x83209bc16118a2 0xebc44147519622))))) (q (q (q (q (w 0x28e405f85ee8f57 0x1b2a436c48d101f 0xba4405488384aa 0x1c7419c8a110706) (w 0x10bc24687110dee 0x202e611846b098a 0x142245ac59316e9 0x22c2928401132e)) (q (w 0x24ae1cd8a54916f 0x202e272880b0e29 0x26e445a894b137d 0x1e7c38885930b52) (w 0x13944a5c97d0a36 0x202e405815f0a0a 0x13942c988d910c9 0x22dc272861b1256))) (q (q (w 0x26fc24748d982be 0x12a419a870d17e6 0x1c7428c8385105e 0x22d44c582210e22) (w 0x5da4a6c61b0b26 0x13944a649618c1a 0x141432f85030742 0x202e0af880b11b2)) (q (w 0x237c0f584590a11 0x22e40f485c0929b 0x105c48185490942 0x1c1c38287030cca) (w 0x20241b841e9950a 0x99c43482ab0b52 0x181418c892b15e2 0x199622c87d911fe)))) (q (q (q (w 0x16f433285051295 0x181431b84e511fe 0x1eca332c15f1016 0x4921edc48507b6) (w 0x5dc40483f710d2 0x99c2c9875f18f6 0x22243ec892b116e 0x186a092c65f0c0a)) (q (w 0xf6c092897d0abe 0x18143ec86370cca 0x57c18c84e51016 0x22c495894c824b) (w 0x9c29e408b8b26 0x14941d689ab0922 0x7a438a43ad8b5e 0x10bc22c850907d2))) (q (q (w 0x22c49588b711be 0x22e0af864309ca 0x16a44df89b90741 0x14ac38b41e98b26) (w 0xe8c28f871d0e32 0x7a418c848b10da 0x140c1b583a1075a 0x49434f808b0a0a)) (q (w 0xea429743db82be 0x240c2a4817f0942 0x1c6438b870d023e 0x1c5426184c50e3a) (w 0xee41d683db085e 0x140c1b581e90742 0x1c2c272808b0a0a 0x19c40af81250d3e))))))))) (q (q (q (q (q (q (q (q (w 0x94c4b0408b824a 0x164c45a865904b2 0xea62728154823f 0xdac4be811f026e) (w 0x3c0aa43ad82be 0x25f408f84e5075a 0x49446c815f06d6 0x303c3a9408b8116)) (q (w 0xeb607582f51756 0x47e1b5811f12f9 0x1f6444483010d99 0x57c092808b0c0a) (w 0x24ac45b81ea8117 0x22e489808a824b 0x23ba0afca8b070d 0x20121dcc8b30516))) (q (q (w 0x1b3a1edc87711ae 0x2c6a1f4c6d902fe 0xa1464d44c380f6 0x51c0a88ce1065e) (w 0x14be61a8b4e8a57 0x21da29ec9c114e1 0x184622466581de 0x243a381cbd91476)) (q (w 0x2a2c1c0480b88ae 0x16cc0c38cdc8703 0xecc0c9854490d3 0x311429e43b38b66) (w 0x202c448453d9382 0x3a425e480b8516 0x21b6471849308be 0xca45cc1610625)))) (q (q (q (w 0x17941334033860a 0x6d410c48d791be 0x243e045870e91b3 0xe0c1108335125d) (w 0x1f1a489c2dd105e 0x17424a5c40107ee 0x2456180810d36 0x92457d821b030a)) (q (w 0x25362d88ad502ee 0x1d9c3a389130e5d 0xd54497491391da 0xa3c4a689130faa) (w 0x119461985ed050a 0x23044a5850708b2 0x142c27281d50b62 0xb741e54913921e))) (q (q (w 0x22ee22c88ba8797 0xe0c169885d1515 0xd640a8871102ee 0x2408b832d066a) (w 0x10bc22285e7098a 0x139447584e511be 0x331c2c1857f03b2 0x22ec283840107ee)) (q (w 0x16a44b7890f0a16 0x2a5428c41519182 0x1b965458a4b0dca 0x1d14394894310a5) (w 0x17b413586e58dca 0x7ac283845908ca 0x13943858151001e 0x546460896f1226))))) (q (q (q (q (w 0xcbc34d857510c9 0xa1440c814702c6 0x116423288850bda 0x247c0f5800f0a0e) (w 0x243c285815106aa 0x546460896f1226 0xccc1ac857913a9 0x15e448d469b865a)) (q (w 0x534262832b085e 0x214e272869b022e 0x221615e8d2d184d 0xb4c42e814f0221) (w 0x5dc4e2803b110a 0x16140ec81cf11ba 0xa1413588df0bce 0x309c2dc87608077))) (q (q (w 0x125438582bd12ae 0xb7448187668b73 0x1b9401d84950b72 0xee272870b04d6) (w 0x214a2dcc8ed0e5d 0x22ec2dc86610076 0x10041fb871109ca 0x243c28588bb0a0e)) (q (w 0x244c0a888c112de 0x2cc1ee827a8077 0x1ef426284c70016 0xcd41a3832d022e) (w 0x2a2c1c1826b0baa 0x3c37286ab0e22 0x22c272870b0076 0x2304489890f0a16)))) (q (q (q (w 0x1204085400b82a2 0x21b425e87a1003e 0x131421788df0bda 0x45c0a3814b0f7a) (w 0x22ec1aa84e5065a 0x5fc36087648077 0x8bc39640b3857a 0x2cc36787310e5e)) (q (w 0x5dc4e88251022e 0x3a41ca82d3060a 0x1e6c0aa816111a6 0x139401d826b050a) (w 0x25bc38583551386 0x243c00588c102a2 0xea2005c9130a16 0x244c0a8800b001e))) (q (q (w 0x12f40c4897a8017 0x203444683db10ee 0xee663858303b2 0x1a6c2bc814d17b1) (w 0xee420083f70076 0x25bc28588bb0a0e 0x30ca01dc28b1182 0xdd2059c45908ca)) (q (w 0x21dc0bc802304c2 0x7ac6638485100a 0xec32f8ce10e16 0x100c1fe896f0a16) (w 0x23bc619850707ee 0xee14588c10166 0xd543008b3917bd 0x23bc61984450076)))))) (q (q (q (q (q (w 0x2304005828b0166 0x2e285890f1226 0x1aec2c18221165d 0xee1fb84010b52) (w 0xec0a5c8ed0e75 0x139434f870b02fe 0x141c04587270e72 0x5464b788c11176)) (q (w 0x10bc2f887790d55 0x23ac46f826711ae 0x178413341eb89ca 0x247c0f5422f91be) (w 0x25bc46081510016 0x5dc56281f082a3 0x17b4444828f0a56 0x11642338465147a))) (q (q (w 0x7544a5850713d2 0x5fc49c86ee83d7 0xee35d803b0442 0x119451e88891819) (w 0xec38641f188b2 0xee0f885070e22 0x100451e8d3304bd 0x27a43b78477198e)) (q (w 0x1c2c01d865f14b2 0x25bc28581eb001e 0x23040a8865f0e1e 0x99a01dc08b0016) (w 0x25bc28389e908ca 0x139401d861a83d7 0x141c4f482a08077 0xec460896f0016)))) (q (q (q (w 0x1b44261870a83e3 0x52c35d85d3049a 0x10041fb8583037e 0x139439c872703e2) (w 0x2304005850b0116 0x52e01d81510cbe 0xe3412c867302ed 0x7c61fb86bb198e)) (q (w 0x97e4e8814701ed 0x11642328a3d19f5 0x5da0f8c1f10a0e 0x11dc1398a3d04b2) (w 0x197c12f81f10ede 0x33842fe41f186aa 0x99c3048b6b02ee 0x15fc6638519092a))) (q (q (w 0x7c40f5840107ee 0x54432f803b0296 0x25bc005850b09ca 0x16a433f403b9182) (w 0x52c50d8a428297 0x5464a585a90d76 0x29840778bf70b09 0x21e20f5c3db045e)) (q (w 0x202c2bc8bd9029a 0x25bc285866103d6 0x5444a583f70802 0x230401d80b30a0e) (w 0x1fac5fb414d8016 0x160c6638a1b17ba 0x10041fb814d0cbe 0x2c48780b30a0e))))) (q (q (q (q (w 0x22dc005c7150076 0x5362a483ca8077 0xedc00f89471115 0xb0406b88eb0922) (w 0x5fc417822103ba 0x13943b3876105ba 0x16e449584e511da 0x1a7c284870b024a)) (q (w 0xec00584e51176 0x2a641f341519256 0x164c43287c703c6 0x16402f809e83d7) (w 0x160c0b481bb07ce 0x5dc191800f1596 0xd7c43e81eb1252 0x2d8c28481e306b6))) (q (q (w 0x24ac2c9812510ca 0x544310800b0cbe 0x27e388803b121e 0x140c28281e90c41) (w 0x2c04f890f06c2 0xf5c258815e824b 0x91c0da81b3006a 0x164c110828502ee)) (q (w 0x1f1c497832b075e 0x5461b081d50a7a 0x55445a822102bd 0x102c1f38151001e) (w 0x197c28284e51386 0x243c1b0812512fa 0x27e388800b013e 0x4961ab86c51835)))) (q (q (q (w 0x15bc60d85e31839 0x179409241518af2 0x95c3a8415f888a 0x12f43e18b6f0442) (w 0x73c0bb815f11be 0x10041fb8585037e 0x265c495850915e2 0x1a7c3858151137a)) (q (w 0x243c33083570076 0x4a20afc00b013e 0x1eac1ca87c303da 0x4a61ab816111a6) (w 0x26f440c81630dd5 0x1a7c48f81510e16 0x14144be81290b5e 0x27c1ab866102be))) (q (q (w 0x2192094c00b121e 0x1f520a8c59316c6 0x75460d892f050a 0x23320afc65f06ae) (w 0x12f429c844506f2 0xd5c43e832d024a 0x100421380a2824b 0x4cc02a858300b6)) (q (w 0x24ac1ab89ad1786 0x178c2ba8c1c8377 0xfdc200857e83c7 0x6ea0f4c9970a12) (w 0x1b345348b6f036e 0x20642f181e302ce 0xd5c0928285051e 0x3c32f81e91256))))))) (q (q (q (q (q (q (w 0x24ac01d815102be 0x2c487809f06ae 0xa143e941258252 0xd5c0ea8c1b125e) (w 0x26f42ba8c7a82bf 0x33841c988190377 0xb20f4c3571836 0x11dc24283d7035e)) (q (w 0x78c493864f0bd2 0x58c4d680350112 0x20641d7803d028e 0x7a4142879b02ee) (w 0x270c08f897d0a0a 0x494205815f06ae 0x243c04f81290cbe 0x102c0af800f0016))) (q (q (w 0x2c094865f024a 0x222204fc09f121e 0xd6c1af817711d6 0x139449588bb15e2) (w 0x27c01d8605121e 0x11dc3d9411f8016 0x160c0bb83231112 0x19541ad835f07ee)) (q (w 0x197c3028af10a12 0x5dc1af8a3e824b 0x117c51e888904ce 0x47c495812508b2) (w 0x27c302890f0076 0x2c8c0bb403b8016 0x221c267859b0aea 0xd844be860518fe)))) (q (q (q (w 0xec2828503146e 0xee005890f013e 0x18651d806117b1 0x201204fc8930075) (w 0x5dc44688770312 0x252c2c18d0903b2 0x22dc284840107ee 0x2c01d88750166)) (q (w 0x6ec18b40b38cbe 0x2f7443b87f90312 0xd843818bd901de 0x2c487809f0166) (w 0x159c28c409f8076 0xdf4023870b075a 0xec04f800b0ce2 0x1b0a045c4e50116))) (q (q (w 0x306c0ea866111fe 0x3bc29b411f8516 0x2cc67087030a66 0xa2c1ab8601023e) (w 0xec005809f0116 0x1f6422b82cc8117 0xa2c61988751436 0xec045890f0c0a)) (q (w 0x3b4004400b8016 0x1c3201dc2d1159e 0x181c444408b90b6 0x8e011819c813f) (w 0x86a059c19d171d 0x1a8208fcafb18ba 0x18ea092c4a3094e 0x2fe2094c2f109c6))))) (q (q (q (q (w 0xfcc2df415f84fe 0x19da0ddc41d0a36 0x78e31f863b0abe 0x7a620884e90a35) (w 0x56a0f5cbad02cd 0xbec4aa41f183fe 0x16ac452422f8ac2 0x9863f281f904bf)) (q (w 0x57213dc59716e1 0xfec1f34097812e 0xc5e0f3866c8543 0x166c63b81f500e5) (w 0x12ec50540738cbe 0xe361448bda86eb 0x1d1a1d4c5b30a89 0x4b428843ad8e42))) (q (q (w 0xee63de8b84825b 0x2a21e5c9ef0615 0x1c72054c1f503f6 0x2c8c50443db8c5e) (w 0xfce545894287bb 0x18da201c7890e15 0x1c1f3440b8b7a 0x117e2aa8904883b)) (q (w 0x249a240c59316c5 0x24f2261c57f07ea 0x1972262c5ad0486 0x1684418814b03de) (w 0x138e0c18404898f 0x1e5c1c3450785f6 0x476277811c8a17 0x2e5c1da89890a7d)))) (q (q (q (w 0x72c67343b58cbe 0x197c3ea821c89df 0x26ac162863e8a57 0x17b2162c65f0ab6) (w 0x32ea29bc2b3054a 0x2efa29ec65f0396 0x10d431f453f85e6 0x1afc5d34435859e)) (q (w 0x16e618288d28af3 0x24ba2e9c46701a9 0x17f60e48353047e 0x23e200bc301002d) (w 0xc041c8460193da 0x31426b84488c43 0x13cc19685ef1142 0x8c10c4655850a))) (q (q (w 0x31c14940238436 0x7e43af83dc8cef 0x2b4333467f83da 0x336444f85be815b) (w 0x329c34f44218842 0x1a6e63d89cc8ccf 0x1aee54f8a810135 0x112235fc8e10705)) (q (w 0x31622c84d1018a 0x134624b84990d41 0xe541c981b101f9 0x1b0e24e851c8d83) (w 0x191a362c33b0c99 0x4c426e46cd8be6 0x149c5f8413189b6 0x87c040826889bb)))))) (q (q (q (q (q (w 0x21a2040c1d300ba 0x87e26e8a1f06ee 0x86a134c6810d3d 0xb7439a46cf8b62) (w 0x168440046e58e7a 0x8b410546eb82e2 0x31bc0da87ae8ddf 0x86c0d487888e07)) (q (w 0x1b02390c1d50b62 0x43a39cc3930546 0x2e2a04ac111012a 0x27404b475180be) (w 0x2763b78272812f 0x2f5c042805b13a1 0x9f40bb8a411776 0x26b2139c2c70042))) (q (q (w 0x2f5c3bb808500b6 0x12d41fc408596ee 0x8413982c7010a 0x216139864b0516) (w 0x9ce164828b09b9 0x282c5f6839f0b4d 0x21a42ae83770c7a 0xa2c0b888a704e6)) (q (w 0x9ce02f81d3058e 0x1aec04081f90f8d 0x20602f85b30782 0x15a41ce83d119ad) (w 0xdde13e828b180a 0x2d7c57d43d1858e 0xa2c139808107a2 0x74c16482c704fa)))) (q (q (q (w 0x16c45a24081810a 0x1b8c24e88c6810b 0x1c5c38980e701ae 0x18ea139c66b01de) (w 0x1c6c2ed85f11602 0x151459f851f0aaa 0xa2c135865f04e6 0x19ac01482c9058e)) (q (w 0x1ba436187408053 0x1042a385c1045a 0x247c3cf851d1392 0x19ac077802901ce) (w 0x2e441648403058e 0xe42014c66b058e 0x1a943ea82170646 0xb243358b910052))) (q (q (w 0x1b2014c27d058e 0x15842938177039a 0x26a036cc050d76 0x282c29383e310fe) (w 0xa2c0ec88310b26 0x3ca0e6c2c70052 0x1b2139c9e913de 0xb1c13e828b039a)) (q (w 0xb24134406d8052 0xdda0e6c70b0052 0x2043fa8217036a 0xb1c13e828b180a) (w 0xa40e9806d0592 0xc9410f88148103 0xa4164828b039a 0x282a040c70b0102))))) (q (q (q (q (w 0x28a41fb840103b2 0x5da0e6c00304e6 0x1974500859919be 0x73431d86110c7e) (w 0xa2c144802904fa 0x7641ba4217858e 0x73431d82170c9e 0xa4144828b1386)) (q (w 0x2c4c50541cd858e 0x151c0ec832f00c6 0x9f414581cd180a 0x73603682c70052) (w 0x85e3a385a30709 0x18ec13983f717c9 0x3ca10fc00308f6 0xc4d1800f0a1e))) (q (q (w 0x6d41fc837a81e7 0x73447f837702e2 0xb1c31f827d00da 0xe841f18a0a84d3) (w 0x205430886510aca 0xc8c014828b04d2 0x18fc31d81cd064a 0x287c5e74269858e)) (q (w 0x11a139c8150ca2 0x5a445881dd070a 0x5dc1a981f503f6 0x109c23c8527143e) (w 0x9cc5f6839d073e 0x18ec134865f001e 0x7341928323066a 0xa403680810406)))) (q (q (q (w 0x5a6145827d058e 0x3cc0b484950c81 0x80c0e68323043e 0xa2416380290102) (w 0x14d430d41698516 0x3cc0b4836103bb 0x80c0e68323043e 0xb1c014806d0102)) (q (w 0x19ba014c28b0512 0xde4004406d83aa 0x2fec1098bce8103 0x31ec37882a90596) (w 0x3ce32c865f0c1a 0x5a632f8a050015 0x121c3a982d31a15 0x18643a982f502d2))) (q (q (w 0x14fc32c865d01e6 0x60c179840481e7 0xd940e6c177048a 0x3ce07981fb86d2) (w 0x1bc4070c24b01c1 0x22a427281fb0fce 0x225a10fc2ed0596 0x2f405a82b70c9e)) (q (w 0x9fc20f82cd02ce 0x56c0f540b58012 0x2fbc413851100b2 0x183415a852710de) (w 0x59a05ec65f0cb6 0x193c15b814f01f6 0x22a205ec2cd017a 0x84c05a80bd014a)))))))) (q (q (q (q (q (q (w 0x92c10f818f0322 0x14cc17686f10fce 0x3cc0fd853f02ee 0x29638e80f30b36) (w 0x315415280e10721 0x2d646182ed175a 0x2f638e85570a31 0x2d638581cd016a)) (q (w 0x2d4070c4eb0e3d 0x21a05ac70b014a 0xbd41c840f38f4e 0x103c2e786e303fa) (w 0x186c28c851b0952 0x38411f871d0cbe 0x2d638580b5014a 0x38611f865f0ffd))) (q (q (w 0x1d3c36a82f50bf5 0x146420b84190c46 0x1c542878cd10a36 0x2b543118a0681f7) (w 0x7f407940e181c2 0xbd41cb839102ca 0x72c10c818f01c2 0x1e7a070c23f0cbe)) (q (w 0x3ce32f840f0b9e 0x13e40fe823f0a36 0xd9c37b86a70e3e 0x8fc17b86b5029f) (w 0x8fc0a7839083d7 0x86c0f98b8c829f 0x197c07087830a56 0x188c28e823f02ea)))) (q (q (q (w 0x80c05a814f05ea 0x1bb434b40e183d6 0x2d405280fb01c2 0x1fb2070c1eb0406) (w 0x2e5457f8527014a 0x315415482a50502 0x197c16782cd15ca 0x19d207dc2ed01c2)) (q (w 0x53e125824d0442 0x143c21f80ff1945 0x5e48b8a0f002e 0x1060208a871391) (w 0x147424a87ed0251 0x197c3c180170a4e 0x53c126824b01c2 0x3144020401781f6))) (q (q (w 0x1e0428d851d0e02 0x93417682210e32 0x149c3f640418496 0x121423f89170252) (w 0x38432f80170082 0x5e07d814f049a 0x184c23f80ff0385 0xe2c0a780170412)) (q (w 0x231a00bc0fb05da 0x1c5c38e87130936 0x1c4a020c0fb01ae 0x10449f8495118e) (w 0xacc07d80d70e2e 0x10617680170722 0x24fc05a86230a31 0x11ac23f80eb0d1e))))) (q (q (q (q (w 0xe441b182b30082 0xbb410180170de2 0x1004225401781f6 0x14442c185a7073e) (w 0x16c052821500be 0x3fc00481290e86 0x3ec070878d01d6 0x197c1e0824d182a)) (q (w 0x5c5fd82810322 0x121c2e3404185da 0x24fc24a85c680bf 0x2fec154824d00be) (w 0x5c1e0824b0082 0x14c0ad405f85da 0x15b43a1805b12de 0x1fcc0948009014a))) (q (q (w 0x143c244847f01de 0xa9c020816700be 0xe2460a824d0496 0x5c0c883c117f6) (w 0x5e176817301f6 0xacc1c48915029d 0xd141cb83931916 0x38410182ed002e)) (q (w 0x5c07081cc802f 0x166c32e40178d4a 0x205c0bb404186d2 0x2bf459540538356) (w 0x16e0c885b3163a 0x26b445481470975 0xb3a02fc3571836 0x7bc02940298052)))) (q (q (q (w 0x304296405390f2 0x14c51d40a5871a 0x14e14582cd05a2 0x30c2d8853b1009) (w 0x1405282d100a6 0x5d459340a58516 0x16cc0c989aa816b 0x3ee2d685d081c3)) (q (w 0x3ea014c0290595 0xbec01440fb8ac2 0xc141c740ff8312 0x16b43fe412984ae) (w 0x70e30285e8829f 0x4a20e6c5af1641 0xbbc20f412982ca 0x7ee2d4867883d7))) (q (q (w 0x2ada030c0610101 0x2d9c03640818b66 0x8261838cb280db 0xffa08fc5ad023d) (w 0x7d433f40c7818e 0x10e1ce80428427 0x1b3a10ac37f154d 0x16a44ae421f83aa)) (q (w 0x10e212804284d3 0x2552139c4b3034d 0x5fc603427d8aaa 0x215c06285ec84ff) (w 0x18aa062c357065a 0x4bc46d42898936 0xa96044802c825f 0x196a164c8390e19)))))) (q (q (q (q (w 0x5c33842ed9816 0x1c74219881e802f 0x106c3ac42f38e2a 0x47608e86f685eb) (w 0x1d3436b82f50eb5 0xbde26988a285eb 0x1c7213ec5ab04f9 0x16843174325983e)) (q (w 0x23b419287191216 0xd8e00b870c868b 0x1c5437b84ed0689 0xd9e2878802868b) (w 0x5f43658a4f02ed 0x146c38c840f0832 0xd9c24a8a0f11da 0xd1438f82bb09da))) (q (q (w 0x143c38a86f702d2 0xb6c1c1417d8dc6 0xdd6386834b06cf 0x1c6420788fb0bfd) (w 0x1c4462988ed0a36 0xaec276817d06ea 0x1bdc0b483450e3e 0x1254371850f0e2a)) (q (w 0x1c541a2871f11a2 0x5f60b4850f0dc6 0x5da1a2c82d0e41 0x7e450a83759152) (w 0x20b43f488f50652 0x240c8818703ae 0x17ac1d9877b0752 0x149422284830876)))) (q (q (q (w 0xdde32f81691132 0x2e821a2c3451679 0x1dec0eb87e90652 0x264422284830012) (w 0x197c0ba860f0c1a 0x160a194c5250766 0x1ea412185cf1716 0x86a1c4c5970396)) (q (w 0x41c2e4438b942a 0x20f42ca84c30b9e 0xe36007817c820f 0x20b4413821b02b6) (w 0x7e40fe81f3139e 0x265c0b485a702f6 0x249c21d85e908d2 0x5ee32f839f0a1e))) (q (q (w 0x1c7c38e89590e1d 0x11c00781f38dc6 0x94247438f8406 0x101400482c70753) (w 0x9240c1814f043a 0x265c145838f0e16 0x634063843b14ca 0x5dc556839d1142)) (w 0xe7c493817b0b2e 0x163c50f0cbe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(5,133605495619799),(6,1080990367359303727),(7,14966702233),(8,1842016232757452818),(9,8043627195683594010770),(10,10847144907794660253719),(11,1581239),(17,71939572589096243238879400),(20,1121499123901980838),(25,7121285482350571135129),(26,16107839632),(28,1121530463943147702),(29,7932924208295196278922),(32,139102986444973),(33,72845750544066088493457553),(35,122607827943471),(37,10994520703100713795622),(38,1486237360424845382),(40,1080949682140225564),(41,1094477526070411414),(45,8523413693229625106605),(46,1071953480082833547),(47,76472048338016765945921697),(48,8965964399369407094918),(50,76473708765689471380701358),(51,869295894427861149),(52,8707881138914925691054),(53,9187573050975391776947),(54,124257364730029),(57,1139533315969523885),(64,1044962122311000233),(66,124258371461295),(68,11678122127),(69,117659959230487),(73,360314359609622535),(74,65288783350142316842197135),(75,66498631664601462463430801),(77,1121528813870317752),(78,1085498366912831664),(79,1121529912375287977),(80,66800826302568819349110920),(82,1094506113641406611),(84,7674696810111240904840),(85,41875144472763757057525538908229812372),(86,34456525915544702910005271),(87,102158438020457321854566470),(88,9003105606937009897652),(89,589328978649876424612765630598),(90,9335142475223409205418),(94,16644243548),(97,133605830647955),(98,76473561196225635710099634),(99,8486475169636828995731),(101,55616380669045303061651592),(103,9187564038825448906897),(112,1040455772226838663),(121,129757338796113),(123,1085473624679514269),(125,9187564030578574876841),(126,98967926169768),(127,1121499123834757255),(129,1139543209829400749),(131,8892402624498763407540),(132,465519862336850895076083253388),(142,1094460479747350587),(143,72846377850447738093035690),(144,130299711725615),(146,224306345377817),(147,1139543762806513837),(148,869298093518168209),(150,1004420377198420115),(151,986391134678147211),(152,67103500542408130997485714),(154,119859250954395),(155,106114617417881),(156,119859250946183),(165,132505983885485),(166,73446708162617947179114534),(167,1085468127255666827),(168,9335169526511208825020),(169,1116971880478531599),(170,136355549216860),(172,1139516820946133137),(175,968375087236817043),(180,133605629862103),(183,222104838832168),(189,8966198607993191981269),(190,1094497319427211416),(192,136355549790391),(198,1990887),(202,1040432681274515591),(211,1094495120471548039),(221,7583932464),(222,7416487435123968778406),(225,1139547611231699154),(227,98967926202513),(230,133606233923750),(232,127557845844088),(238,16913400026),(241,9187564034978970435768),(244,745549),(245,100617461899411),(248,71636972226331059042861204),(249,1135043458022703169),(253,132505849667754),(258,136354408915088),(260,1121528814339891369),(265,76473745411448850015985837),(266,20771053623821256472215982817566662703),(267,9298239982623769100336),(271,102816149790862),(274,133606166577322),(276,8228072111824878878862),(279,9187564047071719063721),(281,1842034374364004401),(286,33851841631294956146851856),(303,1121528813870252208),(304,1121528813870252205),(306,1080969475564880016),(307,9187577558973267247304),(308,1139543212044271820),(310,544997684231667760),(313,9187573043827760636039),(317,1121528813869990061),(318,1121528813870055600),(319,4464575984431777832985),(323,127555697582167),(324,66528238821432),(336,119860391682186),(338,59848248285541806252294279),(349,136347831197721),(354,616563963369134864528970277043),(355,73450582474330967780024500),(356,105565331071033),(363,1842038771873669164),(373,1121523862846480534),(374,1139544860908806312),(377,9150566914005899337778),(378,72544035661054033051467790),(379,121509659238538),(383,106114214731921),(389,1121528812863299737),(392,1116998273120780440),(394,1116994424628682904),(395,1842005786189242408),(402,16643751961),(404,614092315158158086333657424047),(415,737830701709776772904601731082),(418,8781668112460850520233),(423,79171750125615),(433,1581110),(435,35738154885145),(442,1139531664017686696),(443,9003105609688272265391),(444,103366643605651),(448,9150404799259365310512),(452,1085498366711161005),(453,76171182144857986464825486),(454,1094497319427358876),(460,220457719136328),(466,5839069206),(468,7969961829221199372423),(470,1080969468651814976),(472,1139543212379611305),(474,614090803558139192279955792038),(476,1094478076094685318),(478,1121502421430018193),(480,1040432681274704047),(481,1094495120404390089),(482,7416487435122425118868),(484,1135012669683376192),(485,1121528812057993369),(486,139104395690160),(493,139104395559032),(494,8929070911222122463402),(495,8855504605810728960144),(500,8486322008206566809616),(501,869295894964707473),(502,28110846098319750229196870),(503,846779546565189746),(504,828762948696744074),(505,1116998272919207993),(514,8228076619823022727334),(517,75264635318068610969821394),(518,9298028311793626349724),(521,9335169527061702738093),(525,508963388580306958),(526,119860459298963),(528,9334921798837036515345),(529,131951059410991),(532,702611573675876394),(533,134702725243019),(534,1067475718978773158),(536,1121529912375025817),(538,75264192524140601371189414),(539,102158511920029105136517204),(540,925784),(542,1139543212849234093),(551,8929075414271926919334),(553,15973335193),(554,9335174016363987919017),(555,119861331779735),(557,1135043460170186896),(558,869297544768987281),(559,75264524673637914204881096),(561,1080943078560546830),(573,134706416558269),(576,1139543210903273660),(579,136353804386393),(604,1139547061341593814),(605,8154375214670621786268),(610,1085470876840091821),(611,1139543212044165293),(615,1139547611231699126),(616,224306345467980),(625,8228076619823022727337),(631,1071952930192629902),(633,133605830926517),(637,37480131907821365445066780),(638,74962293209714411527602344),(643,9187482952041386860713),(645,4464621021529241034800),(646,7584022545),(650,67405547493827958780666004),(663,67103352950441142543343768),(666,16913219677),(667,133604757184693),(668,119857237680263),(670,1017936124017238189),(677,986394433817034909),(678,15435751495),(681,134702725243055),(683,10201538649),(691,1116994972370542650),(693,1139547610761617589),(696,8486331036855090684078),(700,7121294495597609615513),(701,138551351279672),(711,986394433816969373),(712,4575283473772280610860),(718,1071969424813433002),(722,1121514516997619865),(732,869297543762387097),(734,8597218688323234226386),(738,15906709713),(739,16107307096),(745,995394484165582994),(748,132506319544525),(762,74961886966965239848558639),(763,76171182144864037201485994),(765,1085473625417654417),(766,1071962826737049773),(767,1121528812326518960),(768,75264413966151874183348393),(778,1121531011081502901),(779,8486484144393913065499),(781,1966172),(782,1135043455740772441),(784,1121502422705283248),(791,139104932995244),(792,139104932995265),(793,132505379938449),(794,62126769537071),(809,1139541562776576173),(810,8966135555948537143477),(817,213856219643910),(818,8966085996559346221191),(819,963873136339804299),(820,222652312666118),(822,224853617901608),(825,1121502422705283232),(827,1089987120515678387),(829,134702188167317),(830,216059672625224),(832,8228094636420488282251),(833,3186983),(834,164380478373928),(835,1918668573440794230794),(836,3350827),(837,20771540473459218341595872759017537576),(838,213310893555784),(840,103916399558813),(841,3350845),(842,1139547059864952989),(843,16912711773),(844,3219787),(845,9335169527061367193785),(846,222656742391880),(847,1818799),(848,224306009833544),(852,3187027),(853,138554572243036),(854,563013181447299101),(855,869290946692645017),(859,136901614207129),(860,9298276039463033053394),(863,1842040971433803816),(864,869298094256513184),(866,563009333223759931),(868,846779544820138118),(870,563016481593196636),(877,16913219664),(882,9150449853946866901047),(883,7121240442505469853848),(885,76473708761184222754242733),(886,106114483200145),(887,508942495175229478),(889,9664602200),(895,1135039057962442833),(896,138553096110173),(897,139104395853993),(913,14967038042),(914,869298093920878737),(917,131956831207512),(924,869298094189404320),(936,119860794843279),(938,139104597057709),(939,5838675985),(942,837755298839748666),(943,1139547611231781052),(949,74961592138866218084008086),(951,14832836817),(952,1117019161626460249),(953,8486186887577791701081),(954,1117024659184681049),(958,119311441690777),(959,544999334170386520),(961,16107307089),(962,824256599686439062),(963,869283249037222001),(965,463901001410535466),(966,828762948495417479),(967,9335147008512400974026),(968,62126769504303),(969,11476090926),(970,8523395679932774555783),(972,544997682688041008),(973,1094477525801844870),(974,544971292731129894),(975,1966161),(977,119857236893723),(978,72846562326922064265871494),(979,129754184671371),(980,132502896615563),(982,139104596893867),(983,139104396050640),(984,1121523864993988761),(985,1139547611231568050),(986,1139543212849643722),(987,544997684231733304),(988,103914385932352),(989,1085473625417785504),(990,102814874558598),(991,37783101318056363772248104),(992,1139531664957218976),(993,106115288629401),(994,8781690611216795689130),(996,1139516820342284448),(997,139103053766856),(998,16643727447),(999,1121530462063755417),(1000,9187573042176412975271),(1002,106114953126063),(1003,1103514962096447634),(1004,1139547611231617208),(1005,981886983817895994),(1006,869297544769192109),(1007,1139516821147631770),(1008,103366643826827),(1009,1071959527463968934),(1010,1121528814205984976),(1011,1085473625686343855),(1012,133606502359210),(1015,1139543209829310624),(1016,47833453879321),(1018,1040432130981970062),(1019,1134992872366907451),(1021,544997684231585830),(1024,74962293218737005958398120),(1025,14630756440),(1027,1085498366644265136),(1028,130855441244333),(1031,8966135548799832473751),(1032,1116998273120780461),(1033,1035929631336022183),(1035,102816753819802),(1036,74960522106096258303393944),(1037,66528238559257),(1038,138555109056627),(1040,1116998270905163831),(1041,83571004350519),(1042,463924642386993199),(1043,130857051578507),(1044,981847946591658006),(1045,8121098265),(1047,66524816007216),(1048,139104396001450),(1049,65288783458239154064924822),(1050,9335043359741414219832),(1051,139104597450972),(1053,9335052420824927125704),(1054,130857051988138),(1055,139100838338648),(1056,8191345281055680061587),(1057,1071960626908471438),(1058,76471457997153916479946886),(1059,1139544860908855477),(1060,517946946456313882),(1061,131954079440943),(1062,139102986403949),(1063,8006792252681929171110),(1064,1085497268072218825),(1066,138548934844507),(1067,1139544860908855483),(1068,97314363244624),(1071,7084252354570109820987),(1072,1094495120403939478),(1073,8855301946026721869968),(1075,1116998273120706712),(1076,1121523314097250473),(1077,9298280542513911234761),(1080,124259512213643),(1081,106115020226720),(1082,1139544308938367149),(1083,1094477526070509718),(1084,1094477526070542490),(1085,869297544030929050),(1086,1139544310817661106),(1087,139104395927756),(1088,96768768483467),(1089,132503030833168),(1091,1121530462063894697),(1092,136905573990569),(1094,118209782145162),(1095,1094502817254269129),(1096,1094498968359362743),(1098,563016481593032760),(1100,134156727935186),(1101,139104597278893),(1102,130304812941480),(1104,133605831123122),(1107,1085468127255675049),(1108,139102986346675),(1109,72846562218775742375272473),(1110,4462635250374772020399927075176592),(1111,544997684231471129),(1113,1099011914909311159),(1114,139104395796656),(1116,614076596982460083579682824349),(1118,1094477526070411403),(1119,68723839295544),(1122,1810520),(1123,56630755123222),(1124,8389328925),(1125,71937986182618902122774670),(1126,69521204589670402100478086),(1127,100616656593031),(1130,1139516820946133145),(1132,8781699614017601216678),(1134,1094477525802115206),(1136,1842040971433844776),(1137,999917878962176135),(1138,109413756493959),(1139,134698563895388),(1140,1094498968694833299),(1142,925788),(1144,8486331036855090659496),(1145,75264487744112722557165768),(1147,824256049930616982),(1148,9187550532427432263849),(1149,132504104632497),(1150,1121529913046130869),(1151,1892574),(1152,1121498023584923801),(1155,1121530463808970968),(1156,71939166783244619765596315),(1157,1139547611231781084),(1158,1892466),(1160,8389353552),(1163,1121529911972389045),(1164,999920078253867213),(1165,9298276039463033012434),(1166,1094498968694874259),(1167,1974494),(1168,999919527893885067),(1169,8855256889684583260214),(1170,1139544312226996437),(1171,1071986468854644940),(1172,132503232192657),(1173,121510666248348),(1174,869297544366366874),(1175,8781496958631842013354),(1176,851278747542053002),(1177,73448995856160250357997706),(1178,1139547611231740086),(1179,1040428282691272873),(1180,35737819283481),(1181,75264524673637914204905686),(1182,8781496958631842013357),(1184,752164363649351735),(1186,1094478076094881962),(1188,76171477315273469722001586),(1191,1139540462862344379),(1192,136902151184556),(1193,130304007086160),(1197,544999332492271641),(1199,1094495670428696791),(1202,106115221422141),(1203,1085473625619144864),(1204,103916265373864),(1205,9335174027361318961352),(1206,1121502422235349149),(1209,139104395952309),(1211,999917328870269063),(1212,1071986468854669517),(1214,139103053611165),(1215,124802287943730),(1216,544999334170198057),(1218,116004651491354),(1220,1071984816164249742),(1222,1085498367919333552),(1223,8892402627796627103889),(1224,9298276039463368556754),(1227,1139544311555875029),(1230,6241755206),(1231,307045703918245733260423987272),(1232,16175030487),(1234,990912328639144075),(1238,1139516821147566234),(1242,1089975025887764626),(1243,8929066404872709161106),(1245,1099011913835520147),(1246,1139544311555645621),(1250,118207768879242),(1251,68723839295536),(1254,9335169527061367193780),(1255,1017936125963354250),(1256,106115422855322),(1257,134704335314994),(1259,1094477526137757862),(1260,534854176828936409132123234440),(1261,8389263389),(1262,3320792279621984387142),(1268,136903762043084),(1271,136903761952921),(1272,1121502421899804825),(1274,1139541562374045869),(1276,139104127451336),(1279,1139531664957087853),(1280,139102986395821),(1281,1139547609687875765),(1283,1966168),(1284,8929070911221921120426),(1286,6899906536868456636566),(1287,1121529912375042229),(1288,136351656190012),(1290,9298240007917234692266),(1291,139102986281117),(1292,139104597450940),(1293,136901614297260),(1296,1777744),(1304,131953609809974),(1305,9335174031210750632136),(1306,9335174031209609765079),(1308,8966135548799832473746),(1310,1121529911972421813),(1313,73450729886136926427553966),(1315,869297544769044625),(1319,1085490119702847633),(1320,1139543211641249949),(1321,563016481593065532),(1326,9334921798840191492241),(1327,1094495118525128843),(1329,1121529913046376658),(1330,1121529913046393045),(1331,8120885328),(1333,1121523315305160857),(1338,1139547609419415733),(1339,1139547609687883957),(1340,9335174031760506552529),(1342,626472924403076050965243756749),(1343,106115490054193),(1347,128100688592944),(1350,102816284008602),(1355,37783396483989687744757812),(1359,1121530463808970936),(1361,1747432393037717551),(1364,102816485294234),(1366,133605831155925),(1367,8781442908838773792903),(1368,103366643802266),(1369,133606166700245),(1375,106115557032093),(1379,1094501717608415436),(1381,139104396050608),(1382,103366643761299),(1383,968374537145409671),(1385,130299711848496),(1387,114912589840528),(1388,8191340776356541169818),(1389,9298023808193931911324),(1391,8486502191235264069766),(1392,1094498968963571890),(1393,73450582456316567458594962),(1394,1040432681274695830),(1395,35738087718941),(1396,1135039063399309484),(1397,65289336892081614470955143),(1398,824256600088977543),(1401,517946396499173414),(1404,85771571306524),(1405,1085464278964977830),(1406,1071983720074961031),(1409,1085498363892015185),(1411,56630687957006),(1412,753681),(1413,1179729),(1416,9664061455),(1418,102816283992218),(1421,463901001343385614),(1423,1035945574924869696),(1426,1071958427885191337),(1428,995415378779332754),(1430,9335169526511208620205),(1432,139103388950701),(1435,73450730043779953600913542),(1437,720913),(1438,1017933375103950986),(1440,869297544769216672),(1441,869297544567840928),(1443,103366643802259),(1444,1071959528067948713),(1448,8523413698176957669511),(1449,71937986160098704962502801),(1450,96217066512527),(1451,1071953480082710663),(1452,1004399485672153223),(1453,130304208887976),(1456,132503232192687),(1457,1139540462124204220),(1460,132506319184045),(1463,1139516821147680944),(1464,1121528814205984944),(1465,132506990543024),(1467,9335174003719671251113),(1468,6107562013),(1470,1139547611097579665),(1471,1139543209426755765),(1473,1139544860908757149),(1475,133606166700233),(1477,119860794843274),(1478,74962293209700666021634215),(1482,75264635363083714307678358),(1485,1139516821281800360),(1486,824254950284607626),(1489,981870491076845706),(1490,1085464278965002406),(1493,1094492919233421465),(1494,968375087236792473),(1495,8892402627797902033067),(1496,4612104892779514535976),(1497,106113677795356),(1499,1139541010403442861),(1501,869297544769167533),(1502,986391685037940893),(1504,1121502422705234089),(1505,8043694750228364476572),(1506,544999334170386488),(1507,103366643810479),(1508,869298094726307985),(1509,1099011914909573335),(1513,102815948316811),(1514,463924643527843887),(1516,1094478076094898346),(1518,1094477526137757831),(1529,118209782145048),(1533,1040432681274720431),(1536,12953559227),(1537,8389533725),(1540,517946396499173398),(1541,139100906021032),(1543,824254950418882710),(1545,1139547611231748280),(1549,1139516821147631786),(1550,1139544861982597307),(1551,8120926233),(1552,544755279439118145865691332752),(1560,134702188298408),(1564,222659493994568),(1565,224308761436232),(1567,6863017558368784269427),(1568,614090803816416128956676489358),(1574,1035927981732978822),(1576,106115020071065),(1577,1121529912375124149),(1583,1121523864255791257),(1584,1139547611231649980),(1585,1139543209292456105),(1586,1085498367919128668),(1587,1085497268072161446),(1588,122105972411113419953242152),(1590,62126232567849),(1591,139104395854000),(1592,8966189603542111928454),(1594,1071986467243679917),(1595,130855441146029),(1601,91816201084998),(1602,12415672368),(1603,136904768421980),(1605,103916131229862),(1606,8892402629994106716329),(1608,66524816048183),(1612,8707655931444491026493),(1618,1121528813870096557),(1630,1121529912039489715),(1631,842272648134516890),(1634,9187564047073665196177),(1635,1071969424813547693),(1637,16912711824),(1638,9187577548526832779416),(1639,1135043456009371735),(1652,132506319282349),(1653,8781474434036165386382),(1657,1139547609419391129),(1662,9335174031209408135340),(1663,522480784801194034),(1666,463901001410535438),(1675,824242854582960266),(1679,136905573605465),(1680,139104395591761),(1681,1139543211641364653),(1683,9150404794861318774800),(1684,1071986468384489611),(1685,131945757868079),(1691,126449743486998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c38a82bb0e3d 0x273c413832e8577 0x3c15d438f8cbe 0x249c2cb8177068a) (w 0x5ec1638a390cbe 0xe74287818d018e 0x22844cb8aad073e 0x4420bdc43b14ca)) (q (w 0x7c012802b1196 0x24ba00fc0e9091e 0x74c32f8681189a 0x2ae05581568057) (w 0x74e04081b5126d 0xb1e1af8bb70cb9 0x1c3c38f89c70e21 0xf4628781dc8767))) (q (q (w 0x5dc1fbc1cb0045 0x23a406a43f98cbe 0x56c0be43ff8cf6 0x100e29e83728803) (w 0x22cc00480ff0c3d 0x30840be40ff923a 0xb424285ef1262 0x10c409808902da)) (q (w 0x27a401e83af0c7e 0x1406982090742 0x3fc007818d02d2 0x15840bd89cf03b6) (w 0x41c493859702ee 0xf628783d10cbe 0x3fe222828f0bdd 0xebc23b804308b5)))) (q (q (q (w 0x2401e83a11236 0x5ec4e781db01fe 0x41c493859702ee 0xf44007850f0cbe) (w 0xdcc456817c807b 0x11dc24182090086 0x5a40588a390c3e 0xe84493859702ee)) (q (w 0x34c32f83d1020e 0x764007817b000e 0x10020edc50f007a 0x76c00b840186e6) (w 0x209c0b481d900ae 0xf4007800701a6 0x41c493859702f6 0x15e1e8850f0cbe))) (q (q (w 0x5a400b88bd0801 0x3c00380d3104e 0x41c493859702f6 0x161c02c83d10a1e) (w 0x16601e865f00ae 0x5f20edc50f0575 0x32f40b683330156 0x120c02181db0412)) (q (w 0x34c413816908ee 0x5ec1d0800f000e 0x41c493859702ee 0x197c02b83d10a1e) (w 0x1e9202bc03d00b2 0x27a431f848f0362 0x16407880571236 0xc00383a10ac6))))) (q (q (q (q (w 0x6340bd800f007a 0x41c493859702ee 0xf628783d10cbe 0x1409c810902f9) (w 0x874043807102da 0x2c940d5863303ae 0x82431f80fb0806 0x187c2b188070796)) (q (w 0x9240bd80b10742 0x165c0bb803d068a 0x143c1e88107124e 0x20c22d40578cbe) (w 0x8bc202800905f2 0x60c10e814f123a 0x5dc01e824900ae 0x143c08389270b2e))) (q (q (w 0x23da01ec65f07a2 0x1c04340578352 0x2e44744059800a 0x3ac607408381a6) (w 0x11dc22a40ab801e 0x318444e890a81f7 0x4e611d850a8213 0x18a20a7c485101d)) (q (w 0x1c6438e862b0ee6 0x1006164871c845f 0x1c72201c6e50e4d 0xe4220fc717178a) (w 0x1c52212c65d12a6 0x19442c081bf0852 0x5dc1228391066a 0x5f432f800f1662)))) (q (q (q (w 0x109e287803d0162 0x12542b38165021d 0x105c584851d0da2 0x109c39b873b0eba) (w 0x2c40a7817b07fe 0x109438c414f8a1e 0x53c1b581590f06 0x5da0a7c03d02d2)) (q (w 0x8bc00783051662 0x2c42f8814f05a6 0x107a0a7c18d007a 0x17c41ffc7190802) (w 0x53e0c6814f0162 0x10e2083c10704d1 0x22ba212c7610ee2 0x1c44371842785d2))) (q (q (w 0x1c7400b84250e32 0x249c2cd81770156 0x109632f850f020e 0x12f42f283a90451) (w 0x240558acf01de 0x1a40f783e302ee 0x166432e86570afe 0x2474212839b107a)) (q (w 0x6340bd8169029e 0x197c287803d020e 0x133c07d810880d3 0xf40b480690386) (w 0x42423b888880d3 0xf40b486050386 0x197c1a2838c81f7 0x5a432d83610a1e)))))) (q (q (q (q (q (w 0x3a084c03d00d2 0x197c2878069068a 0x1ba44578746829f 0x22b20e1c7450e92) (w 0x5c42cf83a10086 0x1b8c41587188087 0xd8432e80430e3a 0x1c6417088ae8087)) (q (w 0x1c5c386871d0dc6 0x6a40d982a48453 0xf5c4fc41b3848a 0x6dc56582a5806a) (w 0x58c0d983910372 0x1f8400480431032 0x20c0be83610cba 0xf40bd8169029e))) (q (q (w 0x121407d806901fe 0x10e08485e50906 0x1794021878510ed 0x10e03484850212) (w 0xc8c1888b25001d 0x42632f865d129e 0x27e20d9c1d9071d 0x5ec0d9879b075e)) (q (w 0x1a42f781b38a1e 0xea62f4803d0ca2 0x41c07d818d0451 0x2244287865f01d2) (w 0xea4247803d00d2 0xebe03480ff0012 0xc340800f01e1 0x19441d4848f075e)))) (q (q (q (w 0xf40b481ab0212 0x17a42f780fb01fe 0x42603480431122 0x197c19186510b01) (w 0x70e69581c28647 0x8741f9870b020e 0x143c01e865f16de 0x9c084818d01f6)) (q (w 0x22440a780f10042 0x9e03480ff0086 0xe841eb809702f9 0x197c083859904ca) (w 0x19740bd80830a1e 0xa92041c169007a 0x1974041825904ae 0x122401e817b02d2))) (q (q (w 0x22440a780f10036 0x9c0da806901fe 0x17bc01e83230086 0xd1403480430bd2) (w 0x6e034850f0cbe 0x1a4287865f0689 0x19740d98068804f 0xf41918169007a)) (q (w 0x123c03485e90bde 0xf200dc0430036 0x17bc03485e90646 0xaa021c01b08ee) (w 0x1d9a015c1330a72 0xfcc0e140838872 0x426385800f012f 0xb4044816302f9))))) (q (q (q (q (w 0x42440c83910356 0x197c403838f11ba 0x224423e847f0a1e 0x17bc021818d00d2) (w 0x3c25e83d308ee 0x6c07d817b004e 0xb403a820c8213 0x1c2c1c781bf11ba)) (q (w 0xf4c08481a90442 0x10c013800f097a 0x11dc23f847d0bde 0x1a4287817b0036) (w 0x28040bb401b81f6 0x5a401e80690036 0x34c0b6815c8037 0x123c0a18aea804f))) (q (q (w 0x3a42e38495003e 0xee41f3839f004e 0x7dc63b830f17a6 0x24f42fe802b0482) (w 0x5dc287865f0712 0x6c0b4828f0bce 0x3c0ed401f8516 0x6c2f182ed003e)) (q (w 0x6c292832f02d2 0x99c2598026803f 0x18c1f3839b073e 0x7dc2928c770056) (w 0x24f42fe84c50482 0xa3c0bb850f0cbe 0x5a400d85e30516 0x9a015c01f065e)))) (q (q (q (w 0x15a41fd8bc3149e 0x12ac257859d07ea 0xc3431d863913d2 0x2e2a013c50f0cbe) (w 0x8042e7858300aa 0x160a01ec2530b2e 0x10e0ff80550542 0x12423f847d0059)) (q (w 0xe6c37682670112 0x18c1f38bc30012 0xb6007832f0a1e 0x3c401080a30019) (w 0xf542e283c7091e 0x160c4f4863704ce 0x10c0168cc718ee 0x14940cc8027007a))) (q (q (w 0x179c0bb850f0cbe 0x7c197828b051e 0x178c015870b001e 0x5dc0e781690036) (w 0x14941fc838c801b 0x341a9835d15b6 0x5a42f1828b05da 0x5f2006c01b02ee)) (q (w 0xedc30f848f0966 0x11141cd839f0bda 0x18c00483e71746 0xcac1ae88090a72) (w 0x143c32f81cf0a4a 0x3458a8169058e 0x187a006c01b02ee 0x12b44a4401f88c2))))))) (q (q (q (q (q (q (w 0x14941fc402788ee 0x6c0bb823f0057 0x1bb4585402d802e 0x3c287817d0db6) (w 0x5a40208177005a 0x7f4485402d82ee 0x19740ee403d98c2 0xac1c481f903ea)) (q (w 0x5a4287865f001e 0x1b6a015c01b02ee 0xb6c45f4041881e 0x1c7c38787110dc6) (w 0xb4015800d0e1a 0x17c4375822e8087 0x166c32e865703ea 0x1260b4803d0cbe))) (q (q (w 0x1b8c38e84a91069 0x149402440558e22 0x1260b4803d07e6 0x5da02ac3f300a9) (w 0xac021801b0092 0x1e9c478402b805a 0x166c32e81f50a4a 0x226c2f182cd111a)) (q (w 0x10e0b4803d10ce 0x884024c58901e5 0x18e4e386c50a36 0x1c42034ca4f0d95) (w 0x1c7c29a870f00c6 0x10e287804300eb 0x187c013839d1199 0x111414685ed0b4a)))) (q (q (q (w 0xac021852501d6 0x6c0bb800d005a 0x2261208880804f 0x1c4438c823b0d95) (w 0x3c1c483b30147 0x34016802b0086 0x197c287801b02ee 0x2245ce821881a7)) (q (w 0x72c14680d30482 0xb4021865f001e 0x3400d802b02ee 0x2404480d281e3) (w 0x3c0788acf004e 0x34016802b0086 0x2a2013c01b02ee 0x21c06481050202))) (q (q (w 0x210c3d387510012 0x19741668acf03ea 0x166c2f185e1026a 0x9c44d89f5142e) (w 0xac021800f01d6 0x197c0bb800d005a 0x3600d81690a1e 0x33ac446893305a1)) (q (w 0x9e006865f0306 0xae123865f155d 0x12f2016c1bd076d 0xc44016848f109e) (w 0x32c63183fe805b 0x91c015802d007e 0x152016c6570be2 0xdc4305802d01ca))))) (q (q (q (q (w 0x15d432e890b0cae 0x5a432f821903aa 0x1114013852502e2 0x220400d802b0012) (w 0x1c62016c00d048e 0x1c4438b871d029a 0x304c56581790e1a 0x149401681af0356)) (q (w 0x91c44080270036 0x15d408f402d801a 0xfe32f8b730ba2 0xfa021c4ab013d) (w 0x77428782470082 0x91c4408027005a 0x6c292800d0a1e 0x1c442008386804f))) (q (q (w 0x10c44389f8805b 0xb4020c6051216 0x1e7c38c823b0db6 0x5a428787110d96) (w 0x5a40204043801a 0x9c0214041801a 0xb2c0da806a8087 0x60c0b88a1b0a0e)) (q (w 0x1b6421386c680ab 0x4e4379406b8dba 0x6c292806b0e3a 0x1ac3ba851c80d7) (w 0x2ac02a87110f06 0x9c00d800d0086 0x10142ba8c8c8087 0x92432f8183114e)))) (q (q (q (w 0x123c3c7853480ab 0x143c28e851b092a 0x21c5ac802502d2 0x2bec02e821d0afa) (w 0x2b2c36d405d8cbe 0x143c02e81af00d7 0x6c00680430492 0x15401f840f004e)) (q (w 0x149400680430492 0x143c03540278036 0x15628786da8087 0xfcc02ec3830e21) (w 0x158c02a8151066a 0x6c292800d0086 0x20da021c027001e 0x275c16583730bc6))) (q (q (w 0x1ae0b881af0372 0x21e43de81890cc9 0x172c1bd83730aea 0x5a432f806b1596) (w 0x1ae00681710036 0x172c2ba8bd903e5 0x27e023865f1596 0x27c2b181510db5)) (q (w 0x34287804300d6 0x3c385801b0a4a 0x20dc1d94043804e 0x149452185710bc6) (w 0x1c42035c1b10442 0x164c32e83350702 0x10c110806b0db6 0x6c00681690a1e)))))) (q (q (q (q (q (w 0x152021c027001e 0x1722021c0430082 0x15632f85cf036a 0x3c28785610575) (w 0x10c2078703004e 0x27a431f406b801a 0x1ac2e881b10576 0x103c38180550b2a)) (q (w 0x34287865f0086 0x25a021c027001e 0x6c29283d10082 0x10c013800f0e16) (w 0x1b8c213871c80ab 0x149402087170e32 0x11c021800f0036 0xf44013870b00aa))) (q (q (w 0xdac24040278086 0xaec12c8703116a 0x34104850f02fa 0x123a021c0270cbe) (w 0x271404380251442 0x2b2c3d385e11312 0x197c0b48593106e 0x3c01f840f05fe)) (q (w 0x10c00d8525002e 0x1b6c013800d04b2 0x10c007803f081e 0x6c28782590a4a) (w 0x960138017001a 0xe4409b81710819 0x340078245060a 0x185c18f403f804e)))) (q (q (q (w 0x5e428d87db0a62 0x123c1d083a3037a 0x101c2f0860b0efa 0x15f44e2806f0cae) (w 0x143c0df81d70aea 0x4dc0b8851f02d2 0xcd417f8783006a 0x2dbc29280250722)) (q (w 0x3c1228305007e 0x10e013801b001a 0x17b41eb84850789 0x19441d080d50efa) (w 0xa443d3887d0b32 0x6b40c28059010e 0x10c10c821b035e 0xd41c8803f16de))) (q (q (w 0xbfc1828245026e 0x5c006865f001e 0x941148025004e 0x5c00d85250082) (w 0x941e8400d804e 0x18343b6400d801a 0x211c38f401b8c12 0x1b7a012c00d02d2)) (q (w 0x31440b287011612 0x1bd430e895a804f 0x6c3998393004e 0x1824157860d0566) (w 0x3428780250be2 0x9632182ba8037 0x9462984951005 0x96006850f0036))))) (q (q (q (q (w 0xa141a88b470025 0x1c8c08e870e804f 0x340078c51004e 0x6e012801b0a1e) (w 0x88400d86430765 0xaac1588514804b 0x22a432d85ed004f 0x1aaa01ac00d02d2)) (q (w 0x143c01280350e02 0xeca012c00f049e 0x6c00680250c1a 0x154c00640258442) (w 0x9c009403f801e 0xa1401f85ed088a 0x96006850f004a 0x4c15582b10221))) (q (q (w 0x17b423b8485088a 0x9e006850f050a 0xfe23b84850221 0x14dc020c65b0765) (w 0x10e00d800d02d2 0x10c01f82b10081 0x9c00d800d02d2 0x10c15580408087)) (q (w 0x6c0068169004e 0x146c20b8216804f 0x264013860d0e02 0x34287824f004a) (w 0x96110800f0036 0x9e085847f0229 0x17b423b84850225 0x3401382b5054e)))) (q (q (q (w 0x1b4c57386d0804f 0x10628d841915f2 0x10e28787010036 0x111428a82b10025) (w 0xd402182850bda 0x5ac110800d0a1e 0x112023c01b004a 0x2714002810f0962)) (q (w 0x5cc287842b0026 0x10415982b50552 0x9c023860d0e02 0x5ac110800d0a1e) (w 0x4a020c01b004a 0xd42f68043088a 0x10415782ab0546 0x143c110802502d6))) (q (q (w 0x2ca009c01b001a 0x12540878b570a4a 0xad428a85ef0a32 0x340b9865f0552) (w 0x143c3808013001e 0x2ca012c01b02d6 0x5cc32f804186ee 0x6410e4043801a)) (q (w 0x10400cc65f003a 0x5cc32f8027004a 0x5ac009800f001a 0x64021401d8036) (w 0x17b423b8485021a 0x7415782a3055a 0x5ac009800f001a 0x183401a40198036)))))))) (q (q (q (q (q (q (q (w 0x6c006816b0032 0x760eb80088033 0xfc04a80370436 0xac423b8485088a) (w 0x22a432d85ed0556 0x3c00681690cbe 0x772012c0190026 0xddc01185751002)) (q (w 0x3c00681730cbe 0x9628780250026 0x9e00684451375 0xfc01b88810011) (w 0x17ac2f482a70546 0x4c007800d004a 0x1f3a012c0270032 0x9600680250606))) (q (q (w 0x25401b819d0439 0xca444089c50222 0x18343808519092a 0x9430482af056a) (w 0x197c00780130032 0x4e00681730a1e 0x1fdc37d834b0e7d 0x4e009817c8033)) (q (w 0x1c3a012c60d1705 0x9e38f853500c6 0x6c287828500e9 0x5a40068013004a) (w 0xfe4c28a3c806b 0xfc15d81d5001d 0xd64196832b022e 0x1c543888535004e)))) (q (q (q (w 0x4c0b48025006a 0x4e287800d0036 0x11dc5078bab03b5 0xb3415782ab0cb6) (w 0x340098281090a 0x183415d401b82d2 0x2eac00d85ed122e 0x143c00680130502)) (q (w 0x15fc5ad8586801b 0x7ac3c680088027 0x20243af401b85de 0x23e400940278b36) (w 0x23f401c40358a4a 0x151c641403f8c12 0x10e1f684088083 0x1732022c54d08e1))) (q (q (w 0x77c34340478b52 0x13e18e831b009e 0x15637182e90e39 0x138a031c2d3175a) (w 0x2d842ff406b8492 0x1d6302888880df 0x26da04bc49f1155 0x1bf204cc0050a72)) (q (w 0xb8417486f9002e 0x2a617e8194813f 0x2ce002800d166d 0x1b82064cc0f1419) (w 0x1754435409f813e 0x1f6403a89688197 0x11044bb40d398c2 0xf406940f18a1e))))) (q (q (q (q (w 0x164c4bc826881a7 0xd444a240fb8b52 0x2acc5c383a08203 0x42624087ae820b) (w 0x3262085c81d083d 0x4361c383830442 0x218a089c221138d 0x1ae4471411582e6)) (q (w 0x2bf40c98c40822f 0xb9c312868a823b 0x16dc366413385c6 0xd0437d41358a2e) (w 0xa7437e866d08ba 0x1442db864911c2 0x1460d282d30b6a 0x19242df829d062d))) (q (q (w 0x2a5c14c8c688273 0x30e402881390b1a 0x189c0d2854f1876 0x27c27885f30efe) (w 0x5c16b86f880a3 0x4e437e858d013f 0x144c61d81331302 0x13c42f98051094a)) (q (w 0xd0404f86fc80a3 0x27e32186fb0032 0x10da09cc8950e0d 0x1ac43548bc50a42) (w 0x126c2528c390d1a 0x13c427a80510272 0x1c1c2f9864310aa 0x2a5c14d8c6880a3)))) (q (q (q (w 0x17cc3148bc50aa2 0xc641a641398b1a 0x4e4099829d013e 0x162c350869d0d26) (w 0x17cc52986cd0b1a 0x14438384a1094a 0x27c09a8626813f 0x14638385f300a2)) (q (w 0x149a04fc5f70b01 0x9343ea838b0202 0x4ce0ea85b1043e 0xe52017c02f0125) (w 0x28545e340938af2 0x27e0ea85b1013e 0xa5209ac6730d81 0x66c06382a90052))) (q (q (w 0x31e04d88f10c76 0x147427384150d41 0x4960f481250a32 0x4e611382e5070d) (w 0x214504805f1685 0x317a02fc01703aa 0xbdc32e41438606 0x53e17e82cc829b)) (q (w 0x20d20a8ccbf1519 0x11a40f8415d89ca 0x5b61ab8bc682d3 0x294a0bcc5af18e1) (w 0x11642f6417b8686 0x1764563417d88ca 0x13a434641838a4a 0x2b8438d418989ce)))))) (q (q (q (q (q (w 0x5dc0ea8100831b 0x5b60b68245047e 0x2ac202fc35700bd 0x23fa0cac3570cce) (w 0x6540048099099a 0x51c566805f0a4e 0x5c42b8ab103aa 0x5dc5a1816d06ae)) (q (w 0x9140bb8553048a 0xe440ea83dc80bf 0x5b41ab801700be 0x17c0e480b480bf) (w 0x2d202fc01702da 0xe4204cc017039e 0x7b430280b5862a 0x5b61ab80170f5a))) (q (q (w 0xe4c1ca82131031 0x6560ba8357002e 0x253c63083df0169 0x2d60b88357002e) (w 0x17c40ccc2890e39 0xb4c18481f90cb2 0xd5c3898393072a 0xb4c0cc87128337)) (q (w 0x17c43aa41998612 0x178c2c241998332 0x7e44a786590976 0x6643ee8b6f03da) (w 0x2641ab819b02c2 0x2d40a381668333 0x17c5b7810304a2 0x6640b6887b032a)))) (q (q (q (w 0x18143aa40b58132 0x2640cc80b50626 0x26600b817502e2 0x6d40d884e5190d) (w 0x2d604c817716ee 0xa8c666416d8c26 0x34205ac16d016a 0xada05bc467016e)) (q (w 0x1b9c5bb40d18602 0x51c05b80d102ee 0x2d4196832b026a 0x2d604c835702da) (w 0x1b8c38c849d0a19 0x95c38986310d96 0x2d4501817716ee 0x9fc38b40b58132))) (q (q (w 0x2de371870d0e3a 0x31630682850189 0x2d402f80b70e15 0x11d205bc0170e26) (w 0x1a6c2ba85410746 0x6e42d781cd07ba 0xd5c12b83910356 0x121c50340d1802e)) (q (w 0x2dfc1c84135816a 0x3440bb813504ba 0xd5c38984870116 0x2dc00b80b50132) (w 0x59c34a882881a3 0x2d424380d10e26 0x231442b40d18e36 0x31406841478be2))))) (q (q (q (q (w 0x3141d88176818b 0x5c04580b70132 0x51c31540b7826a 0x2d424382d30e3a) (w 0x2d61ab80b70726 0x2de05a805f08a5 0x1c4c38c82870871 0xe4c0b28263036a)) (q (w 0x1f0c5b7805f06ae 0x2dc2d48099016a 0x54c583876280bf 0x2d62f7871a8133) (w 0x5c408188b90fdd 0x2de318801702ea 0x3162e7898d16c5 0x34619e82710639))) (q (q (w 0x1c6a081c42f08e5 0x27a453a41358f66 0x2ce059871a828f 0x1f120a9c24b13e1) (w 0x183c44c416d8cbe 0xb5402741959322 0x2e92027c1a304ea 0xbe403541998486)) (q (w 0x1ee03d83e88337 0xfa0cec7e90e35 0xc045a0403f8a4a 0x9d44b2831c8347) (w 0xc040d1870f0e1a 0x1e7c56941a5802e 0x1c641b286130cb2 0x2bcc636816e8357)))) (q (q (q (w 0xd0c18d82070382 0x46433481ab0e3e 0x1fc38c86f7034a 0x1c3c13a896d00fa) (w 0x5c38682970346 0x300c0d5871e82df 0x68e0b186f70e32 0x15ac02f8599028d)) (q (w 0x68c0b741a58602 0x2c4438d822104ba 0x12a441f895a82df 0x6ae2ab871c8347) (w 0x1c6a0d9c4410e35 0x182438d41b9850a 0x706306871a837b 0x1c6a0e1c5e90e35))) (q (q (w 0x149438d41c98bda 0x7a63cd871a83b7 0x1c6a0f5c5e30e35 0x175414941ed8bce) (w 0x7fe2ea844c83e7 0x1c6a100c6050e35 0x111c38d42078c16 0x84e2f2871a8413)) (q (w 0x1c6a10bc28b0e35 0xa3438d421d8c0e 0x8a63e8871a843f 0x1c6a117c5d50a4d) (w 0x249438d423b9216 0x96651a871a84a3 0x1c6a131c78f0e35 0x2b8c38d4265941e))))))) (q (q (q (q (q (q (w 0xe601c871a84cf 0x1c6a13fc5d508f5 0x2f2c38d41a7834e 0xa162ea84128503) (w 0x1c6a143cbdd0e35 0x17544e6428b8ebe 0xa3e519871a851b 0x1c6a149c3c30e35)) (q (w 0x26f438d429590c2 0xa6e447871a8533 0x1c6a150c7d90e35 0x89438d42a5926a) (w 0xaa62ea8a08844b 0x1c6a058c0b10e35 0x226438d42ab89e6 0xac62ea844e855b))) (q (q (w 0x192093c5d5024d 0x30c38d40658baa 0x2e005871a8187 0x26d2159c8750e35) (w 0x195438d42b78baa 0x7360e6871a858f 0x1c6a029c0530e35 0x17544db406180c2)) (q (w 0x9ce139871a8597 0x1c6a052c0a50e35 0xf438d42d194c6 0x9e013871a807b) (w 0x1c6a16bccfd0e35 0xd438d42e392be 0x96012871a806b 0x1c6a03ac0750e35)))) (q (q (q (w 0x3fc38d400d801a 0x406080871a81ff 0x1c6a082c1050e35 0x175406340d381a6) (w 0xb9652f871a818f 0x19da173c5d50fad 0x45c38d42e98baa 0x3c6078871a822f)) (q (w 0x1c6a0bcc1790e35 0x60c38d417d82fa 0xbb6218871a8307 0x1c6a0cac1950e35) (w 0x17540b7403f807e 0xbde69386d282df 0x16fa13ec24d04f9 0x5ea17cc7190f06))) (q (q (w 0x9ac0e4417b89f2 0xc0e0ed809e8603 0xa4e14d82930b91 0xa2428e841905ed) (w 0x106404c429b8936 0xa6e428829b0dba 0x276204cc1db0131 0x264144882102d6)) (q (w 0xa6c207876f079e 0x19642f882930e26 0x90c0fa830f0e16 0x16a44c6825504a6) (w 0x9440b881750572 0x2663e585010b42 0x5c40ba80fd1061 0x26604c87cb116a))))) (q (q (q (q (w 0x7d40b5c5a90dd5 0x6742d080990cba 0x168404c865d03de 0xa4e53c80468133) (w 0x13fc0fa896b0abe 0x26401e82010516 0x8bc41840998b42 0x1b4c169810c8537)) (q (w 0x95407e81f70c7e 0x146c2078419008e 0x1f2c2af817102ea 0x26409385a109ca) (w 0xa6a023c4ff10fe 0x11c32e8ca503de 0x192023c0990b42 0xa141af822f165a))) (q (q (w 0x10f207ec099008e 0xa140fa80fd0b56 0xa32023c099008e 0x3ea04cc17506be) (w 0xa2c13080fd845e 0x2944023836f0b42 0x168407e828a821b 0xc5c540fd86de)) (q (w 0x90c6338c77032e 0x3f42d58b7112fa 0x11c0b882b9021a 0x1b4a001ca510b42) (w 0x1b7207ec82f1612 0x88412a80fd1612 0x19742728003079a 0xe05b85a106de)))) (q (q (q (w 0x19744958b6309f9 0x94c31885a102e2 0x2de001804706d2 0x8bc02384c704d1) (w 0x424495865c81fb 0x4262d08555194a 0x43620183830e69 0xcd408687a31091)) (q (w 0x168405b8099050a 0x11c00180fd0212 0x16a463240998572 0x3f62d0803d09ca) (w 0x16ac06281ef0339 0x42604c85a102d6 0x5f4013841d0521 0x31bc2e183fd0a12))) (q (q (w 0x42401e82010526 0x11c2d081750572 0x9e18c80990006 0x1964232814b0a11) (w 0x9c0fa81098cba 0x9e00180470b42 0x4366918c910e79 0x286415681f50dd5)) (q (w 0x52c284820708b2 0x2640018047021a 0x422086c5a9004e 0x1684086873506be) (w 0x9c05b8003008e 0xa2c0fa80fc804f 0x9e04c85a1004e 0xc01383350211)))))) (q (q (q (q (q (w 0xaf2001c5a1008e 0x2e6a00ac2bf002a 0x9e39287c90d5e 0x19ec06a80bb0169) (w 0xa52023c469056a 0x99c0c680c3017e 0x2de2f883008133 0x7ca05dc98902ed)) (q (w 0xcb40ab82a70172 0x35654f81148187 0x5da07ec65f0fc5 0x26c4838109855e) (w 0x32a086c2490486 0x1d2a065c45f1276 0x1cd208ac01910be 0x1e4200cc1150032))) (q (q (w 0x45638c87110802 0x115c224839d11e5 0x7fc00540c18182 0x55e18287ba8297) (w 0x1ee105807b0419 0x89c10a86bf0d41 0x30044a8839282d7 0x2f220b3c1670bfa)) (q (w 0x2ef436d417d9802 0x5dc3f381a50f06 0x2f042fe816712a2 0x59e2d8817d1802) (w 0x1e0c0d289db0e3d 0xe443f381770496 0x2eec37b8c011782 0x1c3c0b38309026e)))) (q (q (q (w 0x207413585da82cf 0x27c080832b0a3e 0x1c3c1a882030f26 0x1c640bb86cb0842) (w 0x934122824b047e 0x27e0b3870f0442 0x197c0a881d51211 0x24dc5d780808203)) (q (w 0x2f1a040c5ab0ab2 0xcd41e641518d22 0xb741c38c910442 0x194c0e9817682fb) (w 0x16cc18181d50532 0x165c63a418d83b6 0x65c4538176832f 0x6600c805c83a7))) (q (q (w 0x64c1ca8165010d 0x86410d81fd07ca 0x72c011819d044a 0x5c418a800f047e) (w 0x18cc2e74023802e 0x64e006851080bb 0x2f20cec2e10e39 0x5c41fb41ef89ca)) (q (w 0x7362ae81cc83ef 0x18020fec65f1691 0xb3c04541ff83b6 0x10d42a1420b81ae) (w 0x157432f82fb0316 0x8a446c863e8317 0x5c432f81fd03aa 0x1fc03e866283fb))))) (q (q (q (q (w 0x49409c866c80ff 0x3ee07d8972824b 0xab209cc1d91061 0x1da20cac1950382) (w 0x248c2e082d91762 0xe14169863f0a8e 0x7063c1851b070e 0xf640e08b1f0759)) (q (w 0x1cc1208c770486 0x64c32f81f70442 0x343898499001e 0x7f40bb41c1892a) (w 0x192416a87be83b3 0xcec45f85f10e32 0x1c3c0cf88890616 0xb5c38881770e3e))) (q (q (w 0x7040ec870d05da 0xbb43898499092e 0x7060068495001e 0x2e42c081f10031) (w 0x240e5853d05a6 0x384618863f03d2 0x8741d080b50ab6 0xf8426584d509b2)) (q (w 0x76c01a803910e2 0xe2200cc65f054a 0x8740e440358cbe 0x2634117821f0742) (w 0x6440c780091002 0x90c01a83e109aa 0x1ea40cb8b690332 0xd632f859702e2)))) (q (q (q (w 0x30c40e58b310715 0x2410481c3016a 0x76c08e8871010e 0x299c38e40398cbe) (w 0x173a070c7130173 0x33cc0bb82430b42 0x146a0b8c30b0cbe 0x8c4388418f8d2e)) (q (w 0x9c4386866d002e 0x77c0e2419784ea 0x23c01881970636 0x4f409f80010122) (w 0x3c10181190236 0x1a2438784e501a6 0xc740f083208063 0x1c42047c1970cda))) (q (q (w 0x8d40bb8719024e 0x23e047819f0472 0x504388884906c5 0x344047809115ce) (w 0x13940698cf30062 0xcfc18e40318e1e 0x1e4000811904f2 0x1344344803100ee)) (q (w 0x1bdc27b870f0d96 0x146c24a84e501a6 0x80c28787130a3a 0xc66658205001e) (w 0x12dc4f787cb14f9 0xc4207878302e2 0x814007865f1996 0x1de3ab86e28063))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c018850f0e26 0x1e7c5be871e80f3 0x5940a9408f8cbe 0x3460d780288123) (w 0x2e5207dc0fb020d 0x1982083c00f05fa 0x48c42240a5814a 0x123208cc007000a)) (q (w 0xff4050411b81ca 0x18ac05b82be8143 0x3600682c6816f 0x2ca2091c5b109dd) (w 0x16c40fb41278296 0x4fe0e38b52827b 0x74a08ec5b30239 0x38c00e41418b5a))) (q (q (w 0xbf43fa80a915ca 0x3fc04c401d801e 0xa1c03082cc8133 0x26742684061842e) (w 0x4606e846f0022 0x256c15f85d708e5 0x34a2054c2e101b6 0x197429a40db83ae)) (q (w 0x9843cf40ff89ca 0x3214388414b881e 0x1e7a0a9c221002e 0x1c320b8c4191106) (w 0x30c42b841979272 0x65c0a9809b0c76 0x3c38886e3017a 0x1b2c127825d04b6)))) (q (q (q (w 0x146c24a84190f3e 0x146a0a9c2210a32 0x3fa0a9c15302e2 0xac20b8c1f503f2) (w 0xdb40bb81b10352 0x1b2461f419986c2 0x15c0d480ed01de 0x15e287819302ee)) (q (w 0x29dc5d68055070d 0x1c4411080571152 0x1bdc0b88199002e 0x13940c9871509da) (w 0x15e28781530a6a 0x15c076c1b10211 0x13940c981990cb6 0x1c5427686f70a6a))) (q (q (w 0x15e287815302e2 0x8840ac88fb05f1 0x10043d886e28213 0x4243888387032e) (w 0x1bdc1108177036a 0x3b42c4871509da 0x3fc0b884e50cb6 0x143c02b81530a6a)) (q (w 0x1b8c46a87108213 0x29dc38e881b105e 0x196c2f880ed0212 0x1bdc29a84e50442) (w 0x54c0b8871509da 0x15e28780570e1a 0x15c19a83850f71 0x54c27584ed0dee))))) (q (q (q (q (w 0x15e28787150442 0xb245f980c9001d 0xf6c3178325017a 0x1c3c5bc83870f3e) (w 0x1bdc27683850672 0x2f6287837d0e2a 0x12c41e28127091d 0x3341ba897d0a06)) (q (w 0x143c02a806301d6 0x18e169815f02e6 0xdb453b8505028d 0x32403184008193) (w 0x2f41c3837d05a6 0x18fc068845480c7 0x18bc17d879f1442 0x6ac0f78834817b))) (q (q (w 0x2ac05e871d00aa 0x1c643cf8a8680ab 0x1c741ed82d30f62 0x65c41783870dc6) (w 0x18c0bb80550e1a 0x12542a381d080c7 0x10e42e0879905a6 0x166c07f40bd870e)) (q (w 0x1e7c1c283350a36 0x143c32f8063087a 0x1ee4426406380ae 0x139427686f70b7e) (w 0x190c38c879f0a36 0x34609b800e8193 0x147427681ab0dee 0x18bc38a8d210a36)))) (q (q (q (w 0x324075c65f087a 0x143c38a80630e22 0x2504216406380ae 0x6ac385895102ce) (w 0x58c0b082d30846 0x1ee432e83950722 0x146c27284ed0dee 0x3ac38c879f0872)) (q (w 0x64c38880170e1a 0x176a064c6430e2a 0xb5415e80150a52 0x46409f401584de) (w 0xc7426085dc81d7 0x3ac387833704e2 0x8cc14b80150e1a 0xefc0c486a10d06))) (q (q (w 0x196c2c485f10b76 0x139427384e901fe 0x10e45bc851b0dee 0x8b438582370e2a) (w 0x154027870c802b 0xdb41c181770e1e 0x1bdc19a836f06c2 0x28c1168b79002a)) (q (w 0x64c32f87190f3e 0x18c064837d0e2a 0x1c3200ac50f00ae 0x10f41ed80c902fa) (w 0x322c06240eb8cbe 0x18bc2c9865f171a 0x1b8a062c65f087a 0x1c2c0078223024a)))))) (q (q (q (q (q (w 0x1540bb8297018a 0x197c21e80c90e2a 0x15c031801501d6 0xa8c01d40158a1e) (w 0x5b40c883c103ae 0x1b1459e870e8077 0x3cc36585891102 0xec11789110832)) (q (w 0x143c29a87150326 0x5c38880150e3e 0x6ac315403b80ae 0x2ac169871d103a) (w 0x540c9806b05f6 0xec0bb40558a1e 0x33a01dc055006a 0xa5c092405585f6))) (q (q (w 0x18e00b871102ee 0x78c47280ef091d 0x1ae2878193018e 0xb4c1c183470249) (w 0xe741cf84ab00d6 0x1c7402a8063198a 0x88c37186cb183e 0xec385800f0456)) (q (w 0x143c29a87150cbe 0x5c38880150e3e 0x5428785350c36 0x2bcc042870e8077) (w 0x47c16981a10aee 0x97c31d823d045e 0x1c742f885f903ce 0x162436686470c9a)))) (q (q (q (w 0x1e7c07984950ba2 0x146420784170832 0x1c2c386865f1222 0x14d402b87150326) (w 0xec00a871f0a1e 0x18ec527895080ab 0x5ac32387110be2 0x125425186cb0b12)) (q (w 0x104420c879f01e6 0x1b8c15d840f082a 0x80c00789110a32 0x1c5401d870d00aa) (w 0x1c7c287853500ae 0x1a44a8403b802a 0x2444388840f0832 0x143c1698715070e))) (q (q (w 0xee01d80150e3e 0x12636680490a35 0x12438e803b0c35 0x15c00a85350e3e) (w 0x18ea01dc50f0326 0x3cc24a858911ce 0x1c7401d89110a32 0x15c38a81930092)) (q (w 0x5438f850f0a6a 0x25441de8066802b 0x144382403b8dda 0x5424940498e12) (w 0x15607280b280a3 0x18b202bc5990475 0x1c4a031c51d1606 0x542884067802a))))) (q (q (q (q (w 0x5424e871280d3 0x21a4385406b8dc6 0x2ae0ae8518810b 0x1c4420780970f3d) (w 0x5c32f851d0e3a 0x1c3204bc06b00ce 0x25c389871d0152 0x2da054c01500d6)) (q (w 0x1ac38e82e10206 0x2a400a808b0e26 0x25c38640a9812e 0x333204bc6e30152) (w 0x280c30984cd102e 0xe82054c097002a 0x15740ff40b3858a 0x6205bc0150cbe))) (q (q (w 0x41416880b50166 0x76c00983e109aa 0x23a00cc65f016e 0x1e7c365825f0226) (w 0x1c3c28e8b3b081e 0x2aa2047c09700d6 0x4ac06587e50aea 0x147437b840f0f3e)) (q (w 0x23c054871f1192 0x25c035865f00d2 0x52c28e408f802a 0xd9a054c09700d6) (w 0x212059c5191762 0x1c643f887910746 0xe94059871f0c5e 0x62c386808b05b6)))) (q (q (q (w 0x1ac0548177033e 0x23c00a8713012e 0x10417540858e22 0x5446380d70416) (w 0x22c04b82f100d6 0x1c4c38b854d118e 0x10600a808500d6 0x103c3cf89290bfd)) (q (w 0x1ac59d851d0d96 0x2434020c041012e 0x1ac462803c810b 0x1aa4346403d812e) (w 0x26742788415015e 0x281a047c5190a3a 0x2a604b806b0c5e 0x2a4057c08f0e3d))) (q (q (w 0x1c4c2a684bf00d6 0xf405740a9802a 0x12fc389854d0152 0x104035801500d2) (w 0x263c365403d810a 0x103c3cf80770aaa 0x25c035865f0a3a 0x10601e80150e26)) (q (w 0x22c389806b1a6d 0xf40208017002a 0x1062a6808e807b 0x19a01ec03d0dc5) (w 0xf0420040678f9a 0x1b2c127806305a6 0x1c7428e84190f3e 0x19c01e800f0cbe))))))) (q (q (q (q (q (q (w 0x26c13d890080cf 0x1ae01e8a6b021a 0xb9c61f8b5501a9 0x2fec1e0802901c6) (w 0xbf40c8801d15ca 0xdfc027401d807a 0xd7c0c740299812 0x4040a88bc702ee)) (q (w 0x2f411080290e1e 0x80c03587190f3e 0x29ac00a8511001e 0x743868711007a) (w 0xa601e800f00ce 0x106412f824f0d95 0xa2027c40f0f3e 0x147428d84950022))) (q (q (w 0x3c00e870d009e 0x543898067007a 0x7612480808023 0xf400d819b02ed) (w 0x1852014cb6910e2 0x1adc0a1863b0abe 0xf41e589ef02ee 0x3c0148068809f)) (q (w 0xa6008822f007a 0x126c417822100c5 0x1c34388871d0802 0x54389865f0052) (w 0x1a42ec804e8053 0x441178b690052 0x10a014c03d001e 0x10e428d84970932)))) (q (q (q (w 0x12fc38c854d0f3e 0xa400a871300d2 0x4dc01e40118022 0x207416982888053) (w 0x2441cb80270e3a 0x4dc018824b02ca 0x54008871300d2 0x2f1a013c03d001e)) (q (w 0x9c18c8c01013e 0x46008803d001e 0x9e32f824f00b9 0x2d42027c65f0bf9) (w 0x824004811d049e 0x440ed819510e2 0x176034803d001e 0xfc01e80690062))) (q (q (w 0x2fc04a40638022 0x11c00f8009016a 0x135409188111662 0x2da40588871023a) (w 0x76c009817700b6 0x3c00880150cbe 0x7e034803d0062 0x5e2013c251004d)) (q (w 0x4400a81870056 0xc400f803d001e 0x640318069007a 0xf4007801100c6) (w 0x1764038401f80d2 0x135c264803902b6 0x65402e82ab10e2 0x1a4007801103b6))))) (q (q (q (q (w 0x7c01e80cd02ea 0x187a015c011007e 0x160426c84cb02d2 0x16c058853d1662) (w 0x197c0ed80130396 0xf40078011002a 0xac00f806902ee 0x3c008802b0032)) (q (w 0xed2009c069007a 0x4400a81db003a 0x6601e800f030e 0x4c0c381cd0026) (w 0x4e01e800f0022 0x4438e849b0081 0x524087401d897e 0x21c2708021028a))) (q (q (w 0x36c56b80bb04c6 0x1c0c45a8acb079a 0x12e41248c630b26 0xf400780150cbe) (w 0x14040128a1702ee 0x7e034801100f2 0x7c3c1801501c1 0x442c98026803f)) (q (w 0x86034803d001e 0xf400780730279 0x1e7c05c402580d2 0x8400a8713004f) (w 0x74389401f803e 0x7c38f8013002a 0x1664147401d80d2 0xa8400fc4b713de)))) (q (q (q (w 0x15a2010c011007a 0x27bc0eb863903f6 0x99400d81bd096e 0x1a4007801102e6) (w 0xfc200dc03d05fa 0x440448009043e 0x141a015c03d0f1a 0x6c0158177048e)) (q (w 0xae01e82fd001e 0x2408381eb10e1 0x53c0bb821f006a 0x1e340348011181e) (w 0xd601e800f05fa 0x1c3c38880a3138d 0x241f281d70282 0x6c015803501c6))) (q (q (w 0xbf43c680210e3e 0x74009803d001e 0x1adc010401b80d2 0x86034803d004a) (w 0xf42a681c1011d 0x5438984bf0022 0x7400d80210e3e 0x14a009c0690026)) (q (w 0x2bb400480e3025a 0x4400a8217025e 0x6e034803d001e 0x64036800d02ed) (w 0xf4007801103b6 0x1464322871e801b 0x126c50880ab0c56 0x6600a87130e3a)))))) (q (q (q (q (q (w 0x540c6818300d5 0x1a401e800f0022 0x72200ec01300ce 0x6e42a98aa909ae) (w 0x3c0ea80690022 0x100400c4021807a 0x66009801b0e22 0x1474207806f0f3d)) (q (w 0x70401e800f0042 0x6c00e8011007a 0x5da009c0190026 0x59443983970046) (w 0x197c018824b05fe 0x1a401e800f0022 0x59404940198026 0x4c01e800f0496))) (q (q (w 0xa400680188037 0x36009803d001e 0x24413e818d00f1 0x44014800d0612) (w 0x4c034803d001e 0x4c068803c801b 0x4dc03c40198032 0xf400780190122)) (q (w 0x44200cc01300d2 0x26942e98ae9013a 0x3d443880db03da 0x6140d68a8d010e) (w 0x91402c80fd1212 0x5dc0998b250b72 0x4432f802103aa 0x17c006801700d2)))) (q (q (q (w 0x3c009804f002a 0x3600c801b007a 0x629180010d65 0x247a007c00d0d3d) (w 0x3447f4011801a 0x56007870a8027 0x3ea00cc00d0cc1 0x12944cf401b8b52)) (q (w 0x1394171401d8942 0x8621c88ed092a 0x7621c801d0a35 0x27a2011c237070d) (w 0x132012c0d300ae 0xa634c867d0776 0x102a011c2d90045 0x340d9820104b2))) (q (q (w 0xc600689188057 0x16fc37b84e513fd 0x1c642118b790a36 0x318c0bb40358f06) (w 0x194126839710e6 0xefc2c840398c62 0xc6c2e085bf03ca 0xe4c1cb83350442)) (q (w 0x1f0400e871d12a2 0x146c22884e50c86 0x20cc55f403d8872 0x3e41c983970dc6) (w 0xb0c57980d705a6 0x9d4007870b02fe 0xf40c784950e1e 0x1c6413a879f0872))))) (q (q (q (q (w 0x10a01ec70f0e2e 0x125c20b88ed074e 0xc01c403f8932 0x31440ab81768007) (w 0x206c37b86e301ee 0x1c7c38e881d02f6 0x9741a7870a8073 0x1fc437189f1049a)) (q (w 0xe44d087130a9a 0x8bc001870f0e2e 0xec37b4003807a 0xe420c86cb0d5a) (w 0x1c3c38a871f0db6 0xc01e822f0036 0x110c08d40038026 0x343ca401b801a))) (q (q (w 0x10bc4bf88268073 0x241f284db09be 0x1c5201dc00d0036 0x299c27587130042) (w 0x243438b851b003a 0x1c4a01ec79f0e32 0x7744888021007e 0x125427280d30e3e)) (q (w 0xf438e84390a36 0x243438b87190f3e 0x3448f8003007b 0xea001c0170e1a) (w 0x1c4c38b85af0072 0x125438e8027003a 0x146c27287190872 0x4c200ec6430f3e)))) (q (q (q (w 0x3400d87cf13a6 0x11b429085de8073 0x126434e89dd0d62 0xc2401c8713007e) (w 0x2de427b8715003a 0x139424a81610dee 0x10e43cf851b08a2 0x108c0dd401d8e32)) (q (w 0x1c6409d816309f6 0x302414f86028073 0x124421780d70bba 0x277435e83a30916) (w 0xe437b84f70732 0x146c228849504ea 0xe600687190872 0xe45bc8bb30069))) (q (q (w 0x12a4389869f0e16 0x74371849d094e 0x1c3c13a879f0c86 0x7600687190872) (w 0x2c440178d050755 0x1a8c4ee870b0846 0x1b2c24e84a7001e 0x13d40b186e30052)) (q (w 0x1c7c0c787871222 0x146c2288003003a 0xf438c84390f3e 0x14744ed861c8007) (w 0x3448f8002801f 0x7600688408007 0x20ea014c00d15b1 0x3456f402f801a)))))))) (q (q (q (q (q (q (w 0xe600685bc806b 0x1daa01dc00d1241 0x340c0403d801a 0x106006852e807f) (w 0x292021c00d022d 0x80c046400d801a 0x5c001870c808f 0x1360be871c8007)) (q (w 0x18fc31d89d30071 0x94015800a8073 0xae2598038804b 0x6a001c0030e21) (w 0x106c36f401b8966 0x48414540398eca 0x1c4438c8635066a 0xd1c11380ac809f))) (q (q (w 0xe0c1c382bd0582 0x16611680bc80af 0x540018719082e 0x16e18c80038022) (w 0xa02ec58f0005 0xd4400140638506 0x19e1ad800280cb 0xa034c3590005)) (q (w 0x4ac001406b839e 0x1be1aa800280db 0xa038c32f0005 0xcb400140738662) (w 0x1e6199800280ef 0xa040c2170005 0xc9c001408586ae 0x2264b38002810f)))) (q (q (q (w 0xa046c9d10005 0x74001408f9402 0x2465668002803b 0xa049c94f0005) (w 0x2dbc0014095935a 0x26e40b8002812f 0xa01dc03b0005 0x16c025409d86f2)) (q (w 0x27e60e80028097 0xa051cc010005 0x306c00140a587de 0x2ae52380028153) (w 0xa019c0330005 0x215c00140ad8552 0x2c64968002815f 0xa059cc0b0005))) (q (q (w 0xb2c001405380a6 0x2de6748002816b 0xa05cc7df0005 0x152c00140bb85ca) (w 0x17e02f8002817b 0xa062caa90005 0xacc00140c7834a 0x32e14380028193)) (q (w 0xa061c0c30005 0x4e400140cd94ba 0x360068002819f 0x15a001c0610005) (w 0x10c004405780b6 0x1eda021c1b30132 0x1c5c38e84010936 0xa8c1c8405b8e32))))) (q (q (q (q (w 0x15ea030c2b703e6 0x1ea04cc71d0592 0x1401a40d18846 0x17c0f982e9017e) (w 0x1bfc00740b98172 0x121c28b400f82aa 0x13940538035081e 0x27406181b705d2)) (q (w 0x58c01983eb0162 0x14003804700de 0x344035817704ae 0x3c0244007837e) (w 0xbfc0f980b1001f 0x540df80b901a2 0x3a019c06b02ee 0x34417f8033000e))) (q (q (w 0x6fc00a806b02ee 0x28c1c840078172 0xce183800f84ae 0x5dc183800f01a1) (w 0x1c0df801500d6 0x22c2438d36800f 0x2fc01a871305fe 0x3e05a800500f2)) (q (w 0x17d42728a530071 0xe65888719003a 0x3c01c82f30e3d 0xba405f80350e26) (w 0x5dc19a800504d6 0x23405680b500f2 0x3e0038095002a 0x18e444485650051)))) (q (q (q (w 0x11200ec01d04fe 0x33fc21985f11a3e 0xcc588801d05ea 0x2fc18380350e26) (w 0x5dc002826b05d2 0x23405680b500f2 0xc1c12b8390800b 0x1c002800e803b)) (q (w 0x12a002c711002a 0x3e0f080078d0a 0x1c340bf878b0046 0x18d43c8829d0e2e) (w 0x1c6400a8005045a 0x9bc16a82bc800b 0x1600880048053 0x1cc0df807f1635))) (q (q (w 0x1e2a019c26b04ee 0x26c0df871714fe 0x540028065018a 0xb6400786ee806b) (w 0x3e11686350f22 0x1c5c38c871102fe 0x540028297006a 0x97403d40358e1a)) (q (w 0x6fc03180610442 0x54032807100ee 0x31201cc035000a 0x11600a878b037e) (w 0xb4c389802b0dc5 0xb0c15e80dd01b2 0x6fc58d807f04ee 0xa5c0228aa3018a)))))) (q (q (q (q (w 0x5438b817f000a 0x2a8a015c0390e22 0xb43ce80690066 0x1c44015871d0132) (w 0x5fc01c8005052e 0x1e2a015c0150e2e 0x20c41e681bf0442 0x5438b802b00ce)) (q (w 0x1c3401a8005045e 0x8840b78d04800b 0x1a2a015c0650c42 0xb7c3bf83bb0942) (w 0x207408585490ff6 0x1c640bf802b0e3a 0x4438b870d0e3e 0x42a015c297002a))) (q (q (w 0x74094871d1046 0x1ac3c581770846 0x1c6438b81bf010e 0xb405180ac805b) (w 0x54008802b0e1a 0xd24003402b800a 0xa431a822d0046 0x1c7c388871902fe)) (q (w 0x54008802b0e2e 0x21c0a640078e1a 0x20c42c980cf0f6a 0x59406640238b52) (w 0x6fc03080a88057 0xb610782110442 0x2c6c01681bf0121 0x5da016c08502fe)))) (q (q (q (w 0x1394063801d011e 0x1c640d188ed0e3a 0x2c4401586e30046 0x1c5c002822f005a) (w 0x160038085002a 0x1c6405b817d07b5 0x143888029001e 0x8bc00a871702fe)) (q (w 0x16009870d000e 0x5c38880590e31 0x443cf8015000a 0x1740378738800b) (w 0x127423a4007817a 0x140278014801f 0x8e3c88014803b 0x1c6400a87910e21))) (w 0x1b8c16d870c8053 0xa600880290e22 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,513464784553852934),(1,103366442541170),(2,115),(3,120409476563101),(5,121510666362994),(6,12282126450),(7,47833453633558),(8,241),(9,231),(10,46),(11,1581239),(12,238),(13,1121516718168154259),(14,139104932987072),(15,9335174018015335489650),(16,120410952581233),(17,7583834168),(18,1139547610359193714),(19,16644964439),(20,12886392984),(21,139101174177937),(23,1139531116342493384),(24,120960977617101),(29,14698561675),(30,9150553451042148909206),(31,16644964535),(32,7969961829223347151000),(33,623996741539562493402816790642),(38,1139547061340348471),(40,118211594469526),(41,100615649935474),(42,1035946122064060530),(43,309519466605533047057358880806),(45,9150666050927230107735),(47,16980295873),(54,14698127515),(58,1139547609419292786),(64,12282388594),(65,136355548954712),(68,132504104575136),(69,117659959230487),(71,16980345005),(73,139104060408001),(75,139101174431920),(79,139104597409985),(80,8154384206473894936712),(82,103366375350386),(84,139101174382762),(85,106115221422225),(87,139104597278913),(89,16980091048),(93,120408805302386),(96,75264487744113822135902359),(100,139100503253106),(101,101167351783538),(120,986406525491798130),(138,1117024661869609007),(154,1139547609016713330),(167,1121496924475826326),(206,136343267500057),(211,986407080079450226),(217,120410953375858),(238,16913400026),(259,139104664330354),(265,134704335839346),(310,544997684231667760),(313,9187464955233519591538),(320,1099002568590942322),(325,1139547610761625714),(363,9335174016363585175666),(374,1121515066619011186),(466,5839069206),(484,1135012669683376192),(512,136352328237113),(561,1080943078560546830),(678,15435751495),(722,1121514516997619865),(765,1085473625417654417),(917,131956831207512),(958,119311441690777),(959,544999334170386520),(961,16107307089),(975,1966161),(993,106115288629401),(1042,463924642386993199),(1061,131954079440943),(1068,97314363244624),(1127,100616656593031),(1142,925788),(1232,16175030487),(1304,131953609809974),(1411,56630687957006),(1416,9664061455),(1514,463924643527843887),(1564,222659493994568),(1639,1135043456009371735),(1675,824242854582960266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xb61c3822300ad 0x8e01180110e31 0xb4c00180111095 0x5400287110046) (w 0x1f400040038052 0x8e026870c8003 0x6404f856f0501 0x674371402980be)) (q (w 0x5fc01e80d70582 0x1c340148717040e 0x17c01280150366 0x1400c80170b5e) (w 0x1dfc04140298006 0x84c02084950e56 0x2bc2b985f10152 0x94014800b0126))) (q (q (w 0x5c00885af0e32 0xc002801900be 0x4401087188033 0x4400c81dd000a) (w 0x1b8c2a6800e8033 0x5c00c808b0e26 0xa2a001c0130006 0x1d416b80b30b36)) (q (w 0x7c001800505da 0x22007c003000a 0x9cc0d9801b0076 0x23b200cc0050006) (w 0x2f5429186b11872 0x1438f8717074a 0x3c00c8713002a 0x45ea400f8026)))) (q (q (q (w 0x37406f879f160e 0x54002800f0e2e 0x1c6400c87130026 0x3468b40018e1a) (w 0xc040814f0176 0x44000400f800a 0x69c0044001801e 0x3e00281b30076)) (q (w 0x3a402883a31049 0xbc02180090a3e 0x3c3be84b107c2 0x6cc02a803b0e2e) (w 0x540008003000a 0x16c38940198026 0x6600080130032 0x1cb41168a3104d9))) (q (q (w 0x6439487310e5e 0x660008013002a 0x8c0bf802d0e3d 0x1438884010e2e) (w 0x4c0008019002a 0xf2447640198e1a 0x29419a83830e8e 0x14c0bb806d0192)) (q (w 0x39c46782d305de 0x3400880090196 0xc00280190176 0x1df427f8030801b) (w 0x140d98055001e 0x340ee40198006 0x6e00a8115003a 0x169400980c10269))))) (q (q (q (w 0x140408003029e 0x77400d800d007e 0x25a006c011001a 0x23c2c487c310b2) (w 0x1c6400c800b0126 0x17c00280110f06 0x4c001800d0056 0x59418480aa8017)) (q (w 0xc200cc003001a 0x3c401b877d0142 0x15401d8009001e 0x59400980050366) (w 0x9a002c003001a 0x1600287130032 0x142fd80890f85 0x16006800302ca))) (q (q (w 0x1c3438b817f08c5 0x4c00a80051622 0x1a004c00d002e 0xe006800302c2) (w 0x1c4c002800b199d 0x2400180011342 0x400581dc8003 0x22)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h95 h97 h103 h112 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1126,(R u98 Z1948 98),(R Z2990 u50 50)⟩,⟨Z329,Z1265,Z2205,Z3496⟩,⟨Z603,Z1433,Z2365,Z3951⟩,⟨(R Z940 u17 17),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R u117 Z2748 117) u125 125),(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R u48 Z2031 48),Z3071⟩,⟨Z401,(R u18 Z1306 18),(R u48 Z2235 48),Z3641⟩,⟨(R Z640 u15 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4019⟩,⟨(R u18 Z971 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,(R u18 Z971 18)⟩⟩,⟨⟨Z185,Z1211,Z2102,(R Z3123 u128 128)⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2283,Z3854⟩,⟨Z691,Z1509,Z2643,Z4068⟩,⟨Z1025,(R u34 Z1814 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z1025⟩⟩,⟨⟨(R u65 Z237 65),Z1230,(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z534 u15 15),Z1404,(R Z2327 u125 125),Z3918⟩,⟨Z815,Z1536,Z2691,Z4154⟩,⟨(R u18 Z1081 18),(R u117 Z1886 117),Z2946,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1150 u31 31) u151 151),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2995⟩,⟨(R (R Z350 u79 79) u103 103),Z1273,Z2214,Z3525⟩,⟨Z610,Z1439,(R Z2377 u112 112),Z3960⟩,⟨Z951,Z1643,Z2753,Z951⟩⟩,⟨⟨(R u65 Z129 65),Z1189,(R (R Z2059 u103 103) u112 112),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z405,(R u82 Z1323 82),(R u48 Z2242 48),Z3697⟩,⟨Z653,Z1490,Z2598,Z4035⟩,⟨(R u82 Z997 82),(R u39 Z1765 39),(R u127 (R u117 Z2834 117) 127),(R u82 Z997 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1215,(R Z2112 u97 97),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z455,Z1381,Z2303,Z3896⟩,⟨Z703,Z1515,Z2652,Z4077⟩,⟨Z1051,(R u98 Z1829 98),(R Z2906 u128 128),Z1051⟩⟩,⟨⟨Z282,Z1234,(R u98 Z2163 98),Z3325⟩,⟨Z547,Z1413,(R u48 Z2331 48),Z3925⟩,⟨(R (R Z826 u79 79) u112 112),Z1541,(R Z2696 u114 114),Z4164⟩,⟨(R u18 Z1089 18),Z1905,(R (R Z2959 u123 123) u125 125),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 (R u39 Z2013 39) 48),Z3003⟩,⟨(R (R Z377 u16 16) u136 136),(R Z1282 u81 81),(R Z2221 u123 123),Z3602⟩,⟨Z615,Z1443,(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z3966 u15 15) u79 79)⟩,⟨Z961,(R (R Z1654 u95 95) u128 128),(R (R Z2778 u50 50) u53 53),Z961⟩⟩,⟨⟨Z147,Z1196,Z2070,Z3112⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),Z2258,Z3773⟩,⟨(R Z665 u79 79),(R Z1498 u125 125),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4048⟩,⟨(R u82 Z1007 82),Z1782,(R u127 (R u117 Z2847 117) 127),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1222,(R u34 Z2128 34),Z3221⟩,⟨(R Z507 u66 66),(R (R Z1393 u95 95) u123 123),Z2309,Z3902⟩,⟨Z713,Z1527,Z2665,Z4120⟩,⟨(R u117 Z1059 117),(R u98 Z1839 98),(R Z2910 u128 128),(R u117 Z1059 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1242,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3357⟩,⟨(R Z559 u79 79),Z1424,(R u48 Z2341 48),Z3936⟩,⟨(R u82 Z906 82),Z1547,(R u117 Z2729 117),(R u82 Z906 82)⟩,⟨(R u82 Z1108 82),(R u34 Z1917 34),Z2965,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1177 u95 95),(R u48 (R u39 Z2020 39) 48),(R Z3013 u114 114)⟩,⟨Z396,(R u18 Z1290 18),(R u48 Z2228 48),Z3633⟩,⟨Z624,Z1447,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z965 u81 81),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u117 Z2787 117),(R Z965 u81 81)⟩⟩,⟨⟨Z173,Z1201,(R Z2089 u33 33),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1341,(R Z2270 u112 112),Z3816⟩,⟨(R Z670 u79 79),Z1503,Z2630,Z4059⟩,⟨(R u82 Z1011 82),Z1799,Z2878,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1226,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z515,Z1399,Z2317,Z3912⟩,⟨Z721,Z1532,Z2680,Z4127⟩,⟨(R u117 Z1069 117),Z1852,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u117 Z1069 117)⟩⟩,⟨⟨(R u39 Z307 39),Z1254,Z2198,Z3489⟩,⟨Z575,Z1428,(R u48 Z2345 48),Z3944⟩,⟨Z917,Z1551,(R u117 Z2739 117),Z917⟩,⟨(R u82 Z1115 82),(R u98 Z1937 98),Z2972,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,(R u98 Z1949 98),(R Z2991 u50 50)⟩,⟨Z332,Z1267,Z2207,Z3498⟩,⟨Z604,Z1436,Z2374,Z3955⟩,⟨Z948,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R u117 Z2750 117) u125 125),Z948⟩⟩,⟨⟨(R u65 Z126 65),Z1184,Z2053,Z3087⟩,⟨Z402,(R u82 Z1316 82),(R u48 Z2236 48),Z3644⟩,⟨Z650,Z1478,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4023⟩,⟨(R u18 Z981 18),Z1746,Z2795,(R u18 Z981 18)⟩⟩,⟨⟨Z186,Z1212,Z2103,Z3177⟩,⟨(R u65 Z449 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3866⟩,⟨Z698,Z1510,(R Z2645 u123 123),Z4069⟩,⟨Z1037,(R u98 Z1826 98),Z2891,Z1037⟩⟩,⟨⟨(R u65 Z238 65),Z1231,(R u98 Z2158 98),Z3317⟩,⟨Z541,Z1407,(R Z2328 u125 125),(R (R Z3919 u15 15) u79 79)⟩,⟨Z817,Z1538,Z2692,Z4156⟩,⟨(R u18 Z1082 18),(R u117 Z1888 117),Z2947,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2997⟩,⟨(R (R Z351 u79 79) u103 103),Z1274,(R Z2217 u123 123),Z3546⟩,⟨Z612,Z1440,(R Z2378 u112 112),(R (R Z3963 u15 15) u79 79)⟩,⟨Z952,Z1646,Z2767,Z952⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R (R Z2061 u103 103) u112 112),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2252,Z3745⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4039⟩,⟨(R u82 Z998 82),(R Z1770 u33 33),(R u127 Z2837 127),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1216,(R Z2114 u97 97),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z486,(R (R Z1389 u95 95) u123 123),Z2304,(R (R Z3897 u15 15) u79 79)⟩,⟨Z704,Z1516,Z2655,Z4078⟩,⟨(R u117 Z1053 117),(R u98 Z1836 98),(R Z2907 u128 128),(R u117 Z1053 117)⟩⟩,⟨⟨Z287,Z1235,Z2170,Z3327⟩,⟨Z548,Z1414,(R u48 Z2332 48),Z3929⟩,⟨(R (R Z827 u79 79) u112 112),Z1542,(R Z2697 u114 114),Z4166⟩,⟨(R u18 Z1094 18),(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1156,(R u39 Z2014 39),Z3004⟩,⟨(R (R Z378 u16 16) u136 136),(R Z1285 u81 81),(R Z2222 u123 123),Z3604⟩,⟨Z616,Z1444,(R u48 Z2446 48),(R (R Z3970 u15 15) u79 79)⟩,⟨Z962,(R (R Z1655 u95 95) u128 128),(R u117 Z2781 117),Z962⟩⟩,⟨⟨(R Z163 u2 2),Z1197,Z2076,Z3113⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2259,Z3774⟩,⟨(R Z666 u79 79),(R (R Z1499 u95 95) u125 125),Z2621,Z4049⟩,⟨(R u82 Z1008 82),Z1792,(R u127 Z2850 127),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1223,(R u34 Z2131 34),Z3222⟩,⟨(R Z509 u66 66),Z1394,Z2311,Z3903⟩,⟨Z718,Z1528,(R Z2671 u50 50),Z4121⟩,⟨Z1063,(R u98 Z1840 98),(R Z2911 u128 128),Z1063⟩⟩,⟨⟨(R Z298 u66 66),Z1247,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3422⟩,⟨(R Z560 u79 79),Z1425,(R u48 Z2342 48),Z3938⟩,⟨(R u82 Z907 82),Z1548,(R u117 Z2730 117),(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R u34 Z1922 34),Z2966,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1179 u95 95),(R u39 Z2021 39),(R Z3015 u114 114)⟩,⟨Z397,(R u18 Z1293 18),(R u48 Z2229 48),Z3635⟩,⟨Z626,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z966 u81 81),(R u98 Z1735 98),(R u117 Z2788 117),(R Z966 u81 81)⟩⟩,⟨⟨Z175,Z1202,Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1343,(R Z2271 u112 112),Z3823⟩,⟨Z671,Z1504,Z2633,Z4061⟩,⟨(R u82 Z1012 82),(R u34 Z1801 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1227,(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z522,Z1400,(R Z2323 u125 125),Z3914⟩,⟨Z722,Z1533,Z2681,Z4129⟩,⟨(R Z1070 u81 81),(R u39 Z1854 39),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z1070 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1260 u17 17),Z2200,Z3491⟩,⟨Z592,Z1429,Z2354,Z3945⟩,⟨Z924,Z1552,(R u117 Z2742 117),Z924⟩,⟨(R u82 Z1119 82),(R u98 Z1938 98),Z2977,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,(R u98 Z1950 98),Z2992⟩,⟨(R Z347 u79 79),Z1268,Z2209,Z3517⟩,⟨Z605,Z1437,Z2375,Z3957⟩,⟨Z949,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R u117 Z2751 117) u125 125),Z949⟩⟩,⟨⟨(R u65 Z127 65),Z1186,Z2056,Z3091⟩,⟨Z403,(R u82 Z1319 82),(R u48 Z2240 48),Z3661⟩,⟨Z651,Z1479,(R u117 Z2525 117),Z4030⟩,⟨(R u18 Z985 18),(R u39 Z1751 39),Z2799,(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1213,Z2106,Z3196⟩,⟨(R u65 Z450 65),Z1369,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3868⟩,⟨Z700,Z1512,(R Z2646 u123 123),Z4073⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z1827 98),Z2897,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z239 65),Z1232,(R u98 Z2160 98),Z3318⟩,⟨Z542,Z1411,Z2329,Z3923⟩,⟨Z820,Z1539,Z2693,Z4157⟩,⟨(R u18 Z1083 18),(R u117 Z1898 117),Z2948,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2998⟩,⟨(R (R Z352 u79 79) u103 103),Z1277,(R Z2219 u123 123),Z3559⟩,⟨Z613,Z1441,(R Z2379 u112 112),(R (R Z3964 u15 15) u79 79)⟩,⟨Z953,Z1649,Z2768,Z953⟩⟩,⟨⟨Z139,Z1191,(R (R Z2062 u103 103) u112 112),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2253,Z3756⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4044⟩,⟨(R u82 Z999 82),Z1780,(R u127 Z2841 127),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1217,(R Z2115 u97 97),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),Z2306,Z3900⟩,⟨Z707,Z1521,Z2656,Z4114⟩,⟨Z1057,(R u98 Z1837 98),Z2908,Z1057⟩⟩,⟨⟨Z288,Z1236,Z2172,Z3328⟩,⟨Z554,Z1421,(R u48 Z2333 48),Z3930⟩,⟨(R (R Z828 u79 79) u112 112),Z1545,(R Z2699 u114 114),Z4167⟩,⟨(R u82 Z1103 82),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1158,(R u48 (R u39 Z2016 39) 48),Z3007⟩,⟨Z384,(R Z1286 u81 81),Z2223,Z3613⟩,⟨Z617,Z1445,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R (R Z3971 u15 15) u79 79)⟩,⟨Z963,(R (R Z1656 u95 95) u128 128),(R u117 Z2782 117),Z963⟩⟩,⟨⟨(R Z165 u2 2),Z1199,Z2083,Z3117⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),Z2265,Z3799⟩,⟨(R Z667 u79 79),Z1500,Z2623,Z4050⟩,⟨(R u82 Z1009 82),(R (R Z1794 u97 97) u103 103),Z2859,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1224,(R u34 Z2134 34),Z3223⟩,⟨(R Z510 u66 66),Z1395,Z2313,Z3907⟩,⟨Z719,Z1529,Z2678,Z4122⟩,⟨(R u117 Z1064 117),(R u98 Z1841 98),Z2912,(R u117 Z1064 117)⟩⟩,⟨⟨Z300,Z1248,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3441⟩,⟨(R Z564 u79 79),Z1426,(R u48 Z2343 48),Z3939⟩,⟨(R u82 Z910 82),Z1549,(R u117 Z2733 117),(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),(R u98 Z1932 98),Z2968,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1180 u95 95),(R u48 Z2025 48),(R Z3016 u114 114)⟩,⟨Z399,(R u18 Z1299 18),(R u48 Z2230 48),Z3637⟩,⟨Z628,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z967 u81 81),(R u98 Z1736 98),(R u117 Z2789 117),(R Z967 u81 81)⟩⟩,⟨⟨Z177,Z1205,Z2094,(R Z3121 u123 123)⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2275 u112 112),Z3847⟩,⟨Z680,Z1506,(R Z2641 u123 123),Z4063⟩,⟨Z1021,(R u34 Z1810 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z1021⟩⟩,⟨⟨(R u65 Z232 65),Z1228,(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z528,Z1401,(R Z2325 u125 125),Z3916⟩,⟨Z723,Z1534,Z2682,Z4131⟩,⟨Z1076,(R u39 Z1867 39),(R (R (R Z2935 u59 59) u61 61) u185 185),Z1076⟩⟩,⟨⟨(R u39 Z316 39),Z1262,Z2201,Z3493⟩,⟨Z595,Z1430,Z2361,Z3946⟩,⟨Z926,Z1606,(R u117 Z2745 117),Z926⟩,⟨(R u82 Z1120 82),(R u98 Z1942 98),Z2978,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1141,Z1955,Z2994⟩,⟨(R (R Z348 u79 79) u103 103),Z1271,Z2211,Z3521⟩,⟨Z608,Z1438,(R Z2376 u112 112),Z3959⟩,⟨Z950,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R u117 Z2752 117) u125 125),Z950⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R (R Z2058 u103 103) u112 112),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z404,(R u82 Z1322 82),(R u48 Z2241 48),Z3663⟩,⟨Z652,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4034⟩,⟨(R Z995 u148 148),(R u39 Z1763 39),(R Z2805 u114 114),(R Z995 u148 148)⟩⟩,⟨⟨(R Z191 u66 66),Z1214,Z2109,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z452 65),Z1370,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3895⟩,⟨Z701,Z1513,Z2647,Z4075⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1828 98),Z2898,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨Z244,Z1233,(R u98 Z2161 98),Z3324⟩,⟨Z546,Z1412,(R u48 Z2330 48),Z3924⟩,⟨(R (R Z825 u79 79) u112 112),Z1540,(R Z2695 u114 114),Z4163⟩,⟨(R u18 Z1087 18),(R (R Z1900 u97 97) u103 103),Z2958,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2011,Z3001⟩,⟨(R (R Z375 u16 16) u136 136),Z1280,(R Z2220 u123 123),Z3560⟩,⟨Z614,Z1442,(R u127 Z2420 127),(R (R Z3965 u15 15) u79 79)⟩,⟨Z960,(R Z1653 u95 95),(R (R Z2776 u50 50) u53 53),Z960⟩⟩,⟨⟨Z146,Z1192,Z2064,Z3111⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2257,Z3765⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4046⟩,⟨(R u82 Z1000 82),Z1781,(R u127 (R u117 Z2843 117) 127),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1218,Z2117,Z3220⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),Z2307,Z3901⟩,⟨Z710,Z1525,Z2664,Z4118⟩,⟨(R u117 Z1058 117),(R u98 Z1838 98),(R Z2909 u128 128),(R u117 Z1058 117)⟩⟩,⟨⟨(R Z294 u66 66),Z1239,Z2179,Z3352⟩,⟨Z558,Z1423,Z2339,Z3934⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1546,(R u117 Z2727 117),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1107 82),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1176 u95 95),(R u48 (R u39 Z2019 39) 48),Z3010⟩,⟨Z395,Z1288,(R u48 Z2224 48),Z3632⟩,⟨Z618,Z1446,(R (R u48 (R (R Z2457 u16 16) u47 47) 48) u176 176),(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z964 u81 81),(R (R Z1657 u95 95) u128 128),(R u117 Z2783 117),(R Z964 u81 81)⟩⟩,⟨⟨Z172,Z1200,(R Z2086 u33 33),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1337,Z2269,Z3813⟩,⟨(R Z668 u79 79),Z1501,Z2624,Z4055⟩,⟨(R u82 Z1010 82),(R (R Z1795 u97 97) u103 103),Z2871,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1225,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z512,Z1398,Z2315,Z3908⟩,⟨Z720,Z1530,Z2679,Z4123⟩,⟨(R u117 Z1065 117),Z1850,Z2922,(R u117 Z1065 117)⟩⟩,⟨⟨(R u39 Z304 39),Z1251,Z2197,Z3488⟩,⟨Z565,Z1427,(R u48 Z2344 48),(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1550,(R u117 Z2736 117),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1114 82),(R u98 Z1936 98),Z2969,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1181 u95 95),(R u48 Z2028 48),(R Z3017 u114 114)⟩,⟨Z400,(R u18 Z1303 18),Z2233,Z3639⟩,⟨Z637,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,(R (R Z3980 u15 15) u79 79)⟩,⟨Z970,(R u98 Z1739 98),Z2793,Z970⟩⟩,⟨⟨Z184,Z1210,Z2096,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2276,Z3848⟩,⟨Z681,Z1508,(R Z2642 u123 123),Z4064⟩,⟨Z1023,(R u34 Z1813 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z1023⟩⟩,⟨⟨(R u65 Z233 65),Z1229,(R u98 Z2154 98),(R u127 Z3260 127)⟩,⟨Z532,Z1403,(R Z2326 u125 125),Z3917⟩,⟨Z814,Z1535,Z2690,Z4132⟩,⟨(R u18 Z1077 18),(R (R Z1877 u33 33) u53 53),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 Z319 39),Z1264,Z2203,Z3495⟩,⟨Z598,Z1432,Z2363,Z3950⟩,⟨Z935,Z1617,(R (R u117 Z2747 117) u125 125),Z935⟩,⟨(R u82 Z1121 82),(R u98 Z1943 98),(R Z2989 u50 50),(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
