import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2066744 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855301943827363070096) (lf 136905372803273) (lf 126456320278586)) (node (lf 3422773267) (lf 68723570860085) (lf 8389566517) (lf 3422773267)) (node (lf 4362313753) (lf 15772246155) (lf 3342661) (lf 4362313753)) (node (lf 102815948431499) (lf 66526963769369) (lf 12482723870) (lf 102815948431499))) (node (node (lf 11208351879) (lf 4094107701) (lf 129758144512170) (lf 704579)) (node (lf 84023517438318590189256710) (lf 139101174472877) (lf 66528238960696) (lf 84023517438318590189256710)) (node (lf 1384611) (lf 43985767317574) (lf 3342701) (lf 1384611)) (node (lf 11611234445) (lf 14832803997) (lf 12215148598) (lf 11611234445))) (node (node (lf 11476787339) (lf 12282380454) (lf 139104396091597) (lf 16912449622)) (node (lf 32437673615371) (lf 12953551024) (lf 139104664527037) (lf 32437673615371)) (node (lf 88859811084653856798556166) (lf 114912656949392) (lf 9664462864) (lf 88859811084653856798556166)) (node (lf 97318524477583) (lf 860261) (lf 100067235512366) (lf 97318524477583))) (node (node (lf 43433863667727) (lf 32439015923739) (lf 132506990739664) (lf 138553901154406)) (node (lf 990895282651873420) (lf 47834057990151) (lf 3195173) (lf 990895282651873420)) (node (lf 3825541159) (lf 48934106587159) (lf 100066027552796) (lf 3825541159)) (node (lf 132503030849709) (lf 127558852591782) (lf 12214452278) (lf 132503030849709)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 8855486620552901755048) (lf 138550948364346)) (node (lf 10403111059) (lf 106115557187765) (lf 139104933028053) (lf 10403111059)) (node (lf 6510092317) (lf 6241787981) (lf 3162451) (lf 6510092317)) (node (lf 129204361715851) (lf 1810635) (lf 704542) (lf 129204361715851))) (node (node (lf 13356032135) (lf 16443154611) (lf 68727060930667) (lf 786510)) (node (lf 100065692762246) (lf 9298023808194401697964) (lf 136905574121688) (lf 100065692762246)) (node (lf 1482925) (lf 1712209) (lf 3187075) (lf 1482925)) (node (lf 12684992653) (lf 139103053717661) (lf 1335374) (lf 12684992653))) (node (node (lf 86321394720907) (lf 35737953558581) (lf 9298240007368016167116) (lf 15704342624)) (node (lf 10537361555) (lf 614467) (lf 139104060407996) (lf 10537361555)) (node (lf 100616656707719) (lf 12470386349580669698066) (lf 10200793112) (lf 100616656707719)) (node (lf 96768768655502) (lf 1908965) (lf 11677646894) (lf 96768768655502))) (node (node (lf 95667176464522) (lf 32438948806682) (lf 7852548179) (lf 95667176464522)) (node (lf 17044242358287) (lf 15638012103) (lf 3211559) (lf 17044242358287)) (node (lf 11342766217) (lf 48384350666774) (lf 10469687324) (lf 11342766217)) (node (lf 106114751783057) (lf 62129454243913) (lf 15369420854) (lf 106114751783057)))) (node (node (node (lf 1105927) (lf 102816619602099) (lf 59930564976683) (lf 12885688384)) (node (lf 99516339658901) (lf 103916399665309) (lf 1135043461982748884) (lf 99516339658901)) (node (lf 319523) (lf 15906480331) (lf 3318163) (lf 319523)) (node (lf 8633913990596238000266) (lf 1810525) (lf 15435874334) (lf 8633913990596238000266))) (node (node (lf 1138699) (lf 31339772796967) (lf 68726792233005) (lf 16643981390)) (node (lf 84122707067016) (lf 9298023808193998979228) (lf 2072701) (lf 84122707067016)) (node (lf 1368103) (lf 53331750412305) (lf 9663922192) (lf 1368103)) (node (lf 1433647) (lf 53332488683600) (lf 1335392) (lf 1433647))) (node (node (lf 918828891648401546) (lf 66524279136297) (lf 9298240007367613317292) (lf 15436914790)) (node (lf 12550627475) (lf 1679561) (lf 3227907) (lf 12550627475)) (node (lf 127005875364007) (lf 7852433491) (lf 10201251864) (lf 127005875364007)) (node (lf 35737416622121) (lf 57731273252903) (lf 126455514972206) (lf 35737416622121))) (node (node (lf 97316511015049) (lf 103366643826842) (lf 7785431090) (lf 97316511015049)) (node (lf 4362330141) (lf 15638143177) (lf 3211577) (lf 4362330141)) (node (lf 32438747504683) (lf 66526426882133) (lf 128653330300956) (lf 32438747504683)) (node (lf 132504104607917) (lf 108807456308923179341512744) (lf 138550679928886) (lf 132504104607917)))) (node (node (node (lf 4764917767) (lf 819754100241744018) (lf 59380809154602) (lf 128655746220096)) (node (lf 47832446984211) (lf 139100906021021) (lf 2039929) (lf 47832446984211)) (node (lf 1400995) (lf 15906611405) (lf 3309929) (lf 1400995)) (node (lf 4094042157) (lf 68725987057693) (lf 16912449566) (lf 4094042157))) (node (node (lf 5033517067) (lf 30790016974870) (lf 132507057873101) (lf 15435874390)) (node (lf 118757524668552) (lf 4362543153) (lf 68727262249020) (lf 118757524668552)) (node (lf 56628540203047) (lf 62128917192721) (lf 102264245534736) (lf 56628540203047)) (node (lf 26391433527310) (lf 126459139874978) (lf 15704809578) (lf 26391433527310))) (node (node (lf 25840603750411) (lf 94300641436780481642561560) (lf 62129655382064) (lf 16913309820)) (node (lf 6241361947) (lf 125358554317000) (lf 3293463) (lf 6241361947)) (node (lf 8486285992611741450374) (lf 14832836821) (lf 136349643374616) (lf 8486285992611741450374)) (node (lf 62126769446957) (lf 56631426072614) (lf 138550143057966) (lf 62126769446957))) (node (node (lf 936845489248256136) (lf 35738222026805) (lf 8389599349) (lf 936845489248256136)) (node (lf 6509813785) (lf 58829174317131) (lf 3178821) (lf 6509813785)) (node (lf 58827026554891) (lf 66526426882121) (lf 286750) (lf 58827026554891)) (node (lf 132503030800529) (lf 132506789404873) (lf 12482953274) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 136905372803241) (lf 128655343566906)) (node (lf 5570256915) (lf 68723570860077) (lf 68727597867093) (lf 5570256915)) (node (lf 6509797401) (lf 128656552321162) (lf 3162443) (lf 6509797401)) (node (lf 129205167038635) (lf 136903762026649) (lf 12885426206) (lf 129205167038635))) (node (node (lf 13355835527) (lf 7852204085) (lf 129758144315562) (lf 786499)) (node (lf 100615582834835) (lf 139101174472861) (lf 66528238829624) (lf 100615582834835)) (node (lf 1417385) (lf 43985767317518) (lf 3285391) (lf 1417385)) (node (lf 15906218155) (lf 16980353229) (lf 12483584058) (lf 15906218155))) (node (node (lf 11476885643) (lf 12282380438) (lf 139104396091565) (lf 827488)) (node (lf 10404098780955983101962) (lf 1581232) (lf 139104597410012) (lf 10404098780955983101962)) (node (lf 100617059377319) (lf 1728595) (lf 131951059927056) (lf 100617059377319)) (node (lf 792729753094504590) (lf 893029) (lf 105564793733166) (lf 792729753094504590))) (node (node (lf 96216999387275) (lf 32989308665898) (lf 132506990739632) (lf 131957099724906)) (node (lf 990895282651824268) (lf 13423403142) (lf 3227941) (lf 990895282651824268)) (node (lf 7046766631) (lf 48934106488855) (lf 102265050841116) (lf 7046766631)) (node (lf 106114751783081) (lf 127008761233574) (lf 12214517814) (lf 106114751783081)))) (node (node (node (lf 1335435) (lf 3959873587) (lf 9150634525732254580904) (lf 12885450816)) (node (lf 12013723795) (lf 106115557187757) (lf 139104933028021) (lf 12013723795)) (node (lf 6509764625) (lf 7315529805) (lf 3293523) (lf 6509764625)) (node (lf 129205167022219) (lf 1810587) (lf 786462) (lf 129205167022219))) (node (node (lf 84122371432583) (lf 16443220149) (lf 68726792478765) (lf 1876046)) (node (lf 1253401) (lf 9298023808194401697948) (lf 16712106216) (lf 1253401)) (node (lf 1876141) (lf 53331750412365) (lf 3219847) (lf 1876141)) (node (lf 15906349229) (lf 139103053652125) (lf 704547) (lf 15906349229))) (node (node (lf 112710479093899) (lf 66524279136309) (lf 9298240007368016167084) (lf 16107044960)) (node (lf 102814874558603) (lf 680003) (lf 3162371) (lf 102814874558603)) (node (lf 127005875314855) (lf 14228807826) (lf 10939990040) (lf 127005875314855)) (node (lf 96218677297294) (lf 1941733) (lf 11677728814) (lf 96218677297294))) (node (node (lf 95667176464518) (lf 103916399648939) (lf 7852417075) (lf 95667176464518)) (node (lf 17044175241230) (lf 13490512009) (lf 3260711) (lf 17044175241230)) (node (lf 15637749927) (lf 47834259308566) (lf 10469769244) (lf 15637749927)) (node (lf 132504104607919) (lf 62129454243881) (lf 126456051843126) (lf 132504104607919)))) (node (node (node (lf 1543626759) (lf 100617462112403) (lf 58830516477995) (lf 12885729344)) (node (lf 117108525703317) (lf 139100906021045) (lf 1135043461982748852) (lf 117108525703317)) (node (lf 352291) (lf 14832771277) (lf 3162467) (lf 352291)) (node (lf 1417261) (lf 68725987057749) (lf 15704342558) (lf 1417261))) (node (node (lf 5033287691) (lf 31339772796951) (lf 110016382146554406048989228) (lf 786518)) (node (lf 118757524684948) (lf 35738222010417) (lf 68727329366109) (lf 118757524684948)) (node (lf 30239724216359) (lf 62127843434513) (lf 10939924496) (lf 30239724216359)) (node (lf 26941189349415) (lf 1859683) (lf 1876003) (lf 26941189349415))) (node (node (lf 1171471) (lf 66524816023605) (lf 1974385) (lf 15705350250)) (node (lf 12550627467) (lf 1745097) (lf 3293443) (lf 12550627467)) (node (lf 127005338427527) (lf 6241853525) (lf 10201333784) (lf 127005338427527)) (node (lf 62125695688745) (lf 57181517660230) (lf 128654538260526) (lf 62125695688745))) (node (node (lf 97316510998665) (lf 103366643761306) (lf 7785300018) (lf 97316510998665)) (node (lf 6509813789) (lf 14564270217) (lf 3277113) (lf 6509813789)) (node (lf 58827026571307) (lf 53332287348809) (lf 131951865233436) (lf 58827026571307)) (node (lf 132503030833297) (lf 108807751456828358694338600) (lf 105565599039546) (lf 132503030833297)))) (node (node (node (lf 11208302727) (lf 837768498751226002) (lf 58830449360938) (lf 131954281152576)) (node (lf 47830836371463) (lf 106115557138589) (lf 66528306077753) (lf 47830836371463)) (node (lf 1466531) (lf 14832738445) (lf 3342697) (lf 1466531)) (node (lf 7315365933) (lf 12839366271999003951132) (lf 11677319203) (lf 7315365933))) (node (node (lf 10403029131) (lf 30790016876566) (lf 132507057873069) (lf 15704342614)) (node (lf 1269787) (lf 35738154893360) (lf 68727262117948) (lf 1269787)) (node (lf 56628003266567) (lf 132505178579089) (lf 105562780467216) (lf 56628003266567)) (node (lf 26391433494542) (lf 128658163130530) (lf 16107462768) (lf 26391433494542))) (node (node (lf 43432789794827) (lf 1531963) (lf 62129386946608) (lf 128658296356966)) (node (lf 846763051944411276) (lf 1630279) (lf 3162395) (lf 846763051944411276)) (node (lf 8486322021408760414342) (lf 16443449557) (lf 10469228572) (lf 8486322021408760414342)) (node (lf 62126769446953) (lf 128108608643239) (lf 102266795671606) (lf 62126769446953))) (node (node (lf 936845489248239752) (lf 35738222026797) (lf 8121131093) (lf 936845489248239752)) (node (lf 4362330129) (lf 58829174300683) (lf 3227973) (lf 4362330129)) (node (lf 90067113590792198824411146) (lf 66526426882073) (lf 1335326) (lf 90067113590792198824411146)) (node (lf 132504104607889) (lf 132506789404841) (lf 12483035194) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 132506789159081) (lf 131953878499386)) (node (lf 10403094675) (lf 68723839311917) (lf 68727597867061) (lf 10403094675)) (node (lf 4362313745) (lf 1679437) (lf 3244363) (lf 4362313745)) (node (lf 102816082649227) (lf 136903761928345) (lf 548894) (lf 102816082649227))) (node (node (lf 11208417415) (lf 12685058227) (lf 129207784521898) (lf 1876035)) (node (lf 100615582834823) (lf 139100905971869) (lf 66527433523256) (lf 100615582834823)) (node (lf 1482921) (lf 43985767284750) (lf 3342709) (lf 1482921)) (node (lf 12685025453) (lf 14832738461) (lf 12885426211) (lf 12685025453))) (node (node (lf 13624500363) (lf 12282282134) (lf 132507057627309) (lf 1876064)) (node (lf 10404224881745549475850) (lf 12953551024) (lf 139104597409980) (lf 10404224881745549475850)) (node (lf 96218610196615) (lf 5839167571) (lf 138548129792016) (lf 96218610196615)) (node (lf 96768768688294) (lf 958565) (lf 11677491246) (lf 96768768688294))) (node (node (lf 96216999387271) (lf 32989308665882) (lf 132506990543024) (lf 136355146301546)) (node (lf 2080595983) (lf 7047159881) (lf 3309861) (lf 2080595983)) (node (lf 3825606697) (lf 48384350765126) (lf 105563585773596) (lf 3825606697)) (node (lf 97318524493969) (lf 1908841) (lf 12214599734) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 9150666052578913616040) (lf 12885540928)) (node (lf 12013756563) (lf 106115557187741) (lf 136905641074869) (lf 12013756563)) (node (lf 6510092313) (lf 7315628109) (lf 3244381) (lf 6510092313)) (node (lf 6862972516324592599178) (lf 1663131) (lf 827422) (lf 6862972516324592599178))) (node (node (lf 92919001391241) (lf 16443154581) (lf 68727060930637) (lf 15704342606)) (node (lf 119307280507029) (lf 9298023808194401632412) (lf 16712106200) (lf 119307280507029)) (node (lf 1876149) (lf 53331750412361) (lf 83572547584016) (lf 1876149)) (node (lf 15906218125) (lf 6510321753) (lf 1335382) (lf 15906218125))) (node (node (lf 95118293082253) (lf 35737953558569) (lf 8855504637150434525356) (lf 16643981408)) (node (lf 10537361547) (lf 811075) (lf 3187075) (lf 10537361547)) (node (lf 127004935774343) (lf 1744981) (lf 100065759117336) (lf 127004935774343)) (node (lf 1450033) (lf 2007269) (lf 11677769774) (lf 1450033))) (node (node (lf 97316511015053) (lf 102816351084699) (lf 6644457523) (lf 97316511015053)) (node (lf 2080612377) (lf 14564335817) (lf 3309863) (lf 2080612377)) (node (lf 15637815465) (lf 1777753) (lf 15369207836) (lf 15637815465)) (node (lf 132503030849681) (lf 66528037642313) (lf 128655075131446) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 102816485367955) (lf 59380809351242) (lf 15369502784)) (node (lf 1237015) (lf 103916399599773) (lf 1117027413064843444) (lf 1237015)) (node (lf 811043) (lf 15906513101) (lf 3309923) (lf 811043)) (node (lf 3288703019) (lf 68725987057741) (lf 16107044894) (lf 3288703019))) (node (node (lf 2885902347) (lf 30239992635415) (lf 110016824868412175078228012) (lf 827478)) (node (lf 972861642219094152) (lf 4362575929) (lf 68727329366077) (lf 972861642219094152)) (node (lf 56628003282983) (lf 62128917192781) (lf 95667175669776) (lf 56628003282983)) (node (lf 26941189316623) (lf 7181492323) (lf 15435874339) (lf 26941189316623))) (node (node (lf 25840603766799) (lf 66524816023593) (lf 62129655578704) (lf 16108003440)) (node (lf 1286173) (lf 1876169) (lf 3326211) (lf 1286173)) (node (lf 127005875298439) (lf 7852499029) (lf 15369175064) (lf 127005875298439)) (node (lf 35737416622097) (lf 57181517660198) (lf 131953073193006) (lf 35737416622097))) (node (node (lf 792713258540826760) (lf 102816283967642) (lf 6577340466) (lf 792713258540826760)) (node (lf 2080579601) (lf 15638012041) (lf 3244349) (lf 2080579601)) (node (lf 32438747488267) (lf 66526963769431) (lf 136349911810076) (lf 32438747488267)) (node (lf 106114751733905) (lf 108807751488355205353373736) (lf 12482797626) (lf 106114751733905)))) (node (node (node (lf 13355786375) (lf 1482805) (lf 130307900137643) (lf 136352327729216)) (node (lf 47832447049751) (lf 139101174472885) (lf 66527500640313) (lf 47832447049751)) (node (lf 1859747) (lf 15906480269) (lf 3244397) (lf 1859747)) (node (lf 11879686315) (lf 12839492372788570325020) (lf 11678277678) (lf 11879686315))) (node (node (lf 11476770955) (lf 30239925518358) (lf 139104127639757) (lf 16107044950)) (node (lf 32437673631771) (lf 12953551024) (lf 68726725247036) (lf 32437673631771)) (node (lf 56628540137479) (lf 132505178546321) (lf 9664315408) (lf 56628540137479)) (node (lf 25841342136334) (lf 1876069) (lf 16644333688) (lf 25841342136334))) (node (node (lf 25840603750407) (lf 33539064487963) (lf 132507057856721) (lf 131956831289446)) (node (lf 990878240020267148) (lf 47834058006599) (lf 3244315) (lf 990878240020267148)) (node (lf 1384489) (lf 16443482325) (lf 10940022812) (lf 1384489)) (node (lf 106114751783085) (lf 127558852821190) (lf 105565330604086) (lf 106114751783085))) (node (node (lf 1812127763) (lf 35738222026781) (lf 8121131061) (lf 1812127763)) (node (lf 6509813777) (lf 12175328511995280900106) (lf 3260741) (lf 6509813777)) (node (lf 102816082665643) (lf 66526963769429) (lf 11677319198) (lf 102816082665643)) (node (lf 8855301943827497320616) (lf 136904835915977) (lf 12483076154) (lf 8855301943827497320616))))) (node (node (node (node (lf 1335431) (lf 3959857203) (lf 136904835670185) (lf 136351925076026)) (node (lf 12013707411) (lf 95507501207548606221221916) (lf 112434676557187076642734132) (lf 12013707411)) (node (lf 6509797393) (lf 6241755211) (lf 3342667) (lf 6509797393)) (node (lf 129205167055019) (lf 136354006204616) (lf 639006) (lf 129205167055019))) (node (node (lf 13355901063) (lf 12148170901) (lf 1941613) (lf 704590)) (node (lf 83573018345606) (lf 139100905906333) (lf 136905641238745) (lf 83573018345606)) (node (lf 1876137) (lf 43435675926542) (lf 3252619) (lf 1876137)) (node (lf 15906250925) (lf 16980353181) (lf 12886237248) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 139104127393965) (lf 15435874400)) (node (lf 102814874558611) (lf 581699) (lf 139104597278908) (lf 102814874558611)) (node (lf 127005338443943) (lf 5839151123) (lf 85772107743256) (lf 127005338443943)) (node (lf 96768768688270) (lf 1876195) (lf 11677581358) (lf 96768768688270))) (node (node (lf 783705509597364358) (lf 32989308600346) (lf 132506722107568) (lf 783705509597364358)) (node (lf 2080563215) (lf 14564270279) (lf 3326245) (lf 2080563215)) (node (lf 11879653543) (lf 48384350765078) (lf 10469621788) (lf 11879653543)) (node (lf 132503030849705) (lf 66528037642343) (lf 12214640694) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 3959840787) (lf 1925227) (lf 12885606464)) (node (lf 86321931657363) (lf 139101174472891) (lf 139104664330421) (lf 86321931657363)) (node (lf 6510092305) (lf 14027432139) (lf 3342685) (lf 6510092305)) (node (lf 8633859947400709554314) (lf 120960373571738) (lf 1875998) (lf 8633859947400709554314))) (node (node (lf 110511187435657) (lf 1499191) (lf 68727060930605) (lf 16107044942)) (node (lf 119307280490633) (lf 9298010295745849426076) (lf 16712007896) (lf 119307280490633)) (node (lf 1026919682631073954) (lf 62128917192783) (lf 85771570872336) (lf 1026919682631073954)) (node (lf 8707709976289488486540) (lf 6510321745) (lf 786467) (lf 8707709976289488486540))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 9298226494919463764140) (lf 16912449632)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 3195139) (lf 12550643867)) (node (lf 100617059360903) (lf 6241820755) (lf 105563317338136) (lf 100617059360903)) (node (lf 35737416622125) (lf 1892455) (lf 15369355310) (lf 35737416622125))) (node (node (lf 114908697059469) (lf 103366643826858) (lf 7785431122) (lf 114908697059469)) (node (lf 2080612369) (lf 15638077641) (lf 3326251) (lf 2080612369)) (node (lf 1400875) (lf 53332287348821) (lf 126454307012636) (lf 1400875)) (node (lf 106114751766673) (lf 66528037642281) (lf 136351656640566) (lf 106114751766673)))) (node (node (node (lf 2617434119) (lf 102816619585683) (lf 59380809351210) (lf 126456722931776)) (node (lf 47830836371475) (lf 139100906021037) (lf 1135041811574325428) (lf 47830836371475)) (node (lf 1368227) (lf 14027432077) (lf 3342691) (lf 1368227)) (node (lf 7315234859) (lf 53332555702301) (lf 16643981342) (lf 7315234859))) (node (node (lf 5033385995) (lf 30790016974886) (lf 139104396091627) (lf 1876054)) (node (lf 118757524684936) (lf 4362575921) (lf 68727262249052) (lf 118757524684936)) (node (lf 30239724199943) (lf 62128917192777) (lf 100065222246416) (lf 30239724199943)) (node (lf 26391433527334) (lf 106993846205060452603936802) (lf 15436374118) (lf 26391433527334))) (node (node (lf 43433863553039) (lf 66524279021593) (lf 62129655578672) (lf 16644874360)) (node (lf 4093878299) (lf 1876173) (lf 3350935) (lf 4093878299)) (node (lf 6715398561535624495238) (lf 16443416787) (lf 131951596797976) (lf 6715398561535624495238)) (node (lf 62126769446959) (lf 57181517430822) (lf 136351119769646) (lf 62126769446959))) (node (node (lf 936845489248256140) (lf 1548349) (lf 2007157) (lf 936845489248256140)) (node (lf 4362330137) (lf 1663051) (lf 3350935) (lf 4362330137)) (node (lf 58827831894059) (lf 53332287348761) (lf 138548935098396) (lf 58827831894059)) (node (lf 132504104607913) (lf 136905372803303) (lf 12482887738) (lf 132504104607913)))) (node (node (node (lf 10134610055) (lf 3825639475) (lf 129758144512202) (lf 138551351017536)) (node (lf 47832446984199) (lf 106115557073053) (lf 66528238960728) (lf 47832446984199)) (node (lf 10773348927599370633250) (lf 44535523139655) (lf 3309933) (lf 10773348927599370633250)) (node (lf 12684992683) (lf 16980353237) (lf 12214255651) (lf 12684992683))) (node (node (lf 10403045515) (lf 100617327796375) (lf 139104127639725) (lf 16643981398)) (node (lf 32437673615379) (lf 1581244) (lf 139104664527069) (lf 32437673615379)) (node (lf 88858040197222780681601030) (lf 131955422757064) (lf 9664380944) (lf 88858040197222780681601030)) (node (lf 97318524510375) (lf 827491) (lf 16912769148) (lf 97318524510375))) (node (node (lf 43432789794823) (lf 33539064422427) (lf 132507057856689) (lf 136354877866086)) (node (lf 990895282651873428) (lf 56630687948871) (lf 3178789) (lf 990895282651873428)) (node (lf 3288670247) (lf 16443416725) (lf 95667980976156) (lf 3288670247)) (node (lf 97318524526737) (lf 127558852821158) (lf 12214362166) (lf 97318524526737))) (node (node (lf 5570224147) (lf 68723839311931) (lf 8389566549) (lf 5570224147)) (node (lf 6510092319) (lf 15772262603) (lf 3293509) (lf 6510092319)) (node (lf 129204361732267) (lf 66526963769417) (lf 12214255646) (lf 129204361732267)) (node (lf 8855234388183685070992) (lf 136904835915945) (lf 15369453626) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8221ac3c30869 0xbb416c4667865e 0x19ae02080668cd3 0x19a2336c3e7093d) (w 0x61c0e5466f861e 0x2940a782448ce3 0x15f40c385808ce7 0x19de04a82428ceb)) (q (w 0x160433cc1770371 0x3ec2a0467b8afa 0x9fc15d467d81fe 0x121414084b88cff) (w 0x67c0d184c48d03 0x1a1621b84608d07 0xb3c286852709f5 0xa34304439b8736))) (q (q (w 0xa642f946098c3e 0x8f2304c6090546 0x7dc161468784c2 0x17ec14c864e8d13) (w 0x1a362df800e8d17 0x3a2d3c5a7001d 0x168c00745b18b62 0xb3c26b85008b47)) (q (w 0x69c160468f89ce 0x130a348c2a10992 0x2a2349c3cb079a 0x168400740a98112) (w 0x1a560ee82c08b43 0x183c2f1824f0c7d 0x91e0a882468d2f 0x8f21d1c3a305b1)))) (q (q (q (w 0x5b425546998416 0x1844127864c8d37 0x14ac270469d8bca 0x4ba270c11f09e2) (w 0xb3a278c6370b5a 0xf3426245ad89f2 0x16fc09746378796 0x135c27345bf8cb2)) (q (w 0x34c13944d7823e 0xaf40ce826e89cf 0x10c137469f8516 0xa3c13946a184e2) (w 0x1a960c381c48d47 0x992353c1eb0579 0x110423246a98416 0x1ab611282408d57))) (q (q (w 0x3a357c1510395 0x16a4007459d8b3a 0x1ac61da85928b53 0x372359c3b50c91) (w 0x45c0ac46b5874a 0x1ade0b5846682b3 0x119423182ef0815 0x1aee114821a8d73)) (q (w 0x1af61e483cd0955 0x1afe05182170485 0x1b0617682f108cd 0x1b0e2e483750bad) (w 0x1b160cf81ab0845 0x1b1e1e5831508a1 0xf601e804100e9 0x12ea364c42708c5))))) (q (q (q (q (w 0xf2c22746cb88f2 0x1b3e29484ca8d9b 0x1b4608f800109be 0x165a0b9c17302f2) (w 0x20bcc59908f2 0x642265c4cd0996 0x82c11c44cd833a 0x1b5609c83d88da7)) (q (w 0xee608e83c70771 0x108236bc399096d 0x11dc23846d9886e 0x1b7612785828db7) (w 0x137a1cfc39f0745 0xe8e08f85090a52 0xd2a284c2290929 0x109c26446df86ae))) (q (q (w 0x1b8e1fc84608dc3 0x140a372c35d0991 0x10a425e45038a52 0x1ba621484588dcf) (w 0x802375c35905b1 0xf9425746ed8252 0x1bc60b684ae8ddf 0xb0a2a5c54b001d)) (q (w 0x1b3c27c46f3839a 0x1b4227cc2cf0002 0x4dc367c2050412 0x486090800e8deb) (w 0x130a347c68f023d 0xb9c17146f786b6 0x1bee10982428df3 0x113a37ec4790945)))) (q (q (q (w 0x7dc231444f8632 0x1c0621484148dff 0x119a381c3f708cd 0x69c227470587ca) (w 0x9ba383c46708c2 0x107a384c2290456 0xcdc22a470b887a 0xcbc22a433787d2)) (q (w 0x1c3e0fa82c28e1b 0x912388c2a3057d 0xa3415f47138292 0x140628082ce8e2b) (w 0xf4a38bc3b30849 0x1c6e2ea871987ce 0xaf238ec09d06d1 0xcbc22c471f83ee))) (q (q (w 0x90c01281588e43 0x7ec16147238482 0x3f42e185350e4b 0xffc257472781fe) (w 0xffc0a583de8e53 0x13ee27d82ce8e57 0xf741ef802905c5 0x5bc17b84228e5b)) (q (w 0x1cc60b584088e5f 0x119227fc4ff059d 0x58c1fa47338676 0x8e239ac3d307b2) (w 0x1c6c2e84737813a 0x1ce626185d88e37 0x199a39dc3910761 0xfdc230473d85be)))))) (q (q (q (q (q (w 0x90c01282408e7f 0x86e08d821a8e83 0x12420abc11702ad 0xf3424a4491879a) (w 0x125e1e68496892b 0x8621ddc11d0775 0x4640c642198236 0x64608c8190831b)) (q (w 0x56a0c7c119031d 0xf34249415b822e 0x11361e5844c8927 0x1032204c3c90811) (w 0xf2c228440d8792 0x11261e5844888a3 0x102a225c3cb0895 0x46c35d440b8792))) (q (q (w 0x133608c84cc8d77 0xfc2284c3cd0a11 0xb2417e43f18782 0xfce1e083f285fb) (w 0x121a1fac3c107e9 0x44409f4487878a 0x10ce1e18432827f 0x5ea1a4c2cb0691)) (q (w 0x4440a0417b8226 0xede08a83b68283 0x5ca389c0a50e25 0x134c00041138226) (w 0x134e26a800082e7 0x2267c4cf0001 0x137c08f400189a2 0x1356271811e89a3)))) (q (q (q (w 0xb3a08fc4e5023d 0x14a428942cf89fa 0x136e29484da89bf 0x2267c52b099d) (w 0x149c26a40018a4e 0x138e29384fa89ab 0xb3a272c52309d5 0x144426c42cf8a46)) (q (w 0x13ae288850a89b3 0x13fa0b9c51102e5 0x13dc27744fb8a22 0x134e27b84d289df) (w 0x3a08bc117001d 0x464007411d823a 0x46e08d800e8233 0x3a27bc57b001d))) (q (q (w 0x16ec00744fd8b6e 0x142e2ae800e89ff 0x3a288c5bd001d 0x14cc00745138b72) (w 0x1e003812e801f 0x4ba005c00b025d 0xb341db400d801a 0xf1c1dd412f877e)) (q (w 0xd5e1ab8508859b 0xede00580070235 0x1b321ddc043031d 0xefe2308467034e) (w 0x14262e987010ba9 0x2c00680070b39 0x12ac1ed82408a47 0x14a61fb87068a4f))))) (q (q (q (q (w 0x107a295c6f308b1 0xa642634533884e 0xfbc0cc868e8abb 0x116425c868107da) (w 0x8408b457b88aa 0x16e610186768b6f 0x146a2ddc4fb0a31 0x13ec28f45bd89a6)) (q (w 0x1a3a33bc19b0866 0x116a340c42f085a 0x126c347c2c3039a 0xafc0d281fe8937) (w 0x126c25241ff8586 0xa2c160449b893e 0x11523a1c1f10e0f 0x11dc25647458852))) (q (q (w 0x11dc23c87388e8f 0x148e2e785228e73 0xec23a4c05f09f1 0xeac16c474b865e) (w 0x1d3626483a98752 0x128237bc3590ded 0x5961f7845b02ca 0x10ca3a7c429096d)) (q (w 0x8a413847518a3a 0x1d56393857c8ea7 0x11c23abc3b308e1 0xbbc2314759825e) (w 0x4c193475b88ca 0xb123aec2e106d2 0xc1c19042c58546 0x4c26943098612)))) (q (q (q (w 0x1d7e19283210066 0x1d7a3b0c2db07b9 0xb741b28369068e 0xe74286850f09c6) (w 0x39e073857c873b 0x12e2181c3110605 0x10bc286c4590332 0x4bc238821f023e)) (q (w 0x127c1f684fb0a2a 0x143e23c86fd02ca 0x1d8e22a84b3093d 0x17142e6840f0a1d) (w 0x664143450f8b36 0x12e42bd82b90442 0x10a422c84790dfa 0x17142e6850f0ba6))) (q (q (w 0x13d41f385d50b36 0xe4c3b183ed09c6 0x17142e68399072a 0x148a143c5d5065e) (w 0xb0c14e84e383ea 0x170c29a8691057e 0x170a27ac109020e 0x11640e682b9058a)) (q (w 0x13d42af839d061a 0xe442cd85c50b9a 0xe72162c5d9065e 0x166c2e285cd09ea) (w 0x148a1cec5d90722 0x1ce4263843f054a 0x17041f0814b08ee 0x39c1b3846b0472))))))) (q (q (q (q (q (q (w 0xc242af832305b6 0xe741c88397060e 0xb1425184a507ca 0xa1c2ea85d9065e) (w 0x175c2e486c30eaa 0x39c23483668613 0xc341838323082a 0xcbc16284a3073a)) (q (w 0x17542e883090ba6 0x17243618755050e 0x11a41b240e78bae 0xf3c16f866d0e36) (w 0x1b0c2e485d701ce 0x1702073c7550baa 0x11cc10182330486 0xd541b384a3012a))) (q (q (w 0x172436180e7069e 0xbfc20f40e78bae 0xcc17e42338872 0x1752019c3250642) (w 0x1b0c073874b0eaa 0x34c180838e81cf 0xf8c17483de850f 0xba60678270858b)) (q (w 0x862183c05b09f1 0x9d41398309844a 0xbb4178868486ab 0xe760658272872f) (w 0xf943b044158316 0x13d616f836888d3 0x128a287c18304e5 0x39c2e5457b88ee)))) (q (q (q (w 0x17060e686c881cf 0xb622ebc16f04c5 0x12aa1d2c3a50742 0x16ec1f9469188ee) (w 0xf74014815687e7 0x14a42ea402987be 0x14a62e78329065e 0xb622ddc401095d)) (q (w 0x25c1b546c385fe 0x100416c4097868e 0xcb419583068d93 0xd941908327068a) (w 0xc1e16f875d012e 0xec238dc3f7095d 0x1a3a39cc39306de 0xcbc07f85c30dde))) (q (q (w 0x15f42e5871b0baa 0xb9c396468f81ce 0xe0c16c42e787ba 0x1c9c2e5475d870a) (w 0xa7c14d84e28ec3 0x3f429a82bf0586 0x1d2c2e183990abe 0xdb43b085d501fe)) (q (w 0x17642be85cb0d1e 0xdbc02d874889c7 0xb7c04b8307064e 0xca183c32b065a) (w 0x68c2828451060a 0x17c20f84250002 0x1cf419282f700b6 0x25c3aa85d5065e))))) (q (q (q (q (w 0x17441dc85c905be 0x172c2cd85c509c6 0x19a202fc40f0afa 0x12b2189c3590626) (w 0x1b1426444e3892e 0x1c442e14505887e 0x14d607980ff0abe 0x109c334c6ef08a9)) (q (w 0x15f429a85ca8d1f 0x3cc2af405f80be 0x16ec3964535874e 0x10a4334474987ee) (w 0x1d242ea832f0cd3 0xb9a3aac0e70bb2 0x1d54073876187ee 0x170a3aac5d3059a))) (q (q (w 0x14ae19780ff0a56 0x174c3aa85d50852 0xb7c2e447558bb2 0x39c25783e507a6) (w 0x11c23b1c5d1076a 0x135c0bd8481040e 0x5ee2cd85cd09de 0x14041c9847f096d)) (q (w 0x11640ca83eb02f6 0xbe419b841708aa 0x1424197842905f6 0xed42e285cd0baa) (w 0x1744393817b8ba6 0x15f42e585d90eaa 0xc1c190419580be 0x1bbc1e9420785be)))) (q (q (q (w 0x1c6c3b1430785be 0x1a3c264433781ce 0x3fc2af85c30546 0x175419780e701e6) (w 0x17c2e98195066e 0x132219bc5cb0afa 0x170c2af84270546 0xfae07f80f30a56)) (q (w 0x175223fc48b0955 0xfae073876107d6 0x5c09f817309d9 0x1c741b482fb02c6) (w 0x81c1e983d9012e 0x166c2e285cd05be 0x17442e4813f876a 0x65419b836d07d6))) (q (q (w 0x174c166857d0b96 0x19a42ea419580be 0xb3407385290e92 0x1cd219bc5d90ba6) (w 0xdcc1b784fb0a32 0xb7c103813f05f2 0xed42cd85c50b9a 0x5ec229813f8b92)) (q (w 0x39c24c83370ba2 0xec20bdc5d90ba6 0xdb41c880e70a52 0x17443a5813e840f) (w 0x12640bd836d040e 0x14d41c885d301ce 0x15f42e5805f032a 0x39e17f870a80bf)))))) (q (q (q (q (q (w 0x4fe2458293098d 0x5ee139808d0431 0xbdc299419584de 0xcde1948702840f) (w 0xfae148821104e1 0x1322276c22b092d 0x12ba277c43f054e 0xb405b45098806)) (q (w 0x14a601386f88a33 0x1d2295c3910979 0x10e416c4533809a 0x157e0d1818c8a6b) (w 0x5622cdc48d0959 0xb620acc40307ee 0x8ac13845c58912 0x1bdc1c345cd8452))) (q (q (w 0x135a1c3c437072e 0x8e20ecc1d903b6 0x93408f41db88d6 0xe5c37b82d888d7) (w 0x80c1204397886e 0x17e02f85c68ba3 0x12a22e3c48b0959 0x174e26184a98626)) (q (w 0x12ac2eac35b092d 0x121424186808bb3 0x1a3e0c282728cd3 0x9d237bc16f0371) (w 0xfbc34046f9830e 0x304269470b87da 0x88c25d4727817e 0x1aae19d86aa8e6b)))) (q (q (q (w 0x17a4006800b0b41 0x1d2606782728b43 0x16823aac1eb0389 0x1940e445a1800e) (w 0x1d8e0c480468ec3 0x9ca3b2c1ed038d 0x8942634767830e 0x72426681ca8ed3)) (q (w 0x1dae0f681c8899b 0xafa2d0c5e90b41 0x31c06f476d8536 0xa6c2d0476f8532) (w 0x2140714771853e 0x234137408581c2 0x41c2ad408d84e6 0x1dd610584708ee7))) (q (q (w 0x1dde09181e10d71 0xac2187c30f0681 0x22c08d42b1844a 0xd560c283548ef3) (w 0x72a3bdc1510489 0x55a3bec119022e 0x55e1ee83e302d6 0x6da3bfc20b046d)) (q (w 0x157c20f478182ee 0x86c121455f884a 0x4ec09a86d08f07 0x1e1635e8656826b) (w 0x8e010802307c5 0x17423c3c3e508ad 0x6dc13185d18262 0x1c1619487048f13))))) (q (q (q (q (w 0xa06102828104c5 0x14d2223c4470991 0xed423845358d82 0x108418884248f17) (w 0x15c03085308623 0x161c02a853c8f1b 0xb7c19240558f1a 0x1e3e04e83668f1b)) (q (w 0x18442c180fd0a75 0x1e4e21d84208f23 0x18323cac32f0645 0x115422b832f03ae) (w 0x1e66084855a8f2f 0x160a3cdc27f04c5 0xeda3cec60d00c2 0x168a3cfc1e303ba))) (q (q (w 0x1e862ff800b000e 0x1c08c81170389 0x163c00547a38016 0x1e9e2c780068f4b) (w 0x1e963d387a509ed 0x71c0e2803f0b6d 0x9cc068817d0b6f 0x343d047a782fa)) (q (w 0x1ea604685b68f43 0x9ca3d1c00d0f45 0x343d247a98f52 0xd7424a47a58b1e) (w 0x169a3d5c4c9098a 0x1854003800b001a 0x119c18a86cc8f5b 0xb1417147af88c6)))) (q (q (q (w 0x124c37284948f63 0xcc419c862e8927 0x125621b84628673 0x1132317c289057d) (w 0x61c212444d8632 0x131422684c68dcb 0x1e940a28760889b 0x5160be81850232)) (q (w 0x7140328063022d 0x13da0a2c145038e 0xcfa3d9c06500c6 0xcfe18a82ef08ba) (w 0x1ed600f80250391 0x91412087b78ef2 0x79c0f087a48f73 0x1ef61cf84c88f77))) (q (q (w 0x1cc23c9c17f0f25 0x1efe25584ad05e2 0xd6c1698731095d 0x9c2398c7bf092e) (w 0x8a411587090086 0x7cc0fc87a48f83 0x1d2614c87488f87 0x1e923e2c28f0579)) (q (w 0x1184233844302ce 0x1f261fb84628f8f 0x162c3b9c7730a61 0xcf422184c9074e) (w 0x1f2c0d2875a8f97 0x41429847cb8886 0x4242c541058ab6 0xa9c150855b0b06)))))))) (q (q (q (q (q (q (q (w 0x110c2c787cb0f7a 0x122c14984c48f97 0x119c200839e8f9b 0x12a23e7c13f0b1e) (w 0x11fa22ec58f08ba 0x1f3422e87cf08be 0x118222ec48b027e 0x142418984ab097e)) (q (w 0x1522254c4030b1e 0x11043ae84bf821a 0xa643cc47cd8b1e 0x12a43e684c90f9f) (w 0x160c0fb87c48953 0x100c257858b0952 0x131222ec45d0f4a 0x171c3d244a9886e))) (q (q (w 0x4042c147cd8a12 0x131c152829d0ab6 0x130c220875d0a92 0x1e941cf84a70b1e) (w 0x1f342c784030802 0x1f460bb8416894f 0x1eec2c8857d0d62 0x119c3e383df084e)) (q (w 0x1a142c982cd08c2 0x43c2c546858b02 0x7dc2988583021f 0x122425547bb8f86) (w 0x1eec231844105b2 0x1e9434282ed0b1e 0x11fc25387cd08ba 0xcf416c445d894e)))) (q (q (q (w 0x10e41fc82d8894f 0x1eee3e584648d0b 0xdb41ba84af0b2d 0xaac09482ac8f8f) (w 0xab61da83d88557 0xdee1ba837b0aa5 0xdec2ac83770c99 0x18cc1c0855086f7)) (q (w 0x15460f182c28703 0xdee1bd83810c7d 0xaf21c0c2290481 0x7122acc1dd0542) (w 0x22c10d40418082 0x1e923e5c2450482 0x7223e6c29f0536 0xc7402840418082))) (q (q (w 0x37c07184c90076 0xc8c39785928077 0x154198867b0372 0x1462be85310b0e) (w 0x1ebc255835b0a69 0x5ac0e44535895e 0x100c3d7467b82da 0x9cc0c287788e5f)) (q (w 0xe40dc47d384e2 0x1ce42d6850305fa 0x11641e0842d0592 0xc8c19282dd08b6) (w 0xb741f94039865e 0x14c2164c3c1058e 0xe2087c67d021e 0x116201cc32f0dd2))))) (q (q (q (q (w 0xcbc3a583910dc2 0x7dc0f885a085fb 0x16b624682d887e7 0x19f60f781f50b41) (w 0x2e23eac095016d 0x1f663ae87d78122 0x1e42227c3cb089d 0x341db4791821e)) (q (w 0x1a161e58684876f 0x1cba3dfc6bd0f7d 0xb7c164472f8246 0x1f6609687d88593) (w 0x1c2a340c3c30d01 0xf0c334470b8782 0x4d608881348787 0x1a6034800300d5))) (q (q (w 0xd52035c12b0eed 0x15c19243558012 0x15da334c2df0662 0x1e822bbc64f01e6) (w 0xed41ea47778bfe 0x1040d181908f43 0xb443664191838a 0x1b3616f83d685a3)) (q (w 0x118a0c8c19108c5 0xb323edc3c90796 0xb4420547dd82fe 0x10e02185b685a3) (w 0xb161ef82c50819 0x108420f80450319 0x102e0b387ca831b 0x103625582290485)))) (q (q (q (w 0x11423efc7cd057d 0x1442188c4210622 0x195c003800b001a 0x1ec63d883e28fc3) (w 0x1ea23f1c4790c81 0xe9c26347e5830e 0x1eee22187ba8fcf 0x1e8a3f4c3310bc1)) (q (w 0x12ba3f5c28b0512 0x22413847ed8bb2 0xeee1dd82708fdf 0x9ba3f8c4430991) (w 0x34c13a47f38346 0x195c23c86588feb 0x144423c868c8fef 0x1fdc003800b001a))) (q (q (w 0x2c006811c8a23 0xeda346c3c7000e 0x77438347f98422 0x1ff60f182bc8ff7) (w 0x128238cc3b50e31 0x54c1dc47ff87ce 0xa240fa87a49003 0x14c415f82c30516)) (q (w 0x41e0848583020e 0x9d43fc829504e5 0x201603281ca9007 0x201e0f781f50ff1) (w 0x2026121808904e9 0x524405c7f90485 0x19427b4149804a 0x203e3da84f6901b)))))) (q (q (q (q (q (w 0x91205ac0a50169 0x12ba408c021003e 0x712176c2ef05da 0x84424b481382da) (w 0x205e0a781ca902b 0x1082404c2171011 0x1eba40cc311034e 0x54412042d185a2)) (q (w 0x9140a587f89037 0x9ac15e481d8486 0x20860a587b0903f 0x1ca2411c4030fd9) (w 0x41c2ad45d98bb2 0x3442db4107851a 0x41e083858a8b6f 0x1fb2412c5d5095d))) (q (q (w 0xde424f482787fe 0x9c2414c6810e16 0x342a5482b8526 0x155400385550016) (w 0x2c00385128a97 0x912289c653001a 0x5f404645558286 0x3400381188ca7)) (q (w 0x2c00385a8905b 0x12aa2d4c62b001a 0x20be15e84c508be 0xa21f9c24107e5) (w 0x1e2c27e483187ee 0xfcc117820b1062 0x168c0f881170d1a 0x46436c851304de)))) (q (q (q (w 0xedc006800b000e 0x11dc1e6848b0d1a 0x7c438f86a7105e 0x5dc131422f857a) (w 0x148a2d1c20b07e7 0x1b6428985a30eaa 0x464147877704ee 0x2c00381170d1a)) (q (w 0xa8424c8785001a 0x1682291c22f053a 0x1c08b85230482 0x1e1400583b7001a) (w 0x8bc14e82a10932 0x12ac26086fe8a47 0x8be291822f0806 0x9ba291c33b05b1))) (q (q (w 0x4e43bf46a7851e 0x1c7e14784c48dff 0x2c00680070b61 0x3d407c85408eab) (w 0x1d563228754905f 0x2c006800709f9 0xa7415f48338ca2 0x20de1018722906b)) (q (w 0x20e62f781390cbd 0xc9a41dc08308e9 0x8ea41ec2df00c2 0xbdc38b483f813a) (w 0x210616f883d07b2 0x8f20a4c1490489 0x1142421c07d0412 0x88c08f431d863a))))) (q (q (q (q (w 0x45a1e2c3c502c2 0x9411587c10fde 0x114611482410486 0x18a4422c0610375) (w 0xe8424848478b16 0x2f42b580df074e 0x162c03080eb0176 0x254116822b0c52)) (q (w 0x12ea248c2290486 0x37c308839104fe 0x2ec05e856b057e 0x8ac23b806101d6) (w 0x193c2c58849845a 0x17ec31484910916 0x8a4121809508a2 0x1a7436944918b96))) (q (q (w 0x179434e82389097 0x8ac245820b057e 0x193a426c4910bca 0x2542c5884d1092) (w 0x18407548498b96 0x17ec13880bb0b16 0x172c11582291092 0x18ca424c629012a)) (q (w 0x8ac15f484d813a 0x128417283f0909f 0xb96326869d0946 0x122c3e483f70a69) (w 0x192c323851b05ca 0x73c0eb813909ae 0x6e40de81cd02be 0x4a42d786430c8a)))) (q (q (q (w 0x18442e58477043a 0x57e24885e5109e 0x1d62172c6990bc9 0x135c0b985170412) (w 0x5d40bb8171023e 0x8742d786430c46 0x4e409b813308ee 0x1e6a172c5e505ca)) (q (w 0x212c245864f0416 0x12442f285cb05ca 0xdea172c84f0c22 0x1a74251836d0166) (w 0x124411684770c9a 0x162a116c84f1092 0xa1408f817300b2 0x4cc09b81b50576))) (q (q (w 0x188c11c823b041a 0x115a0dac5af0c86 0x192c1f284d7085e 0x4bc41883df0a2e) (w 0x8c432384710766 0x190c0db81310272 0x172c10e81250b5e 0xc34219420d8bca)) (q (w 0x135c25d84b90a42 0x8340e781d70566 0x193c0af81b5049a 0x63c207822d0916) (w 0x17ec3e0870902de 0x4a42d7864305ca 0x17942e58477043a 0x57e42786110922))))))) (q (q (q (q (q (q (w 0x57c0dac84d0b15 0x15a20afc4910bca 0x196a106c6410fce 0x6ec33c85ed0272) (w 0xa1621487d0845b 0xb02172c1e90581 0x69c03b437b83de 0xe4c27d41ad835a)) (q (w 0x10ce23c84b887e3 0x1ea2248c1870e91 0xebc37344a18356 0xe541c985008a37) (w 0x172e18084248a43 0x9121f8c39507e1 0x14020aac155014a 0x854138469987da))) (q (q (w 0x5e00b81408e13 0x115c19a81970869 0x92c26b419788b6 0x12d4238433584a2) (w 0x10d61868434896b 0xc0403180490ec5 0x8c3d84763819a 0x1c3410387948f53)) (q (w 0xe8e1d183488f83 0x12aa3e8c0c10995 0x13543a847e787ee 0x183c07f86328ea3) (w 0x4c411e48498b12 0x213e14f84f0909b 0x1db40f181dd09e1 0xa6c42748518586)))) (q (q (q (w 0x3cc4288568909f 0x214642485890c66 0x1252429c7270a01 0x97411c485587f6) (w 0x121e1a8848684bb 0x100c42bc75d095d 0x189a220c44110b3 0x210c132485b80c2)) (q (w 0x8c40db48438412 0x1e6e3cd867f0463 0x1194360831905b1 0xecc23b87748633) (w 0x4bc24084708d83 0x134c0b98517023e 0x1b4c09b813300fa 0x8da240c20b0efe))) (q (q (w 0x8f242ec2510266 0x1f4242fc1bd01d2 0x218626887d1817e 0x217c14181370266) (w 0xa0613482630502 0x1d62379c6f30375 0x1c9c0b98517078a 0x1bcc09c81370902)) (q (w 0x5d435480bf10b6 0x82c140817702e2 0x188431a85ab0b12 0x1bce13b82be8903) (w 0x21442e485e30902 0x120642485f90c82 0x5d409b81330d9d 0x125431e475982e2))))) (q (q (q (q (w 0x7340eb83e510b7 0x4c00c81bb07ae 0x5d40b8811f02e6 0xfcc131823d0c76) (w 0x1bfc12682490416 0x16ac31a86211086 0x17242fc85e30272 0x217e307848110a2)) (q (w 0x218e2f1877f0bf1 0x98c432c1b30575 0x178c2fc88630416 0x183c34b88510b92) (w 0x11c4243847490c7 0x219e292812f090f 0x21a626884d709be 0x8da435c24d0492))) (q (q (w 0x98c0b8886b10ca 0x16ac31a820b07e6 0x21442e485e30bf2 0x218c24c84810962) (w 0xd2242fc60f10be 0x11c423a847b00fe 0x434050434989d6 0x5dc13487d100fa)) (q (w 0x136426f8349025e 0x217409b811f09a2 0x1bfc10582390efe 0x178c2d586350c42) (w 0x9ec31988510b92 0x183c2fc885f04f2 0x83203ec6970c7e 0x1fc050c47308ee)))) (q (q (q (w 0x6ec0ba801302e6 0x934159811f036e 0x4e4105877f047a 0x12c42d586350c42) (w 0x9f413c827b04ee 0xacc3c0886a80ff 0x436105827b046e 0xdc20c83a70dc1)) (q (w 0x5cc04180a0841b 0x4bc0bb8269041a 0x135c26f8525090e 0x4dc099811f09a2) (w 0x188403f820b021a 0x9dc25885ab0c6a 0x9f42b4827904f6 0x183c42f807d0932))) (q (q (w 0x21442e485e30bf2 0x2f42c4407d8902 0x1fe15e82a30ad2 0x7341f283e710b5) (w 0x4c00c81bb07ae 0x6607485888027 0x6dc03fc1cd00fd 0x1b42050c17704ce)) (q (w 0x5d40b8824b0026 0x98c42e8237047a 0x4e42d586350c42 0x210c050863b0416) (w 0x1fc0dd40138272 0x1fe105823d0032 0x47c097847d08e1 0x2fc2c440a18a2a)))))) (q (q (q (q (q (w 0x1fc09b80a102e6 0x98c42e817502e2 0x4c10586a907e6 0x17e42d586350c42) (w 0x120442885c90bc6 0x6ea009c63f00fa 0x1e54313407f839a 0x5bc21280a185ee)) (q (w 0x98c11e80190c76 0xee410586a907e6 0x18f42f183cf0272 0xd441d1410d845e) (w 0xecc23884750446 0x6ec0e980a1084a 0x1dfc421823d0032 0x18ec13285ab0c6a))) (q (q (w 0x98c0b8816f07e6 0xf9425540198416 0x20c0b9851f032e 0xecc238847508ee) (w 0x18f425885ab0c42 0x109c3c340a1845e 0x6cc050842107be 0x5d400c8131026e)) (q (w 0x99431d826302de 0x43431c820b07e6 0x21442e485e30bf2 0x1204009822f0c7a) (w 0x5ca009c63300fa 0x1f200cc05d00b2 0x219a009c0130de6 0x10dc23240598a2e)))) (q (q (q (w 0x1f61ac831880bb 0x108a050c3b30db5 0x1b22086c19d034e 0x65e2328467088a) (w 0x65c0e9c33b094d 0x90402087b6832f 0x1762106c1510ef6 0x4340fe812502da)) (q (w 0x7f641b83f2821b 0x8be3df82290e61 0x1ef213cc0410f71 0xb343d4427b8eb6) (w 0xace19e86e284fb 0xc661fc833d08cd 0x1d321a4c48b0899 0xe1425742b38566))) (q (q (w 0x50c3e5435187fa 0xfe6377845a8747 0xcbc17e83fd86da 0x111604882a88833) (w 0x213a239c53508c5 0x212415f82c303ea 0x11f60be87ae88f7 0x3121cec1850739)) (q (w 0x9ca000c00109ba 0x121e0d580c58346 0x129e16f82ad0cc9 0xdaa26cc7e90a6d) (w 0x862163c2c70596 0xb7c36a44dd811e 0x7e4201847289d7 0x147e0c388048a2b))))) (q (q (q (q (w 0x156a292c2030e6d 0x6943e445358732 0xbfc3ae45378356 0x46c01580b48b57) (w 0x1afc256881506be 0x14f41978542816b 0x5bc38b43398672 0x20f40de83d905ee)) (q (w 0xf822e4c13905be 0xd7440a45d987fe 0x18d604382188c4f 0x1f9c257835b1029) (w 0x50c0e4435b87ee 0x2c416463983ca 0x9bc35081188c77 0x4e40dd46658e82))) (q (q (w 0x1b2614b87f28d2f 0x1b4614984510989 0x5ee09481a302f5 0x1b5609c82df0559) (w 0x118a1ddc3bb04dd 0x108236dc40303f2 0x143a370c68d0c76 0xdb4394450f852e)) (q (w 0x1bbe0eb87208dc7 0x109c364845d0b2a 0x1c861f287c68e2f 0x9ea062c2970189) (w 0xa5c0628273033a 0x1cc614b87f084f7 0x1cc239bc4410db5 0xe7a13dc27b0716)))) (q (q (q (w 0x4fe09f85c7070a 0xe3c022841d031d 0x9c42648357018a 0xe9c14c80cf098e) (w 0x101423340c58e92 0x11420e8302831f 0x131c26486df071e 0x1d241d38299019e)) (q (w 0x16540eb8418808b 0xd5e18084228607 0x2c1c2c1170481 0x2940a44405800e) (w 0x129c32f41498d7a 0xab42e586488833 0x4c432383b905be 0x10763228245103a))) (q (q (w 0x9d2253c2910ea5 0x13e2398c3b70c76 0x110c3aa47498656 0x652220c6450882) (w 0x1b443d544438306 0x7e435b82448da3 0x16543dd845c83f3 0x132235bc1cd03ae)) (q (w 0x1bdc139474d886e 0x12ec18586768ea7 0x1b2431d430b896e 0x5ec1db44b784de) (w 0x1b820bdc637096e 0x1d720bdc17b0886 0x37c06d84ad0636 0xc6e0488291094e))))))))) (q (q (q (q (q (q (q (q (w 0x110e1fb88250fcd 0x382253c18104e5 0x67403a44b7809a 0x20440038803009a) (w 0x19de1f5802b0e26 0xa5413981a101b5 0x129e14a84a68343 0x9c2364c6bd0635)) (q (w 0x33c14a81a109ba 0x13761ba86fc8343 0xa4e14982970e61 0xc3e3ad830f08c9) (w 0xf4370c16d0fd9 0x1af40c0800b005a 0x1cc61b680b68303 0x1a34005883109f9))) (q (q (w 0x12b23c0c007001a 0x1f643ae802f0b5a 0x1e1e04982d88b5b 0xa942d683ab098d) (w 0xa9c25b47ab8916 0x1d742dd82d8896f 0x38422280dc8b77 0x101c1db8722888b)) (q (w 0x37a203c6bd06a2 0x101c16c809306ba 0x1d7415484af095a 0x3721aec6bd0b5a) (w 0x2c21d0c3a10126 0x8fc05b47b78122 0xb641a882f50e46 0x1d7425784ad0912)))) (q (q (q (w 0xeac22342f58d7a 0xbd43e54447854e 0x1ee60948123088e 0x12bc25684070b89) (w 0x101e35e875d0b8e 0x5ae257816b0f95 0xee04882a50075 0x1f2c0058007022d)) (q (w 0x10120b5c6bd02d6 0x2b43c14405876e 0x1c4c090804b01ba 0xeac35e816b080a) (w 0x9140b480b08097 0x12c04780a3001a 0x1c00d87b68097 0x5a60528713048a))) (q (q (w 0x3240b5c11b0709 0x1af402545c5819a 0x12c3d5803a8097 0x1ee420381690b8a) (w 0x1f2a01dc3a70d7a 0x65c1c184af02b2 0xc8a025c6bd0252 0xfec2334337866e)) (q (w 0x1ede04880b28f07 0x20c3aa86e30f1d 0xd41398001052a 0x6e4323813702de) (w 0x188c2d786970376 0x274075856b04b6 0x191c01b83368dc7 0x20409b81390002))))) (q (q (q (q (w 0x75c11c883f0c96 0x3ac37181cd0572 0x33c314831b00c2 0x191431185af00be) (w 0x3c42b5864d04b6 0x3fc2f28633013a 0x1ad4056841c866f 0x60424b84ad0eba)) (q (w 0x16c425380490742 0x114067831b0cee 0x15ac19b86bf0c52 0x191432680f1021e) (w 0x1e0a022c0ff0c66 0x75c191864b0652 0xaec3aa8037039a 0xa5414880010c8e))) (q (q (w 0x20409b813904ee 0x80c075883f04e2 0x33c31480610472 0x17c2f2869d013a) (w 0x126412d86230b5e 0x3c42b58633008a 0xadc3a940ad81fe 0xde41cd433784ee)) (q (w 0x12e4251830d06a6 0x6e423c86cb0572 0x188c321827302de 0x20843234353866e) (w 0xa1c17b82cd107a 0xd2c3658391071e 0x1afc2d880490742 0xd4c14a87550e26)))) (q (q (q (w 0x18432783eb066e 0x2b431480c5019e 0x1264078810f0ad6 0x3fc319805f008a) (w 0x64235823a808b 0x824102875901d6 0x9fc133826502e2 0x5c409b88608033)) (q (w 0x6ec12680ad8492 0x8e2102c67f0f36 0x73c0e8883f0dea 0x6406082050572) (w 0x188c2d786430c9e 0x5c40dc4019813a 0x93412483f310d2 0x75c11c8697056a))) (q (q (w 0x1eac220864b0416 0x19142d786430932 0x1b3a0e8c4c90962 0x4dc09982bb039e) (w 0x3ac41f80c104ba 0x16bc321869d0472 0x73e2f2809d0c46 0xaec0dc80ad0375)) (q (w 0x1cdc32581d701d6 0x9dc153875502ba 0xe9c0e787ab03a2 0x3c4087856b0032) (w 0x16bc32185e5013a 0x6603086450c46 0xd5c07084270a55 0x2943bc85c50092)))))) (q (q (q (q (q (w 0x19240988241048a 0x1e2433c81bb02de 0x9942dc80ea815b 0xfdc025847282bb) (w 0x6ac1ab41cf82aa 0x1ab405287790552 0x19240988241048a 0x19e40dd80ad02de)) (q (w 0x17ec327827f0f12 0x7462e881bc815b 0x98a102c17707e6 0x13c3c341d183a2) (w 0xc641d280e101be 0x5bc0d988410c8e 0x2ec102864903a2 0x734030864502ba))) (q (q (w 0x1b141d086c28413 0x28c2d8425d809a 0x111411280490486 0xc641d2825d0552) (w 0x6cc420864702aa 0x74405d864902de 0x184322815d040a 0x192c2fd8209039a)) (q (w 0x193c13f80ad03ae 0x17ec314801900c2 0x43c02f8633008a 0x2b607f80f10ad6) (w 0xdb43aa80950a31 0x97c25184ef01d6 0x6e423b815f0c92 0xad415b84c70cf2)))) (q (q (q (w 0x15ac087805f04ee 0xa9410d415f81e2 0x28c3bc804901c2 0x90412280bb014a) (w 0x17ec0dd813102ba 0x2104323415d874e 0x19240b781b310aa 0xa943aa820503a2)) (q (w 0x75c3258209054e 0x19340af815d039a 0x184056803b074e 0x1142fd86290032) (w 0x15ac087805f0c66 0xd7200cc0ff01e2 0x44a022c04d009e 0x2b612682490132))) (q (q (w 0x1c6a089c32f0dd1 0x16440aec3f705ce 0xb3408986d50b2a 0x44e2c485870b26) (w 0x22c006802d0161 0x9cc10c8183011e 0x1e64067831b04e2 0x15fc2c7811302bf)) (q (w 0x44e2c0859900aa 0x165c0e8c24f09b9 0x16242bf82098b32 0x33c3cc41138226) (w 0x6e40b7858104e6 0x44e00c857d0226 0x8f411b809f0159 0x6dc0b7826f0406))))) (q (q (q (q (w 0x132410c8716815b 0x1ec212ec38b01a2 0x9c41668219000a 0x161c31b813f04ba) (w 0x1609c85910262 0x14062c0c50f31 0x16342c28589015a 0x22c05840058b26)) (q (w 0xb410c8087810e 0x9c4002850f0f4a 0x154062813f04ba 0x162c386370afa) (w 0x12056c32f08b5 0x9743a940058032 0x161c31b80c5027e 0x642be857f000a))) (q (q (w 0x1600c81130b02 0x29427b818100a9 0x6dc0dc8131048a 0x156c067827302de) (w 0x1afc33282110212 0x1ac43d885908227 0x4c402a84710cee 0xb340db81b908f2)) (q (w 0x9c4139820302de 0x4242ad858f019e 0x44e2cc81130b2e 0x60c08c87130ff1) (w 0x33c1388273042e 0x4242ad8113082a 0x9ec22e41138b1e 0x31431b85870606)))) (q (q (q (w 0x4fe05184f6818b 0x642be80c50225 0x1600c80050b02 0xeb4062c57b098d) (w 0x20c42c841138722 0x1cbc2c382cd0daa 0x164c0eb8595039a 0x14d41d842198afe)) (q (w 0x1ebc19481290342 0xdd425283e508ce 0x166410c8597049e 0x16240eb8595039a) (w 0x1c141d841a18afe 0xdd4089c113094a 0x68435b8597049e 0x16240eb8595039a))) (q (q (w 0x163c0af42198afe 0x97621c873282bf 0x16620afc01902bd 0x97e2cb83750dfa) (w 0x15fc2c4815f0411 0x15f40ea85310432 0xcf43de415f8032 0x8640af805d086e)) (q (w 0x16042c785950a62 0x140ea81d7039a 0x1b3202ec0190afa 0xdd4252415f8272) (w 0xb7c1ec4219849e 0xe0c358830684f7 0x1fe41ad81970b22 0x162439786bf0cca))))))) (q (q (q (q (q (q (w 0xae437e43038b1e 0xc0c2cb8375060f 0x16542c481cd0b0e 0x16640ea853103ae) (w 0x1b7c14380b48607 0x1afc25686650c4e 0xae412f40b58eba 0x14c4181825d016a)) (q (w 0x16242c0858f0b2a 0x2d60ea81d7039a 0x16ec256835f0165 0x2d4002425f8eba) (w 0x2d602e80190afa 0xb427b803d09cd 0xeec10b87f90e26 0x10dc36842878b1e))) (q (q (w 0x14c435b87bb050e 0x75c0e685810b2a 0x1402e80b503aa 0x1ba2002c0190afa) (w 0x141c019405d8a36 0x10bc21682c909ae 0x1bbc22d824d0492 0xcbc02e87390576)) (q (w 0x16342bc84990b0e 0x7442cb82770b32 0x2d62cc857d0b2a 0x1e943e1872f0b2d) (w 0xaec14a8291049e 0x9dc084810f0ab6 0x1d7428487a483a3 0x156c12e82950522)))) (q (q (q (w 0x7442c78109021e 0x156c14887c283a3 0x744143c109021e 0x642c4857f016a) (w 0x165c12782ba816b 0x642bf8277016a 0xa5414887a4816b 0x1d74284879903a3)) (q (w 0x754298825d0b1e 0x15f40eb85950342 0x82405a81cd0032 0x642c485810afe) (w 0xc4c06e40b5800a 0xb6404980b88343 0xc0e00c87ce8593 0x2c003800d0a15))) (q (q (w 0xcbc1fe874a8633 0x641818580866f 0x1e6205ac0b5000a 0x1b1c03d4303852a) (w 0xc041ab83b9021a 0xb40c080490622 0x165402e810f0b26 0x52427b859904ee)) (q (w 0xa4405a86bf0606 0x43600c800503a2 0xe0c0b388150481 0x100c28484730956) (w 0x74408681818d7a 0x6405a80050606 0x902086c0190f32 0x60423987f902b2))))) (q (q (q (q (w 0x4340e681d70b2a 0x642be83030292 0x43605a86bd000a 0xecc0bc820308e1) (w 0x164c0c5831104ea 0x1762cc859500ba 0x12403d83a103a5 0x174143810f005a)) (q (w 0x1c4c35f80cf09ee 0x4242ad829503a2 0xdd4183858f04ee 0x4342c485990b2e) (w 0x1f3c05a80050032 0x642c080050032 0xf5c3908368800b 0x1344265809f002a))) (q (q (w 0x19fc0ba824d0492 0x16142bc8697036e 0x9fc09c88430b1a 0x11d404180c2802b) (w 0x136c097820b0d52 0x93412484d109be 0x19fc00a817502ee 0x15fc2c685790f36)) (q (w 0xe94071401584fe 0x1340cb82d30126 0x7340eb810f0b2a 0x5202ec58f0cfe) (w 0x21240c9805d0572 0x5202ec0d50b32 0x562bf879b02e2 0x164405ac15f0b0d)))) (q (q (q (w 0x165423983e507ee 0x163c00a81cd03ae 0x30e2cc80d50afe 0x2124104884900ba) (w 0x161a02ec7990afe 0xf942dd8595015a 0x1d7425684af0912 0x1adc223810d8b1e)) (q (w 0x109c37785868293 0x1adc08683ab0992 0x1e640a4845d0b2a 0x93c1d380c4821b) (w 0x165c424857f06ea 0x15f402e810d0f32 0x145202ec0050032 0x3427f40c58d7a))) (q (q (w 0x1032086c00b000e 0x12ba0a4c44307ee 0x109c1f284230b56 0x1af419786ef08b6) (w 0x12b42d5842282b3 0x12ec25e8477084e 0x1d743a3415f8d7a 0x1af421384390972)) (q (w 0xe3402280e082eb 0x57c1c881750846 0x5dc2c981590b2a 0x96c3c4810f02de) (w 0x142cc827f0f32 0x7f2070c0190afa 0x1e920afc5930e5e 0x97c2d680a50096)))))) (q (q (q (q (q (w 0x57c0ba825d0db6 0x7542ca8531039e 0x1e6407081cd03ae 0x1af42cc858704fe) (w 0x15f4002825b00ba 0x12cc41440e18032 0xcbc3a586ef0e72 0xcac3a8418186ea)) (q (w 0xca0c9c3b1097a 0xe541f883af05ba 0x140c2c381810326 0x5dc0b884d1023e) (w 0x19fc12982550f12 0xdd42c685850af2 0xdd4183859904fe 0x384019c5990b2e))) (q (q (w 0x1442480190afa 0xec3cc40e180ba 0xad4251403b84b6 0xdd41d384c708ee) (w 0x4242ad803b0b2e 0xe9c3a685948303 0x5dc2c9858705fa 0x4242ad81810f12)) (q (w 0x60601d859706ea 0x75c2ca82b90225 0x165c1ba8181039a 0x212400c857d0076) (w 0x176070805d000a 0x118c2c883e50169 0x540eb85950a6e 0x35406181a50356)))) (q (q (q (w 0x166412d88490556 0x21242bf82090afe 0x1141d085ba802b 0x5d4211838d05fe) (w 0x5dc2c981590b2a 0x96c3c4810f02de 0x642cc857d0b1e 0x12c1544045800a)) (q (w 0x97412f85ad014a 0x165429881cf02be 0x1140e681d703aa 0x163c00a80330b0e) (w 0x9dc42480190afa 0x174002825b0556 0xaa40d480dc802b 0x5dc11883f28067))) (q (q (w 0x130c360818c808b 0xcdc3778391084e 0x165402285930b0e 0x156c15d82a708ba) (w 0x1adc13b825b0212 0x54002805d0afe 0x5401d80190afa 0x164a01dc019000a)) (q (w 0xf942ca84950b46 0xaec10c81cd03ae 0x1162cb857f049e 0x12e37784350e95) (w 0xd5c28c80a30239 0x165421b83870db2 0x135428e85870096 0x5c40b487a50b26))))) (q (q (q (q (w 0xa9c152816f02ee 0x9542ad810f0f12 0x12c415d810904a6 0xdd42c7858d0af2) (w 0x12e13b80450b2e 0x28c03a804909ed 0xb4102824300a6 0x80c15287a50e26)) (q (w 0xb2205ac27707e6 0xb421b83870eb6 0xa9405a87a50b26 0x1eec35581090ab6) (w 0x75c0ea85950a62 0x1142c7804b039a 0x642be803b04ee 0x5402e80051092))) (q (q (w 0x10840cf818c800b 0x108c13b85d6802b 0x12bc176866f0f7a 0x108201dc5d30912) (w 0x142c540458356 0x82c01d40058032 0x6621b873f07ee 0xf3c3c0829702f5)) (q (w 0x13ac20981bc8077 0x160c306879d107a 0x18642e1860f0272 0x1e742e4404b8c2e) (w 0x185c2ee85830c1a 0xbdc3ca861a80bb 0x183a05ac4250db2 0x17742e1804b00ba)))) (q (q (q (w 0x138412c404b800a 0x12dc0a687ac80bb 0xe9c3d5815707c6 0xc942b280bb05b6) (w 0x1854079879101d6 0x183c04e85c30f3a 0x186c19785dd0b06 0x1834308804b02ba)) (q (w 0x1e2061c2cd000a 0x8c00d813100fe 0x1eb200dc15707c6 0x1ef425b84c30456) (w 0xe9c0a682ef067e 0xf8c1ee801b0176 0xb6c075856502ae 0x185438e80f30f22))) (q (q (w 0x2742e1879d0c22 0x1fe2ee85830c1e 0xca4198801b0a75 0xdd403f401b85b6) (w 0xb34308861d0c1e 0x1fe002804b0186 0xcbc3a284690649 0x12c308815d0c36)) (q (w 0x142e1879d0c1a 0xc9c00d83228187 0x1cec1c7401b8b86 0xd9c05d831f0686) (w 0x2741ba80eb0e3a 0x187400d82f70c1e 0x160c2ee86110186 0x170c3ce860d0096)))))))) (q (q (q (q (q (q (q (w 0xe441c740c3800a 0xc8c1d880e185ee 0x187c16680c28227 0x1fe002861900fe) (w 0x170c00d82070f2d 0xb9c25740c38c1a 0x5341f280c2829b 0x12c308815d0c36)) (q (w 0x142e1879d00fe 0xec00c85f282af 0x17ca00cc5dd0c2a 0x1a0c0c184770eea) (w 0x186c3ca82f70846 0x171c3d6843f0032 0x1ca42ee860d0c22 0xbfc1a1838e8033))) (q (q (w 0x641b6875d06ce 0x1e740258615074e 0x160c307809d0b86 0x11c200cc0050bba) (w 0x110a01dc20b0d22 0xfdc01d85f30636 0x6cc19b403b8c2a 0x1c9c11e82810a42)) (q (w 0x20441d41598416 0xb8416e81590002 0xcbc3ca8325006e 0x6430f803b0c36) (w 0x3ac07980bb0aca 0x1694309860f013a 0x18342c186110c16 0x55c1d985c30f3a)))) (q (q (q (w 0x142ee807f0096 0x47c0cc84328003 0xd343d684fb043a 0x10dc34283fb0c3e) (w 0xc9430d832b065a 0xf8c1f282db0186 0x6f4098813307be 0x5bc21381a30372)) (q (w 0x6c17b8425083e 0x170c30585a50c26 0x182200cc60d0bba 0x44c159832b10a6) (w 0xb741a183450aca 0x3cc3c880bb05c2 0xdd4075871d06ce 0x185421b860f013a))) (q (q (w 0x184430585a50c26 0x6e258861d0b06 0xd9c05d83430225 0x183c04e837501d6) (w 0x184400d861b065e 0x170c3ce860d0b06 0xebc185401b8c3a 0x2ec16e8113065e)) (q (w 0xdd41a280eb0e3a 0x11bc1a1860f013a 0xecc00d861f08f2 0x184430586130032) (w 0x183420785830bba 0x430e85c30f3a 0x603f804b000a 0x4ec0b185bd07e9))))) (q (q (q (q (w 0xab41e982fb065a 0xb7c41e878d012e 0x114c3078019876a 0x1264308860b0b4a) (w 0x170c306879d0b06 0x1e34307401b800a 0x1e7400d861b065e 0x1430685c30c22)) (q (w 0x6e00286190c2e 0x4ec01bc34509f1 0xd9417d82f9065a 0x20f43c68097055a) (w 0x183c01dc2df06ea 0x169430985830f3a 0x187430685c30c16 0x186430b86110036))) (q (q (w 0x1e742e1401b800a 0x16ec2cd87ac8097 0x10e421b80c50eba 0xcbc20f861b0876) (w 0x19a419282f70a76 0x184416f8615107a 0x142e1860d0b06 0x6c30b804b0c1e)) (q (w 0x157a025c3b9000a 0x7e4269880b0062 0x107c30d85010876 0xcb404a809b068a) (w 0x14ec194832f0656 0x25c1b4836505ee 0x185441e8669064a 0x170c30585a50c26)))) (q (q (q (w 0xdd43ce858305be 0xee430686170b86 0x1844025860f0c3a 0x6e002801b0002) (w 0xc60de816f0169 0x107c00a83890991 0x1fe07985648097 0x1e5c0de84110f29)) (q (w 0x1ec430d83e50262 0x170c166815d029a 0x18443ce86190c1a 0x400d81550b86) (w 0xbd43d84081800a 0x25e0aa80e70e56 0x1eb421e82250991 0x1de41808505080e))) (q (q (w 0xf84122824107fe 0x18541a8839f02aa 0x11fc28287ac8137 0x52c17a83db05fe) (w 0xb8c1cf80970136 0x25e0aa83510c2a 0x53430d83e50f81 0x6f204dc60d02ba)) (q (w 0x11c42f980eb04c2 0x11dc22880950262 0x1f9c221814907c2 0xd4417185c307ee) (w 0x80c29340b582aa 0xd0c237847508ee 0x15941d285c5071e 0x186c3ca82f701e6)))))) (q (q (q (q (q (w 0x185404d83b3016a 0x160c306815506a2 0x184404b85c30f3a 0x400d80050102) (w 0x34c14982728103 0x5dc2f986bf0b4e 0x4c43ce81bd02de 0x185416688210f62)) (q (w 0x55400285c30c32 0x12da04bc0010036 0x1e441c885650b8a 0x160c1ba874b01e6) (w 0x1f541b4409b8c22 0x1cb41ee82db05d6 0x11e424f83e505ce 0xdd400d860f059a))) (q (q (w 0x20430e860f0c22 0x25e00280970c3e 0xc042b283a7071d 0x169c07983430176) (w 0x254051836701d6 0x2d62e1879d0b06 0x1d2c3d683910ed1 0x125423b861b0136)) (q (w 0xecc1ed81cd08e2 0x4c40a580310376 0x2d412182450406 0x183c1ba860d012e) (w 0x170c3ce86110c3a 0x14000801b02aa 0x1d2408940318102 0xb8416e80bb006a)))) (q (q (q (w 0x6f41a18347068a 0x4c41b3836901d6 0x25e1218241012a 0xb9c11f82eb016d) (w 0xecc3d883dd0e5a 0xf9404b820308e2 0xc430f8479093e 0x183430585a50c26)) (q (w 0x20430e860f06ea 0x170c3ce85830c22 0x400d8155000a 0x1606585a68003) (w 0x18c200dc19d0c75 0x8b2018c8390832 0x1e943bb85a900c2 0xafc161829d039a))) (q (q (w 0x14407985628103 0x12ac02a84c1045a 0xa8c0e6816d03ea 0x14602f82bf0586) (w 0x25e2c3878d0b21 0xafc02882a10101 0xafa028c05f0002 0x4028809b851e)) (q (w 0x17d42fe803a80a3 0x4442fb86030c02 0x6ec11680970062 0x7d402a83390026) (w 0xa840e6808103ee 0x14404d82bf0586 0x18ca018c05f0002 0x19242f286470daa))))) (q (q (q (q (w 0x17c01880518c52 0x20602a81ba8063 0x180c2f686ff0cb5 0x2d604e8012812f) (w 0x4e43bf823b0b02 0x18401d8012816f 0x167c2ef85e10bde 0xee05b857f0bce)) (q (w 0x16442f580b50da5 0xee04b803b0c02 0x179432386ff0bf5 0x274240403b8076) (w 0x180c2c9820b047a 0x11c410585f6812f 0x12ac240847709d6 0x25c1da83d507ca))) (q (q (w 0x6424040b58272 0xed4142857f00c2 0x177c2f085ed0be2 0x126405a85db0b3e) (w 0x82c37983f28033 0x18042f5865b016b 0x11c40748178816f 0x82c0de8269047a)) (q (w 0x1b5424040c382ee 0x25c1da80c30bee 0x1840de40c38272 0x87c107857f026a) (w 0x106c238842b05f6 0x5dc1da8479082e 0x17842f685ef0be2 0x30c2ed85e70bbe)))) (q (q (q (w 0x6605b80190076 0xee2b880f30b25 0x13b409482290775 0x12bc25583830baa) (w 0x4e43d0803a816f 0xf4c16f85e28187 0x30c2f085ed076a 0x15bc07985908187)) (q (w 0x2dc1f280c38186 0x1a5a05bc05f0e2a 0x18436b863d0b82 0x15a43f1864107ce) (w 0x1b541f2863f0b12 0x161c0798566818b 0x31638a80c501cf 0x80c13b869f0775))) (q (q (w 0x11e41cc84710976 0x3142f785f10ac2 0xec06180b7076a 0x401880190e2a) (w 0x1bcc25d403b80be 0x19842b784790732 0x1c5405b803b0cbe 0x402f80310032)) (q (w 0x9d4145863a8033 0x64028403184e2 0x1c442b8401980be 0x160201dc59301e6) (w 0x2d4028c56301e6 0x17c000803b0e22 0x1c4407985608077 0xee000803b0afe))))))) (q (q (q (q (w 0x9c00e873106d1 0x4c41f187b105b6 0x12042c98097013a 0x2d402f40978bda) (w 0x6940fa8776816f 0x30e3b682bf0586 0x160402880fd0a72 0xec04b8001016e)) (q (w 0x1362028c2cd0032 0x74192832900f2 0xf8c3d887a905b6 0x6e40de81cd0262) (w 0x17842bf817700c2 0x17c04b80510bb6 0x7601d8019059a 0x1a01dc09b0001))) (q (q (w 0xf7c3d883c902da 0xb0c0e681bb0262 0x41c030828b0512 0x39c000805f057e) (w 0xb3400e80010e2a 0x2d42fd401d8032 0x179402f86490002 0x209c3264051803a)) (q (w 0xa2414586cb0eaa 0xafc06c80d70c9e 0x162c03080eb0136 0x14438a856b036a) (w 0x400e86290bca 0x1a3200cc01900be 0x14ba00ec2a1053a 0x18b2028c0f301fa)))) (q (q (q (w 0x166204bc5f70cf2 0x5dc33140b58aee 0xf8432d40b78c0a 0x116c20883e507a2) (w 0xc9416d80b708b2 0x25c0dc81310646 0xd041df40978376 0x2de16a82d70792)) (q (w 0x1e9420280bd0ad9 0x98c10182430146 0x144c3bb817704ce 0xa8413b88350e22) (w 0xb0c41a840b057e 0x35e0068404818b 0x402f80c50031 0x3661618000818b))) (q (q (w 0x202073c0510ee5 0x73402f86ad0262 0x31439280b701ae 0x6406c81f703e2) (w 0x2de00082bf0002 0x144c074c1770f11 0x9dc387876d0186 0xb0c0e682bf034a)) (q (w 0x18b442285928187 0x17dc03085808227 0x4c408981bb01d2 0x73406182af0d5a) (w 0xafc1618277034a 0x314000801900be 0x187 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12886327449),(2,58035339130936131205513280),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,12483739734),(10,8707921672960839467182),(11,10847144907794660253719),(12,128655075688601),(13,1026919682966642856),(14,1139535513248047272),(17,127008760782983),(20,8560329705972183711912),(24,68915893003518413156712602),(25,5111711971772919562686222809907348),(27,16617114722467984875198678134427828230),(28,309519165554809388900131659790),(29,139100771696793),(30,792727552393306248),(32,96768768655499),(33,792729752087707787),(34,1058470169930997930),(37,9335115480016876945582),(40,85771571437599),(42,9664061455),(44,123315008933712692035092530),(46,2434136759790973803798492227059736),(47,1425454),(52,11678122127),(53,9150670557827942441133),(62,8892357585753643548848),(63,864776896872185887),(64,79168058810406),(66,990895282651816076),(67,98416559546504),(70,103366643761299),(75,72544183090817760930160654),(77,16980123835),(80,16443531314),(84,100065961238662),(86,508963939007717424),(90,16912711804),(91,1085496165540413593),(97,1053944579064275089),(107,1026921332435419304),(108,11812585625),(112,115459056443467),(115,10470162529),(130,85771571175454),(131,106115557187614),(134,8855464075063215849584),(135,1179713),(139,91819019944070),(140,94018043199622),(141,98416089710726),(142,124804368777350),(144,92918531571846),(151,194620672491619),(159,6752197464743073595422),(160,10847144907794660253702),(162,56523923687580200839815198),(170,127005875183751),(173,1035927981128999046),(178,544999334170198057),(181,100615112966278),(185,14942159955973048975366),(188,138555109056542),(199,1085481872895901865),(200,72846414752945283790135462),(202,846779546498138282),(203,75264524628591469214933137),(208,68916778546300497022845068),(214,1067467472507117710),(218,6442901527),(232,851283145185796126),(233,1085492868750647441),(236,123616834470152191827386402),(237,526966789893447702),(255,1080970025119318160),(262,127005875372207),(268,4464580493531110973495),(269,102266662445202),(279,76171514195260715071594663),(281,132506923581645),(291,1040432131183337622),(316,100617126535334),(317,463924643528040486),(318,128658363957391),(342,58830784872486),(344,9298023808193931870364),(354,9150666051479267508390),(355,5839020054),(358,1917155),(359,14794739153262386675778),(360,5111781311226231937892171847663784),(370,106115489980561),(372,103366643826845),(388,103916064104594),(391,1085497266192908432),(392,9298240006267967209642),(393,125359158403281),(396,8412526040113757782044),(398,1135039063398908045),(410,123617129618052973334986786),(411,9186987508797738180656),(412,131951059804241),(420,76473745650166568704188588),(426,842273197621723275),(427,129758144053387),(445,106115489964177),(448,134702456807590),(450,824256598142697606),(459,9335137998015148269772),(461,247617025508219547944967749660),(462,846779546028187787),(464,959353042628714636),(465,837770148085883049),(468,1139536064882999453),(475,1026919683100868776),(476,1884387),(481,2535600817311215543840439949131810),(482,14905496164052754554914),(501,842273747780214938),(508,1121515062055010352),(516,1080992019110232232),(517,837770148085899433),(522,1058449279075721355),(545,1135044011470151860),(548,1135039063399416012),(549,1135039063399415980),(550,9335151511563211866284),(551,1135037413930541228),(573,10537279574),(574,623994626214584604382704558251),(579,130304678666394),(584,1139539910891790493),(585,1117027413601517748),(589,7120988210136185765968),(592,8744598960837414461610),(596,1139544862318485692),(602,563009883382194226),(607,83569393803294),(614,8633913992245169733770),(615,14499438098204019736582),(616,14315123789751604543522),(625,1135044009792274612),(626,3285287),(632,98967590600790),(634,463919145969901590),(635,80273610948638),(636,2028448957264014187361744988487686),(638,1035908187906162790),(640,15052993570294320398402),(646,4612208498113818263597),(648,9298276004824792498293),(649,1053941280395296874),(655,8670811983992216232071),(656,123315045737123898500644930),(657,8892357580805304287377),(658,806192165813674015),(660,14564253847),(665,6494033123002691993736),(666,702630267856855070),(677,810742502202212376),(680,12953444521),(682,100617059377302),(684,139101174358189),(686,1139544860908806301),(718,783706608773414958),(720,819754099772031030),(723,864771402066083904),(724,98967590600782),(728,80273610948704),(731,842269899086971035),(735,1135006073687965820),(741,129207784259723),(742,134702725243034),(746,138554908549300),(748,1121523314097201318),(791,12953542837),(794,100067639189653),(795,16980418748),(796,824254950418817166),(797,1026919682631098536),(809,846779546028318867),(819,508960089509019718),(820,3800466176182080364561),(821,783720353071489158),(822,544999334170386520),(824,1058448728514674830),(825,100617059246215),(826,1058439924568932382),(829,128104850071694),(830,7121262966551994310710),(832,2535581007851665260734022372622370),(835,2176963522319282823190),(836,16174817449),(837,851266649558089786),(838,124806650757288),(839,846779546028163211),(841,16980418780),(842,106115489980589),(843,463901001410535438),(844,1010195646232350740450671951938),(845,136905573671081),(846,1116998272918749241),(847,106115422896301),(848,103366643826827),(849,1139516821147566234),(850,1058448728581857446),(851,1139516821147631786),(852,32989308706842),(854,103916131229862),(855,1040432130981970062),(857,128649773473888),(858,923324245609709708),(860,74962293209726508034556072),(861,134702658117778),(862,2040037),(863,102816619372691),(866,129206173802669),(868,9187320821354014654617),(869,68727597662268),(873,32439351566358),(876,1139543212648317098),(878,864757652734271518),(880,1135044007376068777),(882,1058470170803527855),(883,563012083009683516),(884,563012083009585200),(885,1026942225639637192),(886,8855301946026721869968),(888,136903694622889),(891,94011465785358),(892,1058448728716075162),(893,100617461874835),(894,68727597629496),(896,563012083009732682),(897,1121528813870252208),(899,106115422879917),(900,846779546430816403),(901,2535600816102142132265419658395682),(902,508966138500882511),(903,12953395345),(904,16980123805),(905,100616656593031),(906,12953542813),(908,544997684500291654),(910,396364600662482975),(911,1139544861982597307),(913,1035928531555958952),(914,16174817425),(915,123615100291544634567647238),(916,136904701575337),(918,127558852821192),(922,563000534983188533),(924,563003285574426704),(926,4169428084752130891850),(928,12282380423),(929,132504104689837),(933,508960090381549647),(935,563013732679901276),(938,98967590600800),(939,15234662450),(942,1121521666105114777),(943,1012659133566734209357168435218),(944,792729752825897095),(945,1058442130236776587),(946,1085463728873414798),(947,1058449279075868826),(949,1085463728604979342),(950,12953493661),(951,9335043396029929128083),(952,7121294492848293650486),(955,837768498281513018),(956,98416425255046),(957,127005875363990),(958,788210208669253766),(959,32439351566374),(961,1085494517749383337),(962,1876088),(964,6751778579394152751146),(965,63778855903282),(966,463918595744325646),(967,396364601467789343),(968,1573008),(969,1085496717980590253),(975,68915892971992665942253714),(977,8412526042313250930856),(978,98967590600734),(979,846779546095444141),(980,127008760971407),(982,864790096045736000),(983,9298244509318241452204),(984,127008760971398),(985,788210208870621214),(986,96768768532615),(987,972877035851686038),(994,139101174456496),(997,102266863780006),(998,869298643206905886),(1000,117570471193471488694116358),(1001,6936818041062713122950),(1003,972877035851686024),(1004,9187397382547679944840),(1005,16175112368),(1006,124806315221163),(1007,106114147655710),(1008,1116991675178483832),(1010,1058449279075877039),(1011,136905574195431),(1013,68915893012529460567990440),(1014,138555177107636),(1015,846779546229465235),(1018,102816283967627),(1019,138555109974133),(1020,8412557571359201657000),(1021,106115422871725),(1022,106115489980585),(1023,544999334170386488),(1024,124806315171975),(1027,68915893003520062491336849),(1028,102816619511955),(1029,8412557571358731862166),(1030,6457018031068129869854),(1031,6494042126903478927390),(1032,12282093703),(1033,1049434931854647462),(1035,824254950485901447),(1036,9298240006267967250602),(1037,127005875388591),(1038,8523422685585472848022),(1039,869297544433631403),(1041,1135044011469734057),(1045,1139513522210095258),(1047,9663930393),(1049,1035926881885814886),(1050,16980123829),(1055,391843957598109727),(1058,355810761995763743),(1059,52779779743782),(1061,74960485185539225999040534),(1062,91812912316438),(1067,1121523865866567833),(1068,9187564041575570153625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2066744,get4 s2066744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2066744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb0c0e68055012d 0x30c000833900be 0x1c540734097816e 0x25c0008725016f) (w 0xee01d80968187 0x15b432a83990dcd 0xa2c06b85bf0a26 0x1c3c31782bf04ee)) (q (w 0x30c01d80e70e2a 0x400c80970e2a 0xafc13b87888077 0x17ec16181cd02ee) (w 0x17c00c80010c92 0x18bc3aa40198076 0x30e38781ef012f 0x30c062c0ef0a81))) (q (q (w 0x438a856b0b16 0x6601d801901b2 0x13f201dc3cb0029 0x1c006800b0052) (w 0x541e5845f0d2e 0x17c3b687710d1a 0x39c0fb81cd034a 0xb0c02f872500aa)) (q (w 0xa600082bf0032 0x162c3b680ef0ad5 0x7dc01487550a82 0xb0c15f81a50e4a) (w 0x2f435440298002 0x1e9400a83cb0632 0x1c3c33e801d0eee 0x1c4416181a504ee)))) (q (q (q (w 0x30e00082bf053a 0x64061871101cd 0x3bc2c540c38002 0x1d542b5870f0a82) (w 0x694388829d0186 0x30e00082c3057e 0xf8421384590cb9 0xbdc16d816f0846)) (q (w 0x19a419183250372 0xf2c31d405780ae 0x5634680150622 0x116c19b870b0b2d) (w 0x165429a8739097a 0x3a62bc85990b0a 0x2d407980390ae5 0x87413b80e900c2))) (q (q (w 0x15cc07985948227 0x4c3b68113065e 0x151401c85428227 0x59c19c805500ae) (w 0x44c00a870f02da 0xafc0d280190026 0x402f82c3039a 0x14f2009c0c30052)) (q (w 0x1db42d4870f01fa 0x4c2c380f30ace 0x416182bf034a 0xc441e287568027) (w 0x5c409b81730472 0x30405f826102de 0x6d407581b90376 0x162c03086230b5e))))) (q (q (q (q (w 0x4c2fd85e50c52 0x6940e680290186 0x17c00c82bf0586 0xc3c36240138002) (w 0x3142b540298876 0xc202bc58b0073 0x18ec1db8425071a 0x18bc3a187db0d1a)) (q (w 0x1d52018c1fb0e1e 0xafc144810700a2 0xb0c0fb81f10e2a 0x400c80130062) (w 0x18ec079856c8063 0x41c34687550622 0xafc14782890516 0x4c00080190e2a))) (q (q (w 0x1c3c05b40318062 0x4c38a81070072 0xe600080310e1e 0x17c02a86f70329) (w 0xe409282bd039a 0x400980310e1e 0x1f6c01480d68027 0x1a3401d83b68053)) (q (w 0xa61128029034a 0x3640e687250101 0x1c9401482410262 0x400c801300be) (w 0x12c1e580d68053 0x3a200ec29d003a 0x161c2ca8589065e 0x3cc42285668063)))) (q (q (q (w 0x211c0e6805f0062 0x8743b686ad0262 0x64009801d002a 0x17c01482770002) (w 0x45a00ac1a5039a 0x90c12087410146 0x400a82c2803b 0x1c8a00ac001057e)) (q (w 0xf2c396842104d6 0x35c34682d50792 0x5415f82890516 0x5600080130032) (w 0x362014c3010241 0x4c00a81250816 0xd5c18e80468063 0x1a2409080d30316))) (q (q (w 0x1afc0148123051e 0x1a401882bf0e26 0x6400980150e1e 0x3e42a740018002) (w 0x3fc25f401381fe 0x3e40798546802b 0x1524081855a8033 0x195408640198032)) (q (w 0xc600985828053 0x152a01cc63b0d4d 0xa6c3e6829f01f2 0xafc0d880010032) (w 0x11e09286e08077 0x1522025c81d045d 0x14b2028c0fd0216 0x146028853101f2)))))) (q (q (q (q (q (w 0x6c4000803b0e1e 0x6c400080310077 0x1563c283b68063 0x138a030c29f06f5) (w 0x1fb420482d305e2 0xf9c25240698422 0x1d2c25984548103 0x2de19783e70cda)) (q (w 0xf7a05fc0a30df5 0x6b2061c14b02da 0x3162258449062a 0x1ae206cc08b0fdd) (w 0x4ac0cb40e98fb6 0x1f63ed807c8207 0x9d2081c1f30205 0x68c31d41078236))) (q (q (w 0xe61db80388217 0x25e3448743012d 0x1c005800d0709 0x1264144804700aa) (w 0xc42023c1a50d7a 0x85c08d410d8356 0x47e0a882c48227 0x4862fc83750bf5)) (q (w 0x15a099c2d101d1 0x7ac161405781ce 0xa7c34a413580be 0x4e6076856a826f) (w 0xe8a09dc4790f15 0xdd43aa4149824a 0x181a0a5c4f10fc2 0x6fc137414d8242)))) (q (q (q (w 0x5663fc81578482 0x5600980150b05 0x3cc2b280c70009 0x85c08c40058b06) (w 0x2c208cc27304e2 0x1fc2c1415d811e 0x57e0c485ca80ff 0x5a60c3821704e9)) (q (w 0x1fc08480ff0ab5 0x183407f858680ff 0x185c07f85908213 0x5ce07f84f682e3) (w 0x1603f8005018e 0x5720b9c1730b4d 0x18c3b24175805a 0x5a40c3810682ef))) (q (q (w 0x5ee0a181c4820f 0x10ec035418183ce 0x466347811880d7 0x120c1c0ff0f59) (w 0x5ca002c07f0196 0x3fc30a40c98192 0xbc29140cb8b1e 0x18c01e83a100ee)) (q (w 0xf60f681770092 0x14ba01bc347006d 0x162a024c0fb01e2 0x1460288553105e) (w 0x186203bc1090c51 0x3ee2c9864901fe 0x15942a780ed0b05 0x5de07b85468213))))) (q (q (q (q (w 0x16fa0c5c76d0ea9 0x5da0c6c70f0eda 0x3c42c5417781e2 0x3c603f86110ad6) (w 0x64e2c3832f0b29 0x156a0cac06302e5 0x4240bb85490202 0x4260a987608203)) (q (w 0x165a0bbc1470bb1 0x15fa0cbc64d01fe 0x4120ccc5e501fe 0x155440540498092) (w 0x46c00f81ca820b 0x205a0cec217047e 0x840ad419f803e 0xca4029878c8043))) (q (q (w 0x68e0be81ae82b7 0x1ec20d4c2db0649 0x77c08481c50fba 0xa5402681a28213) (w 0x6b61d480e28347 0x29a0d9c3810fcd 0x13e20dac0030012 0x2e2041c34f0106)) (q (w 0x2402141b78626 0x3d607a854e8087 0x1fd2068c0d1022d 0xc2437c41b9830a) (w 0x5441f141bb8ece 0xc60188610837b 0x9e20e7c1e10f4d 0x28c40e41d58286)))) (q (q (q (w 0x1160bf804483af 0x1fec3fe81590579 0xb920acc12d0512 0x200428f417f851a) (w 0x194015807883df 0x15a4079863283e3 0x16220f9c47b0b12 0x7cc29f863301fa)) (q (w 0x68603781a083e7 0x1ee027833b00f5 0xf820fac4290971 0x69c3f241a98352) (w 0x840e241a78356 0x4a41a44021838e 0x7de0c386d88357 0x11f423184a10f5d))) (q (q (w 0xdbc1b9850083f3 0xbc03981ac83fb 0x186c0bf800080e7 0x3fc2a185730aae) (w 0x192c07e80f301f2 0x34e069811882ff 0x80208cc0230d5d 0x6b602081cb00c6)) (q (w 0xfc0ce4201830a 0x18420cec23f0396 0x82c13440138026 0xafc02382c2840b) (w 0x2cc17986ea808f 0xc4c03e40b38162 0x50c40987ec80fb 0x7fa103c6bd076e))))))) (q (q (q (q (q (q (w 0x1c1c3fd8743100e 0x7fe35e8211076e 0x19ac033803f0d45 0x1af402387c5100e) (w 0x9ac1034067803e 0x19c0f187fd0f8a 0x19e10881ff0246 0x10611f86f10081)) (q (w 0x1042ea869b03a9 0x6943e940418422 0x7c10684430402 0x1af41db401f807e) (w 0x7c03481c503c2 0x61411f82110082 0x7841db401f80ce 0x8440c081c5007f))) (q (q (w 0x69640382c28083 0x154c2c580f70025 0x1440d28013802a 0x696359864681ef) (w 0x44c05286bd01ed 0x1e7c40f81c28227 0x7fe0c2804083c3 0xc10b8001014d)) (q (w 0x44c35e81ff014f 0x78402f41ff847e 0x8fc108821700ce 0xc06940678d7a) (w 0x1a2069c05f0226 0x7c35781c302da 0x7fc11f82110fda 0x3c200fc113030a)))) (q (q (q (w 0x17c00f80d30532 0x29c089401f80ce 0x1ec200fc01f0362 0x32c32240038006) (w 0x1a600f824480cf 0xedc411804b0489 0xafa00fc01f0422 0xec04b404b8516)) (q (w 0x1f6c3f5409780be 0x9ac04b81eb0302 0x194409d8512812f 0x1a3402a811f0622) (w 0x15610183b70b7e 0x84402a81e302f5 0xec32280f680ab 0x25c02a800100be))) (q (q (w 0x26c02582bf04d6 0x25e0c3842080ab 0x15424c8785003d 0x35a00fc04b0136) (w 0x1672025c1590286 0x1a8406c85b10076 0x12c023828f00ab 0x1e1434f82430e82)) (q (w 0x11e00f84990482 0x7c3a080550485 0x35c0b382c280ab 0x1a7c02580550512) (w 0x1952025c01f0482 0x6fc09985130e9e 0x1444044880902d2 0x156093812d0cb2))))) (q (q (q (q (w 0xe6402a81b9022d 0x90c120828d0ada 0x1c7c32c869f0e82 0x173c40d83cd0796) (w 0x55c15e40558076 0x191401d85cf00aa 0x7e023801f0096 0x124a023c1eb0fb5)) (q (w 0x752025c4c5106a 0x1d2c32a405583c6 0x35c3498391008e 0x18ac0a582a1053a) (w 0xa8414e805501ae 0x52406b40478096 0x12e1e582a1053a 0x1ff41e5883501ad))) (q (q (w 0x156400f80470096 0x11e0798596803f 0x1db42a881370fc1 0x39a023c0470aea) (w 0xb0a025c2c303d2 0xab4324408983ba 0x3b42a9409b8c8e 0xee404d815f003a)) (q (w 0x162c314863305be 0x1ab4098829b0ad6 0x1d54112881b0c8e 0x7615f808900aa) (w 0x12e00e876d0095 0x12c04486bd01ad 0x20cc05b85a880ab 0x11c08f814b0b7e)))) (q (q (q (w 0xa43468055003e 0x12c2a881b1026a 0x162a00ec01d0112 0x4e42a9401f8076) (w 0xa403080508053 0x1c3c02840478002 0x401d80470eaa 0x11e00e805f003e)) (q (w 0x42a025c0690481 0xa6417440558796 0x160c077853a80d3 0x4fa024c0490aca) (w 0x49c42c4089814a 0x25e0d380968137 0x67203ec7db00f9 0xb2c04140a784da))) (q (q (w 0xde16580368107 0xf205bc187038d 0xbdc333403d819a 0x33636e857e8197) (w 0x15ac2a980ed003d 0x17c3b680010076 0xe200ec047003a 0xa200fc28f0c6e)) (q (w 0xcc06f40298032 0xe600080508067 0x165a01dc1970c39 0x4dc01c4047819a) (w 0x79c01f403980c2 0x17e3b68056807f 0x15620f80550849 0x2fe05f867302d5)))))) (q (q (q (q (q (w 0x6b2066c5510f21 0x79c0ea40d38312 0x77c0f287a481af 0xa3c14c810081b3) (w 0x39c172801281cf 0x23c1d3876e81cf 0x39c06c80f1028a 0x1292073c0d90f8a)) (q (w 0xe541d681d90d32 0x121424186e70576 0x15e42c2859303ea 0x3b62ca85830b1a) (w 0x51400280870df1 0x154401680b700ca 0x11c076408781b2 0x16440bb87830b2e))) (q (q (w 0x16241b681a109ea 0x2e404a80890a52 0xb42cc858f02ba 0x23c06380090b16) (w 0x262c3855101e2 0x16542cb80470101 0x51c0fc875d0b22 0x72433d836d062e)) (q (w 0x2e431c807900ea 0x163c0a2808f0012 0x9dc04380f1005a 0x36407385510b16) (w 0x16540c986e88103 0x166400482b708ca 0x164c2c585510b06 0x1bc032806309ee)))) (q (q (q (w 0x23c06f80db089e 0x194031800509ee 0x1544078858b0246 0x6dc06f40058fca) (w 0x163c0a280c7011e 0x1406c802d00f2 0x154407380f10102 0xb04009400581b2)) (q (w 0x4c14680188013 0xc341cd406f8b16 0x26037800880f3 0x2600481e90025) (w 0xb04144828b0f49 0x12037c1e90aa2 0x3c2002c009024a 0x7bc40c408180de))) (q (q (w 0x105404681ed09ee 0x96c0d886750fca 0x1b9c1d7858a810f 0x8e415c82b50dd2) (w 0x13dc01580b1012a 0x80c10882150afe 0x165417480910b06 0x21c2c9859900de)) (q (w 0x20400281d1073a 0x203c05940898012 0x9c406f804f042a 0x2240f680cf01b6) (w 0xe74004858f0122 0x226002808103a2 0x194c0e7880d0189 0x1e940be804d035e))))) (q (q (q (q (w 0x21c1ce808901b2 0x21e040800503a2 0x11c05880950471 0x20ac10182110afe) (w 0x2440e881ab019e 0x2c4012851e8113 0x6c433a808d09ee 0x7b4039808904b6)) (q (w 0x7441ce806f0b1e 0x8a403440258122 0x1be3f28129089a 0xea403e802f0fad) (w 0x74c0f8402f8b1e 0x15743b7848f09ee 0x244012806f005e 0x960e8839d0b1e))) (q (q (w 0xae032802b0a65 0x3643d2865309ee 0x744043839d004a 0x1600480050102) (w 0x3d2004c2df0e31 0x1d9a012c01d014a 0x1bb2017c6f90562 0xdf43a5406f824a)) (q (w 0xcd425140738726 0xcd203ec42f0786 0x1cc290870b0a1a 0xfb4125832f0e96) (w 0x4342104081893e 0x14c0e081a8810f 0x21c40c87e48113 0x1de437c4087830e)))) (q (q (q (w 0x1854020881a811b 0x1872020c151003a 0x80c23884790096 0x12c404383b31036) (w 0x740c3804102a2 0x187c14c80488083 0x5ac020876700c6 0x85c3bd8811014e)) (q (w 0x206c00e81510ce2 0x1261f280888083 0x740f680250a75 0x98c0cd84d0804b) (w 0x186c13487d108ae 0xf942528257004a 0x67c0e683e102de 0x87400887b5004e))) (q (q (w 0x169410d82450b4e 0x17cc0a886130c16 0x74020881b0406 0x54410987ca804b) (w 0x92031c81b0082 0x5440318245036a 0x9600e85830156 0x734199804908b5)) (q (w 0x98a024c53b0c1a 0x1c9c02c8457096a 0x5bc1f283b304d2 0x67c2c183e107c6) (w 0x7342d38011004e 0x6cc106861b01a6 0x9140928129043a 0x9430e80630436)))))))) (q (q (q (q (q (q (q (w 0x5441e7860b0b4a 0x206c10185f3081e 0x1842008c01d0082 0x74307801106ee) (w 0x1abc0ef80488023 0xfc00d87ad0c36 0x52440d86150426 0x6e00e85c30082)) (q (w 0x187c1d9847908e1 0x6cc25487b10c3a 0x46c094822501a6 0x52400d86bb0436) (w 0x19cc40d820302a2 0x170c02080110a9e 0x742e1820d003a 0x170c0a887b08023))) (q (q (w 0x441668023003a 0x6c00184cc8037 0x170c00882cd02a2 0x30c3da4003803a) (w 0x9b43fc82450fa6 0x1854001817d04d6 0x170c00882cd02a2 0x9c3d84003803a)) (q (w 0xb340de8003048e 0x742e181510022 0xb3408c87b08007 0x170c0a880030022) (w 0x1db42a54003803a 0x962008c70f00c2 0x384380401b89e6 0x3e43ef40238dce)))) (q (q (q (w 0x64028870f0022 0x960f482c28023 0x77c0f2818301b1 0x4c434380ea804f) (w 0x5bc0e381c500a6 0x7940ef800a807f 0x1b2c03c84b88083 0x3e42bf404988f2)) (q (w 0x1792029c54d0bca 0x1662b0857f01e6 0x1db409b85510b41 0x6642ee405980b2) (w 0x14e029800100b2 0x160202cc6d30241 0x12f2030c83f0efe 0x5c11b40638862))) (q (q (w 0x17c3c840178472 0x16c407e800e80bf 0x6600c858a801f 0x9c406f82270c69) (w 0x7143ee87a880f3 0x1f9c03740898392 0x1ec40c482cc80df 0xc400140a78efa)) (q (w 0x7240c3827c8007 0x2f42c74031838a 0x9dc15182650ada 0x17fc2f486370416) (w 0x4ac033801d003e 0x52a00fc127025a 0x2c6096812b024e 0x2c6058874b0c55))))) (q (q (q (q (w 0x14840e6807d08b1 0xa341f783ed0582 0xeb41d7856d0936 0x1af432b80b10732) (w 0x17a431285b3077a 0x49c00f85bf003a 0x1954033812d0256 0xef404086fc80fb)) (q (w 0x16fc2f486250b66 0x195c093812d0256 0x7400f86bd0fee 0x20632a862b00ce) (w 0x92c24e86810e19 0x1cc2f486250b66 0x49c096812b0b7e 0x7400f87f702ca))) (q (q (w 0x1954315832f00ce 0x1af432b808106fe 0x194409883de80e7 0x1fdc03987ff0efe) (w 0x1f42ff86bd0cae 0x17a41e483c70caa 0x7e00f8067003a 0x11843ed81fb0681)) (q (w 0xf2c1e482d705aa 0x7e3228067003e 0x186a033c1730b61 0x3c27b407381fe) (w 0x1f600f82d8801f 0x2a006c01f0019 0x7c003400b803e 0x20600f8396800f)))) (q (q (q (w 0x1e8a058c01f0eb9 0x7c01e40b3803e 0x2de00f81d2807b 0x41205ec01f03ad) (w 0x7c42b40c3803e 0x7e00f8040818b 0x9dc15a852504e1 0x31e0ef81a28083)) (q (w 0xb1a002c005021d 0x34e2c28621013a 0x161206cc1e70391 0x74311860b01fe) (w 0x41a069c0d30bbe 0x3460a7815f01a2 0x194a06fc2910e11 0x37e06f87ad052a))) (q (q (w 0x1f206cc14701b1 0x9ec2da40e1891a 0x2073c111022a 0x7a430d40ed8292) (w 0xab411a836a81df 0x3d606982ce81e7 0x1d7a07bc0d3099d 0x34c0fe40f981a6)) (q (w 0x12606980488203 0x62001c01d0005 0x28c05340198052 0x1abc0a881550ef6) (w 0xe40c6401d8002 0x3fc05a85450c3e 0xa6327859901fa 0x29e12781db0945)))))) (q (q (q (q (q (w 0x99205ac2770d51 0x3ba01ac263006a 0x1cc2ca40d383da 0x3be032819480e7) (w 0x3f62f980ff0b01 0x4162cc80ff0c3d 0x13406e80430191 0x1fc00a80930056)) (q (w 0x10e05880b88057 0x2a404586f90065 0x5741ac80810146 0x1bf2019c0930172) (w 0xdd438e80a9808e 0x20405c40c985be 0x14c06480768103 0x414021803b0c72))) (q (q (w 0x1fc03d80930102 0x79c00a8791005a 0x19401980ee8087 0x1fc016807b024a) (w 0xce00a879103ce 0xcc06c804302e1 0x63c03e403383e6 0xb403d8033016e)) (q (w 0x79c3c8801500fe 0x1b4c15a8262802b 0x7743c8402d8416 0x794066403383be) (w 0x1c005800e8087 0x2e07e85fa800f 0x2d2007c1050c9d 0xa4406d40658176)))) (q (q (q (w 0x18c07a407b8122 0x96402e84f30506 0x174110873480bb 0x18e2e684ac80bb) (w 0xf8a03ec0a706cd 0x1fe1d9846d109a 0x14401c870f0315 0x4600980110032)) (q (w 0x1ba009c0630ea9 0x28c35d87cb0f66 0x1dec40d820d0096 0x660088151003a) (w 0xcc438181ed0a61 0x762c383290326 0x3dc02d80c101d5 0x8f4128814109d2))) (q (q (w 0x45a01cc20b0da6 0x1460a3815301be 0x73406983e50159 0xd54028803107c2) (w 0xd1c01c800b019e 0x1c743c782db05c2 0x169400185dd013a 0x40d8837501fe)) (q (w 0x1e4407883cf0022 0xb3201cc07703e6 0x1ec402dc0bf0ec6 0x42407686730eaa) (w 0x18e008800102a2 0x7c052811d0f61 0xc406180bd07d6 0x5440848063019e))))) (q (q (q (q (w 0x12200fc0110002 0x1a4067800f0082 0x80c0a6837906e2 0x27411c86d300fa) (w 0x190c00f80530d3a 0x3543c880390c22 0xe601d81f301e2 0x4243d8805b0f49)) (q (w 0x440a880ed0ce6 0x3dc13b80348093 0x5c1d384e9098e 0x26404f847702f2) (w 0x82c3bf84a302c6 0x14c023821900fa 0x141ba800b0092 0xe42bc85830b16))) (q (q (w 0x4400081b10076 0x7cc3c880f1079e 0xc07f801e802f 0x1eb424580288007) (w 0xeb439484ad00ba 0x2ac1b6836f06e6 0x169424c81f30022 0x88c00d401f8c26)) (q (w 0x1fc0a0847109ca 0x1c743c782db05c2 0x4c40b08109003e 0x2ac10586d3047a) (w 0x12641e781b10022 0x6e07f81f3013a 0x14401886c9004d 0x6c00580cf06aa)))) (q (q (q (w 0x1dc008800101fe 0x1e440018053002e 0x24435a401b81e2 0x1c403687550fb2) (w 0x72c01980430176 0x5bc01f81310d52 0x1b4c016823d056a 0x27400880010416)) (q (w 0x121c063401f83e6 0x4e39480128063 0xb6c03d81770ea9 0xdb4058871d009e) (w 0x2c06780310026 0x14c00d8611003e 0x7cc00880010006 0xe00b879101e2))) (q (q (w 0x12b40e580a10f51 0xb411e816f0262 0xbe409740138416 0x11d419085170202) (w 0xd841b1809901f2 0x7cc1e7836d0026 0xc14041401b8416 0xb8416e86a9006a)) (q (w 0xda41b382b50162 0x7cc00886d30026 0xae41fc40138416 0x40c098807300c2) (w 0x9c3d2802b0112 0x7cc00887290f6e 0x1ad2015c01d0b06 0xb602780e300ca))))))) (q (q (q (q (q (w 0x2bc01387b300e9 0x13c0168091011e 0x4c04a802b0162 0x14c00d83b10722) (w 0x1400c801d0016 0x16342bc85830b16 0x403b80170006 0xe3c880f10022)) (q (w 0x6ec010808b02e9 0x16dc06886f9005e 0x440c381f70d4a 0x2ca002c06b03da) (w 0x4e00880bf01ae 0x147c046401782be 0x1b9406880c3071a 0x5a00cc15f012e))) (q (q (w 0x38200bc1ed0f26 0x2cc06284ad0802 0x44000809b0162 0x12ac11487ca8037) (w 0x4c41f2801d8482 0x2415683d30c9a 0x12a010c63305be 0x24156864d0262)) (q (w 0x32c02a402b85be 0x2fc16f80730292 0x1dc0af80170032 0x4400081710f22) (w 0x5e0f980030772 0xea016c1ed0321 0xb40398009003a 0x4c43c880110002)))) (q (q (q (w 0x5c40f982df055a 0x9e2004c0fb0006 0x2406783eb004e 0xf4c15683e50262) (w 0x1e4403b83b505be 0x44000817101e2 0x5c07d81f30006 0x11402680848013)) (q (w 0x1543aa80670712 0x6405f86730292 0xee4008800102be 0x1e4407880090006) (w 0x84016864a802f 0x6632480110002 0xc401e81ed0025 0x6401580cf02fe))) (q (q (w 0xab41e9813107ca 0x44000862905be 0x1e442c5864903e6 0x5c0d2864701e2) (w 0x3a004c0030012 0xdd421b871d0152 0x8cc00d803b01d2 0x43c981ed002a)) (q (w 0x2402983b90022 0x7cc03b82df0f22 0x160a007c00302e2 0x81413182b701ca) (w 0x1b9400540138416 0x109c0b784590026 0xbdc3c6841f084a 0x3c039873d065e))))) (q (q (q (q (w 0xee4008800100ee 0x5c4004805303e6 0x56c233400f8006 0x11d2009c1ed0ed6) (w 0xbe417d803701e6 0x4c039873d07d2 0x4c409e83c107ca 0x39c16f82ad07a6)) (q (w 0x14c0f980110002 0x5c41da87910012 0x1dc00780fb0006 0x1434e8058801f) (w 0x8cc0f6801b0076 0xee400880010f26 0x27431484f50f22 0x191c00480530b16))) (q (q (w 0x160f98003001e 0x3c4308801f1095 0x3c2c5809d0f22 0x56004805303e6) (w 0x40028491010d 0x3c400183b90022 0x1a2c1d38078800b 0x4c32580230052)) (q (w 0xab41e9813107ca 0x140208649034a 0xd0c00a800b019e 0x431482df06d6) (w 0xc32386110022 0x162c04e879101e2 0x2402981f3001e 0x4dc00680068007)))) (w 0x942a8805f00ae 0x880010006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h16 h31 h55 h57 h59 h61 h64 h92 h95 h97 h109 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2066744 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1234,Z2690,Z4059⟩,⟨(R u1 Z423 1),Z1507,(R u57 Z2972 57),(R u1 Z423 1)⟩,⟨(R u16 Z789 16),(R u109 Z1898 109),Z3641,(R u16 Z789 16)⟩,⟨Z1057,Z2242,(R Z3965 u79 79),Z1057⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1299 18),(R (R Z2748 u119 119) u125 125),(R Z4081 u107 107)⟩,⟨Z534,Z1541,(R (R (R Z3093 u59 59) u64 64) u188 188),Z534⟩,⟨(R u82 Z901 82),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3817,(R u82 Z901 82)⟩,⟨(R u82 Z1108 82),(R u109 Z2362 109),Z3984,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2793,(R Z4123 u107 107)⟩,⟨Z632,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3221,Z632⟩,⟨Z940,(R (R Z2059 u103 103) u112 112),(R Z3909 u112 112),Z940⟩,⟨Z1161,(R u34 (R u18 Z2557 18) 34),Z4017,Z1161⟩⟩,⟨⟨Z320,Z1464,(R (R Z2906 u119 119) u128 128),Z4157⟩,⟨(R Z721 u80 80),Z1764,Z3489,(R Z721 u80 80)⟩,⟨(R u18 Z972 18),Z2174,Z3944,(R u18 Z972 18)⟩,⟨Z1212,(R (R Z2645 u119 119) u123 123),(R Z4038 u103 103),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,Z2696,Z4064⟩,⟨(R u65 Z443 65),Z1527,Z3003,(R u65 Z443 65)⟩,⟨(R u16 Z793 16),(R u34 Z1916 34),Z3697,(R u16 Z793 16)⟩,⟨Z1065,(R u111 (R u109 Z2304 109) 111),(R (R Z3970 u79 79) u107 107),Z1065⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2755,(R (R Z4105 u103 103) u112 112)⟩,⟨(R (R Z564 u79 79) u107 107),Z1548,(R (R Z3118 u123 123) u128 128),(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z910 82),Z2011,Z3866,(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),Z2374,(R Z3994 u103 103),(R u82 Z1119 82)⟩⟩,⟨⟨Z275,Z1395,Z2800,(R Z4136 u112 112)⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1666 1) 34),(R (R Z3227 u125 125) u128 128),(R u109 Z651 109)⟩,⟨Z951,(R Z2086 u45 45),(R Z3919 u79 79),Z951⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z4023 u107 107),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u57 Z2920 57),(R (R Z350 u79 79) u103 103)⟩,⟨Z735,(R u98 Z1828 98),Z3500,Z735⟩,⟨(R u82 Z999 82),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3950 u107 107),(R u82 Z999 82)⟩,⟨Z1216,Z2653,Z4043,Z1216⟩⟩⟩,⟨⟨⟨Z88,Z1262,Z2710,(R Z4070 u112 112)⟩,⟨Z497,Z1532,(R Z3012 u121 121),Z497⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3756,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1074,Z2329,(R Z3975 u79 79),Z1074⟩⟩,⟨⟨Z194,Z1343,Z2773,(R Z4112 u103 103)⟩,⟨(R (R Z612 u80 80) u92 92),Z1552,Z3177,(R (R Z612 u80 80) u92 92)⟩,⟨Z917,Z2020,(R Z3897 u79 79),Z917⟩,⟨Z1129,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4000 u112 112),Z1129⟩⟩,⟨⟨(R Z296 u66 66),Z1403,Z2805,Z4142⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),Z3321,(R u109 Z663 109)⟩,⟨Z961,(R u34 Z2125 34),(R Z3929 u107 107),Z961⟩,⟨Z1187,Z2604,Z4028,Z1187⟩⟩,⟨⟨Z385,(R (R Z1496 u95 95) u125 125),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z385⟩,⟨(R u16 Z780 16),(R u98 Z1839 98),Z3582,(R u16 Z780 16)⟩,⟨Z1025,Z2226,Z3956,Z1025⟩,⟨Z1223,Z2670,Z4049,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1285 u121 121),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4074⟩,⟨Z528,Z1536,Z3071,Z528⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z3799,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1087 18),Z2345,(R Z3980 u79 79),(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2782,(R Z4118 u107 107)⟩,⟨(R (R Z617 u80 80) u92 92),(R u16 Z1623 16),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z617 u80 80) u92 92)⟩,⟨Z935,Z2031,Z3902,Z935⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2538 u97 97) u121 121),Z4008,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z314,Z1420,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4152⟩,⟨(R u16 Z675 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3428,(R u16 Z675 16)⟩,⟨Z966,(R u98 Z2154 98),Z3938,Z966⟩,⟨Z1197,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4033,Z1197⟩⟩,⟨⟨(R Z404 u80 80),Z1501,(R u57 Z2966 57),(R Z404 u80 80)⟩,⟨(R u16 Z784 16),Z1855,Z3632,(R u16 Z784 16)⟩,⟨Z1039,Z2231,(R Z3961 u79 79),Z1039⟩,⟨Z1227,Z2679,(R Z4054 u107 107),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2691,Z4060⟩,⟨(R u1 Z424 1),Z1509,Z2977,(R u1 Z424 1)⟩,⟨(R u16 Z790 16),(R (R Z1901 u97 97) u103 103),Z3661,(R u16 Z790 16)⟩,⟨Z1058,Z2265,(R Z3966 u79 79),Z1058⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R (R Z2750 u119 119) u125 125),(R Z4085 u112 112)⟩,⟨Z541,Z1542,(R (R (R Z3094 u59 59) u64 64) u188 188),Z541⟩,⟨(R u82 Z906 82),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3823,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R u109 Z2363 109),Z3986,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2794,(R Z4133 u112 112)⟩,⟨(R Z640 u45 45),(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R Z640 u45 45)⟩,⟨Z948,Z2064,Z3914,Z948⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2560 18) 34),Z4019,(R Z1176 u95 95)⟩⟩,⟨⟨Z329,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2907 u119 119) u128 128),Z4158⟩,⟨(R Z723 u80 80),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3491,(R Z723 u80 80)⟩,⟨(R u18 Z974 18),Z2179,Z3945,(R u18 Z974 18)⟩,⟨Z1213,(R (R Z2646 u119 119) u123 123),(R Z4039 u107 107),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z1248 57),Z2697,Z4065⟩,⟨(R u65 Z446 65),Z1528,Z3004,(R u65 Z446 65)⟩,⟨(R u16 Z795 16),(R u34 Z1917 34),Z3704,(R u16 Z795 16)⟩,⟨Z1069,(R u111 (R u109 Z2306 109) 111),(R (R Z3972 u79 79) u112 112),Z1069⟩⟩,⟨⟨Z172,(R u82 Z1332 82),Z2762,(R Z4107 u103 103)⟩,⟨Z565,Z1549,(R (R (R Z3119 u92 92) u123 123) u128 128),Z565⟩,⟨(R u82 Z912 82),Z2013,Z3868,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),Z2375,(R Z3995 u107 107),(R u82 Z1120 82)⟩⟩,⟨⟨Z282,Z1398,Z2801,(R Z4137 u112 112)⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),Z3317,Z652⟩,⟨Z952,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3921,Z952⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R Z4025 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1478,(R u57 Z2922 57),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1829 98),Z3503,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1000 82),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3952 u112 112),(R u82 Z1000 82)⟩,⟨Z1217,Z2654,Z4044,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1264,Z2719,Z4071⟩,⟨Z498,Z1533,(R Z3013 u121 121),Z498⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z3765,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1076,Z2341,(R Z3976 u79 79),Z1076⟩⟩,⟨⟨(R u1 Z207 1),Z1344,Z2776,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z614 u80 80) u92 92),Z1617,Z3194,(R (R Z614 u80 80) u92 92)⟩,⟨Z922,Z2021,Z3899,Z922⟩,⟨Z1130,Z2488,Z4002,Z1130⟩⟩,⟨⟨Z300,Z1407,Z2859,Z4144⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),Z3325,(R u109 Z664 109)⟩,⟨Z962,(R u34 Z2128 34),(R Z3931 u112 112),Z962⟩,⟨Z1189,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4029,Z1189⟩⟩,⟨⟨Z391,(R (R Z1497 u95 95) u125 125),(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),Z391⟩,⟨(R u16 Z781 16),(R u98 Z1840 98),Z3585,(R u16 Z781 16)⟩,⟨Z1027,Z2228,Z3957,Z1027⟩,⟨Z1224,Z2671,Z4050,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1286 u121 121),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4075⟩,⟨Z530,Z1538,Z3086,Z530⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),Z3800,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1094 18),(R Z2351 u45 45),Z3981,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2783,(R Z4119 u107 107)⟩,⟨Z618,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z3200 u61 61) u64 64) u190 190),Z618⟩,⟨Z936,Z2053,Z3903,Z936⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2539 u97 97) u121 121),Z4010,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z315,Z1447,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4153⟩,⟨(R Z718 u80 80),Z1746,Z3441,(R Z718 u80 80)⟩,⟨Z967,(R u98 Z2157 98),(R Z3940 u79 79),Z967⟩,⟨Z1200,Z2624,Z4034,Z1200⟩⟩,⟨⟨(R Z405 u80 80),Z1502,(R u57 Z2968 57),(R Z405 u80 80)⟩,⟨(R u16 Z785 16),Z1868,Z3635,(R u16 Z785 16)⟩,⟨Z1044,Z2233,(R Z3962 u79 79),Z1044⟩,⟨Z1228,Z2680,(R Z4056 u112 112),Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,Z2692,Z4061⟩,⟨(R u65 Z437 65),Z1515,Z2978,(R u65 Z437 65)⟩,⟨(R u16 Z791 16),Z1905,Z3665,(R u16 Z791 16)⟩,⟨Z1063,Z2269,(R Z3967 u79 79),Z1063⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1319 82),(R (R Z2752 u119 119) u125 125),Z4088⟩,⟨Z546,Z1545,(R (R (R Z3096 u59 59) u64 64) u188 188),Z546⟩,⟨(R u82 Z907 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3849,(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),(R u109 Z2364 109),Z3987,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2795,(R Z4134 u112 112)⟩,⟨(R Z643 u45 45),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R Z3225 u125 125) u128 128),(R Z643 u45 45)⟩,⟨Z949,(R u57 Z2067 57),Z3917,Z949⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z4020,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2909 u119 119) u128 128),Z4160⟩,⟨(R u16 Z726 16),(R u34 Z1813 34),Z3495,(R u16 Z726 16)⟩,⟨(R u18 Z981 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3946,(R u18 Z981 18)⟩,⟨Z1214,Z2647,(R Z4041 u112 112),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),Z2699,(R Z4067 u103 103)⟩,⟨(R u65 Z449 65),Z1529,Z3007,(R u65 Z449 65)⟩,⟨(R u16 Z796 16),(R u34 Z1922 34),Z3745,(R u16 Z796 16)⟩,⟨Z1070,(R u111 (R u109 Z2317 109) 111),(R Z3973 u79 79),Z1070⟩⟩,⟨⟨Z184,(R u82 Z1334 82),Z2767,(R Z4109 u103 103)⟩,⟨Z595,Z1550,(R (R (R Z3120 u92 92) u123 123) u128 128),Z595⟩,⟨(R u82 Z914 82),Z2016,Z3895,(R u82 Z914 82)⟩,⟨(R u82 Z1121 82),(R u16 Z2448 16),(R Z3996 u107 107),(R u82 Z1121 82)⟩⟩,⟨⟨Z287,Z1399,Z2802,(R Z4139 u112 112)⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1669 1) 34),Z3318,(R u109 Z653 109)⟩,⟨Z953,Z2117,Z3923,Z953⟩,⟨Z1182,(R u98 (R u82 Z2587 82) 98),Z4026,Z1182⟩⟩,⟨⟨Z382,Z1490,(R u57 Z2932 57),Z382⟩,⟨(R u16 Z778 16),(R u98 Z1836 98),Z3505,(R u16 Z778 16)⟩,⟨(R u82 Z1009 82),Z2223,Z3954,(R u82 Z1009 82)⟩,⟨Z1218,Z2664,Z4045,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1267,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4072⟩,⟨Z512,Z1534,(R Z3015 u121 121),Z512⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),Z3773,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1077 18),Z2343,(R Z3977 u79 79),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1355,Z2778,(R Z4116 u107 107)⟩,⟨(R Z615 u92 92),(R u16 Z1618 16),Z3195,(R Z615 u92 92)⟩,⟨Z924,Z2025,Z3900,Z924⟩,⟨Z1135,(R u57 Z2499 57),Z4005,Z1135⟩⟩,⟨⟨Z308,Z1412,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4146⟩,⟨Z671,(R u98 Z1737 98),Z3327,Z671⟩,⟨Z963,(R u34 Z2134 34),Z3933,Z963⟩,⟨Z1190,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4030,Z1190⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1499 u95 95) u125 125),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),(R Z400 u80 80)⟩,⟨(R u16 Z782 16),(R u98 Z1841 98),Z3601,(R u16 Z782 16)⟩,⟨Z1037,Z2229,Z3959,Z1037⟩,⟨Z1225,Z2673,Z4051,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1288,Z2736,Z4077⟩,⟨Z531,Z1539,Z3091,Z531⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),Z3813,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1103 82),(R Z2354 u45 45),Z3982,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2787,(R Z4120 u107 107)⟩,⟨Z621,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z3201 u61 61) u64 64) u190 190),Z621⟩,⟨Z937,Z2056,(R Z3906 u103 103),Z937⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2541,Z4014,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z317,Z1453,Z2897,Z4154⟩,⟨(R Z719 u80 80),Z1751,Z3445,(R Z719 u80 80)⟩,⟨Z970,(R u98 Z2160 98),Z3942,Z970⟩,⟨Z1210,(R (R Z2641 u119 119) u123 123),Z4035,Z1210⟩⟩,⟨⟨(R u1 Z417 1),Z1503,(R u57 Z2969 57),(R u1 Z417 1)⟩,⟨(R u16 Z786 16),(R Z1877 u45 45),Z3637,(R u16 Z786 16)⟩,⟨Z1051,Z2235,(R Z3963 u79 79),Z1051⟩,⟨Z1230,Z2681,Z4057,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),Z2693,Z4063⟩,⟨(R u65 Z440 65),Z1521,Z2991,(R u65 Z440 65)⟩,⟨(R u16 Z792 16),(R u34 Z1910 34),Z3670,(R u16 Z792 16)⟩,⟨Z1064,(R (R Z2270 u107 107) u112 112),(R (R Z3969 u79 79) u103 103),Z1064⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),Z2753,(R (R Z4103 u103 103) u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),Z1546,Z3111,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z909 82),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3854,(R u82 Z909 82)⟩,⟨(R u82 Z1115 82),(R u109 Z2365 109),Z3988,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,(R (R Z1393 u95 95) u123 123),Z2799,(R Z4135 u112 112)⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),(R (R Z3226 u125 125) u128 128),Z650⟩,⟨Z950,(R u57 Z2080 57),Z3918,Z950⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z4022 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2910 u119 119) u128 128),(R Z347 u79 79)⟩,⟨(R u16 Z729 16),(R u98 Z1827 98),Z3496,(R u16 Z729 16)⟩,⟨(R u82 Z997 82),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z3949 u103 103),(R u82 Z997 82)⟩,⟨Z1215,Z2652,Z4042,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u57 Z1254 57),Z2700,(R Z4068 u107 107)⟩,⟨Z486,Z1530,Z3010,Z486⟩,⟨(R u16 Z797 16),(R u98 Z1932 98),Z3749,(R u16 Z797 16)⟩,⟨Z1072,(R (R u109 Z2327 109) u125 125),(R Z3974 u79 79),Z1072⟩⟩,⟨⟨Z185,Z1341,Z2768,(R Z4110 u103 103)⟩,⟨Z606,Z1551,(R (R (R Z3122 u92 92) u123 123) u128 128),Z606⟩,⟨(R u82 (R Z916 u66 66) 82),Z2019,Z3896,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1126,(R u16 Z2450 16),(R Z3999 u112 112),Z1126⟩⟩,⟨⟨Z288,Z1401,Z2804,(R Z4140 u112 112)⟩,⟨(R u109 Z654 109),(R u34 (R Z1729 u2 2) 34),Z3319,(R u109 Z654 109)⟩,⟨Z960,(R u34 Z2122 34),Z3925,Z960⟩,⟨Z1184,Z2594,Z4027,Z1184⟩⟩,⟨⟨Z383,(R (R Z1495 u95 95) u125 125),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z383⟩,⟨(R u16 Z779 16),(R u98 Z1837 98),Z3525,(R u16 Z779 16)⟩,⟨Z1023,Z2224,Z3955,Z1023⟩,⟨Z1222,Z2665,Z4048,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1273,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4073⟩,⟨Z525,Z1535,(R Z3016 u121 121),Z525⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),Z3774,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1083 18),Z2344,(R Z3979 u79 79),(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2781,(R Z4117 u107 107)⟩,⟨(R (R Z616 u80 80) u92 92),(R u16 Z1620 16),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z616 u80 80) u92 92)⟩,⟨Z934,Z2028,Z3901,Z934⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2511,Z4006,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z310,Z1414,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4150⟩,⟨(R u16 Z674 16),(R u98 Z1740 98),Z3328,(R u16 Z674 16)⟩,⟨Z964,(R u98 Z2151 98),Z3936,Z964⟩,⟨Z1191,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4032,Z1191⟩⟩,⟨⟨(R Z403 u80 80),Z1500,Z2965,(R Z403 u80 80)⟩,⟨(R u16 Z783 16),Z1852,Z3613,(R u16 Z783 16)⟩,⟨Z1038,Z2230,Z3960,Z1038⟩,⟨Z1226,Z2678,(R Z4053 u103 103),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1290 18),(R (R Z2747 u119 119) u125 125),Z4078⟩,⟨Z532,Z1540,(R (R (R Z3092 u59 59) u64 64) u188 188),Z532⟩,⟨(R u18 (R Z900 u2 2) 18),Z1959,Z3816,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1107 82),(R u109 Z2361 109),Z3983,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1381,Z2788,(R Z4122 u107 107)⟩,⟨Z630,(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),Z3220,Z630⟩,⟨Z938,(R (R Z2058 u103 103) u112 112),(R Z3907 u107 107),Z938⟩,⟨Z1156,(R u34 (R u18 Z2551 18) 34),Z4016,Z1156⟩⟩,⟨⟨Z318,Z1455,Z2898,Z4156⟩,⟨(R Z720 u80 80),Z1763,Z3488,(R Z720 u80 80)⟩,⟨(R u18 Z971 18),(R u98 Z2163 98),Z3943,(R u18 Z971 18)⟩,⟨Z1211,(R (R Z2642 u119 119) u123 123),Z4036,Z1211⟩⟩,⟨⟨(R u1 Z421 1),Z1504,(R u57 Z2971 57),(R u1 Z421 1)⟩,⟨(R u16 Z787 16),(R u109 Z1886 109),Z3639,(R u16 Z787 16)⟩,⟨Z1053,Z2240,(R Z3964 u79 79),Z1053⟩,⟨Z1231,Z2682,Z4058,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
