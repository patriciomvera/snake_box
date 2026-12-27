import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 132505178595533) (lf 139104664527069)) (node (lf 25840603750411) (lf 132504104607889) (lf 67626206978075) (lf 105562780467216)) (node (lf 963853893275631750) (lf 103916399648923) (lf 1892455) (lf 16241279006)) (node (lf 53328528777241) (lf 1745091) (lf 1974385) (lf 12483076154))) (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 8855446076609906933904) (lf 8658067553)) (node (lf 97316511015053) (lf 133602945163411) (lf 68725987057693) (lf 100065759117336)) (node (lf 50029859659795) (lf 68723839311925) (lf 13282128667113555558440) (lf 15033720928)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 65428660183123) (lf 128655746220096))) (node (node (lf 900812294652502150) (lf 26391433494542) (lf 1745045) (lf 3309861)) (node (lf 5570453523) (lf 65424767508519) (lf 6510338079) (lf 95667980976156)) (node (lf 121508719730843) (lf 139101174472877) (lf 130307900334251) (lf 113261375242286)) (node (lf 1482915) (lf 1053954476615417994) (lf 16443662517) (lf 15705071722))) (node (node (lf 86321394720907) (lf 62126769446953) (lf 1761493) (lf 3211625)) (node (lf 1237015) (lf 35737953558569) (lf 15101206689) (lf 1335326)) (node (lf 423355959239458830) (lf 12953551024) (lf 139104127393965) (lf 12214550582)) (node (lf 100617059377319) (lf 44535523139599) (lf 8389615707) (lf 138552290541646)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 58827026571307) (lf 114912858284177) (lf 139104597409980)) (node (lf 43433863667727) (lf 1466419) (lf 4501428942383386017818) (lf 9664413712)) (node (lf 84122774184073) (lf 103366643826842) (lf 531481937547378726) (lf 12215148598)) (node (lf 35736342700049) (lf 1745101) (lf 576522881958805552) (lf 131953878499386))) (node (node (node (lf 13355835527) (lf 133056342933606) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 102158438002440724053245970) (lf 8657838145)) (node (lf 114910844690577) (lf 8929043885775664726162) (lf 123709890863261) (lf 113259898847256)) (node (lf 102814874558611) (lf 106115557187765) (lf 15638257833) (lf 15704809578)) (node (lf 1008911880453062808) (lf 1646791) (lf 4501537042520552914994) (lf 13825065027))) (node (node (lf 2885902347) (lf 11879702695) (lf 65426781003799) (lf 3309875)) (node (lf 12013723795) (lf 531455546046693414) (lf 6376054863) (lf 13087506460)) (node (lf 121508719730829) (lf 7084401006900703232156) (lf 1941613) (lf 15369355310)) (node (lf 1482925) (lf 14027432139) (lf 16980549813) (lf 16241942642))) (node (node (lf 112710479093899) (lf 97318524526737) (lf 15101255833) (lf 3342701)) (node (lf 47830836387863) (lf 35737953443865) (lf 106994141352965631956762658) (lf 12885426206)) (node (lf 18144022470681) (lf 1597507) (lf 9298226494919463764140) (lf 126456051843126)) (node (lf 100617059360903) (lf 423381800648753166) (lf 8255332411) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 96218878664843) (lf 123709085556881) (lf 1056891)) (node (lf 113809185431687) (lf 63225878470707) (lf 53332555816989) (lf 128652524994576)) (node (lf 10805780629) (lf 1548349) (lf 15638257831) (lf 12886237248)) (node (lf 88521223381137) (lf 56630687948871) (lf 16175177905) (lf 13087801408))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 963886882651390098) (lf 3293443)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 1135030266232471756) (lf 15369175064)) (node (lf 102265051635858) (lf 103916399665309) (lf 8855486620552901755048) (lf 16241680498)) (node (lf 811043) (lf 1908937) (lf 134156727894226) (lf 737347))) (node (node (lf 13624254603) (lf 35737416622125) (lf 531476438915366934) (lf 3178821)) (node (lf 14161436819) (lf 100617327796375) (lf 576514084926357584) (lf 123155772080156)) (node (lf 8117414157133615939724) (lf 1581121) (lf 110016824881924623227781164) (lf 133052584837166)) (node (lf 1368103) (lf 14832771277) (lf 7986896951) (lf 13825163342))) (node (node (lf 112711552868493) (lf 106114751783057) (lf 1843413) (lf 3219847)) (node (lf 47832447049751) (lf 67623924949019) (lf 8929278099347788546210) (lf 14362001438)) (node (lf 18144022437905) (lf 811075) (lf 1974447) (lf 138550679928886)) (node (lf 8486322024707295297670) (lf 53331750412361) (lf 2072701) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 16107044965) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 132505178546321) (lf 1007711)) (node (lf 927820697673220230) (lf 133602945179827) (lf 68725987057749) (lf 85772107743256)) (node (lf 32437673631771) (lf 68723839311931) (lf 1044962122311188646) (lf 14362001443)) (node (lf 123705863938193) (lf 127008023109831) (lf 132507057856721) (lf 123158187999296))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 14832804051) (lf 3178789)) (node (lf 1812127763) (lf 16443154611) (lf 1135028616360984732) (lf 133051108442136)) (node (lf 51131384569883) (lf 139100906021021) (lf 549498535348355114) (lf 102266258800686)) (node (lf 1859747) (lf 58829979639883) (lf 133605831098546) (lf 1876163))) (node (node (lf 11476885643) (lf 35737416622097) (lf 14430036119) (lf 3277139)) (node (lf 99516339658901) (lf 100617260679318) (lf 576514084926259232) (lf 131951865233436)) (node (lf 52228882915351) (lf 576496490458251296) (lf 139104127639725) (lf 12214362166)) (node (lf 56628540203047) (lf 14832738445) (lf 2007273) (lf 126457662455886))) (node (node (lf 1171471) (lf 132503030833297) (lf 15101141145) (lf 10939924496)) (node (lf 118209782161559) (lf 549472143847866394) (lf 1876195) (lf 1875998)) (node (lf 53328528793617) (lf 1859779) (lf 1892559) (lf 113262180548666)) (node (lf 11879653543) (lf 62128917192781) (lf 4722929499901061333052) (lf 1876058))))) (node (node (node (node (node (lf 1138823) (lf 16912449626) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 114912858316945) (lf 139104664527037)) (node (lf 25840603750407) (lf 8855234388183685070992) (lf 4501428942933745877066) (lf 13087408144)) (node (lf 963870385950048390) (lf 102816351084699) (lf 65427989127267) (lf 16912449566)) (node (lf 35736342732817) (lf 1679561) (lf 70926084186161) (lf 15369453626))) (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 8633913991695749628042) (lf 1728595) (lf 8658067521)) (node (lf 114910844559503) (lf 133603213598867) (lf 139103322218709) (lf 102264782405656)) (node (lf 32437673615371) (lf 68723839311917) (lf 13282160193960214593576) (lf 1876131)) (node (lf 123708011454609) (lf 8486466154191170060422) (lf 67627683438643) (lf 131954281152576))) (node (node (lf 1138699) (lf 25841342136334) (lf 16443482325) (lf 3326245)) (node (lf 10134659219) (lf 65424767508503) (lf 6376087639) (lf 100066027552796)) (node (lf 103914654638221) (lf 139101174472861) (lf 15772442795) (lf 117659421818926)) (node (lf 1417385) (lf 1053955576127045770) (lf 139104664576213) (lf 16107044931))) (node (node (lf 95117487743115) (lf 62126769446929) (lf 14430150809) (lf 3342697)) (node (lf 17044108140563) (lf 35737953558553) (lf 123709823778976) (lf 11677319198)) (node (lf 423355959239426062) (lf 12953551008) (lf 9298240007368016167116) (lf 123157516910646)) (node (lf 96218610196615) (lf 423382350740144198) (lf 8389615675) (lf 14362034262)))) (node (node (node (node (lf 1204363) (lf 128657893703776) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 132506252353743) (lf 139104597278908)) (node (lf 96216999387275) (lf 32439284441139) (lf 1810525) (lf 123154966773776)) (node (lf 10268893333) (lf 103366643761306) (lf 531481387455791142) (lf 12482723875)) (node (lf 53328528744465) (lf 1876173) (lf 576522881690370096) (lf 133053390143546))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 133605092925651) (lf 3162371)) (node (lf 6493974569610265067656) (lf 8929061900174174208146) (lf 139103322218653) (lf 117657945423896)) (node (lf 102814874558603) (lf 106115557187757) (lf 16175145161) (lf 16107044899)) (node (lf 319523) (lf 15638012103) (lf 134706483716275) (lf 13826023502))) (node (node (lf 5033385995) (lf 11745452199) (lf 65426780905495) (lf 3211577)) (node (lf 14161207443) (lf 531455546046693398) (lf 6376054815) (lf 113260167282716)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 68727060930667) (lf 126455514972206)) (node (lf 1876141) (lf 14832738507) (lf 9298262528114529304756) (lf 16912449603))) (node (node (lf 112711552835723) (lf 106114751783081) (lf 1761481) (lf 3285391)) (node (lf 47832447000599) (lf 11511025036863824265240) (lf 133606435250403) (lf 548894)) (node (lf 18144022470673) (lf 581699) (lf 1974507) (lf 128655075131446)) (node (lf 127005875364007) (lf 936862535504150670) (lf 8255266907) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 15435874405) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 132505178579089) (lf 1056887)) (node (lf 113811198713999) (lf 63225610002451) (lf 51133398294557) (lf 131951059927056)) (node (lf 10268876937) (lf 35738222026805) (lf 128108608413863) (lf 1597603)) (node (lf 106113677893785) (lf 56630151012359) (lf 16175145169) (lf 113262583201856))) (node (node (node (lf 9740205152083120300038) (lf 133057014022256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12684992653) (lf 1089987672217763986) (lf 3326211)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 1008927826794610844) (lf 126454038577176)) (node (lf 102265051635850) (lf 139100906021045) (lf 59930564976683) (lf 16912449571)) (node (lf 1368227) (lf 1646729) (lf 134156727894194) (lf 1597530))) (node (node (lf 10403045515) (lf 62125695688749) (lf 531476438915268630) (lf 3227973)) (node (lf 1220629) (lf 100617260679318) (lf 436900847076114464) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 70922862567481) (lf 139104396091627) (lf 138550143057966)) (node (lf 30239724216359) (lf 15906513101) (lf 7986798679) (lf 123159127523406))) (node (node (lf 774704907479523466) (lf 132504104607919) (lf 15101239449) (lf 83572547584016)) (node (lf 100615582834835) (lf 67623924883483) (lf 827491) (lf 737310)) (node (lf 35736342749209) (lf 1630403) (lf 1925351) (lf 105565599039546)) (node (lf 1384489) (lf 62128917192783) (lf 68727732019293) (lf 138552827412566)))) (node (node (node (node (lf 2617434119) (lf 16108003440) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 132506252353681) (lf 974943)) (node (lf 927837190414786698) (lf 133603213615283) (lf 53332555767837) (lf 10200793112)) (node (lf 50029859676187) (lf 68723570860085) (lf 1908841) (lf 14362632278)) (node (lf 123708011454621) (lf 118211393151111) (lf 132507057660081) (lf 12885729344))) (node (node (lf 110511187435657) (lf 1433647) (lf 16443416787) (lf 3195173)) (node (lf 5570224147) (lf 16443220149) (lf 6510338139) (lf 138548666662936)) (node (lf 3394471143134332141588) (lf 106115557138589) (lf 549497984988561450) (lf 105564793733166)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 2007157) (lf 15435874371))) (node (node (lf 13624369291) (lf 62126769446959) (lf 118211661586583) (lf 3318163)) (node (lf 117108525703317) (lf 12282282134) (lf 15101305041) (lf 133051376877596)) (node (lf 144132232251097102) (lf 576496490189815840) (lf 139104396091597) (lf 13087719478)) (node (lf 56628003266567) (lf 15906480269) (lf 1999080) (lf 128656685744206))) (node (node (lf 25840603766799) (lf 106114751733905) (lf 1843353) (lf 95667175669776)) (node (lf 118209782145171) (lf 549472143847800858) (lf 1908965) (lf 15435874334)) (node (lf 53330676293663) (lf 11953940565911115726914) (lf 1892527) (lf 117660227125306)) (node (lf 11342766217) (lf 62128917192777) (lf 4722929499901061201980) (lf 15435874394))))) (node (node (node (node (node (lf 1204359) (lf 15033213024) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 123709085573321) (lf 139104664395965)) (node (lf 43432789794823) (lf 8855301943827497320592) (lf 4501428942933745877018) (lf 113259361976336)) (node (lf 1253401) (lf 846779546229620890) (lf 65427989127207) (lf 11678277678)) (node (lf 53328528777233) (lf 1745097) (lf 576522881959002192) (lf 126456320278586))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 63228026200147) (lf 8657969249)) (node (lf 97316510998665) (lf 6863008549520194945170) (lf 123709890928797) (lf 105563317338136)) (node (lf 50029859659787) (lf 68723839311901) (lf 16175145191) (lf 15435874339)) (node (lf 864779649611399312) (lf 7047028807) (lf 4501537042520553046098) (lf 133053792796736))) (node (node (lf 1812062219) (lf 97318524510375) (lf 14832803989) (lf 3162407)) (node (lf 12013707411) (lf 65424633258023) (lf 6376087631) (lf 102265050841116)) (node (lf 121508719763613) (lf 139100905971869) (lf 15772246187) (lf 11677679662)) (node (lf 1482921) (lf 1679437) (lf 139104664576181) (lf 16107724912))) (node (node (lf 112709673787531) (lf 91882494649641645356941328) (lf 15101255881) (lf 3244397)) (node (lf 17044108140551) (lf 31339772715033) (lf 1859683) (lf 12214255646)) (node (lf 423355409148067854) (lf 106115489988768) (lf 9298240007368016167084) (lf 12214640694)) (node (lf 100616656707719) (lf 423382350740144142) (lf 8255332459) (lf 123159664394326)))) (node (node (node (node (lf 1335435) (lf 131956428636256) (lf 1335435) (lf 1335435)) (lf 58827026554891) (lf 123709085573265) (lf 139104060407996)) (node (lf 113809185431691) (lf 63225610018867) (lf 53332555817045) (lf 15369109520)) (node (lf 10805780631) (lf 846779546229620890) (lf 15638257891) (lf 12483584058)) (node (lf 53330676293657) (lf 1026937276964864194) (lf 16175177961) (lf 138550948364346))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 133604958691475) (lf 3187075)) (node (lf 7674566190327676371080) (lf 8929061901273685835922) (lf 139103053717661) (lf 10201284632)) (node (lf 837755303000948874) (lf 106115557187741) (lf 16175145129) (lf 16107462768)) (node (lf 352291) (lf 1712329) (lf 134706483585203) (lf 14362001475))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 531476438915366982) (lf 3277117)) (node (lf 12013756563) (lf 531455546046595094) (lf 6375989279) (lf 117658213859356)) (node (lf 8117288054694580748428) (lf 9298010295745849426076) (lf 62129722712109) (lf 128654538260526)) (node (lf 1876149) (lf 15906480331) (lf 7986896999) (lf 16913031292))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 14430052505) (lf 3252619)) (node (lf 30238650327059) (lf 1531963) (lf 8634112179769926238370) (lf 1597470)) (node (lf 35736342749213) (lf 614467) (lf 1974503) (lf 131953610063926)) (node (lf 127005875298439) (lf 1712209) (lf 8255266875) (lf 128657222615126)))) (node (node (node (node (lf 873787397950750854) (lf 15436914790) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 132506252353737) (lf 1056863)) (node (lf 113811198697611) (lf 92487031319405306755432466) (lf 51133398229021) (lf 133050571571216)) (node (lf 720660063086346376) (lf 35738222026797) (lf 15504007335) (lf 13825064995)) (node (lf 123705863938201) (lf 56630687883271) (lf 16175145137) (lf 117660629778496))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 6241820755) (lf 3350935)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 1135030266232471708) (lf 128653061865496)) (node (lf 102264984453258) (lf 103916399599773) (lf 549498535348551754) (lf 16912769148)) (node (lf 1400995) (lf 15638012041) (lf 134156727763122) (lf 15033172035))) (node (node (lf 11476787339) (lf 35737416622121) (lf 14430134471) (lf 3342661)) (node (lf 46730922074131) (lf 12282380454) (lf 576514084926357536) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 292766964886405152) (lf 132507057873101) (lf 102266795671606)) (node (lf 56628003282983) (lf 14027432077) (lf 7986798647) (lf 13825253454))) (node (node (lf 918828891648401546) (lf 106114751766673) (lf 1745049) (lf 85771570872336)) (node (lf 118207768879251) (lf 270248416591036442) (lf 860261) (lf 15033171998)) (node (lf 53328528793625) (lf 1663171) (lf 1925327) (lf 12482797626)) (node (lf 3825541159) (lf 53331750412305) (lf 68727731888189) (lf 15033172058)))) (node (node (node (node (lf 9597689991) (lf 16241279077) (lf 9597689991) (lf 9597689991)) (lf 8633913991695816810658) (lf 8855446076609906966728) (lf 70376932425822)) (node (lf 927837190347636870) (lf 102816619585683) (lf 68725987057741) (lf 10939990040)) (node (lf 50031738724379) (lf 68723570860077) (lf 62129454243913) (lf 737315)) (node (lf 106113677861009) (lf 127008023044231) (lf 1085497268139327664) (lf 15369502784))) (node (node (lf 900803498022609030) (lf 26391433527334) (lf 1810645) (lf 3227941)) (node (lf 3422773267) (lf 1098981675319574676) (lf 6510338135) (lf 10469228572)) (node (lf 121506840682651) (lf 139101174472885) (lf 15906726115) (lf 11677491246)) (node (lf 1384611) (lf 129206375243915) (lf 16980549875) (lf 15436636262))) (node (node (lf 13624500363) (lf 62125695688721) (lf 118211594469526) (lf 3162467)) (node (lf 954848893111279762) (lf 100617260679318) (lf 15101304993) (lf 138548935098396)) (node (lf 3468132018089646800910) (lf 106115557105825) (lf 139104396091565) (lf 113261912113206)) (node (lf 56628540137479) (lf 8707854109071898132620) (lf 8389615731) (lf 131955220676686))) (node (node (lf 43432789811215) (lf 132504104607913) (lf 1646745) (lf 100065222246416)) (node (lf 118209782145159) (lf 549471593488007194) (lf 1941733) (lf 15704342558)) (node (lf 18143888220177) (lf 1646787) (lf 1695919) (lf 12482986042)) (node (lf 15637749927) (lf 62128917192721) (lf 4722929499900524331068) (lf 15704342618))))) (node (node (node (node (node (lf 1335431) (lf 15369764960) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 132505178595529) (lf 139104597410012)) (node (lf 43433863536647) (lf 8855301943827497287824) (lf 4501428942933745811482) (lf 117657408552976)) (node (lf 144128933447761928) (lf 103366643826858) (lf 65427854876711) (lf 12214255651)) (node (lf 53330676293661) (lf 1876169) (lf 576522881959002160) (lf 128655343566906))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 63228026216531) (lf 8657969217)) (node (lf 114910844559501) (lf 8929061901273753084066) (lf 139103322218701) (lf 13087473688)) (node (lf 50031738740763) (lf 95509714816837451367415836) (lf 15638257865) (lf 15436374118)) (node (lf 1008894837687255184) (lf 7047094345) (lf 4501537042520553046066) (lf 138551351017536))) (node (node (lf 2885804043) (lf 11879702699) (lf 1761367) (lf 3244337)) (node (lf 10403111059) (lf 65424633159703) (lf 6376087583) (lf 105563585773596)) (node (lf 103914386137229) (lf 139100905906333) (lf 1062978719843958954) (lf 123156980039726)) (node (lf 1876137) (lf 7315529805) (lf 16980549845) (lf 16241279043))) (node (node (lf 95118293049483) (lf 106114751783085) (lf 1843415) (lf 3260781)) (node (lf 30238650343447) (lf 35737953542169) (lf 63229100089443) (lf 12482723870)) (node (lf 1318945) (lf 12953452704) (lf 8855504637150434525356) (lf 15369420854)) (node (lf 127005875314855) (lf 423382350740111374) (lf 8255332443) (lf 14362124374)))) (node (node (node (node (lf 1597579) (lf 133055940280416) (lf 1597579) (lf 1597579)) (lf 102816082665643) (lf 132506252353741) (lf 1139544861982818492)) (node (lf 96216999387271) (lf 32439284424723) (lf 68725987057755) (lf 126453501706256)) (node (lf 10268893321) (lf 102816283967642) (lf 128108608643239) (lf 12885426211)) (node (lf 53330676293649) (lf 1630279) (lf 16175177937) (lf 12885450816))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 133605092909203) (lf 3195139)) (node (lf 7674638247921714299016) (lf 1482805) (lf 139103053652125) (lf 123155503644696)) (node (lf 85772310036618) (lf 139101174472891) (lf 15638012073) (lf 16241279011)) (node (lf 417827) (lf 15638077641) (lf 133605898215603) (lf 14362894422))) (node (node (lf 11476770955) (lf 1450033) (lf 423386199232135190) (lf 3350935)) (node (lf 14161240211) (lf 531454995955236886) (lf 1843297) (lf 10469720092)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 68726792478765) (lf 131953073193006)) (node (lf 1026919682631073954) (lf 13758980237) (lf 7986896983) (lf 117661569302606))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 1761433) (lf 3187075)) (node (lf 30238650327047) (lf 67624059232299) (lf 8929260084949279064226) (lf 13825064990)) (node (lf 53328528793629) (lf 680003) (lf 1974479) (lf 133053121708086)) (node (lf 8486285992611741450374) (lf 53331750412365) (lf 8255135803) (lf 131955757547606)))) (node (node (node (node (lf 1105927) (lf 15705350250) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 123709085524113) (lf 1007735)) (node (lf 783705509597364358) (lf 102816619602099) (lf 68725718605853) (lf 138548129792016)) (node (lf 1269787) (lf 35738222026781) (lf 15503777959) (lf 13825761358)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 16174948529) (lf 12885639232))) (node (node (node (lf 92918464454791) (lf 138554706460786) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 1745107) (lf 3293449)) (node (lf 1204243) (lf 12148170901) (lf 1135030266232406172) (lf 131951596797976)) (node (lf 1286173) (lf 139100906021037) (lf 549498535348551722) (lf 100067235512366)) (node (lf 1466531) (lf 1663051) (lf 1099011914909499570) (lf 15033983072))) (node (node (lf 13624270987) (lf 62125695688745) (lf 14430134423) (lf 3211591)) (node (lf 86321931657363) (lf 12282380438) (lf 4722803383716721328160) (lf 128653330300956)) (node (lf 17044242358287) (lf 576496490458316832) (lf 139104127639757) (lf 105565330604086)) (node (lf 30239724199943) (lf 15906611405) (lf 7986667575) (lf 15369617486))) (node (node (lf 918828892453707914) (lf 132504104607917) (lf 1843401) (lf 9663922192)) (node (lf 100615582834823) (lf 549472143847866410) (lf 893029) (lf 827422)) (node (lf 35736342749201) (lf 1728707) (lf 1925295) (lf 13087752250)) (node (lf 7046897705) (lf 62127843434513) (lf 4722929499901061333084) (lf 827482)))) (node (node (node (node (lf 10134560903) (lf 16242221170) (lf 10134560903) (lf 10134560903)) (lf 8633859947400709554314) (lf 8855446076609906966672) (lf 8658067569)) (node (lf 1187857) (lf 133603213631667) (lf 53332555702301) (lf 95667712540696)) (node (lf 32437673615379) (lf 68723570860061) (lf 62129454243881) (lf 1335386)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 1990771) (lf 126456722931776))) (node (node (lf 900812294115631238) (lf 26391433527310) (lf 2007253) (lf 3260709)) (node (lf 5570256915) (lf 1499191) (lf 6510338127) (lf 10940022812)) (node (lf 103914386186389) (lf 106115557073053) (lf 15906726059) (lf 13087653934)) (node (lf 1417379) (lf 927853687049044106) (lf 16443662549) (lf 15704342595))) (node (node (lf 7453250302387237781643) (lf 35737416572945) (lf 15101255893) (lf 3260771)) (node (lf 954862087250813074) (lf 31339772813337) (lf 123709890896033) (lf 286750)) (node (lf 423355959239458838) (lf 106115489988768) (lf 132507057627309) (lf 117659958689846)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 8389615723) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 132503030800529) (lf 1008923978503880856) (lf 102264245534736)) (node (lf 819738705199775878) (lf 103916399648939) (lf 2007269) (lf 16107044894)) (node (lf 35736342732825) (lf 1679555) (lf 1080992568866095278) (lf 123157785346106)) (node (lf 11879653513) (lf 123709085573325) (lf 4612235521360850026556) (lf 16107044954))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20e6345825d0e8d 0x20ee12e82630e75 0x20ec33d825b0d01 0x20f61d6838c9077) (w 0x142a41fc07b047d 0x49c0af484183b2 0x211602a80969087 0xe32423c1270efd)) (q (w 0x130426c446d88da 0x17bc30e484982f6 0x1bfc1fe86769097 0x213e1e4883c909b) (w 0x102620184090719 0x1362428c1d90479 0x96c1ad485387da 0x1ffc24886d890ab))) (q (q (w 0xff40c584d890af 0x17ac2f6877c90b3 0x2176093816090b7 0x1304379485f82f6) (w 0x131c37a48618976 0x8fa430c8610fea 0x219637388638416 0x219e0bd81770d15)) (q (w 0x21a60db82a30029 0x58a435c25b0479 0x21be0ba886d81ce 0x21c6115822d0c11) (w 0x1e32439c5bd0b69 0x1dca43ac7a7065a 0x21d643a83430672 0x21de3d7871b0029)))) (q (q (q (w 0x21e637483430e05 0x1bca43dc27d06cd 0x17843c6487d8986 0x18a43bf487f8efa) (w 0x188c40848818ee6 0x1fd431487969107 0x1ecc38f8014910b 0x1df4094812b0e3f)) (q (w 0x1cd43e68014910f 0x1e4438880149113 0x1c843db80148e23 0x1ddc38680148e43) (w 0xd9c117834c8e1b 0xffc271488b86c6 0x11e4239838d094e 0x129c251838c911b))) (q (q (w 0x118e231846c911f 0x11b626284c90fc5 0x4c6099800b0261 0x4ce3c9857d0e75) (w 0x1f3a448c3ff0719 0x11b623686ef0996 0xbe2391c7230029 0x13fc30348938512)) (q (w 0x175c3ab489589fa 0x175c37848978f2a 0x1c2400a48998dca 0x175c3b847098eb6) (w 0x227610085da9137 0x73a44fc267039d 0xdea38dc7e90e36 0x13fc30448a18ca2))))) (q (q (q (q (w 0x1cd40e748a389fa 0x18d432147359046 0x9ac44f46358376 0xd8411483068c87) (w 0x13fc2d9489f8656 0xcbc18448a589f2 0x22a602c8306914f 0x6dc16e48ab8612)) (q (w 0xddc22e48ad8366 0x173c3d248af86e6 0x9cc1b048b18f2a 0x22d62de85b29167) (w 0x22de3a982731069 0x1bec31285250dfd 0x14943f548b98dea 0x9dc1b248bb8fde))) (q (q (w 0x1aec30f86b6917b 0x6cc0db82d4917f 0x230e0b186e29183 0x231637184cb0e85) (w 0xb521d1c3730745 0x17bc3fe48c7856a 0x17a464c85b0f0e 0xf9c37748cb8262)) (q (w 0x7ac4638642919b 0x133437146439182 0x21f437848c18e82 0x132c26387e290fb) (w 0xa7c373487d90fa 0x1c0c2ee85e30e02 0x23360b188cc919f 0x1c16382873f0029)))) (q (q (q (w 0x22b645788ad0029 0x1c5e3d587170029 0x234638084e70df9 0x1fd2469c4e71015) (w 0x16c246ac6d10236 0x7ba46bc4f909fe 0x17343f848d98366 0xa5c18348db8ba6)) (q (w 0x13fc2ed48dd8652 0x125c3fa48df89f6 0xbea470c6d11022 0x1dfa471c31f0416) (w 0xa4417c48e58612 0x1d840ec87fa91cf 0x23ae14885a691d3 0x8fa476c2890b4d))) (q (q (w 0x13f42b448ef849e 0x23c618f85fc8ad3 0x1fd2479c20b0485 0x18aa47ac7d3098a) (w 0x431c88f78cde 0x82410688f98376 0x23ee1278240841b 0x18ae316862b0001)) (q (w 0x17f2316c289059d 0x16ec2fc48fd8a96 0x240617182cc91ff 0xd82481c4e70a75) (w 0x71413e8905869a 0x12fc3e849078386 0xb3247ac8f50976 0x101c1c6490983b2)))))) (q (q (q (q (q (w 0x242e0ec8242880f 0x13be0dc84f909dd 0x181a164c1d90591 0x97411f490d8aa6) (w 0x24460ec8240921f 0x182a489c2910595 0xaec30349158572 0x166c2b349178c1a)) (q (w 0x24661d980b48b37 0x1a4a48dc32f0c15 0x96c48ec74f04b2 0x20ec48e491f8476) (w 0x2486105823c923b 0xe32491c54b0b11 0xbc1f54925887a 0x10fc1c64927804e))) (q (q (w 0x10fc1d9838c9253 0x117c232838c9257 0xe6e1cd845c88bf 0x17da496c4770719) (w 0x82c3b9492f8a92 0x24ce15a83489263 0xa1614381c30509 0x1422143c07f047d)) (q (w 0x24de28d893583b2 0x14d249cc2910b51 0x1014448493b89ca 0x1a9c34e8014880b) (w 0x447b86508d3b 0xad41b1465186f6 0x13b247bc2a51123 0x23e249ec57b0aee)))) (q (q (q (w 0x52147c28b051e 0x10541c641bd837a 0x25061d7838c927f 0x9024a1c29f05b9) (w 0x251e343894584ba 0xb524a4c29f061d 0xc2a0f7c1c503de 0x8bc1b1494b8656)) (q (w 0xeb4271494d86ce 0x254621f8606929f 0x254e207858f071a 0x25563a084c90e85) (w 0x13b24abc4970bf9 0x18a43d344ed89f2 0xea41cf49598c42 0x12d41c484b692b7))) (q (q (w 0x12de1fe84d8896b 0x13524aec4430b61 0x19f24afc6190c22 0x1d4a4b0c73700f6) (w 0x17ac3ff49638c16 0x186630c815e92cb 0x259e26580e902bd 0x20324b4c29f0b71)) (q (w 0x138a4b5c62908ce 0x18724b6c1a30822 0x109c242496f8c42 0x259a4b9c5ef12e3) (w 0x189c30e49758232 0x25e61f983e492ef 0x25ee2ef854b0a69 0x121a4bec19306c5))))) (q (q (q (q (w 0x11cc1c6497f824e 0x11c4496498188f2 0x24fe207893e925b 0x17ac1dc811b090d) (w 0x26161dc853a9307 0x261e15c82bb060d 0x57a4c4c07d02c1 0x5ac34c498b8232)) (q (w 0x74020498d8ce6 0x121a00ec0b50162 0x16ca4c7c5e1091e 0xfec2c24991853e) (w 0xfcc2c2451d8a3a 0x265608d815e9327 0x1f44cbc3f507c9 0x266e03e81629333))) (q (q (w 0x57a4cec49109a9 0x5d4371499f81e2 0x268e10d89489343 0xd9a4d2c48f09a9) (w 0xfd426c49a784f6 0x26ae24584d49353 0x1a7a4d6c1f911b1 0x128426a49af82ea)) (q (w 0x26ce19c86c09363 0x258c24784910ea6 0x45c4b34963891e 0x258e2458962936b) (w 0xdea4dbc32d12f9 0x178c30e46558caa 0x26ee0b3815e9373 0x13424dec07902c5)))) (q (q (q (w 0x27063a989bf891e 0x18724e1c53d0b61 0x14b42ed49c58bc2 0x270e2df89c2938f) (w 0xf8a4e4c21b10d1 0x47417c49cb8722 0x13524e7c31f139b 0xe443a049d1831a)) (q (w 0x27560d0836293a7 0x1d1a4ebc27d06c1 0x1d243a78625125a 0x16ec2fb49d98e7e) (w 0x1d4c30f85b10bef 0x15543a785490a7a 0x155c3a9848f0bc2 0x1d2439f89c3071a))) (q (q (w 0x27761f9858893b7 0x1d0c4efc5d30c39 0x1d4c2f0861f08ce 0x1d043a5874f098a) (w 0x15544ed87470aea 0x1d2439f838d0aae 0xac46c45559386 0x1d124e1c2d505ae)) (q (w 0x13422aac5730aaa 0x1d041f9874f0c4a 0x12124edc74f0aea 0x123c4ed49e1824e) (w 0x276e25d85570ea6 0x1d244ed84370719 0x264a4edc5550e7e 0x15d43a049938c4a))))))) (q (q (q (q (q (q (w 0x276e4ed874693c7 0x276a4f2c3910899 0x12ec24149db8ad6 0x276e4ed874493cf) (w 0x25543a184230899 0x174c2ba89d30aea 0x15544ed84670e86 0xfcc26845558e96)) (q (w 0xb5a4edc74113a7 0xa642d949e98196 0x194c1bd49eb8b82 0x15562b9855486f7) (w 0x1212329c48f13cd 0x12ec4df49e7822e 0x181c24584d093db 0x15544f687530b7a))) (q (q (w 0x1d3c3a083f30976 0x16f430349ed8aea 0x1b8a4e0c9c113df 0x27b43a249af935e) (w 0x27b4233874693db 0x27c609382fc93db 0x27ba4f9c0e702bd 0x18943a98747111e)) (q (w 0x27d639f87490c3e 0x1d0c2f089df0e95 0x27d44f6857512aa 0x25563a285550e9e) (w 0x15d446289db0e8d 0x1d4c4f7848b094e 0x1d2439f838d12aa 0x15543a789f513da)))) (q (q (q (w 0x276e0fe853092ab 0xfdc27181990cf5 0xa642da49ed87da 0x276c16d49f58b82) (w 0x27e6247874493ef 0xf924fdc17509a9 0x123c26b49fd80fa 0x46c4d9873893ff)) (q (w 0x15ac4aa49b3824e 0xfcc21e89c092ab 0x15ac3a0874f13b2 0x23141c485550aea) (w 0x1d24230892d0e8e 0x1d144aa83890e7e 0x25fe2f7897e92ab 0x27062f7811d090d))) (q (q (w 0x181a4ecc1751349 0x181c3a94a018946 0x135a501c48b091e 0x223c3034a058916) (w 0x25562b98954940f 0xd6a504c61f0c39 0x1f433d4a0b85c6 0x13be1bc84ee941b)) (q (w 0xaaa276c1b909d9 0x6cc0f842ab836e 0x10c61bb843083e3 0x13c22e5c4ff0b95) (w 0xdcc1cf44f18372 0xaa60db82a8873f 0x872219c3770865 0x6d4110421d836a))))) (q (q (q (q (w 0x87e0da821e8443 0xab21dfc375077d 0xdcc1d042ad836e 0xa9e0db82a68743) (w 0x88a152c1b70549 0xdd41e04223836a 0x159e27e85668783 0x213a1e1c3750785)) (q (w 0x13ec298484f86ea 0x158e27e85628a63 0x24722b2c4fd0ac9 0x13fc495491d86a2) (w 0x24f60dc893c9257 0x25aa1b9c37312b5 0x18a4424495b8c4e 0x148627a85209093))) (q (q (w 0xa52291c4f50a45 0x13dc2a84295835e 0x10a61b784288aa3 0xe5a0efc1ab03bd) (w 0x6c4274439786d6 0x13a6260886e8363 0x210a2cdc4fd0b35 0x12ec4c7486f898e)) (q (w 0x2166312885892d7 0x12da47bc1b711ed 0x130442f44b78c4a 0x238e2f188e290bf) (w 0x8320f7c1c103dd 0x12f4229420d835a 0x254e26d8952931f 0x1362507c62909a9)))) (q (q (q (w 0x13344c44a11897e 0x284e25d89a49313 0x161250ac4c102bd 0x12ec24245858c4a) (w 0x28662eb861c942f 0x2332461c8c51185 0x18c400048cd88da 0x18ce31980008c63)) (q (w 0x6ea000c62f0001 0x18ec0dd462f8c72 0x18ee31e81ba8c73 0x6ea31ec63f0375) (w 0x19bc32e41bb8c82 0x190633786448c7f 0x18e2000c6710001 0x19b431d46398ce2))) (q (q (w 0xdee336837a8c77 0x199a322c66b0cbd 0x19ac31e465d8cd6 0x18de32d86368c7b) (w 0x18ca318c65b0c61 0x6cc00a46338c9e 0x7060e080148367 0x520dcc1b90029)) (q (w 0x6dc00a41b5836a 0x6fe0df8014836f 0x52327c6e10029 0x1cc400a465b8e4e) (w 0x199e39680148cbf 0x52335c6bf0029 0x19e400a466d8e52 0x1e00381ce802b)))))) (q (q (q (q (q (w 0x73a006c00d039d 0x1c4c0e740118022 0x13cc1b881b0839f 0x13ce3dc87228363) (w 0x13c2337c37909d9 0x13e449e44f189f2 0x6e61bc81b88ce3 0x166a0e7c7b9039d)) (q (w 0x1bb4327459b87a6 0x196e3de865a8c9f 0x199a32fc7c90cbd 0x1b2433546678f8a) (w 0x19b63e0866c8cd7 0x267a00ac6830029 0x12fc4bc46798996 0x1b86263897e8d7f))) (q (q (w 0x25d2389c41512a5 0x1884509472382d2 0x1ca626189728e4f 0x1872396c3b91395) (w 0x1d2449647318bd6 0x8446c47b98e7e 0x3400381b6927b 0x1b8c093896692a7)) (q (w 0x131c37149738d3e 0x47436049798e8a 0x25fe24584a9090a 0x277a4cfc3b90905) (w 0x23162338743118a 0x16ca4e5c55b140d 0x119c50dc43101a2 0x1cfc2768a1d8b62)))) (q (q (q (w 0x287e4aa87b90712 0x4ba510c059043d 0x8ac10f4a2380b2 0x289e1878a258612) (w 0xd62514c00b019e 0x23143a54a2b8632 0x25543a687450bd6 0x28b609382f8918b)) (q (w 0x1b0424589830dc5 0x28be2b787410952 0x1a7c073807d1185 0x59c0d0867b0dc6) (w 0x119c51784e312da 0x25a439b856f0e82 0x255439f84ed0e9a 0x17fa461c7b9081e))) (q (q (w 0x17ac17d84870a66 0x1b0408e8533863e 0x16ec3a6848b0952 0x17fe39c87530c2a) (w 0x1d0c0b381a112e5 0x1ce42ff846709c6 0x1d3c39d840f1186 0x16f43a9861f0c46)) (q (w 0x17fe30a87b912aa 0x10c2461c3b90911 0x25ce1c48a2908ce 0x25fa324c6310c91) (w 0x108c3a687450bd6 0x49c24b853292ff 0x138c0cd86e30d82 0x103c4b9873912fe))))) (q (q (q (q (w 0x187c311874f0e76 0x17fc2d685bd0ea6 0x287c2dd88c50c2a 0x1d143dc89550e9a) (w 0x17fe08d86788a67 0x16e2462c43912b9 0x25ea21dc5b30876 0x15e43a0495d8772)) (q (w 0x25ee074898a92e7 0x25fe30582350acd 0xc8c31a4a1f9402 0x255e18f8956945f) (w 0x260a518c33f06c9 0x28341f24a33892e 0x28d62b6874e941b 0x27f251bc0cb0861))) (q (q (w 0x7b416d49fd87ee 0x10440cc84e29473 0x27b45068a3b8952 0x1d3c51986c10952) (w 0x1ee4371874d0772 0x27b6299897312aa 0x3400880070e09 0x28f621185b4941b)) (q (w 0x152449d4a3f8512 0x14cc2b689ec9277 0x3a44d9815e8a67 0x11ec34f86e302ce) (w 0x27bc30583d309c6 0x1d4c25387430b7a 0x14ce23387b90a66 0x1b043dcc11b12cd)))) (q (q (q (w 0x59c0d0819b0d3e 0x27b60b989669367 0xb5a01fc1fb007d 0xcbc3064a418512) (w 0x291607881629487 0x1872523c5ed0c39 0x7e416a4a498bbe 0xa7c51289489497)) (q (w 0x14ce2998744944b 0x14ca526c39d08b9 0x102c271453392f2 0x26ce4d986e28817) (w 0x25c2527c16b1311 0x47424249718bce 0x294e2f3861c94a3 0xce43054a558ea2))) (q (q (w 0x29662dd85a494af 0x18724f2c42713c9 0x17a430e4a5b8bca 0x57608d815c94bb) (w 0xa0a1f1c3b907c5 0x297e1b38363045e 0x298613b832b06c9 0xe32531c0e902c5)) (q (w 0x299639f874908e2 0x1872533c5cf0c39 0x29ae3a58a698b9a 0x29b63a885e70af2) (w 0x25fe2e3897f0c0d 0x1212537c0e102bd 0x27a2538c11b092e 0xa422e4a7381a2)))))))) (q (q (q (q (q (q (q (w 0x26be4d78a108053 0x89e29a82270aa1 0x283a506c7491419 0xfd42694a75830e) (w 0x267e211899e94ef 0xe3253cc9d30e9d 0x120a53dc4ad095e 0x18d43344a7d8846)) (q (w 0x254621e89508cd3 0x16c253fc28106c9 0x16ca215c5c30856 0x2a0e14c8a818b8a) (w 0x2b2542c33b0019 0x3f45264a87879e 0x198e31a8662949b 0xc2a544c3f309b1))) (q (q (w 0x15ac53c4a8b865e 0x2a3e095830a951b 0x24fc2714a918436 0x28a60688a289527) (w 0xf9254ac29f05a9 0x128426b4a978772 0x2a6e14083669533 0x181a54ec3f309ad)) (q (w 0x11841c64a9f8ab6 0x11d41c64aa188d6 0xf4441e4aa388fa 0x46417d483d887a) (w 0x2a9e2e485da954b 0x2aa62ac83370c19 0x2aae2e483330c15 0xc1c18580cd0551)))) (q (q (q (w 0x2abe2b984ee955b 0x1d12558ca690ea1 0xaec2e54a5594aa 0xe141c48a649567) (w 0x294e2e78a5294cb 0x2ad61a283471419 0x29e255bc5610c19 0xfcc51a4a798a4a)) (q (w 0x123c55cc4d1146b 0x1d0c23789ae9577 0x1d443a38a350b9e 0x17344f249af94aa) (w 0x179c4d78a6a946b 0x1d0a4d7c7510e8a 0x1d444d7846714a6 0xec44aa49af8e8a))) (q (q (w 0x1d142478a8c92ab 0x295630b848294a7 0x29ae14f8215060d 0x294e3a38a530ea5) (w 0x294c2de89550bb5 0x29e43a54955935e 0xfcc2a5858494a7 0x29e653e85b08b0b)) (q (w 0x1cfc529850109da 0x17641dc8617135e 0x1d2a53ec74d091e 0x6345074a8d9572) (w 0x123c53c89ae9573 0x157c13c859c94f3 0x9fc497859c957b 0xfd433d8abd141a))))) (q (q (q (q (w 0x1d3c30b89bf07da 0x16ec2e0848f13a6 0x2a8430b89af14f2 0x13b41dc873f0e92) (w 0x1d3439f8a8d0a02 0x1d2a497ca7d091e 0x24bc3a185d31576 0x24be3a389550ea6)) (q (w 0x12443058ab50d81 0x1d2c52985290916 0x294e2118a54937f 0x294c501855b0afd) (w 0x1cfc28084ed0b62 0x280e3a683b907be 0x2a8450189bf0bb5 0x26bc2de87490e7e))) (q (q (w 0x26fe2e989be9407 0x176a529c2350c15 0x16f45018743137e 0x25543a389af125e) (w 0x26fe07b8a38925f 0x1d12501c29f0611 0xa6c2da492f925e 0x24bc3984a398b82)) (q (w 0x24be3a289550e9a 0x16c24aac06d0155 0xcac1b04a1b9436 0x29e614f89c294ab) (w 0x14ca53ec5d50c39 0x24bc4d78a8d88ee 0x26be1008530925f 0x29b64978a6d0e81)))) (q (q (q (w 0x2ad6296852511b1 0xe3255dc5590c11 0x29b43a2497f92fe 0x278e49789e294db) (w 0x28324b9c92f12e5 0x12ca55fc341067a 0x65c1b14ac1870a 0x2684237869e9587)) (q (w 0x24924d0c74709aa 0x1cc43a249258796 0x1d0c4b9874b0ba6 0x25ce4f1874d1342) (w 0x101a4d0c32f06c5 0x3c443744018802 0x278e15a82a4880f 0x29a2562c2a3061d))) (q (q (w 0x27e43a94a698bba 0x10ca4fcc9730e8e 0x14a42ed4ac7886e 0x2b2e0d8853a9593) (w 0xe0c22b89f70bb5 0xd1c21782a50ace 0x258c2d885b3068a 0x122c3a486070c16)) (q (w 0x124436089f914da 0x1cfc276874712e6 0x29b42de89f892c7 0x2b361c4856693ef) (w 0x182c4b183471436 0x15bc27689f70c0e 0x1d0439f85750af2 0x27e4536848b125e)))))) (q (q (q (q (q (w 0x25cc3a284910d82 0x109c22849638e8e 0x27de434830892e7 0x27e62e780e912e5) (w 0x1d2a567c33b0295 0x1d342ef85791562 0x1d4c49787410aea 0x286a3a5c963151a)) (q (w 0x15e42768a8d8b7a 0x1d0439f84650aea 0x14cc3a58a65125e 0xd82276c96314da) (w 0x2afc1b0474b8c06 0x2832497c52d0b2a 0x258e13b827d154e 0x1d2e4b1874b0bb5))) (q (q (w 0x1ce408e8491090d 0x18341a1832f0d82 0x18443a4873f107a 0x18843a986290e76) (w 0x24bc4b1874b0b3a 0x1d4c2b5874d0772 0x1894310873b0e9e 0x1d043a287470c52)) (q (w 0x1ca608e87288d83 0x138c39cc477111d 0x1d444fc86e28e97 0x11ec29987430d3e) (w 0x13b4360847708ce 0x1244269469f8e8a 0x1b062b7874e89a7 0x24be34f84ed0c4a)))) (q (q (q (w 0x1d4c34f861f0d81 0x189c360496389da 0x1d0c27189b30e76 0x24b4233888f07fe) (w 0x13b43a4873f08ee 0x24bc3a3869f0e8a 0xffc49644ed92c6 0x1b0611886088d3f)) (q (w 0x172a3a4c24f06c1 0x258e2ed892f887e 0x6ca4d9c2bb0bb5 0x1d82532c02b0196) (w 0xce43614a6d8bc2 0x2ac624784910ee2 0x283a55fc5eb0ed5 0x85c1854ad1891e))) (q (q (w 0x2b56103823e95a7 0x136256bc0590369 0x12f426c4ad98302 0x2b6e1318358897b) (w 0xd6247ec5df11f9 0x9543174add84b6 0x4943184adf84a2 0x12941c641258242)) (q (w 0x124453a4ae18952 0x2b962e68a5c95c7 0x1d9c008800d0e11 0x10dc2d84ae7800e) (w 0x9645154ae9887e 0x10dc2184aeb831e 0x2bbe15a860a95db 0x135251bc437146d))))) (q (q (q (q (w 0x1d9c5734ab19562 0x2bc620684e295cf 0x28c2579c33b06c5 0xa8c1844a3184ea) (w 0xce4094814e95eb 0x2be6314861c95ef 0x2bee19f833b15cd 0x2d410183b50039)) (q (w 0xa6c2e085b2876b 0xcac1948ae695fb 0xc2c066830695ff 0x25ce2e789729603) (w 0x121a581c5730ed5 0x131c0b04b058772 0xa7c4074b078236 0x2c262f185dd0efe))) (q (q (w 0xb8c585c46f0d5d 0x2c3e0c286bc961b 0x902588c20b0a6d 0xae41544b1383a2) (w 0x2c5e17182ca962b 0xa9258cc0c9036d 0x2c6e2dc85b10572 0xe8622e83a90741)) (q (w 0x2c5a58ec22511f1 0x7ac16d4b178c36 0x2486490880a963f 0x202a590c20b1015) (w 0x2c343b14b238aea 0x2c9621b839a961b 0x176a590cb210efd 0xaac16b4b278a62)))) (q (q (q (w 0x2ca616d88d9038a 0x7560ed81d511f1 0x182c30483d70965 0x23e612e867e83b7) (w 0x2952595c25b1415 0x1fc1204b2d84ee 0x2cc610582f6965f 0x181a599c25b047d)) (q (w 0x74411e4b358bb2 0x2ce60ec8808966f 0xbda59dc28905ed 0xd62145c28b0636) (w 0x1a7c3a54b3d84b2 0x16f45008a1a967f 0xea61d483a29403 0x26425a0c4e70b4d))) (q (q (w 0xbfc1524b438b7a 0x18241e582b50a8e 0x286a5a2c5570c0e 0x3445a283771542) (w 0x2ba42de85b30b62 0x187c4dc4b4591be 0x1db44858826968f 0x1fc04486769693)) (q (w 0x1bbc03d86849697 0x11bc0d44b4d9696 0x2cc0378a1b08ce 0x13b25a7cae9015e) (w 0x2d3c5a648c19182 0x119c2364b4f80f2 0xfcc56c4b5190c2 0x1e6435286c712b2))))))) (q (q (q (q (q (q (w 0x26c2599cb3315b3 0x1f84365895902f6 0x2ccc3e986ef0f26 0x1f8439387d09667) (w 0x256426a4b538fa6 0x1bd443686ae96ab 0x122c5aa8b578ec6 0x1bc0a583dd02ce)) (q (w 0x119c23780df1666 0x16cc0688a1b16a2 0x80c1008b4f038a 0x2ba41d8838d0a62) (w 0x2d5627d85b106ee 0x162c1fe83f30d09 0xfdc2c54b5992b2 0x2d5441d823e96b7))) (q (q (w 0x80c10088c1169e 0x2ba41d8838d0a62 0x2d2427d85b106ee 0x2ba41c688c1169e) (w 0x80c27d85b106ee 0x14fc1d885310402 0xbfc1b085450aea 0x2d1410382190606)) (q (w 0x14c40e282a50402 0x16cc2d880d10762 0x1ffc393880c8a8b 0x2240b14b49906a) (w 0x1d8c35780e7169f 0x2d244c98b558dea 0xd9c1a74b5d96a6 0x17544e24b5f829a)))) (q (q (q (w 0x204440487f50c3e 0x2d7c0b38b5c96c3 0x15241eb83db0aaa 0x2ce659c87628aab) (w 0x1a2a5b1c62715b9 0x18945584b6587ee 0x2a22558c7610ec6 0x2ac45b08b678c4a)) (q (w 0x2d7c0b38b531692 0x15542a383cb079e 0x119c23788f501be 0x146c5a2830b1436) (w 0x71415282010386 0x15dc2d980d10a62 0x2ba41d8838d0aea 0x155627d85b106ee))) (q (q (w 0x2d4c5a48b6716ad 0x6a2558c8f500f2 0x2ac401881bd1522 0x119c237845708aa) (w 0x2ba41bb8b451436 0x3440e282a50602 0x902558c5b30b62 0x15d45584b4984b6)) (q (w 0x2d4e5748a1a9563 0xf3c1de8155025d 0x2d742a485470796 0x37c2ba85771182) (w 0x2ac45a9846708de 0x80c4ed851b168a 0xa942aa830106c2 0x8042d980d1038a))))) (q (q (q (q (w 0xec41c685450a62 0x13ec2d8837715d2 0x2d645b2858a877b 0x2d2460cb590fa6) (w 0x14c04d812f00de 0x230437f409b82ce 0x230648e895b10ce 0x23043d18ad90f25)) (q (w 0x2cc01881bd1522 0x11bc22b84550136 0xddc5a28a1b08ce 0x714152830115d2) (w 0x59c2d985b101a2 0x1ba40bc86808137 0x26c1de41bd8f32 0x15d410189db0a36))) (q (q (w 0xa942aa830106c2 0x8042d980d1038a 0xe342a285770a62 0x16c41bb8ae90762) (w 0x2874430409b89f6 0xb3a04dcae90136 0xb2427643bd81d6 0x26c2ed42c98baa)) (q (w 0x1bbc08c86ca8137 0x1b622aac7790a8b 0x23063c486ff0232 0x1adc3d182e30591) (w 0x1e4599876d104e 0x276c100803106c2 0x37c0a980370bb6 0xbfc181821512a6)))) (q (q (q (w 0xa245a28afd1392 0x15dc2d980d106ee 0x16c422a845708de 0xf441c5842111ea) (w 0xf242a3820707aa 0x286c233841d07a6 0x26c1d6857515d2 0x71459340318ae6)) (q (w 0xc427642c9854a 0x286c23388f50592 0x26c1d685750aee 0x16cc2d880d10ae6) (w 0x1f8a018c56b15d2 0x1c0a04dc7610bae 0xb263f986bb12ce 0x1ba247ac6271069))) (q (q (w 0x1e924adc7930112 0x197a4e4c69504e2 0x287640f800d000e 0x2ac61358267000d) (w 0x2b66135826712a5 0x42593c22b0441 0x1c3864b338df2 0x1c7a5acc783001a)) (q (w 0x325aec00d000e 0x1a5afc64f0df2 0x2cce5998b5f0df2 0x2d625afc4910ec1) (w 0x109c2d44b598022 0x10e621c84328b53 0x1c00680110e21 0xee43cb4b618f3a)))))) (q (q (q (q (q (w 0x2da6273898496cb 0x2ab25b5c3f509ad 0x15c42b34b6d866e 0x182c304821f07ae) (w 0x15c410f487190e2 0x110c306822d0ace 0x1f72438c8710712 0x1b725b7c3f507fa)) (q (w 0x16ca5b8c48f0922 0x10bc1d04b738ce2 0x230e21188c296eb 0x200a5bbc1e905b9) (w 0x2dc65b886cf0942 0x15ac5bcc56d0cdd 0x2df62de860896f7 0x2ac05983d500ed))) (q (q (w 0x2e0655985da96ff 0x159a5c1c32906c5 0x9ac0e74b8587ae 0x27fe1fe89fe970f) (w 0x12e251ec5bb1479 0x23825c4c383070a 0x2e244a748e196e2 0x2e2642c867696e3)) (q (w 0x16d25c5c4e50a6d 0x1bf25c6caf5019e 0x2e143054b8f8a96 0x23c1264b858c12) (w 0x2e4e13681e31723 0x104620884170719 0xf4c1d785990839 0xf4444784b2875f)))) (q (q (q (w 0x276a221c44314f6 0x24bc2ccc5db0762 0x107c1c18420972b 0x108652486fc883f) (w 0x1bca524c24505a9 0x2cca5cbc7030bc2 0xd825ccc27904fe 0x179c3794b9b865e)) (q (w 0x15b437d4b9d8e02 0x1824221860c973f 0x2e7e2e68b9e8887 0x2e862de8b3b0b65) (w 0x1822528c5ef14a1 0x1ba25d1c5c90666 0x10f42594ba595f2 0x2ea609b84cf174f))) (q (q (w 0x1af45d4888f0de9 0x1bb42ed852b14f6 0x2aac1eb85c90df2 0x218455c4ba99746) (w 0x1bb439c4bab899e 0x18a426c4bad8df2 0x19dc374818f07ea 0x15bc5cc827d0dde)) (q (w 0x20f42ed86010b3a 0x218429686f90dda 0x1672300cbad0dea 0x61c1ac824f10a6) (w 0x183418883390d7a 0x214e31484cf10c2 0x1bec37789e50de5 0x1bc4380856d0ade))))) (q (q (q (q (w 0x1bb44f2c55b1542 0x133c43088530df2 0x14b430089c70b7a 0x1ba413e8b9a90a7) (w 0x16f43808b9f10a6 0x6943a54853938e 0x18345218b990672 0x11ec207855b0b3a)) (q (w 0x1bb442986f5125a 0x2ccc300852d0df2 0x272c49648539752 0x1ba24e5c6f90dda) (w 0x1bcc35e8ae395c6 0x2e7e3078345067a 0x174c305833d1749 0x2e7c2ad8aa10de2))) (q (q (w 0x272c37a88610df2 0x1bf42f686ed0a56 0x149437d85d9121a 0x182419e8ae2973f) (w 0x1bcc35e838d0ab6 0x1bd45cf8a7b087a 0x176459989cb10c2 0x1be4376852d0a56)) (q (w 0x2cca295c8530dce 0x18062958aa70c02 0x1be437689e50b39 0x1bec2e6856f16a2) (w 0x8fa4e5c7010ada 0x272c1278b99169a 0x15c42b786e30416 0x16f4373856b0dfa)))) (q (q (q (w 0x28d437949cb8bb6 0xd9a4f2c7010de2 0x18a43748879034e 0x11bc34d818b09b2) (w 0xe34209867713ca 0x2d4437a86fb13de 0x165c22189510dde 0x15bc389856d0b1e)) (q (w 0x1bb44e583ed075a 0x14ac42985f10df2 0x14ae2958aa70c02 0x2b42300c3b90de5) (w 0x182a429c4cf10c2 0x2a845764879868a 0x279624786f29397 0x220e4ac88830f31))) (q (q (w 0x256653d83470c1d 0x2b462b785790a61 0xaaa571c26b06cd 0x2d4615c85ad01a2) (w 0x21da5ccc2b905a9 0xd041b048ad915a 0xaaa5d2c267173f 0x2ea616d82d50192)) (q (w 0x2eb619f833b1665 0x260203ac3db00e9 0x9dc5994baf8706 0x15cc37d4bb184fa) (w 0x2bae3108aea9767 0x2c624f9c16913e5 0x2ed6184830b042e 0x162426885f30c39))))))))) (q (q (q (q (q (q (q (q (w 0x17ce1f984bf0c4a 0x1bd25dbc32d06c5 0x219e4338677031e 0x2ee613e827715cd) (w 0x2eee3b683f30eb9 0x582028c05100ed 0x18942c54bbd82f2 0x9d413d8ae6977f)) (q (w 0x2f0e08c88e29783 0xc7c5e2c11905f1 0x2f26044875c978f 0x34c14485bb0579) (w 0xc7c09d82f90bf6 0x34e08c84a10bc6 0x4ee1c1838908fd 0x19c2278c37909e1))) (q (q (w 0x8c42cd467186f2 0x29961bb8a648b37 0x10e251bc457146d 0x13ec4ed40cf819e) (w 0x6f643381bc8873 0x269a4edc19315e5 0xdd44924bcb833a 0x24963118a2a86eb)) (q (w 0x248a515c4131579 0x444a94abd8c3e 0xa2e2f1828a92a7 0x25ca47ec61f11f9) (w 0x3f45bb49738986 0x260e262898296ef 0x29c2396c4c50e59 0x17844e74a71898e)))) (q (q (q (w 0x28ce2628a32939f 0x28d242ec4c710b9 0x5a43dc4a35898a 0x2f3643084ec8f73) (w 0x272a522c4cb1489 0x189454e49cb86ee 0x2c462f68b10953b 0x25c2231c00908c5)) (q (w 0x178c4ab49718986 0x166646f859892af 0x18724acc1cb12b1 0x13344fe4bcf8c4a) (w 0x2f46261848293fb 0x27e25e9c4bb09ad 0x6ac0ea44c7898e 0x132e2658a6283ab))) (q (q (w 0x254a4fcc4cd0c39 0x189428e4953839e 0x298e2f08a708a3b 0x2e32538c4bf1539) (w 0x12fc5b34a9d8546 0x2cae3138b2a96cf 0x1cc225fc4bf179d 0x188454c4b8d898a)) (q (w 0x2f5631189b89533 0x296a42ac62710a9 0x8b42b34a5b8b9e 0x2f6602d83c097af) (w 0xa25acc78316b1 0x7a416d4029804a 0xc002812c97b7 0x2c9e593824c825b))))) (q (q (q (q (w 0x1a5a5eec33d06c1 0x14225efc7e107ea 0xad416b4be18a36 0x2f9621183a097c7) (w 0x2f9e155800511b1 0x16625f4c02505b5 0x115c0804beb83d6 0x340e781b297db)) (q (w 0x2fc65f582da97df 0x19da5f9c3f31421 0xfdc5fac6f50346 0x198c2904bf787e6) (w 0x198e28a85b28a43 0x1f4a5fcc5250bb5 0x1bca5fdc68b07ee 0x15f43774bfd92e6))) (q (q (w 0x176c15c82d697ff 0x300e063812e9803 0x15ac4b48a2917d9 0x10fc08685cb16f6) (w 0xca45cd83670bb6 0x31c18445cb86c2 0x2374510830897db 0xb4a602c3290392)) (q (w 0xb4e00280c711b2 0xb5a603c5531485 0x13842ce4c0981f2 0x3036254845e9817) (w 0x25c2607c1a306c5 0x2af24b8c11b092e 0x7e454a4c1187ee 0x152c2c34c1394f2)))) (q (q (q (w 0x305e002812e982b 0x1c00680110371 0xa5c4a94c1989f2 0x307600881b29837) (w 0x237460fc1cf001a 0x99c52a48dd8496 0x1b64519882c9843 0x1bfc41a87ff0fba)) (q (w 0x309612283609847 0xd8231ec63d0c99 0x16c097464d84d6 0x29c2613cb010616) (w 0x9ec5994c298942 0xd9c19583291857 0xc9447e4c2d86c6 0xc2c19a8c1a985f))) (q (q (w 0xa5c1824c31861e 0x2abc2a34c338662 0x9d413d8c1a955f 0x30de14f8306986b) (w 0xb5a61cc19706c9 0x30ee14f8a950056 0x79461ecc1b05ad 0x23c3274c3f8056)) (q (w 0x310e255812e9883 0x2fa2622c5771709 0x264c37a4be9804e 0x402623c6ff1327) (w 0x30ca624c46708f6 0x31c1874c338256 0xc1406382d69897 0x97433b4305853a)))))) (q (q (q (q (q (w 0x313e07d82d6989b 0x306a628c2d3025d 0x314e16b82db03ce 0x30b262ac2ff06c1) (w 0x2af437e4c2d833a 0x316622b896898af 0x28f62428a3d0bf5 0x16ec37f861f0bf5)) (q (w 0x125c2f085db0b96 0x1af418882d70de6 0x7941978703065a 0x2ccc0fe81f903c2) (w 0x172e16a832b0652 0x1bfc62dc52d12c5 0x1bc262ec7030c3e 0x1c0430e85cf08ce))) (q (q (w 0x3186233887c98bf 0x233c14f8c5d18be 0xcac1948b330b96 0x14a44b14c5d865e) (w 0x25bc2e686fb18bf 0xca459987010e06 0xcbc14f88cf0656 0x172c62e88610dea)) (q (w 0x31761c886ee8b97 0x1082631c9c50de5 0x15b42b586fb0baa 0x188443085cb0dca) (w 0x108619787030dea 0x1bd4430862118c5 0x1b942ea832f0e06 0x1bf22e5c6fb0b96)))) (q (q (q (w 0x172c250857311fa 0xc4437a84210dfe 0xcbc381832d0d7a 0x172e0d083668843) (w 0x15ec631c53f043d 0xccc1844c65845a 0x34008869c98cf 0x31a635880070d62)) (q (w 0x16d2225c44b02c5 0x1c3364c6b9452 0x31b640b8011001a 0x2c02637c07d10b9) (w 0x1c0da4c71841e 0x1c38b4c738022 0x31d63eb8011001a 0x31de3ec81d90eb9))) (q (q (w 0xc4417d811d0fa1 0x82c2f683430d96 0x15ac3ed85710e82 0x24d23a0c32f0ef2) (w 0x1b3a63cc4e70baa 0x58442e8c7b8232 0x31fe2738b1098fb 0x31d400a8a770e41)) (q (w 0x2184008800d000e 0x122c26e81670b92 0x183446f83630bb6 0x9dc2ca856f0b22) (w 0x29de4eb83610502 0x15ac5068b3118d9 0xc4414885e90ae2 0x22d450e832f16b2))))) (q (q (q (q (w 0x237c0088c1912a6 0x283653b833d0682 0x6cc50682d515cd 0x344a98011000e) (w 0xcf41a081cf11be 0x1ec1204a0d94ee 0x320e63e877a9903 0x1de43c58a350f09)) (q (w 0x2d346418c7d0efa 0x104c0d3846f0a56 0xeb443084ed071a 0x167449f84010ae2) (w 0x180c2de85c70ada 0xd0419780130bb6 0xd9c0b381c70686 0x283413e8a770a5a))) (q (q (w 0x320e2de85da8803 0x1e143be8a350ef5 0x59c3a08c7d0f16 0xd042b6852b1906) (w 0x15c42768b4d08de 0xd0c0d38861065e 0x14b413e8a7706ce 0x14e23a0c56f141a)) (q (w 0x1fd2642c5ed0416 0xbea643c7d30772 0x17a44734c898bda 0xeb4209838c9917) (w 0x171c647c59d191b 0x9f40e38a770c06 0x1aca648ca0d0a5a 0x49c63d4c9392ce)))) (q (q (q (w 0x271e4e38a0c98f7 0x1c7c33584d30e41 0x1674004800f07da 0x1d044e386031922) (w 0xd9c0b3834310c2 0x14b4200827d14ee 0x180c6054401941a 0x14b41b384010bb6)) (q (w 0x100653b8a0d04fa 0xc1a269c3b90dc1 0xcbc3044741865e 0x28362b884ec938f) (w 0x1e1a53bc07f0fbd 0x20a2605c5e90bca 0x39c3554c918baa 0x82c3b54c9581e2))) (q (q (w 0x124438f4c978eaa 0x1c8264cc66b0e42 0x326e0068011000e 0x32760c281810ce5) (w 0x327e08e81270d79 0x1dea650c11b0d89 0x328e35186e701d2 0x325435080e90ebd)) (q (w 0x5c40ba868a994b 0x32a60068014994f 0x196a64dc8071935 0x20540068011000e) (w 0x25e64bc84ec9957 0x2872656c33d06c5 0x1ec4884a1d8022 0x32be33f87850dce))))))) (q (q (q (q (q (q (w 0x82c348807b0df9 0x32ce14489c29963 0x187265ac07b10c5 0x1ec5de4cb790c2) (w 0x32d43804bbd824e 0x13341f44cb98d2a 0x8f40238b1c9977 0xc6447e4b1d8482)) (q (w 0x32fe14d8a80997b 0xd5a660c2070479 0x1f4a661c2e302e6 0x2241204cc58112) (w 0x52c03784b0998f 0x1ec0b14cc9829e 0x24e621389389997 0x33362e885d70fe1))) (q (q (w 0xf941c883b91049 0x20ec3d14ccf87ce 0x5cc37d483b923e 0x9c41b24cd18d66) (w 0x335614f85b499a7 0x335e3388543043d 0xf9a66cc27506c9 0x17bc2434cdb8722)) (q (w 0x3376652815e890f 0x337e11b82310161 0x28ba670c07b0de1 0x140c2c34a2f8642) (w 0x127424c86548a07 0x339607b82da99c7 0x8f411f801903bd 0x1faa00cc62f0c82)))) (q (q (q (w 0x77e2ea8ccd09d6 0x16e2320c1270fc5 0x16c2673c2a113d2 0x48c3154ce981a2) (w 0xc6431183568247 0x33b666186aa99d7 0x21f45ea4cef8ebe 0x33ce51687e299e3)) (q (w 0x566489815905f1 0x33c267aca3b1301 0x1e543af87eb0baa 0x1a1c67a86cc99e3) (w 0x14d61dc853499ef 0x562678c57b19e1 0x1dea0acc61d0522 0x33dc3f24cf199e2))) (q (q (w 0x1fa40bd817702da 0x33de0b986ab0f5e 0x10c267cccf30de1 0x1fb267dc5b90876) (w 0x19c42bb85b91186 0x49c2f1857d0f9e 0x33f619f871a9187 0x1bc43f1887d1185)) (q (w 0x13a627486aa9187 0x1dea67fc19306cd 0x66c1b348c39186 0x340e2f18cf89a03) (w 0x276c13582670e35 0x1b3466e8cff99fe 0x21f40938d03063e 0x1d7c14886f10fc6))))) (q (q (q (q (w 0x33f2681c77b0fe2 0x66c1b14cfd8676 0x33c44618d029a0b 0x340e2bc87ce9187) (w 0x5ac35589db0d99 0x99c343871b02e2 0xd9a683c26b04e2 0x230c6838d0982ce)) (q (w 0x27fa461ccf10de2 0xffc4c049ff8c3e 0x342e2f18bc69a0f 0x210a686c86f0fc5) (w 0x329468644c18982 0x33c43bd8cff1087 0x2f1c3664cff8de2 0xa243bd85e319fe))) (q (q (w 0x33ca67fc6f11186 0x33fc0b383630622 0xa243bd85e30de2 0x1c6a461ccf11186) (w 0x1f8a678c345068e 0x16f43054cf38bde 0x1fca686c7f319ff 0x1ebc5b988c30b7a)) (q (w 0xee01d80b29a1f 0xd6a688c5570cdd 0x156c4964d138c4e 0x345e666861c9a2b) (w 0x223268cc7f10bd2 0x1fa4430846d032a 0x17a467c4d1b8f5e 0x34643af4cf98522)))) (q (q (q (w 0x1d7c67c87f09a33 0x15c43f74cf98ef6 0x1dec3ca8d190c4e 0x343c46187f31a36) (w 0x17a45e286f09a33 0xc5c3af87f10522 0xc5c5e24d1d8f2a 0x1bc43ca8d190d9a)) (q (w 0x343c3f882910bd2 0x344268cc77b0ebe 0x320c55185b10a52 0xd1467882a501a2) (w 0x33e42de89ef0c16 0x34643f987af0fd2 0x8d44994cf99186 0x16f44f7860b1267))) (q (q (w 0x1fcc67c86cd1a3a 0x33e63bd88c31a32 0x54c307819100e9 0x3140e482b9029e) (w 0xab4153800b019a 0x64411b8074855b 0x334062814f02a6 0x16ac5a88b1b0016)) (q (w 0x1b34156860b0c1a 0x346467c8311062e 0x1e5446187f30ef6 0xa4468787f080eb) (w 0x8de3af877b0512 0xb8c67786130595 0x1aac3af86f1194a 0x1fc46668912855b)))))) (q (q (q (q (q (w 0xab41888d0c9227 0x230c11b80750f2a 0x1aac65282e31226 0x1e543af877b00ea) (w 0x17bc51640758de2 0xbf2156c6f10fc6 0x3b4077862b008e 0x49c2f7815f02c2)) (q (w 0x1eb4170862f008f 0x1e543af87190fce 0x64420c803a81db 0x97c13086870fde) (w 0x58402380790c5e 0x49c38c87e70f5a 0x18a4076835b049e 0x29ec25587e30fca))) (q (q (w 0xc5418b83130d9a 0x1d7c3d787e9055a 0x210c43e86f10f2a 0x1fcc3bd823700ea) (w 0x1bc467b86f11186 0x16f45b9403b8f2a 0x1d62388a92808f 0x3b627184730821)) (q (w 0x3be023893313dd 0xd5211bc46d0c39 0xfcc3e7425f85c6 0xab608c89f284c3) (w 0x1f92170c5e90fe1 0x33721aac861096e 0x66c378887d193e 0x1f8c0b3835513aa)))) (q (q (q (w 0x1a1c38d833d06c6 0x1fbc135827104ce 0x218442543558802 0x1f9420087ef0c4a) (w 0x1dec01d88c30fe6 0x15ec3f544198fc6 0x10663af84190baa 0x11c152867119d1)) (q (w 0x1ebc64587f10b7a 0xcf4188875f0ef6 0x46401d88c30fe6 0x1bc420c8d010d9a) (w 0x1dec46187f306aa 0x21f466e40478076 0x11c1b289d502ce 0x340436686f10232))) (q (q (w 0x230c3f983550832 0x1c6a01dc03b0ef6 0x96c49240478682 0x106616282f686ab) (w 0x15b43f7446d847a 0x8fa461c7eb1087 0xd5446149138112 0x152c1dc8c849267)) (q (w 0x2f542ea893293e7 0x1bc43ca8cf70ebe 0xec3bd87430fe6 0xe94291493390fa) (w 0x11b21d2c5090a16 0xa4417b45098bc6 0x18844dc877a8a47 0x10641214a2d8fe6))))) (q (q (q (q (w 0x1fba20cc7f30bc6 0xa3c17b4bd58ade 0x1eb45ea825304ae 0x1f3c2f187190fce) (w 0x20404180890a12 0x1fcc01d87430832 0x94e3af8a2d0ef6 0xbf408fc11f0245)) (q (w 0x48e16281d30c5e 0x1eb4162c24303ae 0x178c3a187190fce 0x106618d831d0ebe) (w 0x8f4284c24f06bd 0x1f9c3d6812297ab 0x2f5404185e30e32 0x106403d8687032e))) (q (q (w 0xc7c18e831b0d9a 0x1d7c51682530622 0x1dec3f9803b0e86 0x18844dc41239266) (w 0x1dec43087e50fe6 0x17542b987ea84a7 0x82c3f682530833 0x1d0c3af877b0246)) (q (w 0x1bc43f288610076 0x90c0ec88c28247 0x94e3af861d0c3e 0x1a1c461ca3b1259) (w 0x1b34129807b1267 0x1ebc3f482fb063e 0x94e37886410bc6 0xbec18e831b0589)))) (q (q (q (w 0x22468142c58bc6 0x94c2ea87eb058a 0x1d7c38c87e70f5a 0x94e43e86f10c82) (w 0x187430f856b0fdd 0x94c10587ed0bc6 0x1d0c3bd87f30246 0x10643af42c58076)) (q (w 0x106443e82c48833 0x1d0c129820b0fda 0x1dec01d81230fe6 0x94e254892c8247) (w 0x175457c42c589c6 0x1e543f2886119e6 0x18a465b44198ebe 0x1dea3f3c5d50fca))) (q (q (w 0x5ec37844198832 0x11b412d8842945b 0x22d40ef87ed0416 0x77c5a2446d8512) (w 0x2cc43f641df8ebe 0x1d7c30e846d03be 0x21843f286290fd6 0x1dec01d87430246)) (q (w 0x18a4430875f1a2e 0x13ac5a241df8fca 0x17a43f687f108db 0x10643f581df0bda) (w 0x77e3ca81230ef6 0x13942758b110fd9 0x33fc2a484ad1436 0x345c3f585bd16fa)))))))) (q (q (q (q (q (q (q (w 0x1f9431488610fce 0x33cc18b86cd0622 0x1d7c3bd879503be 0x77e091803b0e86) (w 0x1d7a023c33d008d 0x10043f7862514fa 0x12b656480468833 0x12b45be85491621)) (q (w 0x1fac45a84ad89ca 0x12b23f3c7ed0b7a 0x23144bf44ad8b7a 0x2cea1c2c3850712) (w 0x48c23687ed0416 0x1f9c01d87430ef6 0x77c20c87eb08da 0x1d0c09188610fca))) (q (q (w 0x1d7c68b877b0076 0x10043f7862510c2 0x10663f281df0246 0x18c604180810c61) (w 0x1f9e0ec8be11905 0x2d1423684e50fd6 0x17b42f487ed0fe2 0x1d7c3bd84190c2e)) (q (w 0x1066091803b0e86 0x724421c0d10549 0x2c462b388b50b62 0x48c2008bcf0fdd) (w 0x2cee0ef87e510c2 0x2c425e7c75f0baa 0x33fc3f683d7095a 0x1dec23685bd16fa)))) (q (q (q (w 0x1064188803b0e86 0x1fac0ef81230802 0x1d7c59d8ccd179e 0x1bc20efc77b19e6) (w 0x68c5784419994a 0x82c2b587ec895b 0x11ec67642fd85fa 0x1b32588c6f10ebe)) (q (w 0xc4418b8cff0956 0x57a588cb111677 0x11ec3558ca502e6 0x1bc43208b110c2a) (w 0x2f3e23d86aa9623 0x1872588cb110f29 0x2c5c30e4bd59a36 0x1b345ea86ab194a))) (q (q (w 0xa443788159062e 0x190417e41598ebe 0x1bc40ac86270fde 0x1b320acc75f0522) (w 0x8dc44681951a3a 0x1d7c66687af0fd2 0xbf41a98c8a85fb 0x56417186ab0c82)) (q (w 0x1bc458887f1199a 0xec3a1875f0ef6 0x5663ca81df0246 0x11c294866f1435) (w 0x129c5038cff0aae 0x320c496847708e2 0x48c3d787e90b7a 0x1d7a17ec15903be))))) (q (q (q (q (w 0xd4e378864111ce 0x56e03d817102b5 0x22360d1840d0e95 0x329411b815b0d0e) (w 0xd4c18889d50d56 0x1bc432087af0fd2 0x1904645875e82b7 0x26ec1b142378de2)) (q (w 0x8dc18889d5194a 0x1bc4320815b0c2a 0x15cc278851882b7 0xd4e1888c8a846f) (w 0xbf43f88ccd02b5 0x1d0c3af877b02b2 0x33cc0ef81230076 0x49c51e403b8ef6))) (q (q (w 0x49c44985e3091e 0x26943f141238bc6 0x5ec3f9862910c2 0x1fba0acc6f10fca) (w 0xd543a1415b95ba 0xbf646d861c83bf 0x2e520acc1590f29 0xd6230ac5990572)) (q (w 0x3cc43b46418c52 0x320c1d889ae9127 0x33fc1d88a7a91cf 0x2b943f849af9906) (w 0x28f61d885309377 0x13ac5414b11954e 0x15463348550962f 0x286a334c9af1375)))) (q (q (q (w 0x2f562de8385870a 0x1fa43f5866f1376 0x2cdc5d44be18f5e 0xc5c33486cc996f) (w 0x1fac12d86410622 0x15ac2b987430fde 0x1dec3d787e90aee 0x15b40ad46418c52)) (q (w 0x7845ea8ba882b7 0x1ebc3f48cf1068a 0x17b457c46698076 0x2184320877b0fda) (w 0x2be63f281590f2a 0x3bc5eac48b14e1 0x1ebc3348af911b6 0x15f43e787eb0ce2))) (q (q (w 0x1f940ac86410af6 0x15c43f7879510c2 0x1dec31489ba81df 0x2f5467f46698fd6) (w 0x1fbc3e780ef0cd2 0x1f942b8857b0afa 0x3be3ca815910c2 0x19bc17e83111741)) (q (w 0x82c2f686290fd6 0x1fb43bd80ef0e86 0x21843f281590c82 0x18a4188815b0f2a) (w 0x1e543f280ef0e86 0x2df42c68c8282b7 0x17b43f58be105fa 0x32da2c6c7ed0ef6)))))) (q (q (q (q (q (w 0x2f5412d860b0b92 0xd6418b86cd135e 0x15e43f787cf04b6 0x82c0ad858d0ada) (w 0x19043f680ef0e86 0xec3bd87af0fd2 0x1e543f2862910c2 0x1e543f28a2d02b2)) (q (w 0x566044885c81df 0x1fa468a415b8f9e 0x2de4500458d8f5e 0x1fa41c246418ad6) (w 0x2ea21c2c5bd0f5e 0x7445d4466983c2 0x49c64449bb8482 0x1d0c3f6820b0de2))) (q (q (w 0x280618c85710ad6 0x1b3449282631265 0x15dc3f6854b12ae 0x1fbc31187af0fd2) (w 0x28043f781df1402 0x1dec3f980ef0fc6 0x189c17e41df8f2a 0x15dc3f783850fd6)) (q (w 0x98e2b886710af6 0x1fc21c2c7e30bde 0x19041dc820b1206 0x16343e787eb0fda) (w 0x3bc2b7856d0ad6 0x1dec3f185ef03be 0x105e20b888e8b1b 0xbf2320c62706b1)))) (q (q (q (w 0x15cc3f586411676 0x2f8217ec6270bde 0x1bc2320c7ef0c4e 0x19042bc87cf1226) (w 0x1fbc17e87ed0416 0x1dec1c287430b1a 0x1f8c0ef80ef0f2a 0x1bc42b7815a81df)) (q (w 0x98c3a1825b0fde 0x1dec3f185ef01de 0x3b2077c1df0f2a 0x21f407740ed833e) (w 0x67e67b86f081df 0x77e252893f0589 0x3bc0cfc19f0f29 0xd9c13d8cfc81df))) (q (q (w 0x270a131c0ef06c6 0x11a17ec52504e6 0x3bc1b1836704f6 0x177c2f087fc808f) (w 0x12962ee8800870b 0x2a3a14ac6490529 0x3844b9458d842e 0x19260958c308c83)) (q (w 0xd3a43ec8e109a9 0x240e184830f0456 0x2f60d780bd0529 0x129214ac63d064d) (w 0x177441743278bc2 0xc9436544a58bbe 0x244e1c888408c7b 0x24ce41b85e71005))))) (q (q (q (q (w 0x19d24abc5e10f2d 0xff44914a018236 0x1a141f986929247 0xc9c4994a2d96de) (w 0x24ce0418124864f 0x2032547c5df0ee1 0x12dc3ff4af98c3e 0x175c2e987689677)) (q (w 0x10f41d8847e96df 0x3c10f4b798bb6 0x2f265e486e49743 0x111c65280eb0d35) (w 0x2f8617481ba97ab 0x2d3a4d2c9a51001 0x346394cb781d2 0x267435e4c73839e))) (q (q (w 0x44006812e99bb 0x179c2f5882e99d3 0xcdc1998c9a99db 0x33c62f5880a99df) (w 0x277250ec81f1439 0x28b426c49dd84b6 0x1f442f587da99e7 0x33e612c828699ef)) (q (w 0x3467ec1b305a9 0x1fc3404d01800e 0x2e3437e4d038f26 0x2f4e2478bd29a1b) (w 0x1ffa687c25b12b5 0x1a22688c835091e 0x2c1a68bc697091e 0x2c1c3634d198112)))) (q (q (q (w 0x1c0a68dc79712b6 0x46c3ff49e593ca 0x31cc1874d1d8db2 0x126c32a4d1f92a6) (w 0x18a43ca449b893e 0x4640b0449f8fca 0x299c3804d218112 0x34962e786da9a47)) (q (w 0x2ea2693c5e31005 0x232430e4d2983ce 0x34b649287e09a57 0xb6a59ac55b1669) (w 0x5643fa4d2f9626 0x34ce3bf87d31a63 0x1ba44ad885d0f2d 0x3c43b04d358ee6))) (q (q (w 0x79c54a4d378fc6 0x135424086189a73 0x18660dc8cfa8903 0x200269dc4910db5) (w 0x34f667687fd0bca 0x305a69fcc1b1385 0xe40554c178006 0x3460d8c669a83)) (q (w 0x1c0088ca898cf 0x350e09387549953 0x5326a2c3270c39 0x96465a4d4780de) (w 0x34064a98d009a93 0x349a67ec1b719f9 0xb046634d278bde 0x352e0ec8cc68583))))))) (q (q (q (q (q (q (w 0x30226a6c33714d5 0x17943804d4f8532 0x3dc079864e9aa3 0x355669e861c9aa7) (w 0x20c25d9c5d51765 0xe161c288030bd6 0x1d824b2c9651059 0x175c4894abf957e)) (q (w 0x3c009865a9227 0x20d42f087fe9aaf 0xcd41988b329ab3 0x1f6c2a587dc9ab7) (w 0x226e44d87f29abb 0x2dbc3f585d50ebd 0x357e2488a7096df 0x19aa6b0c5eb0df9))) (q (q (w 0x358e00680070022 0x236c3f585cf1051 0x349669286cc9acb 0x199a52eca5d0e01) (w 0x359e00680070022 0x1bca6b4c1870d95 0x7ec49e4d6b8bde 0x2cde59b82da927b)) (q (w 0x1e5a6b6c52d1905 0x255c3d34d6f8bd6 0x35c62e085da92af 0x176a6b9c5e70f2d) (w 0x5bc3634d758b56 0x27c610589f09aef 0x260a6bcc24f198d 0x8a46394d7b8922)))) (q (q (q (w 0x1c042e886e49afb 0x17442e687689aff 0x3604648876e9b03 0x360e0b786c49923) (w 0x302c3c585ed105d 0x1fc42f287ec9b0b 0x36265a682409b0f 0x20c26c5cd850c39)) (q (w 0x10044164d8d8bca 0xee44fe4d8f9062 0x254c0088cfa93fb 0x2240b78c7c9b23) (w 0x1df43e886f30d9e 0xd0419e8c189b27 0x1b9a6cbc5291b2b 0x19d26ccc6fd0bda))) (q (q (w 0x2e126cdc16f02f2 0x1bfa6cec1c9067a 0x28145214c4d989a 0x367e4a98cfa940b) (w 0x364a6d0c5e30f0d 0x4644c44d93960e 0x17b42ef878c9b47 0x189431088349b4b)) (q (w 0x1e24105882c9b4f 0x1bf42ef87029b53 0x73c0088d009b57 0x7140e482829a03) (w 0x366c58786769b5b 0x36be1f98abc961f 0x36c63bc80890dcd 0x1e226d9c0890e05))))) (q (q (q (q (w 0x30a43e748f991f2 0x36de2e688249b6b 0x36e63ee825d0d09 0x1c026ddc24f10c5) (w 0x2c1c3be4dbd8bd2 0x21fe693887e9b7f 0x1b125d9cbb30dc9 0x364c3624d279b7e)) (q (w 0x35ac3734d9398fa 0x1bfc46089889ad7 0x178c41b4dbf8d26 0x17743c54dc18bd2) (w 0x1bca6e0cdc10f1a 0x5ac3684d5f9abe 0x371666386f49b87 0x97433f81190ce9))) (q (q (w 0x2c1c3ff4dc79182 0x31bc3fa4dc98db2 0x327c4714dcb8d16 0x1bcc37e86e70d7a) (w 0x373e2ff86d69b9b 0x1dc26b0cd610de5 0xcac66c4a6d94da 0x1ffc25b86889ba3)) (q (w 0x375608682da9ba7 0x1f8c3bd8bbd0d0d 0x37665bc860a9baf 0x376e35b818d0f45) (w 0x37762f385ef0f15 0x377e0bd81750d49 0x37743be85e91001 0x5ec0c6869a9bbb)))) (q (q (q (w 0x1a842ea86b29bc3 0x1ab42f386b89bc7 0x1d842f787549bcb 0x3a4240861c9bcf) (w 0x20cc42c86948903 0x332c3434de98b9e 0x4460c8d9e9bd7 0x2d760088b5c9b3f)) (q (w 0x5d4339827518d1 0x26743fd4ded82f2 0x300c16b499d8daa 0x5d40b786989807) (w 0x1a6c0c086bc9bdf 0x206c6b34df19bde 0x1aa469086a29acf 0x2242654d218d32))) (q (q (w 0x1f3c54487ee9be7 0x364e0448d929beb 0x2c126a8cd510df9 0x1fe45ae4b058bd6) (w 0x1e5c42e877296bb 0x37e663987409bef 0x19d2346c68d1951 0x327664e86990316)) (q (w 0x32a60b1807b0cfd 0x135468b84b71a21 0x9d41408d669a23 0x37f60cb83669bf7) (w 0x2a544b14dff84f6 0x38060e281f90402 0x1f82701ca710ffd 0x1a6a68cc6dd1a32)))))) (q (q (q (q (q (w 0x19ca702c1790316 0x381e702867702ea 0x38263f185d30ff5 0x382e3f985d31055) (w 0x383635481810d95 0x383e35b81810db1 0x17f2708c8c71751 0x1e8a709c7e11aba)) (q (w 0x5643c94e1594e2 0x54422280de9c2f 0x27ac4a944458296 0x38662b68b7b1386) (w 0xb5416b81ed0201 0x237c4a94e1b9386 0x387e0cb8cd89c3b 0x3682710c33b1439))) (q (q (w 0x1ec2654da19b4a 0x389665b87d09c47 0x2d724ecc17513b2 0x345a713c33f0676) (w 0x389c1b18197096e 0x133c24788e10ffe 0x5d44ec856f09aa 0x1e3443788029c53)) (q (w 0x3a40ba8e291c57 0x38b643787d09c53 0x65c53f4e2f8ef2 0x24166ff890494ff) (w 0x2cec68b4e3184f6 0x5d426a85f1091e 0x70c4ec856f1c62 0x27662f88e29038a)))) (q (q (q (w 0x22d259dc3431585 0x32dc3ef4e3192a6 0x14345a94e3382ea 0x2cec2de8c83133a) (w 0x5d42008cf31c66 0x38a42e985cf088e 0x320c1d88ad09c6b 0x265459d8d249c6f)) (q (w 0x100471b88011bd2 0x173c074844702ea 0x38a67148e351bd3 0x38ae07481751c55) (w 0x320c2948cb70fb1 0x174c2e781751c66 0x27647148e2b196f 0x2ba4297847e9c6b))) (q (q (w 0xd0c4ce4e399906 0x16f42ba8579170a 0x34a46b2499d8ba6 0x15bc4ce4e3b838a) (w 0x70c7158e351c76 0x111c0ba89d91c52 0x14544f58010933b 0x2a5453c889f1c36)) (q (w 0x38cc4ecc8df053e 0x173c22381050476 0x269441b4e1b933a 0x5d4082823b13b2) (w 0x37a44ce85cf088e 0x150c51249a59c36 0x29cc0638ac512d2 0x30ec16b81010016))))) (q (q (q (q (w 0x15e465b4a25853e 0x7145128d6518be 0x41411d899d134a 0x2d3c717499d888e) (w 0x2b166ee861c934b 0x267465bc4811c49 0x15d46954de982ea 0x200a695c99d1bd2)) (q (w 0x27646954de9898e 0x276611d8105088e 0x12962528d8d106d 0x27664ce89d91a89) (w 0x5d414f89b50611 0x5d465b49b5865e 0x32dc2ba8d54996f 0x267469589d9136a))) (q (q (w 0x36946d08830936b 0x41411d8a2493b3 0x26746a28d2b088e 0x9f42408dd2996f) (w 0x34ac65b8b9b04f6 0x26760ba899d136a 0x342c1b0833f0d99 0x1c6c3f9877b04ee)) (q (w 0x117401783a0936b 0x14542dc4cb785b6 0x14346ba4d2b85aa 0xb6c28b845c9aab) (w 0x363622c85189aeb 0x58c0af80890aa9 0x36861fe8abc8aab 0x36961fe825d1579)))) (q (q (q (w 0x69a131c19704c5 0xd341b1836104f6 0x1dea6e9c1c3038a 0x14c20adc7e302b6) (w 0x38962ed8e1b88d6 0x33cc714c19710f9 0x270c14c8953129a 0x15ac267823b11be)) (q (w 0x123c5384e2b8ae6 0x38ae0ba8e2a9c67 0xf7446c80030785 0x272c2c984b505b6) (w 0xcfc119823508ae 0x9dc5a883610bb6 0x237c2b68e191386 0x28dc16b4233885e))) (q (q (w 0x115c28882da8787 0x15fc1e18b510bb6 0xcfc43e42338466 0x133c70c827706c2) (w 0x36322c9c8df02ea 0xb446aa85b10bb2 0x164c2bf8d751a56 0x8ec71584cf0466)) (q (w 0x8ce0ba899d02b6 0x16da2c9c33f1c3d 0x1d226aac5db0a1e 0x2d340d38241067e) (w 0x26926c6c23b14be 0x38660ba89a581c2 0x26960f389a505b5 0x33cc70fcb7b0b71)))))))))) (q (q (q (q (q (q (w 0x14b41024e2b88ae 0x11ac01e8cf304fa 0x38ae07e8e2b05a2 0x7f471acb510bb5) (w 0x38ac16b82db196e 0x26942678dd31bfe 0x9ec6fe8dd2934b 0x56c4d282329ba7)) (q (w 0x56e4ce8175020a 0x200a119c17510dd 0x21f24d2c78d024e 0xa644a98d110b26) (w 0x8ec2b785791386 0x2d62715c8df099e 0x38ac0ad4e3b8982 0xcec5f74e2b82ea))) (q (q (w 0x38f62c9819706c6 0x344271dce3b16b9 0x374c0ad81750ade 0x56e26781051c56) (w 0x34461b0832d10f9 0x38ae26785731826 0xa7c4e183c31a55 0x390614f82d69c7f)) (q (w 0xb5c3378a3712d1 0x38ac71f82d503ce 0x5d411d815b053e 0x1dec26087e282b7) (w 0x93c6638e2e9c7f 0x2fe44b182bb06c2 0xcec1b04e438a4a 0x72452f8283034e)))) (q (q (q (w 0x364c0ba8e2e9c8b 0x391471d4d9382ea 0x390c6c98e3d1b1a 0x5d408284cf0476) (w 0x15e40e888df02b6 0x26740ba8e3f189e 0xac11d89c305aa 0x37aa6c6c0e105aa)) (q (w 0x1dec68586cd032e 0x38a47224d938fe6 0xd8c267823b17f2 0x37ac2ca8e249bd7) (w 0xd841b185db1b26 0x32415582b50572 0x5d40828d8d0512 0x3636070815b133a))) (q (q (w 0x258a542c33f1509 0xfd434a4d939802 0x16541b043f58fbe 0x2ad400282ab056a) (w 0x144430a4deb8476 0xb5c16d8d931bd6 0x21743ff4e2991be 0x345c1fe807b0f12)) (q (w 0x20c2717c4d509b2 0x38a271dc78d0416 0x34a26c6c15b1b1a 0x5d40b14d29838a) (w 0x1a1c4d487ce9c53 0x3845948a73196e 0x5d411d8b4d1c52 0x4146e98d29133a))))) (q (q (q (q (w 0x7145d481e5099e 0x26a62b7815b1b1a 0x4142678dd31c5d 0x26a66c689a902ea) (w 0x2ca646f8b2d1a7d 0x34fe11d89a90ada 0x2952602c2971809 0x258a6c6cc1b186a)) (q (w 0x38a62b98c050a22 0x363416a8e3d10f9 0x33cc6fa80fd01f6 0xb6a717c8df099e) (w 0x15e47174e299c52 0x2fba714c23b1c52 0x2fbe6c682d5113e 0x56c4d48d3f1c51))) (q (q (w 0x258a6c6c175133a 0x270c14b8e29947a 0x34fc6c6823b1c5f 0x316a0adc9a902b6) (w 0x17344134d3f838a 0x1f7a71fc8331b1b 0x3442721c7d90b9a 0x26a40ad84cf1c02)) (q (w 0x36dc417415b82ea 0x344604488f29353 0x3072722c13d182d 0x307600681cf000e) (w 0x16c2723c40102b5 0x143416d8e49946e 0x392e2de8c830a22 0x3846798b3b0aa9)))) (q (q (q (w 0x39360ba8df48aab 0x2e12727ce4b02b5 0x16f472446c18d82 0x39462ba866f1c93) (w 0x391c0ba8e538aaa 0x2aea72ace4f02b6 0x17bc3e84abb8682 0x2d442cc4e578ef2)) (q (w 0x396e2de85989cb3 0x393c0ad8e4705b6 0x7e41b04e4f9caa 0x386272ac2d51386) (w 0x144471a4e198af2 0x391c4ce8e4d1aea 0x15e470c82db05ae 0x36ee6dd83609c33))) (q (q (w 0x26ac155833d1229 0x155416b8cb714e6 0x26740ba8df50aab 0x38647278e4702b6) (w 0x36146b2861c922b 0x38942e482aa9c6b 0xeec55042ab9386 0x326403c800f07d6)) (q (w 0x136426a816307da 0x2ea40fc83610686 0x3ec22c82ab038a 0x237c26780e101fa) (w 0x3266598878a8557 0x32642e68b310f09 0xc4430e8d851352 0xe6c46c81f906c2)))))) (w 0xb6c144859916a2 0x361471a82ab05ae 0xaae11d81750aea 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,16949685320931284596141119062757670946),(14,515043509127709532471063355532),(20,118211594018951),(24,1099011915513610422),(29,117660227911766),(31,900811744359817350),(35,9335016373882610393174),(40,918845935957803149),(58,8892357587952868016288),(77,117659958960218),(94,282270278373146871828672757766),(103,133055739748507),(105,3813541178470973697929759298936861),(118,8412728728487013326993),(119,117660630597718),(143,117570471193471488694116358),(145,4928942484119923925065414379790367),(146,122407096840658888262115334),(150,102265051635847),(152,12483526811),(153,105558351282222),(157,123159665287320),(172,3357663238224448061471),(173,5111645120288464154373816829861913),(174,28413114212497433196412942),(207,117660629778465),(216,194621209362531),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,123158188392481),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(234,2089335797133173826439968242941962),(237,9335151502765642449052),(239,72846193360510444545245341),(247,8486326532155951661190),(248,1035927981531652230),(262,2170465435547780508135207559380998),(270,1053944579064430763),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422538),(275,7383104141735320859482716518301739),(281,3579078210303417327638),(283,1089998668676251814),(297,1026944424931246237),(303,2398346975799675191321),(304,7896134267199843647569),(305,7896075760540889260118),(322,1080969475564880016),(323,355810761995796497),(325,562982392705753130),(327,16616688732438838669006218255830958086),(330,2515266397298923014271456770277404),(338,837769598330101906),(339,1089973376620331187),(340,1089971177462849682),(341,189339183981962988318001746151714445361508546509004825),(342,3468253628474060939289),(352,35968457975834282608156703),(354,8412728721889943617693),(356,9298122867041076772890),(361,69519986937908557700620435),(368,1089988765822926907),(382,72846377683815101770375336),(386,846779546565165203),(403,16913416315),(425,851243555451494426),(426,4612194960923368480800),(441,117661570228358),(442,125359158288584),(445,14647165200672710262850),(450,16913350779),(459,12027736546106405347334),(461,968389382498336903),(463,963883583378350214),(464,8486470663288824971398),(465,1035945575462789254),(466,108807677701377810869059622),(468,126458200121478),(471,1067481219825541326),(474,70427603630808318149271692),(478,4353823444802960932889),(479,113263389532298),(480,128656552321162),(481,14161469618),(497,3948026620171965292614),(506,8929151952371149709393),(512,16980517057),(514,8412728724089973891266),(515,3357699267022003896351),(516,8412670175645416308881),(517,1085491220020060320),(520,8412728724089973784721),(523,76472970819354333076275345),(524,963870386016665623),(527,1080987069898670224),(528,1008912432088178718),(532,12470512451469814947858),(533,1139544311555875029),(536,117661972979858),(537,133055135768722),(540,1080992019110232231),(541,133605831123122),(545,76473265980763713637466300),(546,465519862336850895076083253388),(549,35969011513273277734969358),(559,1026944424528675010),(561,1026938926231920775),(566,1139544312159985846),(576,2596440612436604687426136234516505),(579,3468402267055859392538),(589,123314123386407213708361757),(591,1008923977161121878),(594,138554707361915),(598,1013430876330533009),(602,138553499295900),(603,508960090515308561),(606,576514084456497184),(607,549504033309335631),(608,3579078210303484485654),(611,517963990765395993),(613,391830761847857166),(617,3948017612972643278879),(628,64683139596477515096645646),(630,11677712430),(631,16242229475),(632,16242262243),(633,125903880405126),(641,38690017061723814897672240),(644,106115489857585),(654,508966138433773641),(656,259998239548003133278107533346),(657,4501523500931586908202),(661,139104395558942),(664,1080992019110232232),(665,1094498417932353582),(666,4501492001575336108111),(674,927827290380263451),(680,2515296122368525333366585419956258),(682,1551066595180240811192266183422337545194070756931083173919),(689,1135039063399416012),(690,1135039063399415980),(691,1080994218401956012),(692,1135037413930401964),(706,4612194984016132972623),(710,846779546028187787),(713,106114483200145),(716,134156526600359),(717,130307833077937),(724,36876591452328370083913778),(741,123708011577497),(761,4612217505312334798896),(763,9039481125597648617564),(767,3357699264821437128733),(768,58829174300702),(778,76171255940843683137872039),(780,8966081488009433268358),(789,14351864145614343323654),(790,806209208176656406),(791,14315123789751604543522),(792,122406174417886809864421391),(793,15089733908562725388294),(794,15089887040847405711394),(795,3318025),(796,14499591230488700059682),(797,14647165183078376472610),(798,7600761188634916823101),(799,3187043),(800,83020846162007),(801,69823878667341090608521391),(802,3285347),(804,68915671624569631903293579),(806,106115489980585),(807,80273610948638),(808,2028448957264014187361744988487686),(809,4612235510914348630090),(810,15052993570294320398402),(813,1035908187906162790),(814,3285357),(815,1089951383434608754),(817,1099011915244781735),(819,1080944184179867760),(820,8929061901823508865193),(821,702641815480746012),(822,1053922586415644778),(823,15705358563),(824,1859759),(828,391843406298734618),(838,810742502202146832),(846,684627416971264024),(847,1026944424126046402),(863,508960089509019662),(864,9335151511563211866289),(880,414381198463688735),(898,783706608773414958),(900,819735405792378934),(902,837749804301860922),(904,864771402066083904),(905,9335137994166656180418),(907,927821796849270862),(909,963869287847886934),(911,80273610948698),(912,1008886590141939808),(913,391845605254864921),(915,68725987041312),(916,4243165518152532975645),(918,3948067152569081397327),(920,576525630670880859),(922,1135006073687965820),(924,1139536065151606978),(928,1139516821147631786),(932,12953550897),(933,9335079445721091948704),(988,409875396927135769),(1011,76473523739726505597919279),(1052,8264925050529462878257),(1053,8855301942176215605295),(1054,125359158337730),(1055,216198623455862801),(1056,4353895526037841174575),(1057,950361788171845811),(1058,783720353071489158),(1059,8264979067335235330075),(1060,53331683188767),(1061,576525629798441019),(1062,1080943081916342302),(1063,125358554357963),(1064,463901001410535466),(1065,563003285842698272),(1066,508942495779250208),(1067,1080949679992873053),(1068,508960090515251217),(1069,12483256427),(1070,409860003831472142),(1071,3579078213603831308302),(1072,1835103),(1073,481917598943272974),(1074,6862670706971515273230),(1075,123154966519841),(1076,8965991420966902775942),(1077,508942495175229478),(1078,3468235601431167705102),(1079,409860003831472150),(1080,9335106460720444039306),(1081,139104530088114),(1082,851266649557827642),(1083,963850593868234838),(1084,1139544860908757149),(1085,132504104542368),(1086,76170591479698577009917984),(1087,16912957563),(1088,1008911882130563130),(1089,138553499058305),(1090,123158188269658),(1091,707150362641645626),(1092,1134987379708313724),(1093,9298028310144358809756),(1094,76472970819346635488239761),(1095,9335079445721964413122),(1096,106115020251296),(1097,64684283546847403920375894),(1098,16980418780),(1099,963875885588340800),(1100,117659958960158),(1101,1135024766056366199),(1102,16376012969),(1103,106115422896301),(1104,14315123807345938333762),(1105,16980418748),(1106,16309330098),(1107,1139516821147631770),(1108,846779546229497995),(1109,103366643826827),(1110,6752183951195412414550),(1111,14430003350),(1112,1089988770453708864),(1113,132504104698031),(1114,139104530219186),(1115,9298028305192797995054),(1116,1049461867137515550),(1117,1049456368438526038),(1118,1085473625686253728),(1119,1135039057694302232),(1120,1080966175620202523),(1121,1026944423119003793),(1122,133605831188693),(1123,103916131229862),(1124,15704998011),(1125,61057616845031901366419595),(1126,64685131768267484426321934),(1127,1135007723424800798),(1128,1089999759597133854),(1129,8634085096041432768608),(1130,1008892084880662555),(1131,16309330130),(1132,1035923583082487942),(1133,133055269232743),(1134,4624867291011779376985480034050182),(1135,229),(1136,138553498763357),(1137,4612167936026263920666),(1138,8264988119618695200826),(1139,1139544312495521969),(1140,1035927975893524519),(1141,36876591452328370553446455),(1142,6604483882421530288226),(1143,97309933518862),(1144,38690238463185095320100893),(1145,481917598876090382),(1146,1135039056150757441),(1147,7121280982050149761170),(1148,8855274904080005603375),(1149,97309933486094),(1150,563012083009683516),(1151,9039481125597648617532),(1152,4353724365610353369110),(1153,76169411027718040785748122),(1154,623980117333627604528285425809),(1155,9298244486775166017692),(1156,4353895502947090292758),(1157,463901001343385614),(1158,1139544862318485724),(1159,508932599234830350),(1160,463901001410535438),(1161,3800470679781707800623),(1162,34231535857084096192877068882635120665),(1163,139104060407989),(1164,7674750854956036792460),(1165,1139544860908855483),(1166,1080959577744744497),(1167,1080943079768596527),(1168,70730425021178831641632806),(1169,38690238422652149253406737),(1170,562985691509030944),(1171,936862535503896711),(1172,1103507266723184834),(1173,134703866200201),(1174,125359426732226),(1175,138554908754100),(1176,7084387452663326171179),(1177,1002758937318736161087940681743),(1178,4353900032388126662703),(1179,8596714219736106721327),(1180,302093037177474007727421743159),(1181,1067477914444718154),(1182,126455515504777),(1183,8892357587952331268290),(1184,8597209675625951494338),(1185,1094477526070509718),(1186,508932598966394894),(1187,64682844520629929244934158),(1188,1094477526070542490),(1189,869297544030929050),(1190,12953428128),(1191,123709823721632),(1192,16980476117),(1193,1026919683100868776),(1194,53199119357155448965939336),(1195,138551351009344),(1196,76473561164692741804105885),(1197,927847080649941007),(1198,4612194984015730270287),(1199,67626475421728),(1200,6715398548333900587023),(1201,138554707345588),(1202,131957099815024),(1203,391830761847865369),(1204,1094498968359362743),(1205,563003285842771994),(1206,1013430876196315281),(1207,563017031550247006),(1208,4612203982418153299997),(1209,63228026216470),(1210,3209999198797743497241),(1211,549504033309311041),(1212,1425454),(1213,28412966760142583349092377),(1214,106115489833113),(1215,626470204061682465020520759490),(1216,1026944423790395545),(1217,3948017612972643049501),(1218,4501487493027436552234),(1219,134702725243050),(1220,355801964828901393),(1221,3468253615829677219862),(1222,5756068777307792465944),(1223,531478088182710294),(1224,1099011914909311159),(1225,8264650311160379858974),(1226,3468397731017753075734),(1227,3579091732100301332494),(1228,3579091732100301447185),(1229,3468343687822224572433),(1230,3914958178248356160407062704283673),(1231,63775338472162517446254671),(1232,139101174456480),(1233,8966176068551893532811),(1234,1135009369000501275),(1235,106114214789265),(1236,1089999768120123498),(1237,995365892903387168),(1238,1035925232752582790),(1239,9335147001363830374557),(1240,4722929486155688968221),(1241,15570804917),(1242,41875570457836004396980792918523920415),(1243,106115422724249),(1244,576529479699775547),(1245,73146875099738176099835918),(1246,644066425908224022),(1247,127005875183751),(1248,3468402267055859392541),(1249,1035928531555958952),(1250,576529479699775579),(1251,1139544861982597307),(1252,8929021365024385925136),(1253,125358487208082),(1254,4501415414540529975325),(1255,562999985160208413),(1256,4722803383716721205273),(1257,4722875442960161013839),(1258,123708011675801),(1259,132504104698025),(1260,138554170097787),(1261,106115020071065),(1262,38689795678270883321356335),(1263,576527829425700951),(1264,36875705900513246224801823),(1265,851282596369686674),(1266,138544975421470),(1267,5719040153687721467986),(1268,116010759110803),(1269,133605830877365),(1270,391848903789723673),(1271,139104530301148),(1272,36876185511337968712146975),(1273,37783101309053013278023727),(1274,133604757135541),(1275,73449401725068866288173190),(1276,576527830432210975),(1277,4722803383716720926745),(1278,4169446095851568226321),(1279,37783101264018667076845585),(1280,5756032719373581115408),(1281,1094478076094898330),(1282,5132033995759985771951916940132384),(1283,76473561164708137047490754),(1284,563017031550378078),(1285,4722659247085215547417),(1286,16174006318),(1287,436900847075991584),(1288,576514083986726944),(1289,576529478290464800),(1290,436866758121570326),(1291,4501442453732627988506),(1292,576527828821663799),(1293,1099011914909532372),(1294,1089970077414260850),(1295,626471413208890032881827225804),(1296,1053937981860438171),(1297,94018714427538),(1298,8966081492959718916248),(1299,8633918497494601515146),(1300,1053958323832209555),(1301,1085495067303846033),(1302,1080977169931051089),(1303,123617277192009961460531234),(1304,869289846577012881),(1305,4612167953620597465117),(1306,517970588104056911),(1307,1728663),(1308,133604757168309),(1309,123708816728209),(1310,131957033582760),(1311,134156726722611),(1312,12282150963),(1313,1139540462862344379),(1314,391843406298734606),(1315,576525630670880827),(1316,824256600223375531),(1317,100617260769449),(1318,1040449725516931207),(1319,355801414938869777),(1320,3468402267056396263453),(1321,1139544862049927341),(1322,106115422879917),(1323,1139544860908806301),(1324,9039454100151123853394),(1325,576523981403439191),(1326,8928800657305221160990),(1327,8855306445777454497936),(1328,1085473625619144864),(1329,562999986703556637),(1330,116009685147786),(1331,576527830231007319),(1332,576529479498522718),(1333,8966176069101918019757),(1334,138550679920694),(1335,680095222927187994),(1336,508960090381475872),(1337,14161469587),(1338,436900847075991581),(1339,8929151935873978343439),(1340,8966153550553756844200),(1341,9335079443521531822237),(1342,576527829425700919),(1343,1085473625686122641),(1344,1139544311555596466),(1345,1139544311555612853),(1346,8412584596254762442891),(1347,62871706699349633019265160),(1348,4722875442960160907296),(1349,1139516821147566234),(1350,1139544311555866836),(1351,1135007169910759478),(1352,1058449279075721355),(1353,72846193360509895997669536),(1354,133603213631654),(1355,3948026620171965292558),(1356,4612122919273658318877),(1357,132504104468625),(1358,1099011912359174291),(1359,1139544862318362829),(1360,125358755643586),(1361,125358017364121),(1362,4501275802401184669725),(1363,16980443317),(1364,1139539913106481325),(1365,139102986395829),(1366,8929070911221921120426),(1367,1090000867967975594),(1368,8412584591307564245127),(1369,1135041812513849533),(1370,1085495614979235974),(1371,1139531665762648237),(1372,436900847075991577),(1373,1139544861915488429),(1374,563012083009585200),(1375,128655075270710),(1376,1008927826257715356),(1377,106115489833105),(1378,1089973372995944542),(1379,16242073746),(1380,16376455337),(1381,106994436554917855330123818),(1382,1080994218402029740),(1383,58337349238422802915295372),(1384,128106997809320),(1385,846779546028163211),(1386,94011465785358),(1387,873792346357121158),(1388,564559297937638673671957897362),(1389,4722875425365692776465),(1390,4722875425365692899360),(1391,117269494144196338226946082),(1392,8412728729037172129949),(1393,106114617516192),(1394,576523981135003707),(1395,819754099772031030),(1396,16309305557),(1397,4612122903329330552849),(1398,14363025554),(1399,1139544860908757171),(1400,1013430876330262673),(1401,106115020095645),(1402,1094478076094660755),(1403,76472675500278829288685715),(1404,1080987064529297504),(1405,7121294492848293650486),(1406,133605830910133),(1407,7121294495598012334134),(1408,103366643761299),(1409,127005807689782),(1410,3948026620722459303962),(1411,409845160357371918),(1412,8264965602168368226400),(1413,123159731503128),(1414,8265109719003764891705),(1415,85771571437601),(1416,1139542662556590248),(1417,91812442529806),(1418,1103514961828012178),(1419,9335147005214604058805),(1420,873796744135131270),(1421,8966135548799832473746),(1422,136123914136696357036982884273683326713862),(1423,127005875363990),(1424,8634085135073625366571),(1425,123159194714208),(1426,968391031765778567),(1427,579413066993516285054074077322),(1428,72846267003352858871840936),(1429,4169256924873861890073),(1430,132504104689837),(1431,355810761995763729),(1432,4501487472134567903279),(1433,98967590600734),(1434,1139543212514050253),(1435,824241198402494506),(1436,8486511180284925698087),(1437,139101174210705),(1438,4722659249833927507985),(1439,9335079445721024839840),(1440,36876591452328371157786674),(1441,1139544311555645623),(1442,1139544312159944886),(1443,563014832191422523),(1444,508942495175196686),(1445,79170139185167),(1446,113259361722383),(1447,3468343696068628963350),(1448,134704335896755),(1449,134156727894230),(1450,554652149332885424436536533024),(1451,67706561197861990287278094),(1452,837768498281513018),(1453,4722875446807444717585),(1454,98967590600794),(1455,819708464736944157),(1456,864790096045736000),(1457,508942496047685664),(1458,864749957629435968),(1459,62128917176352),(1460,36876480731324934110437418),(1461,38689205319407381053177873),(1462,76473487157030168680571050),(1463,126458199982199),(1464,1135030814645682332),(1465,1099011912761753775),(1466,73450730012249808406995078),(1467,968374537145409671),(1468,1099001469213524120),(1469,1974499),(1470,139104530301116),(1471,435806883542358030672054009992),(1472,1135040162575319229),(1473,106115422920864),(1474,9335151511563211866284),(1475,7195099482442733838508),(1476,5313171253318866157593),(1477,1022384192871030826),(1478,576525630670856271),(1479,1053911039865626654),(1480,6494042137350181625991),(1481,788223404620783751),(1482,76171255940843683137880231),(1483,16912441374),(1484,134702456807590),(1485,139101174456496),(1486,16241352734),(1487,139101174366381),(1488,1053949526866755755),(1489,139104060137653),(1490,139101174358189),(1491,123160135041180),(1492,1089973376687440038),(1493,53332488495129),(1494,869298643206905886),(1495,1026944423589068953),(1496,1085473625149415454),(1497,129204831051806),(1498,58639839069350577686372486),(1499,106115422748829),(1500,8892199938323725557814),(1501,8855364996965891448886),(1502,29319919523400619720433681),(1503,508963939007725616),(1504,7121262966551994310710),(1505,4612167936026263937053),(1506,4501275802401721540637),(1507,4612235490020875821085),(1508,927841582420713487),(1509,106114214731921),(1510,15033810990),(1511,123709420126232),(1512,4501419935184466886730),(1513,4722929486155488034848),(1514,819738700904062999),(1515,1080994218401956011),(1516,128656552321179),(1517,100617059221639),(1518,139101174407344),(1519,9298086833846011830353),(1520,1000285777286411091199117246489),(1521,103916131229846),(1522,8486470661086043488339),(1523,599232499111751435999570624679),(1524,12282093703),(1525,1099010262756090023),(1526,846779546229465235),(1527,4624867291011779399501277671071878),(1528,1099010262756090006),(1529,576522881220599840),(1530,869283245211238416),(1531,7121168354119737008158),(1532,16376537319),(1533,8265069165717538734161),(1534,63227757314070),(1535,11744690206),(1536,127555631227030),(1537,824256598813925514),(1538,8633945524040772264110),(1539,9335137998014611202235),(1540,118209782366361),(1541,128655343706227),(1542,8412728729038178762909),(1543,123708011675793),(1544,4612194984014454849553),(1545,8966153550553756868782),(1546,4722929494952654995504),(1547,10470252679),(1548,124806650757288),(1549,8412557571359201657000),(1550,1026919682631073959),(1551,8412526040113757872262),(1552,106115422871725),(1553,9298240005716869087344),(1554,869298093920968871),(1555,914334090999971996),(1556,4612194978516896579613),(1557,7121253957703136583710),(1558,869297542688546846),(1559,4612194984015327404061),(1560,68915671624569631903293594),(1561,6899906541816393212043),(1562,68915893003520062491336849),(1563,1094478076094898346),(1564,869298093987963025),(1565,133603213631623),(1566,8412557571358731862166),(1567,8412557571358731853959),(1568,6457018031068129869854),(1569,9335065932719629418634),(1570,9335151511560124752044),(1571,8855446021077723635742),(1572,123705192759430),(1573,842270998262898835),(1574,1080943078694838302),(1575,118209782366355),(1576,569507732995346904683549778058),(1577,8523422685585472848022),(1578,869297544433631403),(1579,8633639238577267539998),(1580,8966135551548678660247),(1581,1135040163179036841),(1582,927798153926205470),(1583,1135040162507948201),(1584,1843295),(1585,1067448780742549642),(1586,130307631440010),(1587,626466575550026989830371754123),(1588,810742502202212376),(1589,73753441168057331587858579),(1590,1053941280395296874),(1591,3357663238223441420305),(1592,846779546028318867),(1593,1026919682631098536),(1594,927840490828922958),(1595,8486430115490425069607),(1596,4243233079294842822703),(1597,85765866643483),(1598,5755807521800093687822),(1599,4243237584543737667631),(1600,216198623187427345),(1601,16980533480),(1602,486447588594638895),(1603,1008919573410086987),(1604,481918149437243418),(1605,517946946456313882),(1606,8892357580805304238225),(1607,596758434119226743100211069073),(1608,133056343490679),(1609,69518842897454578144632858),(1610,963853886832238615),(1611,8633913996085943459883),(1613,1008905284121591904),(1614,702645114417979425),(1615,85768014356507),(1616,6862891406993494630427),(1617,963872585039691799),(1618,963870386016215063),(1619,1008885483583037465),(1620,460557219411916709389217816598),(1621,1035926881885814886),(1622,139101174407328),(1623,69520097465186833368743983),(1624,8633724777281158995983),(1625,1035928531287474227),(1626,3947868970543292342289),(1627,8486470663288825241750),(1628,73145325262447478772727855),(1629,355825057190371342),(1630,4612194984015327404091),(1631,1139544311555645621),(1632,94011465785382),(1633,4722659249834464370713),(1634,8265069139324829949967),(1635,355810761995763743),(1636,5111721881337825933207185560600721),(1637,3468199572634148716561),(1638,133055269232695),(1639,579425455088583571087947325454),(1640,1035911484024561697),(1641,869298093920878737),(1642,1099011913835569335),(1643,124806113878154),(1644,869298093786661009),(1645,3800452665383265624078),(1646,47152829768354254467366942),(1647,8744693534779314937998),(1648,963817602411536399),(1649,123315045737123898500644930),(1650,100616455266439),(1651,133605830877331),(1652,8412526040113757782171),(1653,562985691509096480),(1654,133056611442779),(1655,9335061411529963667552),(1656,1053965466362183771),(1657,72543149884024840413495328),(1658,8412728714190879137937),(1659,128656685883470),(1660,355820107844632593),(1661,1094498968627724434),(1662,873798942822842502),(1663,139104530170044),(1664,1026921332435419304),(1665,7600923328665922953231),(1666,123708011675805),(1667,8412728722440572125337),(1668,12953452577),(1669,562982392370028573),(1670,8633652752125667172382),(1671,7600923311622486089743),(1672,3947959048583153762335),(1673,508942495779258400),(1674,9335137999114659963074),(1675,1134986277444886544),(1676,623984045235484459333763465247),(1677,62266763962474436361453599),(1678,1080949679992332315),(1679,8412557569709464420506),(1680,4178636939200573467328547400179736),(1681,8928800659504244645918),(1682,1089988768037789724),(1683,6862891388849807941646),(1684,1089998115900416169),(1685,1094501717138399410),(1686,76169927045596515364372512),(1687,824241198402494478),(1688,67703388029098195327123487),(1689,67707446794699912522235935),(1690,7600923351755667136544),(1691,963870381855465495),(1692,1094501715594895529),(1693,8928926755895965884507),(1694,16242262139),(1695,138554707419305),(1696,53198971783200660266270860),(1697,6863008500583537827867),(1698,1135040155595227230),(1699,66498483964537087903039633),(1700,3947895998188370518033),(1701,3800385093794521276447),(1702,9335147005211651268781),(1703,1094492919233421465),(1704,133056611442718),(1705,824242854582894622),(1706,9003105609687399547047),(1707,126456924520550),(1708,138554572234864),(1709,851283145185796126),(1710,8855491110951476633678),(1711,4169401053255070629917),(1712,15704481822),(1713,8412526040113757782044),(1714,133056343752823),(1715,1080962878159519856),(1716,7600761173241754034209),(1717,12483256350),(1718,139104530342057),(1719,105561371533376),(1720,16309354677),(1721,105561371598912),(1722,1040449725516931222),(1723,7084252339176946802719),(1724,797180567908302879),(1725,3948040130970779901981),(1726,1026919682966642856),(1727,133053121749022),(1728,126456051982451),(1729,6862891410292029530143),(1731,1089999767046414422),(1732,927820691297132582),(1733,8929278076251399962718),(1734,1080990362393010288),(1735,1053948423999193194),(1736,73450656274817509529845928),(1737,1135040162575081622),(1738,1139535513248047272),(1739,9335101967019038744765),(1740,128655343706142),(1741,702640713216827423),(1742,9335151511563211907253),(1743,8966144558197707735208),(1744,4612194984015662809105),(1745,2914851293618390671377),(1746,4612194984015662800913),(1747,138554572284001),(1748,8855491099955487432747),(1749,138554169581598),(1750,1080963428250927248),(1751,4612194984015663063088),(1752,927843781712404495),(1753,1134975281120272399),(1754,529900601106047889576688877597),(1755,1053968764628787306),(1756,8855364976073895190575),(1757,7121289948009664471054),(1758,133049161834526),(1759,72542412068313884659408928),(1760,138554706968699),(1761,8264843959342521901073),(1762,8264573734020037599270),(1763,594267439663627308493114171419),(1764,8855139778497253466126),(1765,67705158993101461030961183),(1766,8633913981797057028126),(1767,579403090403642558215566393375),(1768,869297544030847121),(1769,76170591646363653892145297),(1770,100616455331993),(1771,529894557177854031988473061407),(1772,9335151502765776666776),(1773,8855301930079440609313),(1774,16241868923),(1775,864774697848676383),(1776,83569393803297),(1777,1035927980054863896),(1778,133051108515864),(1779,102266796204086),(1780,9297717522731165278233),(1781,599235825391807869802280968239),(1782,477899263356943534823896784927),(1783,702645111263338527),(1784,85772108308513),(1785,3210089279036695240729),(1786,594275903988966987065687982112),(1787,7084387429021678559246),(1788,626466575771405937512113602728),(1789,7121253957702868148336),(1790,106114684526737),(1791,106114214764689),(1792,1135009922716934313),(1793,8854874055128015036448),(1794,83569393541137),(1795,83572548182049),(1796,126458199466074),(1797,1135033564296872055),(1798,7600761203479598972961),(1799,8855139800492855271457),(1800,1089975026156232870),(1801,5111761502068839011908662646652988),(1802,72542633163501801642131488),(1803,510089327982513859688862580767),(1804,38385373343911958295701465946011197465),(1805,1080992019110355112),(1806,98968060395688),(1807,133606837731506),(1808,73147133381172415805235314),(1809,3209945155602215018513),(1811,869298643206905946),(1812,9298249016216269521064),(1813,343045005923522096228062122855995517157408),(1814,7600409871577010921494),(1815,623994928667391429725727867048),(1816,76473524235190090077667496),(1817,4612194978517702271008),(1819,139104530063528),(1820,76473524226181793592975512),(1821,9298212957725321977899),(1822,564558994783788007437322297478),(1823,1090003066655006832),(1824,133603213631638),(1825,1089997567486255182),(1826,121506840666247),(1827,4888538614648295779710397065715737),(1828,139104530219159),(1829,139104530260151),(1831,40379215337589332105057176536431714329),(1832,1139544311824244887),(1833,23112704507545815328752817104341006731759971467295),(1834,8486371572000851640494),(1835,113262180917326),(1836,8855473099305840435367),(1837,1139544312495521959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24520a7c197029d 0x56c7278e190556 0x30ec0da42ab9c8e 0x150c4b4837714e6) (w 0xa7c18480590afe 0x2df248ac32f186e 0x16411d891518ca 0xcbc61b829f0612)) (q (w 0xd9472281b4922b 0x8a41bb8a731486 0x19bc10f8969045a 0x16448a85750af2) (w 0x8ec14f8c370612 0x56c155832f1c8e 0x33cc13d8bee922b 0x15cc60280fd01f6))) (q (q (w 0xa742194c658476 0x37d463282d71aea 0x228c1b086c10b8e 0x290a2e3c573065e) (w 0x8a41188c31027a 0x33ca632cc1b034e 0x2fba64cc2d7186a 0x3ec13d8c3503de)) (q (w 0x32646fa8cf301fa 0xcbc451823b06c2 0x7e460d45c78b8e 0x228c5cd82d705b6) (w 0x5d42e34c99865e 0x56c1558e47133a 0x9ec4e145c7922a 0xff42d386870512)))) (q (q (q (w 0x361c3f684d909ce 0x1fc46b287eb0fde 0x270c5f78c649aeb 0xcbc1b183611146) (w 0x29ec5d08a8a97df 0x2e8619788a3027a 0x166c1e689bd07d5 0x11645d08a430ace)) (q (w 0x70c13d81a708d6 0x38407e80fb17de 0x15d46028579099e 0x26f6197836106c6) (w 0x69c2358a7b1485 0x22bc64c8c350462 0x16ec6ba89bd05ae 0x133c1b083630d82))) (q (q (w 0x15d42bc832f1146 0x5d472389150476 0x171c155899d020a 0x279426a415b82b6) (w 0x37fc5d642ab82b6 0x374c5d645c786c6 0x56c08284cf06c6 0x59c6f88e050cee)) (q (w 0x24560ad81050556 0x381433b81970b8d 0x12dc33b499d9be2 0x2e265c486fe937b) (w 0x1bcc5c48b3b19b9 0x24540ad8401133a 0x31c56b4915820a 0x1084184830705ae))))) (q (q (q (q (w 0x2676376829f1876 0xaac0b38bb71be1 0x2ca2082c915020a 0x8c461542ab9a7e) (w 0xff45218aab0cee 0x2e6c26a84d90916 0x1bfc197836302ce 0x56c48a81050802)) (q (w 0x31a40698698820b 0xd841b18275032e 0x164c19d8c6881a7 0x19cc0698bc30d32) (w 0x1aec35a86b71b4a 0x1a4a069c1050d46 0x56e3c4882d196a 0x19d248ac4b70d21))) (q (q (w 0x2b5e25b867f1786 0x2b5e56b84b70d2d 0x93c0ce815b122a 0x56e4be836106c6) (w 0x24564ed833f1acd 0x245446088e30db1 0x245641a8789105a 0x2e264ed833f18d9)) (q (w 0x20c45c489b10dad 0x276c19f8d008daf 0x35540798aec9713 0xa642e088c705ae) (w 0x67456b4ba19a9e 0x2e841a6822f06ce 0x56c48a86d71712 0x15b42b988df01a6)))) (q (q (q (w 0xb422c837281a7 0x15e41b9c51902b7 0xb6c16a85db0b56 0x37c236bc1e70a52) (w 0xd3248acc690676 0x8bc48a8b891742 0x237c0b3836306ce 0x41436b80d30dae)) (q (w 0x1b5e5de86ac81a7 0x133c3398dd31229 0x59c1b18367045e 0x2b5e1188282922b) (w 0x2a160c98a8506bd 0x1a8a5d0c34d06bd 0x43436bc6730dae 0xaec1b083630502))) (q (q (w 0x14945fc89631b26 0x2ef448a84d497df 0x1a8c35d86ad091e 0x64c43e4915820a) (w 0x2ef6267823b14be 0x6741b18b8910f9 0x245446f84cf177a 0x34c694810517de)) (q (w 0x3844b986cc90fb 0x1b3c15a82d71812 0x2e2411786db1ac6 0x59c0b7836306ce) (w 0x34a446f891510fa 0x4341b140d381a6 0x2fe44b18d930576 0x2bcc63445258a4a)))))) (q (q (q (q (q (w 0x21f634c8593032e 0x2ef646f8b8912f9 0x1a1c3f78da50fe5 0x41436b4bef8fda) (w 0x1a142e985f28daf 0x1a3c34986970d0e 0x93c2378cf302f2 0x13622f9c19306ce)) (q (w 0x28b406985f3161e 0x17ce36b856b0aea 0x1b5e46f8b951751 0x270c1448d0b10f9) (w 0x133c35186bb1ba6 0xd3415a89c290fb 0xd8c13d82751712 0x17cc43e819d06ce))) (q (q (w 0x34c082823b11be 0xbe01788d88be7 0x7140e1827b1741 0x270c5f38ba890fb) (w 0x20946d2868e9713 0x2fba5d0c8271056 0x2e8416d80f913be 0xd9c5d0c27d03f2)) (q (w 0x2f9e5de819313b2 0x64c1b3827b1779 0x30ae14c8e1c977b 0x2f9a632c23b1386) (w 0x24542f980d3177a 0x20ac68586d4977b 0x26d45f74be78f0a 0x17cc4ec846f13be)))) (q (q (q (w 0xa245f38299122a 0x34c5de823b1386 0x27645d08360936b 0x2e860e281c3069a) (w 0x245406985f3136a 0x8bc63249b5977a 0x21f40ce836306ce 0x2ef448a89b5033a)) (q (w 0x37ac16d49b581a6 0xd841b1810d0506 0xae40e482b50bb6 0x8ec5d089c31712) (w 0x26d448a85f301a6 0x22445c445f3977a 0x17cc0ce887d1386 0x8ec48a89b5177a))) (q (q (w 0x368433b40d381a6 0x93c5d8827b0dfe 0x276c4be8367175a 0x1c0c082869b0326) (w 0x17ce06985730dfa 0x121c1dc85790ddd 0x15cc37e86f3193e 0x1c0c2f986bd0942)) (q (w 0x1bc2243c0d30dce 0x1bc22f9c46f14ce 0x1bec2f1846f13be 0x1c0c082869b0dce) (w 0x1004069c0d3090e 0x1a9c35889ae890f 0x34c1a1897d020a 0x21f403d89ba90fb))))) (q (q (q (q (w 0x2cec12786731b5a 0x121c34d823b06c2 0x414069834312fa 0x166472982da90fb) (w 0x37bc06985bd1c96 0x121c43e81050d36 0x37bc2bc8d20890f 0x1734359887d0d36)) (q (w 0x187424381050d72 0x1a8c24386b90bd2 0x37541b34487820a 0x286a448c8e71cb6) (w 0x2244286847508de 0x11d62008c830b7a 0x336a448c0d3090e 0x9ec6b1491587e6))) (q (q (w 0x2534369833d12fb 0x5bc6cd836306ce 0x124440049b582ce 0x11a4efc4d50b9e) (w 0x34944ef8dd7033a 0x20cc54487de808f 0x11bc02349df8b9e 0x262c43786ce808f)) (q (w 0x22442b98d8a94cf 0x21f42438891008e 0x11bc6b2404781a6 0x2244023861d1513) (w 0x22448a4ba1890e 0x2eb641988290fbe 0x1e143bc8db11229 0x24565d685e90f12)))) (q (q (q (w 0x2e8448a82e10ef5 0x34c4488401008e 0x224420085750aaa 0x2a246c580d3008e) (w 0x26d44488487008e 0x348a023c87d01a6 0x121c23786f108ea 0x11c06985731b32)) (q (w 0x2a2452e86e681a7 0x11c24380d31122 0x93c4918672808f 0xcb41b18361032e) (w 0x15cc35a856d0d6e 0x34e08286bb008e 0x1aec06989b10d31 0x19bc62c40d3820a))) (q (q (w 0xa7c71582d7144a 0xb8453486b885c3 0x8ec35d80d30d66 0x2992069c047020a) (w 0x227c6028d2b001a 0xa7c16b857311be 0x1494170ca9503ce 0x36d43f744758476)) (q (w 0x26dc69289df0fe6 0x18742bc846f008e 0xb8423a8573094a 0xb8611d804701a6) (w 0x304c16b810d06cd 0x34c170823b053e 0x35946a24475808e 0x7145ca82db01f2))))))) (q (q (q (q (q (q (w 0x8ec46f82ab1c5e 0xb840698475008e 0x59c5db8dee81a7 0xcac7008d628557) (w 0x237c1b183670652 0x59c0b782ab136e 0x358a069c04701a6 0x64c1af42ab8da6)) (q (w 0xcac4be42e1865a 0x1b4c1b183670652 0x227c6394475936e 0x30dc60985151502) (w 0xcbc451829f152a 0x4f454544879736 0xa0c56b82291486 0xd8c0d38b9b0802))) (q (q (w 0x59c26c4525865e 0x11c069832f06c6 0x149413e86b707fa 0x414267823b0ce6) (w 0x149602380d31736 0x15e456b8a2d1409 0x59c5cd823b0ada 0x11c069832f06c6)) (q (w 0xc241698a228aab 0x228c5968c1b0e82 0xeb422142d3865e 0x2364493800910fb) (w 0x2abc2bf8a6f05b6 0x8a45458117184e 0x1554169828315ae 0x2e6c451823b090e)))) (q (q (q (w 0x26dc197836302ce 0x121e02380d30a4a 0xcbc1b1810d1931 0x1494448c1c30aab) (w 0x121e0698047090e 0x301410d857318a1 0x30d463487410612 0x2cec0ce827504f6)) (q (w 0x8ec5cd8363090e 0x11c19788a3020a 0x11bc37840d381a6 0x1c0438185dd1a46) (w 0x11c082869b133a 0xb4a243c0d3099e 0xb4e5cd856d04fa 0x17ca292c5cf0de1))) (q (q (w 0x1c042b986fd0bca 0x41434d84cf133a 0x1bf22f9c0d3008e 0x309c30e8aaf0bca) (w 0x1c045998ad70452 0x17344488dad065e 0x26dc16985f30df6 0x1c0461684871736)) (q (w 0x11c069869b133a 0x11e267823b020a 0x1fba069c8fd0ffd 0x1b32082c8270ba6) (w 0x337a169c6d50ba6 0x121e2b2856307a6 0x1a522b1c33f1179 0xf2c5ec45f394ee))))) (q (q (q (q (w 0x20ee11d883a9123 0x37ea45ec2bf17a9 0x98c077491584f6 0x13262648cda84c7) (w 0x26121f1c4c507c5 0x3245f649238bd6 0xdf61be8bae92fb 0x112a4cec1c518bd)) (q (w 0x14b417e444b8c36 0x186e25d89fe85fb 0x2cc24d8cded1bbd 0x100469f49b58bda) (w 0x23c62f188f093bf 0x14824ffc4a3143d 0x179c49c44f589ea 0x24e61518c6a8a43))) (q (q (w 0x332a502c1771679 0x17ac4f84a1f82ee 0x288e6e38c4c93e3 0x11d227bc4f70aa1) (w 0x130c6674475833a 0x6be0d7828e8987 0x2d3a147c4bb1329 0x237c5ca44cd899a)) (q (w 0x185646f86148aa3 0x48a4cac5dd1411 0xe1c1be41238976 0x12ee2628b0486fb) (w 0x1482262c5c313fd 0x189c4ee45218bae 0xa3e0b7828e8b87 0x48a4eec16f160d)))) (q (q (q (w 0x8a44a541238c42 0x254c6fc49ff94aa 0x2896273865a9413 0xcf452ecdad06c1) (w 0x1de403f899694d3 0x14f433749978cfe 0x29de114821e94df 0x132a540c54b1015)) (q (w 0x131c3ff4a89969a 0x2c1e6f486ba960b 0x2cc640688390481 0x304259ecc5d0df5) (w 0x132c3574b4f84ba 0x1fc2644b958fca 0x2eb61bb85b09743 0x2ebe37885cf0e01))) (q (q (w 0x82c6d4825d0d21 0x2abc2ba83be977b 0x2f660b8867497ab 0x1b724c6c98d0d35) (w 0x1b625f3c70302d2 0x28725f6c6ff02d2 0xd7a5f7c32b0652 0x5a45ec4c2d8676)) (q (w 0x11cc5494bd9931a 0xca47008d0088e7 0x258a628c22f11be 0x176a62cc1c50402) (w 0xbf615a82bb05fa 0x25cc62ec3910ff5 0xfdc2644c5f88a6 0x1e3447e878698cb)))))) (q (q (q (q (q (w 0x7648c801c98d7 0x13b248cca49060d 0x25ec36c4a498aee 0x132a665c6b70dfe) (w 0x1aec3f08ccf80fa 0x336e3f987030d2e 0x2c3c3458dc30de9 0x1adc58286fe961f)) (q (w 0x15dc4ec4b058fde 0x1b544bd86fa99bb 0x25ee3f587850d66 0x332e3f78ccb0f11) (w 0x359a66fc57d0ef1 0xd8c13582670676 0x2fb435b4cf386ce 0x20cc2ee883497db))) (q (q (w 0x34860b486d08bbb 0x2e22691c08b0499 0x3412692cba903f2 0x133437a4d2b8676) (w 0xbe451f8a509a7f 0x59c0d18dbe947f 0x19a60e286689a8b 0x353e19f826706c1)) (q (w 0x1b6a6aac25d107d 0x20426b1c6b902d2 0x13323a9c753008e 0x2f0c4174d7581c2) (w 0x4ba5e1c6db0f16 0x223c3064d858336 0x292e52589c29b0f 0x362e3c285ef0ff5)))) (q (q (q (w 0x263435e817d0ced 0x36f4373417d97b2 0x1dfc2f4880e931b 0x26f64de86f48bd3) (w 0x2f663bf85ed1015 0x366e64f8c7b0de5 0x35126d0c11d0975 0x32a43734d458336)) (q (w 0x1bec4c586d49953 0xa1e143868a9b6b 0x3362698cd310de9 0x166c3064cd98682) (w 0x12ac1a184e306ca 0x313e14e8c4e9b7b 0x2ed26dfc27b06bd 0x370e0808013018e))) (q (q (w 0x371e6ef8de10dd1 0x374e0598143015d 0x343e11e8d0f0485 0x1bfa6eac7270ef9) (w 0xcdc6334dd782f6 0x78454a4ddf8616 0xc3c199833719d2 0x37a614f8217186e)) (q (w 0x319a6b7cd6f0f41 0xc3a633cddf0426 0xa740da4ddf95aa 0x1f426f5c30b0612) (w 0x224a6f6c7df0bce 0x15d4464489381f2 0x37d62ba8e569bdf 0x37e638685ef0e3d))))) (q (q (q (q (w 0x37ee06b81910229 0x1ba2700c5ef0f2d 0x15dc69e4d779aee 0x38660958de91c0b) (w 0x1fe42bb899119d9 0x264670c84f909fe 0x1dca676c1910295 0x5ec35e4e019c02)) (q (w 0x193a6bbcd77030e 0x5ec3774e1982f6 0x5ec37d4e258f26 0xce46f54e2b8f3e) (w 0x386670c87109c6b 0x19ba722c5050481 0xe443ef4e478aee 0x392e4b984531052))) (q (q (w 0x1e32726cac70741 0x15ac69e4e4f8e4e 0x395e2b588c89ca7 0x2bba569cad31bd5) (w 0x6343394aef8572 0x12ec377418f831e 0x2da43c94deb8dfa 0x2da63d287970f42)) (q (w 0x36f2520ca4105f1 0x10cc1cd4dbd8336 0x281a219c005164a 0x16e2503c3830aae) (w 0x2cca592c2a1085e 0x31844304e5d80f6 0x106645e841890c3 0xe3245ec27718e5)))) (q (q (q (w 0x2c6a630c81b0f8a 0x2c6e1bc83770026 0x1b0a72fc8610c39 0x238e3b8876b11c6) (w 0x20c43f084bb1005 0x121406987fc9cc3 0x299a069c8611cc2 0x134c4014a6790c2)) (q (w 0x398638188310fc2 0x34363798d0d0ddd 0x1a5a4f0c86113c1 0x17543cf4e6380fa) (w 0x17545c64e658eae 0x1b8637086f49ccf 0x1bd2734c80b190e 0x329e70386af194e))) (q (q (w 0x39ae3e984c10fa1 0x1e82712ce250fa5 0x1e5a736c80b02f6 0x134c37f4e6f82f6) (w 0x39be73786f29ce3 0x1d8a739ce6d0df9 0x96c4314a7d94fa 0x1a940b486e89ceb)) (q (w 0x5cc34c4e778d8e 0x39ee43089c09cf3 0x39925a3c861168d 0x1352732cde3031a) (w 0x39c43ff4e7d90c2 0x39fe0bd8a709ce3 0x2712740c1730f21 0x39c43749c590c2)))))))) (q (q (q (q (q (q (q (w 0x2dae4308b6a9d07 0x63c35781890d15 0x1b942ea8d0c831f 0x39bc3fa4e858df6) (w 0x2bec53f867c9d0f 0x21840238a0c94ff 0x175454d868e9d13 0x29fe43d8e8914fe)) (q (w 0x37f2485c20b1215 0x17543b04dfd8502 0x25ba745c61d1d13 0x39824b7c5d510c2) (w 0x15cc3cf4e618916 0x3a3e2b987fa9d1b 0x3a464168da10db1 0x3a4e3ec85d50eb9))) (q (q (w 0x3a5641285d50ed5 0x3a5e30f86230f45 0x29c2119c0e70465 0x2e3c37f4e9982ea) (w 0x3a6e0cd82c4971f 0x1f4c3ee861b0d09 0x3a7e53886f49d3b 0x17543b64ea18dfe)) (q (w 0x175433e4ea3904e 0x39e60b68e789d4b 0x2032753c25b1491 0x371c26a4a819502) (w 0x21842458e691d53 0x1e5c55c87f49cd3 0x220c2458e690d5a 0x39a6430846f08ce)))) (q (q (q (w 0x24942b58ea71019 0x1e6437a86af02e6 0x39a4754886108de 0x119c245888308de) (w 0x122c3704e6990c2 0x1fd43e9880b0772 0x1aa44fd86ee8dc3 0x2184310848b1d4f)) (q (w 0x37f465384d49d57 0x3a8a756c8610916 0x3abe430862113a6 0x1adc37f82330ed9) (w 0x8ce430862113a6 0x33cc6b381450c99 0x19c44f589d31a9e 0x13b443086210916))) (q (q (w 0x3aac7568233008e 0x1b8431084b50916 0x1bca119c86108de 0x11bc11986ad13f6) (w 0x119c24586e10c42 0x1ffa119c8611cd2 0x2022370c7d107e6 0x1a2a4fdc86114fa)) (q (w 0x59c53ec19718de 0x1a2c6538c6e99e7 0x2bcc4a68c9b1bfe 0x1fd43e986f519e6) (w 0x39a423384b508de 0x1876749861c99e7 0x397a755c8610c42 0x18840238eab1d5e))))) (q (q (q (q (w 0x175472f4eab90c2 0x15ac75584ec9d5b 0x2922755c8610aee 0x3ac64308eaf808e) (w 0x1bfa753c8611d4d 0x135425f86b702ea 0x21fc7554eb390c2 0x8cc245857319e6)) (q (w 0x20b2119c2ed1cd2 0x49c3744cf39ce2 0x39c674487fa9cd3 0x220c23789d10d75) (w 0x8cc408848b0f4e 0x1dc24e8c86108ce 0x397c3a98e898baa 0x369a3a9c8610aee))) (q (q (w 0x20ac40887530ad6 0x119c4e88e610ae6 0x8ce176887f0466 0x12123a9c8610909) (w 0x5dc3424485993e 0x13b24e8c7930dde 0x15c464fc86102b2 0x1b4464389c09cc3)) (q (w 0x1bd24e0c8611016 0x35dc3cc86d102da 0x1ffc7378a709aef 0x3ad6430815e9d57) (w 0x3ad2425c8611095 0xe0c5604eb781c2 0x27862f789e09583 0x344e3cc8d131019)))) (q (q (q (w 0x3ae631286290f45 0x121275dc5d50ec5 0x121643082ed1192 0x3ad275ec2770b39) (w 0x65c6694ebf81ce 0x1196232888e9d83 0x1aa26b4cd690f25 0x1b625d5c7931756)) (q (w 0x35a425f87a3030e 0x2702761c86109aa 0x108c2424ec588ce 0x122c2b6866f0b62) (w 0x376a242c2330b7a 0x13542688d6907e6 0x16c26b4c8611d72 0x19bc74a8e93133e))) (q (q (w 0x12146b44ddb90c2 0x12162458ec508de 0x38364308e0d09a9 0x383a763c11d147d) (w 0x383426a84d107e6 0x3a443ee44d190c2 0x19ba268c4d10c4a 0x10042684e0d9592)) (q (w 0x11bc2458ec5090a 0x221426a44858466 0x1fd424586cf0302 0x218423786ad08ce) (w 0x122c507879689a3 0x11bc35686cf0302 0x218423384850fea 0x392416d87609c1f)))))) (q (q (q (q (q (w 0x7f43fd866f0baa 0x2d7425f8c830a52 0x10046ce83410ffe 0x12143e887f51c1e) (w 0x16f4233843d03b6 0x121617688c90466 0x1f5c46b899f102d 0x23242428a7b0ff2)) (q (w 0x11ac11982ed0916 0x3b1c368448590c2 0x17bc18885bd08ce 0x28fc365499f90c2) (w 0x151643085ef0a8a 0x28fe43085ef1d8d 0x11bc4cf856b1ad1 0x16f451f86d0933f))) (q (q (w 0x3a462ea86c29c1f 0x1b6431284bf008e 0x17bc2a28a3f0daa 0x10047078a4910c2) (w 0xc442de8467133e 0x76c268854590c2 0x12142b985bd087a 0x1346233848b0466)) (q (w 0x60426884011c05 0x1f443fa86ad0d9e 0x122c2b981db0a8a 0x8cc2de8467087a) (w 0x1e72242c48508de 0x1ac445183431572 0x11ac2428a7b100e 0x122c119846708de)))) (q (q (q (w 0x119c258423390c2 0x16c42de837f0702 0x8cc1c0c37906ee 0x20ec60886808467) (w 0x134668c8702890b 0x39e434d817f0d79 0x18f43f045459cee 0x1e344ae87888c7b)) (q (w 0x3afa403c7790f0e 0x1fc1f4499f82d2 0x1e4c3d086810772 0x188c3cb4a3f90c2) (w 0x76433e4a499006 0x119c25a4ab98d1e 0xa6c10789529a33 0x27de2c689f69c07))) (q (q (w 0x19da4ccc8611331 0x380c1844b6b96d6 0x21840b04e038616 0x383e4348a2682c3) (w 0x39de0f680fd1285 0x280c02c81290369 0x5ec3734e79986e 0x1352762c7730efe)) (q (w 0x119c3bf86e702f6 0x122c3c687730c46 0x1d8a763c8610466 0x3b2640588091cce) (w 0x3b2e43088830c39 0x3b22241c8610905 0x220c1c28ecb1cfa 0x1d8c6a586f49d97))))) (q (q (q (q (w 0x122c7654d4b9012 0x1d5a765c56d08ce 0x3a140bd8e6d1cce 0x3b2c7128ec91c56) (w 0x39b62b684671106 0x3a1614f83c312d1 0x15b43378ec71cda 0x3ab474287609cdb)) (q (w 0x39b43be87fb1492 0xe14119856d0cde 0x1dfc6fe89969cdb 0x1e1c27683b908ce) (w 0x20224cbc8610ef2 0x397c73e8ebb9d76 0x18843f04ec7994e 0x26dc5ab4ec98fa6))) (q (q (w 0x2f7c54b4b5790c2 0x3b245ab86211062 0x13b45a68ca71d8e 0x37f44db83850916) (w 0x15c42b6899708ce 0x21847368d190466 0x2a5c4eb8b28952f 0x15c42b68997065a)) (q (w 0x265e7368d190466 0x1d1431080471d15 0x1fec23385710fea 0x39b44cb88030ada) (w 0x6e24cbc861070a 0xfcc41649d78252 0x202c4ae880c952f 0x2c34689495d9022)))) (q (q (q (w 0x5845b54b0d8f32 0x4a40da830696af 0x16344fb8b6b90d2 0x1aa40c68b2a93ef) (w 0x1f4c3c987dd0eba 0x59c26a895c97bf 0x6e40958d13888a 0x39b643084e51106)) (q (w 0x39b6736812915e9 0x2a5a4ebc12b13ad 0x21841f483e70772 0x13b47368bde952f) (w 0x28e4233848b1cf2 0x13e455083d908de 0x2d5c4ae4e6d90c2 0x4f405681bd169a))) (q (q (w 0x344c441848b022e 0x117400f84ed17be 0x141ce8e770052 0x2a8441e83d91cda) (w 0x13e44418a3908de 0x119c2bd84e5100e 0x122c11989971a32 0x3a6435a402990c2)) (q (w 0x122c4f3439d905a 0x20424f3c30910c2 0x16bc4f34a399502 0x201c1c280290846) (w 0xa6119899709ca 0xe7625d839d1bd5 0x3aa225dc8831c25 0x11bc5ef895d10c2))))))) (q (q (q (q (q (q (w 0x306469c84ed1106 0x201c01483350662 0x265c68c846709ca 0x21842bd848b0466) (w 0x13b412d8dae8053 0x1e343b987890efe 0x16be43087790f0e 0x135a403c12b16d5)) (q (w 0x201c70744d790c2 0x279e4308b5492bb 0x2c222816709aa 0x2f7c57e895d100e) (w 0x21842378e7909da 0x5cc4f344d59106 0x3aa43cc86f50d5e 0x2184540cbdf13cf))) (q (q (w 0x122c26a8e7709da 0x11bc1ec84671106 0x279c27644d590c2 0xe1425d846f1106) (w 0x13541888e8510c2 0xa446284b10b5e 0x8cc24584670af6 0x1d12014c9971a32)) (q (w 0x119c3fa857b0b86 0x1e5c3fe87ff0a96 0x265c01487d11006 0x3b044cc867e8053) (w 0xee447e83110dce 0x1de46d886be8977 0x1dfc1dc84bb179a 0x1de43c3878d0f12)))) (q (q (q (w 0x135674e87e08977 0xa1e4068839050d 0xa1c5168da709ad 0x11140b3819709aa) (w 0xc24103804f0536 0x201c4ae830b15ea 0x11165e689b7065a 0x1aa40ba8ac309a9)) (q (w 0x26dc19687d30dde 0xc2c103828689ab 0xa1e196813d032e 0xd8a2d7c11702c1) (w 0x135a143c32d050e 0x122c0b38197145a 0x45c53b830a8d7f 0x369c35f8365073a))) (q (q (w 0x111400184d5050e 0x2f344db832d0916 0x122c25d857b050f 0x3a64379439d88ce) (w 0x1ffc3fa89b70d5a 0x119c1ce87d10efa 0x3464119848b0052 0x39fc3734029932e)) (q (w 0x1de42458773073b 0x1d52222c77f0f12 0x2b8a25dc61f1cce 0x353c5ac864d028a) (w 0x12ec4f5804709da 0x187c606877f088a 0x1e1c3c687890f0a 0x218433787830ef2))))) (q (q (q (q (w 0x3a5c47a87a6888b 0x135610b81b48977 0x187643084bb0c39 0x152c2fb83851bb5) (w 0x12ec1c28e5f1d46 0x202c74a8eb28bef 0x201e2ea84be8d7f 0x20ac41a88110ee2)) (q (w 0xe1423786bf0bee 0xa4233861d0976 0x17de2458385132e 0x39e40a084d5061d) (w 0x15fc30ec29f16ee 0x11142fb866f164a 0xa41198d19132e 0x380c09e83648bef))) (q (q (w 0xcb44fb864d1562 0x12c41c585f7050e 0x8cc2228afd08ce 0x19bc46289971a32) (w 0x201c3b042878052 0x1114592861c888b 0xe1468c84670fea 0x1fec4cb87ff0fa2)) (q (w 0x19bc11982870efa 0x265c014857f0052 0x1bea143c56b0053 0x3a6435d444582ee) (w 0x2622258c8110e06 0x7643b645f782ee 0x11bc540461d904e 0x218427688830916)))) (q (q (q (w 0x151e66085468d7f 0x1aea403c18d14e1 0x15ac35f48c588de 0x1afe01484670aee) (w 0x1e143aa896f0efd 0x15cc119878d10fe 0x1f4a47ac02908ce 0x3acc406495d9d4e)) (q (w 0x30e441c496f9d46 0x25bc4e98d4b049e 0x2576430832d12ba 0x25be6d38af91021) (w 0x17846ac84b10fc1 0x15ac276896f12ba 0x1afc2bb88f5136e 0xa42b98d190916))) (q (q (w 0x1e22258c86108ce 0x1dcc3bf8287073a 0x119c119848b0ef2 0x30dc0a08948850f) (w 0x12c468c8e850a86 0xa1e14381418052 0x1e343bf86211d5d 0x12c4143814110c2)) (q (w 0x506014823308ce 0x5043fc8c0d1a31 0x122c2b58eaa850f 0x5043fa80290fa2) (w 0x15ac3ff4287850e 0x119c3fa8e99073b 0xa1c4db86f30d5a 0x1f440148d190916)))))) (q (q (q (q (q (w 0xa611981410efa 0x8cc014878308c9 0x1de46bd86e6850f 0x1b140c389aa8963) (w 0x22043b988610efe 0x1afe2578aa08a87 0xa1c3c180290a86 0x12c43c345438466)) (q (w 0x1afc11986c50efa 0xa1c3bf87830052 0x36c44ee44b18466 0x1df42bb84ed0dce) (w 0x218411986c50efe 0x90235fc2870962 0x3a6435181930a12 0x1e140ec86e71b62))) (q (q (w 0x15ac27687890ae6 0x1d543bc848b0aee 0x8cc143877f0962 0xa42a186bf0686) (w 0x2240b0428790c2 0x1426430899a8963 0x1cc235fc86110d9 0x39c266473190c2)) (q (w 0x1b640c3880c90db 0x1d8c0bd86e4830f 0x1ad42f586ac91eb 0x262660b830892bb) (w 0x22f24cbc6010df9 0x9ac4a948bd84fa 0x26661dc89989337 0x1bd24d5cbab0fa5)))) (q (q (q (w 0x202c406868b13fa 0x26ac6b489d38fea 0x26ac1da8c829357 0xf6423781a911ce) (w 0x19bc21584b307a2 0x119c24585710af6 0x35b44a949ab8052 0x279e2b6866f116a)) (q (w 0x31a2540c5291905 0x33bc6b38c75100e 0x201e19b833316c2 0x279c4038a810afd) (w 0x10f40ed8333066e 0x16f4143848b11be 0x201e4d5802908ce 0x201a4d5cc191c61))) (q (q (w 0x63c586480788de 0x283c70a418f8f32 0x2f7c41d818f193a 0x239c64183b510c2) (w 0xf6423781a90ad6 0x119c21e84b307a2 0x15cc245857709da 0x63e4308029100e)) (q (w 0x228c1dac3d71541 0xa1c0c7832f138e 0x26ba0c7c0290b7a 0xa1c0c783391146) (w 0x16461b418f8052 0x57c37742879406 0xf0c66a415f90c2 0x39221e8c5bd053e))))) (q (q (q (q (w 0x13b45f8857b1c8e 0x11943bf8625008e 0x1e0c2a184010f12 0xa40c785bd07a2) (w 0x16c2014c8610466 0xe04014418f8b7a 0x58e43081628053 0x13621c0c8610899)) (q (w 0x21840b243d190c2 0x1136430885882cb 0x1142229c86108a5 0x2184244445190c2) (w 0x113e430844e88cb 0xf9a1f2c86107c9 0x21841f443e790c2 0x12264308a0e87d3))) (q (q (w 0x262a259c861096d 0x218450c44b790c2 0x13b64308a9889b3 0x29422a1c86115c9) (w 0x218452d480790c2 0x262e4308a4690b3 0x31f24f3c86114e9 0x21841564a0f90c2)) (q (w 0x26564308994855b 0x287a4dcc8611371 0x21842404a1990c2 0x25de43089768903) (w 0x572023c861008d 0x2184562415d90c2 0x291e4308c5e943f 0x25ea528c8611995)))) (q (q (q (w 0x2184506497b90c2 0x26f643089bc941b 0x32a252dc8611c95 0x21846da4a7590c2) (w 0x20cc200883690c3 0x1c02540c6250c42 0x2bcc50e4a999ac6 0x5822b1c87b0ac6)) (q (w 0x21b43b74ac58232 0x2b964ef87511652 0x2b940b385631ac5 0x1f7c5f789d50d72) (w 0x277c2b8856d0ade 0x15ac2b18bc295cb 0x100441b85710ea2 0x66c5e1456395ca))) (q (q (w 0x1d442b58ae50ac6 0x1c0420088370ae2 0x1374389874a8ac7 0x158c3d28623106e) (w 0xfa2572c81f0f92 0x17cc40083910772 0x1fc41178a1d04fe 0x16442338aa70c1a)) (q (w 0x20bc2b787df0b2a 0x1d442b688290ad6 0x1e9431188370ae2 0x16721f4cae50ac6) (w 0x24b22f9c93f1a2a 0xfa423885f3166a 0x1e94311883715ca 0xfa640f87c90ac6))))))))) (q (q (q (q (q (q (q (q (w 0xe342b1c3791759 0x22544f785bd0ab6 0x2be6309845095cb 0x106665284190dc9) (w 0x2c363f986230f29 0x2c9635286230d75 0x2cd641586230f3d 0x286a1c0c6130701)) (q (w 0x2d5e2338b5596f6 0x1d521e1c3c30b6d 0x188c3ce45b7995e 0x188c3c848239046) (w 0x3ac2294b6b8f9a 0x7641674bab8c26 0x2f0e2658702975b 0x165e2cb84e106cd))) (q (q (w 0x59c0d18a890dd9 0x1a9c5b5859709c6 0x4022cbc56f0f5e 0x8140f88e4119ce) (w 0x106422941f1807a 0xd3459981f11876 0x2ec42ce83610abe 0x2d3433786130996)) (q (w 0x2ec62af8ebc9513 0x1ad25efc1631679 0x1ab434d86a91466 0x10645ef8a890d32) (w 0x9f448381f11876 0x2d3433784ff12a6 0x33ea5efcbb119b6 0x15c41b0834d1452)))) (q (q (q (w 0xe445444a299762 0x9f46348c751956 0x17045ef85b91452 0x2ec42b785710cde) (w 0x2a2620c81629453 0x9f448381f11876 0x2ec4514871b0de2 0x17044b6819b169a)) (q (w 0x15c4299856f0cde 0x37cc38141f182ce 0x256c2654a298fc2 0x2c9451486230dd2) (w 0x2a4c0b381f1161a 0x14cc2cb893f125a 0x119c2b6856f0ae2 0x13fc23b8ae508f6))) (q (q (w 0x7c62b58b570bb2 0x14ce3f086230f25 0x28a638186230dd1 0x7c61f4847103e1) (w 0x188c36e817f09a1 0x3642268c9791492 0x134451f8a2b04fe 0xe442e085d90b3a)) (q (w 0x15c42998a1b12f2 0x208c2b7856b16f6 0x15b459a8b0d1492 0x24b45708b2507ae) (w 0xfa4238847708f6 0x13464118b6b03e2 0x502299c11d05f5 0x7c41f484d10ade))))) (q (q (q (q (w 0x7c426d8a4916d6 0x134607081628283 0x119c2de84a316a9 0x208e5078d268c47) (w 0x13fc2e0894d1b21 0x5045bd887b1436 0x119c23883e90c46 0x1e120f8c1f109ba)) (q (w 0x1acc36a86fb0e46 0x28ae1c88baa941f 0x114e309839108a5 0x130e1dc84c30fd9) (w 0x1f8c36689cf0ef5 0x125c40349cf8fe6 0x1af438186e7084e 0x1ab2403c4010de6))) (q (q (w 0x7c440386cf12ea 0x25d60b3819b0342 0x28fe75a886f1941 0x59c0cd81f1100e) (w 0x25d64ba877c9527 0x3a434c8a630d75 0x201c4ba84271526 0x10040f881a10336)) (q (w 0x241c2b68cb2900f 0x8ec233803b139e 0x283440384010336 0x241e03d8162900f) (w 0x404008832912f9 0x306c16b82d5187e 0x25d659689df11be 0x176c2b5821f130d)))) (q (q (q (w 0x277c00883610b2a 0x2cb446f81f10b3e 0x702549c00b100e 0x167c2ed892f1156) (w 0x13742cb859503e2 0x2a4c1b089790802 0x26240d0880708ce 0x1faa0e0c8070336)) (q (w 0x2ff22cbc75f1222 0x1a222cbc59702c6 0x2ff403d8eb51402 0x262667086869157) (w 0xae45fc85971156 0xd8412781c11c3a 0x10640d1819b02ce 0x25e423381a112ea))) (q (q (w 0x167c4ef8807165a 0x17fc15541c183e2 0x2bfc38d8b5d1666 0x59c4ef81c10652) (w 0x167c23389750336 0x201c59681a103e2 0x165e6748d1e8383 0x201e21383b917a1)) (q (w 0x1cd20e0c5710381 0x1fba455cd670c3e 0x1ffc36c86ff12e2 0x17fc3f749718c3e) (w 0x1ffc36c86ff0eda 0x2e6c3f045ff8c3e 0x1a5c28487029403 0x10642be861f1402)))))) (q (q (q (q (q (w 0x2e6c0b381a30342 0x1a4c28487dc9403 0x59c2be8a010dfe 0x68420c81c10346) (w 0x16c454e8aec9403 0x2a4e33885bd065e 0x443a0861f1111 0x38746398d67001a)) (q (w 0x2a7613582671562 0x46c0d081670591 0x17fc36e87031006 0x66c0b384dd1556) (w 0x70450088df153a 0x17fe08d88008593 0x280615f85791921 0x215254eccf50db5))) (q (q (w 0x333257fc25b0582 0x123c4004b3588de 0x2d5e2bd897896ab 0x58a5b5c61307a1) (w 0x32425d8c07d02e2 0x267a5e8c2bf0ada 0x2245ab4bdf8236 0x203c0ba8bf29873)) (q (w 0x1f7c666861308ce 0x20cc59a86b91402 0x280615f8d7f17a2 0x359259ac3b907c9) (w 0x317e2b68bd188ce 0x25e263ec1171d69 0x9745ab4c918afa 0x38445898750993b)))) (q (q (q (w 0x1dbc1b0857b17de 0x1e40b14ca19402 0x32be56e8b569953 0x119c659c5791ac9) (w 0x332e23d86b89983 0x1c0466087df1be6 0x1ae266dc7f1199b 0x336c0b9816d153a)) (q (w 0x2a7638087c9103e 0x2a7434a81771999 0x2d5c23387010fe2 0x32746d68ca0953b) (w 0x32860e28833013e 0x231c12781d1198d 0x1a540d1836306ce 0x15ec3a880891942))) (q (q (w 0x2a74500876f0f4a 0x1c0466087df18be 0xd9c1178a1c9943 0x33360d189a706c6) (w 0x200266dc32f18a1 0xd8c0cd86db02ba 0x119c3f880e90112 0x3284666869502e2)) (q (w 0x33043ef857b0ea2 0x2a743d2847b0d72 0xcbc7084ce18e02 0x258c66381d119c2) (w 0x1a5464e8b5b0a36 0x15ec3a88ca1199a 0x1dbc3098a9d0f4a 0x1c0462f88331402))))) (q (q (q (q (w 0x2a765e88cc10fbe 0x1f7a5adc3d30885 0x96c3d24bd18af2 0x28043b78613008e) (w 0x2aa62fca9d101e 0x4844004ca18352 0x33065d28a1c8243 0x203c309804716ad)) (q (w 0x28043b787a5153a 0xd8422689c8999b 0x1e9402389790576 0x203c500876f0c26) (w 0x359423786b9153a 0x330449749c9999a 0x11ac29885db1392 0x11c4bc8ccd1aca))) (q (q (w 0x160454e880f0c26 0x2726500876f0f4a 0x330615d824906c1 0x2c6417f8d23034d) (w 0xb54086832d01fa 0x19a43268d6505b6 0x33340f0826b06ce 0x11c4bc87c91392)) (q (w 0x28043b786130f4a 0x20ca4e4ca9d101e 0x11c4bc89c90ae2 0x28043b786130f4a) (w 0x21224e4ca9d101e 0x1f7c2b8883307e6 0x203c4e487010afa 0x5ec3804ccd953a)))) (q (q (q (w 0x2e665cc8bf899c3 0x33a6001800b0201 0x272454e8ce1101d 0x345630b85369a27) (w 0x194268cc56d1ac9 0x205fc435017e 0x1f1c1cb86570242 0x7d411e40018e5e)) (q (w 0x2fc000844e8243 0x3ad40b180830102 0x133439787c7103a 0x39f4666875101c2) (w 0x184c1e883f907f6 0x2a744078d130e02 0x1fc446d8d191066 0x153428185368003))) (q (q (w 0x2fe30b86130412 0x1cbc3e381251001 0x21541738be083eb 0x2724397881d03ea) (w 0x1ae466687510106 0x28043b7800101f2 0x2fc75a8d130e02 0x20bc68980e118be)) (q (w 0x1d4404487df0aea 0x20ca000c701199a 0x1f7c41480010ade 0x1c0466687510112) (w 0x1d4404487df0af2 0x3840b18701199a 0xbaa000c7011a26 0x18e4315864b01c6))))))) (q (q (q (q (q (q (w 0x1cbc3e3881d0c5e 0x89459b40bf9402 0x33343a88a010ede 0x2dac40741f58002) (w 0x1c423142eb953a 0xabc1738a1d0d72 0x1dba038c9c9103e 0xabe0008a0105b6)) (q (w 0x1e2c36d806d187d 0x2b7c31a811f0936 0x5c01380af00e2 0x207c15788d90042) (w 0x1dbc39787c7103a 0x95454e880f1402 0x2724666875104a2 0x14b4127856d1aca))) (q (q (w 0x2bc0378aa0802f 0x207c46c8021004e 0xabc6b28ccd0f92 0x5c1ab81390db6) (w 0x15b44e486130a5a 0x156c4974017849e 0x167460085db1542 0x207c2b68d65002e)) (q (w 0x4500876f0f92 0xfb43098e7d049e 0xbac3ef83f107ea 0x2240b08a9d101e) (w 0x5e3ef8ccd0ea2 0x18d424d88630529 0xacc2f88a9d101e 0x2724309835b06b2)))) (q (q (q (w 0x1f1c3978ccd0ea2 0x2a8c35c4071903a 0x27243e4881f05d2 0x1c4112823e8273) (w 0x184c1ad83590272 0x33343a880891392 0x1c62a9855b105e 0x2e400d80490c65)) (q (w 0x13340b08241047e 0x20dc671801b8112 0x1cbc3e3881d00e2 0x1f7c1f88ccd0ea2) (w 0x5c54e880f05d6 0x2a745aa880e8093 0xd64188860d106e 0x12424589c90c26))) (q (q (w 0x203c3098e7d002e 0x184c73e4017953a 0x1c042b780168093 0x1c60fb84f4802f) (w 0x203c17583f317a1 0x2e600b8833153a 0x41a00cc1210031 0xfec32a803301aa)) (q (w 0x6ec05f863716d6 0x7440fa8b1d0c6a 0xd6417382e905b6 0x1cbc3e3881d06b6) (w 0x2724500876f0c26 0x20404183c50002 0x20cc62f86b9089a 0x203c6668751002e))))) (q (q (q (q (w 0x1f2440f8aa1153a 0xce38080b91aca 0x5c4198c5f1a5d 0x1dbc66687510002) (w 0x359423780331402 0x203c4e48ce10172 0x5e72f8001953a 0xce00086251cbd)) (q (w 0x2ac2c9827b1439 0x20ca040c10901b2 0xce3d282810066 0xcc05580391509) (w 0x184029812b1bba 0x1a5435c87a5103e 0x2e625f87de8067 0x31c01984750269))) (q (q (w 0x1b6c34a86b90f4a 0x133c59d8cc88067 0xcec0a7843d0db6 0xd9c13d8a1d01b2) (w 0x350205fc6db00da 0xcfc19d8a1d04f6 0x1b6c05f80810296 0x287406c8ace8103)) (q (w 0x164c1b380a104f6 0x1a5436d80330102 0x5d40bc816f0d72 0x33843d281670e02) (w 0x20cc20180b88067 0xeb46468dc1071a 0xe41af80b50686 0x36450e827b05c2)))) (q (q (q (w 0x43e4881f01b6 0xe471040819462 0x28c404081150296 0x2e66df8a1c8103) (w 0x287205fc0d9028e 0x45401c80a5185a 0x1b6c5188081017e 0x1c040bc816f0d2a)) (q (w 0xcc67087a502ce 0xe44ed8a1c8103 0x36405c40a5822a 0x1b6c2c980a5027e) (w 0x59c0bc816f0d2a 0x2040198ce10f4a 0x5d438040338e02 0x552019c0330d72))) (q (q (w 0x207c4614081814e 0x296019880f0f92 0x29434a81710e01 0x203a052ca990d72) (w 0x296052803308f6 0x2aba05cc61f1cbd 0x44c05a40bf87a6 0x183206ac06f029a)) (q (w 0x14fc30640db8aae 0x15dc4bc41078616 0x1f7c25887508213 0x45c05285750aee) (w 0xc9c19c8d3d020e 0x37a083cddd0e02 0x54422082b70222 0xc2c184804f02a6)))))) (q (q (q (q (q (w 0x102027c12b0016 0x22465d41138766 0xfcc31383d08243 0x12240838d3a826b) (w 0x10f431380011cbe 0x203a019c0331002 0x397a019c03308e2 0x34f2083c0011a7a)) (q (w 0x10f40198833121a 0x18a40008e5f087e 0x20ca019c471101e 0x4e669e825b0ad6) (w 0x122209fc3390db5 0x309c557414f8922 0x7d614e8c4a82ab 0xf92112c3f707cd))) (q (q (w 0xa740d9429596ca 0x6ce16d82d703d2 0x2242157ca330f2d 0x137c15bc3eb0aea) (w 0xbae2f38e5e85c3 0x25e21cbc48b0905 0xee423243f58962 0xe062138380886b)) (q (w 0x2c340a084c71451 0x12ec23d8b2508ce 0xefa0a0ca491106 0x9044bc43bf8796) (w 0x2d843148c9a889b 0x202c65a86f4889f 0x189c3cc44638d16 0x113a23aceb9101a)))) (q (q (q (w 0x126e0e681c70396 0x12ee3db86290f21 0x2e8c3048337089d 0x15bc23a44bf8282) (w 0x1ca436844df88ce 0x12fa27ac629101e 0x18a43cf44bf8a5a 0x189c3d245039012)) (q (w 0x39ec36345379066 0x18a43d044f589ea 0x18a43ab454d9016 0x18a43d2462b8ec6) (w 0x11dc23a4633901e 0x1e743c8838c8c6f 0x24d2325cc610c4e 0x190416d46518c26))) (q (q (w 0x176c28d86510eae 0x139c52c879f0b32 0x19bc5468537084e 0x15d43cf81330f42) (w 0x5041ef86130c22 0x1e5c26f879508e2 0x15e42b784750c4e 0x14dc26386fe8267)) (q (w 0x15e42ba866f151a 0x4cc3f787ff0d6e 0x15bc23a847108f6 0x1ffa099c4df0282) (w 0x1ba226fc7970c4e 0x1a92320c6ff0c4e 0x1fba328c6b70c4e 0x2da232bc7950c4e))))) (q (q (q (q (w 0x8cc25789c10c52 0x4cc0a086111542 0x122c44284bb0936 0x1f4a119c54d0416) (w 0x1ca609987930c52 0x1cbe40286290f35 0x28d431985bd16a5 0x127c3948141110a)) (q (w 0x20762ad8aa10f8f 0x1f1c5508233153d 0x2dec25d849b0282 0x25e42b5856d0a06) (w 0x1f1e44084750ae2 0x1f1c2de8c7f0c65 0x15b428181411102 0x15c44bc856b0a9a))) (q (q (w 0x184429a47c788ea 0x1534394888509ce 0x11d42b685030ad6 0x14d60a085bd0c66) (w 0x220e23a85950bb5 0x12fe23a84bf0b39 0x1f1c29a8883103a 0x2dec25d849b0282)) (q (w 0x14d623a856d0a06 0xee424f8a8d09e9 0x12bc44088850466 0x181c25f838d0916) (w 0x126c2ce85d90762 0x140c5bd87290976 0x25e42b5854d0ada 0x15244a884750ae2)))) (q (q (q (w 0x23aa119c1410a6a 0x18aa25fc6130c22 0x139c44084bf1a4a 0x1a2a25fc5030c66) (w 0x13d603f8d030c52 0x18a6309861111d9 0x18a452588510c55 0x16ec127857112f2)) (q (w 0x220c2de863309ce 0x15b428181410466 0x18a623a856b0a9a 0x21c55084c9093d) (w 0x13dc10683c5078e 0x169c1b780c1051a 0x17c430986110b4a 0x1ca42c084bb0936))) (q (q (w 0x140c31984e70e5e 0x18ac4bc8209035a 0x81c5b6844f03e6 0x16ec2de84bf0c52) (w 0x15b42b8856b0a9a 0x8cc44185c908ea 0x13d2043c1410a6a 0x292a060c7290266)) (q (w 0x139c04383c591da 0x220c2dd85bd0c66 0x15c4281854d0466 0x184c308856d0ad6) (w 0x2212043c4750282 0x15341f68729166a 0x8ce04384750ad6 0x254423a858f010d)))))))) (q (q (q (q (q (q (q (w 0x12ec24d8087191a 0x8cc06084750282 0x24b2043c475141a 0x30604381330f56) (w 0x8ce04387bd1259 0x21a1e3c2911399 0x1324119444f88e2 0x1ebc00a807f0ada)) (q (w 0x24fc004800f0026 0x25e420d83ed0182 0x21c20784670ae2 0x103e44a81408467) (w 0x136c207844f0465 0x28d46ab4233810e 0x243d7856d0f66 0x119c1f480c1125a))) (q (q (w 0x122c40340c1810e 0x22543f488170ff2 0x50430880c10fae 0x21c23383e90266) (w 0x3ac16d875c8183 0x38463a86a903f2 0x3ac16d8768881f 0x28d465586b303f2)) (q (w 0x184c52d80e1081e 0xf143af440f8266 0x1e543f684e704be 0x184420786ab0fd6) (w 0x97e12785710c26 0x3843e88a470fc5 0x292c4a981f905b6 0x1d821e2c22f0716)))) (q (q (q (w 0x97c1e286ad1756 0x1d2c0b38311045e 0xdfc2ec85f308f6 0x15c454f85bb0716) (w 0x129c48b860d0466 0x3040a0856d0ab6 0x113c04383e908ce 0xe461c886130266)) (q (w 0x1f8c1c881330fa1 0x59c188822f04be 0x17cc1f4856d0b76 0x245c3068a9f0bb2) (w 0xe2c1bf874b0ab6 0x50406084a70466 0x113c043846708f6 0x17cc117825f0ff6))) (q (q (w 0x16ec2ec81670622 0x2a7c3a589170c1a 0xdfc2b684a70ab6 0x8cc0a080c10716) (w 0x11ec23383e9089e 0x7c2060c56b010e 0x30604380c10b3e 0x8ce4f7893b1519)) (q (w 0x97e3cf8627104d 0x11ec32880e90c81 0x30404384670cae 0xf160b98df28723) (w 0x184c213839108a1 0x21c06084670cae 0xe4411985368723 0x192c25384670c22))))) (q (q (q (q (w 0x21c060863708e2 0x19ba119c3b90282 0x8cc26f43918a1a 0x189c3ee42338182) (w 0x97a099c1330f26 0x14dc26f8a350ae6 0x189c416855713de 0x192c25384670cae)) (q (w 0x504043863708e2 0x97e06081330466 0x14dc3cb84c70c81 0x97c3d0855713de) (w 0x192c25381330466 0x11ec23886570ca2 0x21c060863708ce 0x1f41f240878282))) (q (q (w 0x4ce0448a0c8183 0x50600780130029 0x8ce6e381730f31 0x397a12fc07b02c1) (w 0x179472f43e9810e 0x113e2e98e5e881f 0x11465338a3f0ef9 0x11d640782eb0fe9)) (q (w 0x397a24dcd3d07d1 0x5cc505449f9c86 0x12fe0948cfa8977 0x271226fc61f0fc1) (w 0xcdc55b44f58ba6 0x11262248eb489ef 0xf92281cc430c19 0x359472f44c38986)))) (q (q (q (w 0x19d466786988a6b 0x14de0b381a30342 0x153604780350165 0x5bc0b48bcf0fc9) (w 0x98e13186f10d9a 0x1c6a2c7c1671706 0x98c6e8858f134e 0x12a46a3426382ce)) (q (w 0x67e131819e8b1f 0x1a1c3f281790de1 0x1bc2131c47b033e 0x1a1c13186ab02e2) (w 0x8c45be419f833e 0xdf4570847284c7 0x11ce2458e7c86fb 0x2ac102806f1281))) (q (q (w 0x17ce2e082bc8b4b 0x1bbc37a8d5f0dfd 0x175c3b546298d7a 0x1ce467f462b8fda) (w 0x1332319c7e90f5e 0x2d9c3f2847b0832 0x1f3c2b687ef033e 0x2dbc2bd89790af2)) (q (w 0xcac38d46378de2 0x15ec5b746418652 0x19462ef8e5e8c97 0x2e232bc5df12ed) (w 0xcbc3f986ab8bbe 0x21c56e87948e53 0x1d0c2b987ed0e52 0x18dc0cf83110af6)))))) (q (q (q (q (q (w 0x18dc35547298076 0x16f436083608e5f 0x16043f6872f0fe6 0x2de2397c5730e52) (w 0x16f43f487af1546 0x33fc5be863307ae 0x15cc3f686570fe6 0x1ca431b872f0f2a)) (q (w 0x195e31b8e5e8c67 0x12ea394c9c50fe5 0x2e6c39444bb84b6 0x1cbe32083628e53) (w 0x1cc63f187310fd9 0x1ce631b82eb0fc5 0xa3a3e3c27b0e5d 0x65c0ce86cd0832))) (q (q (w 0x1bc413d864106c6 0x18dc01d87290076 0x17ac2ba87ec8c83 0x18dc320879512ee) (w 0x2243e789890c4a 0xd9a394c7430de2 0x1ca43f147c78f8e 0x1f5e0d187c68e53)) (q (w 0x2f3a3f4c7431312 0x21c3ca86f10976 0xec39487e50fd2 0x2442394c7430ebe) (w 0x1d0c3af879504b6 0x67427486f08fd3 0x1fa43eb87c70fca 0x251c394875f0076)))) (q (q (q (w 0x1d0c3af81d90e52 0x1fc431b899489d3 0x1ca627487eb0c66 0xcbc6d68ad51559) (w 0x97439487f31736 0x1d0c2c086871312 0x13a43f5803b0c66 0x189432087e28e53)) (q (w 0xec39487d70fca 0x1ca639c87f08c83 0x21c27487eb0c66 0x11e444744e98c82) (w 0x15dc398463381da 0x190604384e90c6e 0x195e3f685e50cad 0x1f9419782c906c5))) (q (q (w 0x13a430f86250fe6 0x195e32086570076 0x18dc3558a930fe5 0x13a401d87f10fda) (w 0x13a42bb86410cae 0x7242e48b8489d3 0xccc4c386088c83 0x1cc621e847e8caf)) (q (w 0x2fe21bec19506f9 0x21ec3974739925e 0x21c31087e50382 0x1cbc20087f28e5f) (w 0x1fbc01d8729010e 0x2884183472989d2 0x35b43f7475f8612 0x32fc38d872909d2))))) (q (q (q (q (w 0x1ca427487ef16f6 0x15745be471b8076 0x13a43f7871b066e 0x1fb238dc03b0e52) (w 0x1cbc31b856b0ca2 0x13a43f7871b0fe6 0x2ef447c403b8076 0x1e92274c2410486)) (q (w 0x10043b846379ae6 0x1c6e0b381608ca3 0x532394c35107d1 0x15f43ee472f87aa) (w 0x1a4c03d807d0e9e 0xb123e3c1a30dfe 0x1ada3ebc81b0f8a 0x1fbc23d8bed12ce))) (q (q (w 0x1f5c37f8d1d08ce 0x2ec23f4c80d07da 0x253404347f181d2 0x20764608160900f) (w 0xfa2440c1610dfd 0x306c71f8991174a 0x2c041838c370cce 0x2b4c0f581e11036)) (q (w 0x31ca441c1e90f8a 0x220c10c820f0c82 0x359a441c1e11036 0x220c442c333066e) (w 0x206c61e488383c2 0xc0416b489183c2 0x177471f8e5e91b7 0x8ac04388db1292)))) (q (q (q (w 0x220c0f588910656 0x7a43e28ad28bbb 0x7ac30a48918bba 0x220e44185dd186e) (w 0x236e094812b0ccd 0x220e16b820f1105 0x220c60d88a90365 0x17740f0881b0f8a)) (q (w 0x309418241b39122 0x6ce0d982da8bbb 0x14c1268ad907d1 0xc2c183881b0f8a) (w 0x299433789689107 0x85c10c8a9503d6 0x8640fa86668433 0x20ca448c1b31876))) (q (q (w 0x22a64168891081e 0x23ae07d80fd0ccd 0x173c2bb80871151 0x20cc0d988eb0fde) (w 0xaec6b348919122 0xb540f08beb0bba 0x6cc3e28b190cce 0xbfc12645dd9842)) (q (w 0xa5c60d8ad90c9a 0x14015802505aa 0x206c3e28c210bba 0x2d022eec8910366) (w 0x15dc41688918bca 0xa2441988271c7e 0x22a654a85bb05aa 0x1bfc3d1817702c5))))))) (q (q (q (w 0x33a423381a691db 0x23b41968367021a 0x93403c808b0d26 0x15ec45485db0402) (w 0x177410b81b301c2 0x9340b68ca89153 0x308411786d90f46 0xc044548c1b1862)) (q (w 0x85c0d980e11036 0x206e16a86ff0bba 0x85c0058e3f1105 0x15ec419882d0bca) (w 0x2a542ee881b0aee 0x3ad240dc2d5052e 0x4ac36c888382da 0x85c070830f022e))) (q (q (w 0x6cc16886ff0bba 0x359a0d9c7a31036 0x6cc6108beb130e 0x177410b881b03c2) (w 0x1ffc09387888367 0x206e2e88e5e8bbb 0x22a61b18c5106cd 0x20ca476c5cd0001)) (q (w 0xd6248bc61f03e2 0x1844044823f05de 0xf2454342ef84b6 0x29dc52a821e926b) (w 0x79416d493b8616 0x271c0238b149283 0x128f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,133049497895026),(12,16949685328359529442341665865445228578),(13,1012658830855564870146263875615),(14,62870636630567371377090700),(20,133605495595214),(23,1035937327380496551),(24,1099011915513610422),(25,1139543760926818369),(29,14362787926),(31,900811744359817350),(35,869295341987176495),(36,65427452166176),(39,990895284665163915),(40,918845935957803149),(56,31738066224965565326655522),(58,8892357587952868016288),(64,544756790596415182150296567953),(67,1572993),(77,117659958960218),(82,16241279009),(92,68727664984177),(94,282270278373146871828672757766),(95,8929282592500579123370),(96,360331405865246737),(103,133055739748507),(105,5111761502068838984870571536777242),(106,4462645157823652441288706662539409),(109,1139539913106628796),(118,8412728728487013326993),(119,117660630597718),(130,1080990368768385136),(131,133056611483762),(132,1925166),(137,92369178402950),(143,117570471193471488694116358),(144,355825057190502431),(145,73446855664506345412321311),(146,122407096840658888262115334),(150,102265051635847),(152,12483526811),(153,132496453001231),(154,508960089508945952),(156,8928778137106114813999),(157,123159665287320),(159,9335142476323255894044),(160,107212048482320),(167,436899195996340253),(170,73148720008337135053914268),(172,3357663238224448061471),(173,13826056343),(174,3357451553647590817806),(175,927784406339502102),(176,17594266632206),(177,17594266599438),(178,17044175241230),(190,85772108693537),(195,8855446047466539458593),(199,139104530219218),(207,14362001441),(215,2028404386284037923462673126735878),(216,194621209362531),(217,1080966727188471920),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,123158188392481),(223,873793445264703622),(224,1085491218207744129),(231,107214464712872),(234,2089335797133173826439968242941962),(237,9335151502765642449052),(239,72846193360510444545245341),(247,8486326532155951661190),(248,132506251698290),(250,842273747041968275),(262,2170465435547780508135207559380998),(268,8965959893570219761815),(270,1053944579064430763),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422538),(274,508950193299922958),(275,7383104141735320859482716518301739),(281,8265006119715432816665),(283,1089998668676251814),(297,1026944424931246237),(303,211686776753045521),(304,7896134267199843647569),(305,1139544309005426861),(322,1080969475564880016),(323,1094478076094898315),(325,562982392705753130),(327,436899193714614294),(330,7084031653450363699214),(338,837769598330101906),(339,1089973376620331187),(340,1089971177462849682),(341,810742502202245148),(342,265742616665235481),(343,58033051509449222906961949),(347,8154397743114857177230),(352,35968457975834282608156703),(354,8412728721889943617693),(356,557137702331055992014961385601),(361,1035945572509343772),(368,68010231746557456021676174),(373,70376663965787),(375,304567404733485990960005644319),(382,8892199942172217614513),(386,846779546565165203),(403,16913416315),(425,851243555451494426),(426,4612194960923368480800),(441,8560329705973794259095),(442,125359158288584),(445,14647165200672710262850),(446,8892357587951122882713),(448,581027579957010502),(450,16913350779),(456,15705383139),(459,995362593965752394),(461,968389382498336903),(462,15771500634),(463,963883583378350214),(464,8486470663288824971398),(465,1035945575462789254),(466,108807677701377810869059622),(468,126458200121478),(471,1067481219825541326),(474,1067478470845194434),(478,4353823444802960932889),(479,121509860958346),(480,128656552321162),(481,1099011914909278386),(482,3210089288933306523673),(483,36876480659243698424832029),(488,70375254392864),(497,481935193277063238),(498,43985767317518),(499,43985767284750),(500,12885901430),(506,783669768019501082),(512,16980517057),(514,8412728724089973891266),(515,3357699267022003896351),(516,8412670175645416308881),(517,1085491220020060320),(519,70376663965803),(520,8412728724089973784721),(523,76472970819354333076275345),(524,117659959230487),(527,1080987069898670224),(528,1008912432088178718),(532,12470512451469814947858),(533,1139544311555875029),(536,117661972979858),(537,1089989321216409735),(538,4501487489178541875226),(540,1080992019110232231),(541,133605831123122),(545,76473265980763713637466300),(546,1035883993750577169),(548,4390716948342334808090),(549,4390716941745265041422),(550,95660733153294),(551,70376932302935),(552,837755294745616406),(553,581020982618742806),(559,1026944424528675010),(561,70730425237371955458736175),(562,549489187821797402),(566,1139544312159985846),(569,121504625598496),(570,1089994263716872288),(576,316948316947814207631476908057),(577,549489738181656650),(578,4868253717377428188883566316748847),(579,76171182140358783877128334),(580,53332488495136),(589,133056612008054),(591,8929260072848006791246),(594,138554707361915),(598,1013430876330533009),(600,355810211233259546),(601,62128916791313),(602,138553499295900),(603,265729972281516054),(605,38689795484593007452479513),(606,576514084456497184),(607,73450582433783175621877915),(608,3579078210303484485654),(609,70730646913550066519760910),(610,76473524289237686672859340),(611,517963990765395993),(612,463918595744325646),(613,391830761847857166),(614,355810211233259542),(616,83015275634702),(617,3948017612972643278879),(618,7158178969948368552070),(619,576514084792041504),(620,70376932171831),(623,1135020364452995150),(628,72544183090852945235066894),(630,563003285104230429),(631,16242229475),(632,16242262243),(633,125903880405126),(634,576529478693118039),(635,1139531665762640045),(641,76473265967241366862971018),(644,355801964828868625),(654,508966138433773641),(656,4280162589091381600311),(657,4501523500931586908202),(658,117655731068958),(661,139104395558942),(664,1080992019110232232),(665,4501415414540529909789),(666,1089997568023199866),(667,557131354289771730672688554012),(673,70376462540859),(674,105563586494497),(675,71335294344902334478671910),(678,62870636662092568835793031),(680,9298249016216269521063),(682,9334921798841735151769),(689,16376553667),(690,1135039063399415980),(691,1080994218401956012),(692,1135037413930401964),(706,4612194984016132972623),(710,846779546028187787),(711,68009641239055374371422353),(713,106114483200145),(715,8412557569709464420508),(716,134156526600359),(717,130307833077937),(722,2542573546809656607102101497795490148166779016),(724,36876591452328370083913778),(727,85214298890254),(731,69520097636370898410143791),(737,4169450602749730758703),(739,869282699550007326),(741,123708011577497),(750,1080966172666748955),(756,1089994267609227360),(761,1094478075692204180),(763,355820106770759697),(767,1089933784067055643),(768,58829174300702),(778,9298249016216269512871),(780,8966081488009433268358),(781,4612194978517701885969),(782,8855473083357954695207),(785,1139544312562589917),(788,8855446074957282672670),(789,1053959972763656298),(790,806209208176656406),(791,14315123789751604543522),(792,122406174417886809864421391),(793,9335079445720152088721),(794,15089887040847405711394),(795,133053792870464),(796,14499591230488700059682),(797,14647165183078376472610),(798,9298086840439994327101),(799,3187043),(800,1139542662825083061),(801,69823878667341090608521391),(802,3285347),(804,68915671624569631903293579),(805,117659959418999),(806,106115489980585),(807,80273610948638),(808,1085473625283199030),(809,4612235510914348630090),(810,15052993570294320398402),(811,1139540460647653546),(813,1035908187906162790),(814,3285357),(815,1089951383434608754),(817,1099011915244781735),(819,1080944184179867760),(820,1089973376687399081),(821,702641815480746012),(822,1053922586415644778),(823,15705358563),(824,1859759),(828,391843406298734618),(838,810742502202146832),(846,684627416971264024),(847,1026944424126046402),(853,68727396507755),(863,247715573772001294),(864,9335151511563211866289),(875,76171255940843680319332532),(880,1080977166776877137),(898,783706608773414958),(900,819735405792378934),(902,837749804301860922),(904,864771402066083904),(905,9335137994166656180418),(907,927821796849270862),(909,88512766623758),(911,80273610948698),(912,1008886590141939808),(913,391845605254864921),(915,68725987041312),(916,8188248129),(918,3948067152569081397327),(919,66498631741153310279942292),(920,1008927826928795800),(922,1135006073687965820),(924,1135040163179454644),(928,1139516821147631786),(932,12953550897),(933,9335079445721091948704),(937,549489738181656602),(943,8633923006042299809964),(988,409875396927135769),(995,8855450571410420662287),(1003,8855450579656691130480),(1011,76473523739726505597919279),(1012,1080951879016120401),(1016,391856600371109905),(1027,11611144321),(1037,70376932401207),(1038,72542412068296287104262158),(1041,837755294745616398),(1052,8264925050529462878257),(1053,1080969473349263407),(1054,125359158337730),(1055,216198623455862801),(1056,4353895526037841174575),(1057,950361788171845811),(1058,783720353071489158),(1059,8264979067335235330075),(1060,53331683188767),(1061,70376663769147),(1062,1080943081916342302),(1063,125358554357963),(1064,463901001410535466),(1065,563003285842698272),(1066,508942495779250208),(1067,1080949679992873053),(1068,70376462573655),(1069,12483256427),(1070,409860003831472142),(1071,3579078213603831308302),(1072,8486204891527316242454),(1073,481917598943272974),(1074,6862670706971515273230),(1075,123154966519841),(1076,8965991420966902775942),(1077,508942495175229478),(1078,2914833287466285522969),(1079,409860003831472150),(1080,9335106460720444039306),(1081,139104530088114),(1082,851266649557827642),(1083,963850593868234838),(1084,1139544860908757149),(1085,132504104542368),(1086,9335115476167445463228),(1087,16912957563),(1088,1080925485367771150),(1089,292751020155682838),(1090,9335133469124001595504),(1091,707150362641645626),(1092,1134987379708313724),(1093,9298028310144358809756),(1094,76472970819346635488239761),(1095,9335079445721964413122),(1096,4353954082181329248306),(1097,6752197464743073595478),(1098,16980418780),(1099,963875885588340800),(1100,117659958960158),(1101,1135024766056366199),(1102,16376012969),(1103,106115422896301),(1104,14315123807345938333762),(1105,16980418748),(1106,16309330098),(1107,1139516821147631770),(1108,1135013221520302240),(1109,9298239976027773534337),(1110,6752183951195412414550),(1111,14430003350),(1112,1089988770453708864),(1113,132504104698031),(1114,139104530219186),(1115,9298028305192797995054),(1116,1049461867137515550),(1117,1049456368438526038),(1118,8892357570357997478059),(1119,1135039057694302232),(1120,1080966175620202523),(1121,1026944423119003793),(1122,138552894521368),(1123,103916131229862),(1124,15704998011),(1125,61057616845031901366419595),(1126,64685131768267484426321934),(1127,1135007723424800798),(1128,1089999759597133854),(1129,8634085096041432768608),(1130,1008892084880662555),(1131,16309330130),(1132,1035923583082487942),(1133,8855279414832968810608),(1134,4624867291011779376985480034050182),(1135,229),(1136,138553498763357),(1137,623992508675596551167242788890),(1138,8264988119618695200826),(1139,1139544312495521969),(1140,1035927975893524519),(1141,8855405529915917942896),(1142,16241320039),(1143,97309933518862),(1144,4722929492202868924445),(1145,481917598876090382),(1146,1008906376451637281),(1147,7121280982050149761170),(1148,8855274904080005603375),(1149,97309933486094),(1150,563012083009683516),(1151,9039481125597648617532),(1152,4353724365610353369110),(1153,76169411027718040785748122),(1154,623980117333627604528285425809),(1155,211686776753012753),(1156,4353895502947090292758),(1157,3948067134974747598862),(1158,1139544862318485724),(1159,508932599234830350),(1160,463901001410535438),(1161,3800470679781707800623),(1162,869293696008462448),(1163,1089994813539852402),(1164,6936818045462370459823),(1165,1139544860908855483),(1166,1080959577744744497),(1167,1080943079768596527),(1168,70730425021178831641632806),(1169,481939042305957930),(1170,562985691509030944),(1171,936862535503896711),(1172,1103507266723184834),(1173,134703866200201),(1174,125359426732226),(1175,138554908754100),(1176,7084387452663326171179),(1177,1002758937318736161087940681743),(1178,7564079388915934544008),(1179,8596714219736106721327),(1180,9003105611335123452051),(1181,70729281737447804568289418),(1182,126455515504777),(1183,8892357587952331268290),(1184,100616656568455),(1185,1094477526070509718),(1186,508932598966394894),(1187,42041744294188084298209897299854499887),(1188,1094477526070542490),(1189,869297544030929050),(1191,123709823721632),(1193,1026919683100868776),(1194,53199119357155448965939336),(1195,138551351009344),(1196,76473561164692741804105885),(1197,927847080649941007),(1198,128653062004760),(1199,67626475421728),(1200,6715398548333900587023),(1201,138554707345588),(1202,131957099815024),(1203,391830761847865369),(1204,1094498968359362743),(1205,563003285842771994),(1206,1013430876196315281),(1207,138554573062273),(1208,8855401011471407095923),(1209,63228026216470),(1210,73148904381205028753825944),(1211,67078129066049),(1212,1425454),(1213,69521130672060028032958496),(1214,103366643605651),(1215,626470204061682465020520759490),(1216,1026944423790395545),(1217,3948017612972643049501),(1218,4501487493027436552234),(1219,134702725243050),(1221,70376663900219),(1222,133053390217246),(1223,531478088182710294),(1225,8264650311160379858974),(1227,128648162664478),(1228,3948040130970779901969),(1229,68915892971992665942253740),(1230,138554707337385),(1231,247715023881977881),(1232,139101174456480),(1233,8966176068551893532811),(1234,1135009369000501275),(1235,106114214789265),(1236,1089999768120123498),(1237,9335147001362890719400),(1238,1035925232752582790),(1239,9335147001363830374557),(1240,54408192786748712834834463),(1241,15570804917),(1242,481918149437308975),(1243,106115422724249),(1244,70377133752379),(1245,73146875099738176099835918),(1246,1008885488951754782),(1247,127005875183751),(1249,1035928531555958952),(1250,70377133752411),(1251,1139544861982597307),(1253,125358487208082),(1254,4501415414540529975325),(1255,9298122885734922371122),(1256,927847086018904097),(1257,8855491120848356245583),(1258,123708011675801),(1259,1022419930287661190),(1260,138554170097787),(1261,106115020071065),(1262,436899193714614286),(1263,133057081778345),(1264,414381199000559647),(1265,851282596369686674),(1266,138544975421470),(1267,53332488495133),(1268,116010759110803),(1269,133605830877365),(1270,391848903789723673),(1271,139104530301148),(1272,3948013091778883608607),(1273,37783101309053013278023727),(1274,133604757135541),(1275,73449401725068867697614982),(1276,576527830432210975),(1277,8486511180287073796192),(1278,4169446095851568226321),(1279,106115422855322),(1281,1094478076094898330),(1282,4722659249833927499793),(1283,76473561160204537420161218),(1284,76472970675220451356410024),(1285,4722659247085215547417),(1286,1974318),(1287,8486340029209193005143),(1288,576514083986726944),(1289,576529478290464800),(1290,436866758121570326),(1291,4501442453732627988506),(1292,292759816382890001),(1293,1099011914909532372),(1294,1089970077414260850),(1295,133053390258294),(1297,72542412068313880431288347),(1298,69518621698681124309262435),(1299,8633918497494601515146),(1301,4759723889612741337113),(1302,1080977169931051089),(1303,123617277192009961460531234),(1305,4612167953620597465117),(1307,1728663),(1308,9298240005718076661856),(1309,123708816728209),(1310,131957033582760),(1312,6752183937996037775386),(1313,1139540462862344379),(1314,391843406298734606),(1317,1035928531555983534),(1318,1040449725516931207),(1319,355801414938869777),(1320,72543445221096600969805856),(1321,1139544862049927341),(1322,106115422879917),(1323,1139544860908806301),(1326,8855306453474908422288),(1327,8855306445777454497936),(1328,1085473625619144864),(1329,562999986703556637),(1330,116009685147786),(1332,9335133471322622247056),(1333,8966176069101918019757),(1334,138550679920694),(1335,15906685155),(1336,508960090381475872),(1337,14161469587),(1338,6862837345655286136854),(1339,1053939631262097546),(1340,8966153550553756844200),(1341,9335079443521531822237),(1342,37222298785695295744195475372966674463),(1343,4888630225234698308742704121258000),(1344,1089977221353717857),(1345,1139544311555612853),(1348,7896026202244900970510),(1349,1139516821147566234),(1350,1139544311555866836),(1351,1135007169910759478),(1352,1058449279075721355),(1353,9335146993667181863087),(1354,133603213631654),(1355,72544182690003443488702478),(1357,132504104468625),(1359,1139544862318362829),(1360,125358755643586),(1361,125358017364121),(1362,4501275802401184669725),(1363,16980443317),(1364,1139539913106481325),(1365,139102986395829),(1366,8929070911221921120426),(1367,1090000867967975594),(1368,8412584591307564245127),(1369,1135041812513849533),(1370,1085495614979235974),(1371,1139531665762648237),(1372,8486322008206566809616),(1373,1139544861915488429),(1374,563012083009585200),(1375,128655075270710),(1376,123160135016604),(1377,106115489833105),(1378,265729972281516046),(1379,16242073746),(1380,16376455337),(1381,106994436554917855330123818),(1382,1080994218402029740),(1384,128106997809320),(1385,58639839069354977142194310),(1387,8855504605810728960144),(1388,564559297937638673671957897362),(1389,4722875425365692776465),(1390,4722875425365692899360),(1392,8412728729037172129949),(1393,106114617516192),(1394,9335147008512400982216),(1395,819754099772031030),(1396,16309305557),(1397,4612122903329330552849),(1398,14363025554),(1399,139102986346675),(1400,1013430876330262673),(1401,106115020095645),(1402,1094478076094660755),(1403,76472675500278829288685715),(1404,70924339134486),(1405,7121294492848293650486),(1406,133605830910133),(1407,294663884419202946561789394975),(1408,103366643761299),(1409,127005807689782),(1410,1080981568514580592),(1411,9297843628470413484063),(1412,8264965602168368226400),(1413,123159731503128),(1415,123155772473377),(1416,1139542662556590248),(1417,91812442529806),(1418,1103514961828012178),(1419,9335147005214604058805),(1420,873796744135131270),(1421,133603750527158),(1423,127005875363990),(1424,8634085135073625366571),(1425,123159194714208),(1427,579413066993516285054074077322),(1428,72846267003352858871840936),(1429,4169256924873861890073),(1430,132504104689837),(1431,355810761995763729),(1432,594278925122996459962341048334),(1433,98967590600734),(1434,481935193277063182),(1436,8486511180284925698087),(1437,139101174210705),(1438,1035941169831927838),(1439,9335079445721024839840),(1441,1139544311555645623),(1442,1139544312159944886),(1443,68727396507707),(1444,508942495175196686),(1445,79170139185167),(1446,113259361722383),(1447,4612194984014454841361),(1448,134704335896755),(1451,1892398),(1452,837768498281513018),(1453,76472970747287942341345468),(1454,98967590600794),(1455,819708464736944157),(1456,864790096045736000),(1457,508942496047685664),(1459,62128917176352),(1462,76473487157030168680571050),(1463,126458199982199),(1464,1135030814645682332),(1465,1099011912761753775),(1466,73450730012249808406995078),(1467,968374537145409671),(1468,1099001469213524120),(1469,1974499),(1470,139104530301116),(1471,435806883542358030672054009992),(1472,1135040162575319229),(1473,106115422920864),(1474,9335151511563211866284),(1475,7195099482442733838508),(1476,73148498426729119549341864),(1477,1022384192871030826),(1478,576525630670856271),(1479,1080992561818869790),(1480,6494042137350181625991),(1481,788223404620783751),(1482,67707741789482703537823758),(1483,16912441374),(1484,1085494516071702694),(1485,139101174456496),(1486,16241352734),(1487,139101174366381),(1488,3800421136337515962385),(1489,139104060137653),(1490,139101174358189),(1491,123160135041180),(1492,1089973376687440038),(1494,4353895502396998934550),(1495,133055269232670),(1496,355801414670401553),(1497,129204831051806),(1498,58639839069350577686372486),(1499,106115422748829),(1500,8892199938323725557814),(1501,8855364996965891448886),(1502,594281947880267333963476230187),(1503,508963939007725616),(1504,7121262966551994310710),(1505,9297717507334311452686),(1506,4501275802401721540637),(1507,4612235490020875821085),(1508,927841582420713487),(1509,106114214731921),(1510,15033810990),(1513,4722929486155488034848),(1514,8929287110393790283914),(1515,1080994218401956011),(1516,1053965470590263392),(1517,100617059221639),(1518,139101174407344),(1519,409857804741091353),(1521,103916131229846),(1522,8486470661086043488339),(1523,1134992876326101017),(1524,12282093703),(1525,1099010262756090023),(1526,1080949682677350433),(1527,8929093430319905046642),(1528,1099010262756090006),(1529,576522881220599840),(1530,869283245211238416),(1531,7121168354119737008158),(1532,16376537319),(1533,8265069165717538734161),(1534,63227757314070),(1535,11744690206),(1537,824256598813925514),(1538,8633945524040772264110),(1539,9335137998014611202235),(1540,118209782366361),(1541,128655343706227),(1542,8412728729038178762909),(1543,123708011675793),(1544,4612194984014454849553),(1545,8966153550553756868782),(1546,4722929494952654995504),(1547,10470252679),(1548,124806650757288),(1549,8412557571359201657000),(1550,1026919682631073959),(1551,8412526040113757872262),(1552,106115422871725),(1553,9298240005716869087344),(1555,914334090999971996),(1556,4612194978516896579613),(1557,1094475326778867880),(1559,4612194984015327404061),(1560,68915671624569631903293594),(1561,6899906541816393212043),(1562,68915893003520062491336849),(1563,1094478076094898346),(1564,126998894862351),(1565,133603213631623),(1567,8412557571358731853959),(1568,6457018031068129869854),(1570,9335151511560124752044),(1571,8855446021077723635742),(1572,123705192759430),(1574,1080943078694838302),(1575,118210050842771),(1577,8523422685585472848022),(1578,869297544433631403),(1579,8633639238577267539998),(1580,138554706895017),(1581,1135040163179036841),(1582,1035877398157582407),(1584,1080980472493310064),(1585,1067448780742549642),(1586,4169428079254035374094),(1587,76472970648196653763477643),(1588,810742502202212376),(1589,76170960549679793349034042),(1590,1053941280395296874),(1591,3357663238223441420305),(1592,846779546028318867),(1593,1026919682631098536),(1594,927840490828922958),(1595,8486430115490425069607),(1596,4243233079294842822703),(1597,85765866643483),(1598,85214298890262),(1600,216198623187427345),(1601,16980533480),(1602,486447588594638895),(1603,1008919573410086987),(1604,481918149437243418),(1605,517946946456313882),(1607,596758434119226743100211069073),(1608,1695790),(1609,69518842897454578144632858),(1610,963853886832238615),(1611,8633913996085943459883),(1612,9334921798841735151766),(1613,1008905284121591904),(1614,127001176711185),(1615,6419876808651683659807),(1616,4543735173391551892811294102880392),(1617,963872585039691799),(1618,963870386016215063),(1619,123155504037921),(1621,1035926881885814886),(1622,139101174407328),(1623,8522972284932885807136),(1624,8633724777281158995983),(1625,133055269953655),(1627,8486470663288825241750),(1628,73145325262447478772727855),(1630,4612194984015327404091),(1631,1139544311555645621),(1632,1103488023725990055),(1633,4722659249834464370713),(1634,8265069139324829949967),(1635,355810761995763743),(1637,133056007389208),(1640,1035911484024561697),(1641,869298093920878737),(1642,1099011913835569335),(1643,124806113878154),(1644,1139516820207960209),(1645,869298644482187441),(1646,138550948782203),(1647,102266326073402),(1649,123315045737123898500644930),(1650,100616455266439),(1651,133605830877331),(1652,117657945956491),(1653,562985691509096480),(1654,56825306493165181198278796),(1655,9335061411529963667552),(1656,1053965466362183771),(1657,8855491059272215289915),(1658,8412728714190879137937),(1659,128656685883470),(1660,355820107844632593),(1661,1094498968627724434),(1662,873798942822842502),(1663,139104530170044),(1664,1026921332435419304),(1666,123708011675805),(1667,8412728722440572125337),(1668,12953452577),(1669,562982392370028573),(1670,1053955571093258270),(1671,7600923311622351831078),(1672,3947959048583153762335),(1674,535987736466440234),(1675,1134986277444886544),(1677,62266763962474436361453599),(1678,1080949679992332315),(1680,8264843959342521901081),(1684,1089998115900416169),(1685,123708011618461),(1686,76169927045596515364372512),(1687,824241198402494478),(1688,8264573734020775796768),(1689,67707446794699912522235935),(1690,7600923351755667136544),(1691,963870381855465495),(1692,1094501715594895529),(1694,16242262139),(1695,8264573734019970367510),(1697,6863008500583537827867),(1698,72543851081007913249931343),(1700,3947895998188370518033),(1702,9335147005211651268781),(1703,106114617548957),(1704,133056611442718),(1705,824242854582894622),(1706,508932599234945041),(1707,126456924520550),(1708,138554572234864),(1709,851283145185796126),(1710,8855491110951476633678),(1712,15704481822),(1714,133056343752823),(1715,1080962878159519856),(1717,12483256350),(1719,128655746359360),(1720,16309354677),(1722,680086977596620831),(1723,123158188490785),(1724,797180567908302879),(1725,3948040130970779901981),(1726,1026919682966642856),(1727,133053121749022),(1728,126456051982451),(1729,6862891410292029530143),(1730,8301904116418469838986),(1731,76473265980772509730488508),(1732,927820691297132582),(1733,126456320450662),(1734,1080990362393010288),(1735,1053948423999193194),(1737,1135040162575081622),(1738,1139535513248047272),(1739,9335101967019038744765),(1740,128655343706142),(1741,10469466139),(1742,9335151511563211907253),(1743,8966144558197707735208),(1744,3948017612972643278877),(1745,2914851293618390671377),(1746,4612194984015662800913),(1748,8855491099955487432747),(1749,138554169581598),(1750,1080963428250927248),(1752,927843781712404495),(1753,1134975281120272399),(1755,1053968764628787306),(1756,8855364976073895190575),(1757,7121289948009664471054),(1758,1139539363686260893),(1759,869298093518225553),(1760,138554706968699),(1761,64684468167423723425685638),(1762,8264573734020037599270),(1763,105563317608481),(1764,8855139778497253466126),(1765,67705158993101461030961183),(1766,8633913981797057028126),(1767,579403090403642558215566393375),(1769,62871116281940435107168392),(1770,837738256677683232),(1771,1080925489730166817),(1772,9335151502765776666776),(1774,16241868923),(1775,6899884008966661201934),(1776,83569393803297),(1777,1035927980054863896),(1778,133051108515864),(1779,102266796204086),(1780,626471110534501579180253347979),(1782,133054732394574),(1783,13893058683),(1784,85772108308513),(1785,3210089279036695240729),(1786,129205099520078),(1787,7084387429021678559246),(1788,837749804301860987),(1789,5792966772361025167496),(1790,132504104444049),(1791,106114214764689),(1792,105565599522880),(1794,16241778811),(1795,83572548182049),(1796,126458199466074),(1797,1135033564296872055),(1798,134156123922601),(1800,1089975026156232870),(1801,5111761502068839011908662646652988),(1803,510089327982513859688862580767),(1804,7084207325725359611937),(1805,1080992019110355112),(1806,98968060395688),(1807,133606837731506),(1809,3209945155602215018513),(1810,1008919579114192929),(1811,869298643206905946),(1812,9298249016216269521064),(1813,1035933474257379361),(1814,7600409871577010921494),(1815,623994928667391429725727867048),(1817,4612194978517702271008),(1818,626456299680560257235109888134),(1819,139104530063528),(1820,76473524226181793592975512),(1821,9298212957725321977899),(1822,564558994783788007437322297478),(1823,1090003066655006832),(1824,133603213631638),(1825,1089997567486255182),(1826,4390798024131817627662),(1828,139104530219159),(1830,73148498557346151113310342),(1831,9297996736012726255648),(1832,1139544311824244887),(1833,16242319483),(1834,8486371572000851640494),(1835,16174760059),(1836,8855473099305840435367),(1837,1139544312495521959),(1838,6641602578033477296143),(1839,8590934134),(1840,8891740514528763576351),(1841,9297807599670978142223),(1842,69520318997304185065316385),(1844,864741160529649691),(1845,67707446308290810794467350),(1847,105559626563617),(1848,126456051982426),(1849,1053965470992777249),(1850,4169446081556575019022),(1852,73449401725068868234485894),(1854,70375254491168),(1856,878307482668359705),(1857,3357573164031870754841),(1859,123158187950113),(1860,1135007169977966695),(1862,129205502001216),(1863,15771418714),(1864,819740902075195420),(1865,1035941176207663182),(1866,1053968768856678506),(1868,4169401060405050335257),(1869,8412728721889943888029),(1871,8264650302362608730142),(1872,8855446012279952506910),(1873,1080990366620901488),(1874,819734305005428752),(1878,70376932302903),(1880,1058452027586117729),(1882,17594266632214),(1883,83015275634714),(1885,1035951071812313184),(1887,247715573772009497),(1888,869298093920854161),(1889,4868288394206781780601626946183260),(1890,1008911882129981473),(1892,1135030265225158734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2244a6c5751bd9 0xe3418880da92a3 0x184409c803306b2 0x1f2440f8d3d064e) (w 0x246c2ab89288067 0xcc31b40db9486 0x34f46ee888f01b6 0x29419387c9103e)) (q (w 0x36e2bb87508067 0x34f2019c4770065 0xcc06d49898aea 0x162441940339a7a) (w 0xc9c30885490aa6 0x26246f640db9a7a 0xcc407883307e6 0x4fc30649899ca6))) (q (q (w 0x184426b80db0922 0x4e440083271bba 0x1c040bd8e0512f2 0x4e64c48033101e) (w 0x4e431b80db1485 0x1dba06dcddd064e 0x3ad45ef80e11932 0x1b6c5ce8de50236)) (q (w 0xff434a8197033a 0xcc407880101b6 0xd8c0b38c071066 0x4e431b8aa9065e) (w 0x1d246ee83271a7a 0x377409c8637065e 0x262426b40db864e 0x122c019880f0c22)))) (q (q (q (w 0xaa2019c0a501b6 0x251c02385531b5a 0x96c2d78dde81b7 0x39c4a881628273) (w 0x34f45ce8e0512f2 0x3774197836302ce 0x20fc344413f864e 0x25e409f8de5033a)) (q (w 0x93c1038b9d1c0a 0x377419783631736 0xcc2f38761064e 0x241c0708c98827f) (w 0x11c3fa81a30d12 0x8541b18167027e 0xcc2f38d3d0c22 0xcbc5ce8e0512f2))) (q (q (w 0x253209fc3271bba 0x154c3ff858907ee 0x18446138aaf0a92 0x4fc01985e71a7a) (w 0x34146ee8327065e 0x184412780db0fea 0xc1c70289791a7a 0xc9c197813f1602)) (q (w 0xcc2f386891bba 0x37944cf876081b7 0x2cec0ce8c350d9e 0x45c5cd836301b6) (w 0xcbc09f83070616 0x179c3fc83271bba 0x20206dcb9d0066 0x244c4a640818152))))) (q (q (q (q (w 0x1f8c69b82cf0b46 0x1ffc25d8de508de 0x34f430b86110ad6 0x76406d8637173a) (w 0x179c3b08e0512f2 0x179c69e8e8f0066 0x2fcc6f640a98066 0x15ac2ba8e6f0ffe)) (q (w 0x34f4308847b0fea 0x4fe06d80330bce 0x2aa45ea83cb155d 0x250460d82150ab2) (w 0x3843fc83270e3e 0x22409c829d02c6 0x25e406d863702e6 0x2e746ee8d3d1c0a))) (q (q (w 0xcc2f3813f1bca 0x15cc72643278152 0x3a43f183270006 0x4e414e816301c2) (w 0x179c69e83df0112 0x5cc6ee80a90066 0x18dc5ce813f1bca 0x2534702897901b6)) (q (w 0xcc2f3839d1a7a 0x67405a40339a7a 0x64c54a834c8153 0x36e39a8ae303c2) (w 0x40402b83dd1541 0x9404c8565083e 0x51412685770afa 0x2b6406d81430336)))) (q (q (q (w 0xd2c5d48dff15c6 0xb6c0648571069a 0x1f3446f895303c2 0x189c0bb8ada80af) (w 0x59c0ae880281b7 0x1e9c43a8ae30dba 0x1c0c045869701b6 0xc4403c80251632)) (q (w 0xbb441a87cd01c2 0xa7c4b18201049a 0x78416d857100ae 0x1bba02bc8df12a6) (w 0x6f40b18b8f1326 0x1c840bd8bf281b7 0x22c38b87110c9e 0x187c0708c4901b6))) (q (q (w 0x1c8206dc02500f2 0x22c38b866d0b0a 0xcb40868c49034e 0x15dc28d80db15c6) (w 0xb6c012852d0366 0x108206dc96303fa 0x14c4a5413982c6 0x30841148c35012e)) (q (w 0x9414b895314aa 0x14c545413f91be 0x2e6c61a8845012e 0xd846248138812f) (w 0x25c4548c5902ce 0x4fc46f807901c2 0x25e14f829d004a 0xbfc02b857d01b5)))))) (q (q (q (q (q (w 0x25c135864d1736 0xa7414f813f0386 0x58c3274097852e 0x2b4c06d8056827f) (w 0x3c10b80530afa 0xa5c0e18025053a 0x23b472f4057853e 0x50e0b186fb01b7)) (q (w 0x51614b829f1c51 0x15e02b857b0ae2 0x1a720aec087081d 0x38640b987b708f6) (w 0x25c09f87110c9e 0x1e414e81b701c2 0x64e20087c4827f 0x15dc2bd8a250cd9))) (q (q (w 0x18940c987cc864f 0x312439080470c42 0x6dc38283e90327 0x261438f434b853a) (w 0x30844cd439d840e 0xc9c1ce824d02ba 0x15dc2be866d0e2e 0x197c16882970696)) (q (w 0x4fc14e84f3053e 0x1c140ba84cc827f 0x119c38b857b0e42 0x21dc44985790d3a) (w 0x4fc47685cf1aae 0x197c070864f0066 0x4fe14e81b7053e 0x397a0aec9df1651)))) (q (q (q (w 0x2e5437a43278066 0x1bfc31286f48697 0x103e6b283e8873b 0x1aca20fcbaf1cbd) (w 0x13ce37d880902ea 0x1bd22b2cc3506cd 0x8ce6e386af0466 0x15960b38ca70aca)) (q (w 0x2eba2c2c8d31011 0x1f4a2d1ce5f1d6a 0x22d7c6f5099a 0x18de72f85e78b9e) (w 0x179c32fc03307d1 0x21c01985348cdb 0x19b413088ba8e0b 0x1bc2130c0fd053e))) (q (q (w 0x12f43e7466d897a 0x15e4130866d099a 0x21c3828501046e 0xb407b88df0aca) (w 0x384168813f01fa 0x18dc3f24261853e 0xa7c01980fd04c2 0x14d2130c13f010e)) (q (w 0x21c13089790af6 0xa7c019813f01fa 0x2b6462a824c84c3 0x11c6b28474897b) (w 0x38744b1896f0a52 0xa5c14f8a551736 0x1bd4483868a88eb 0x2a043128b048cdb))))) (q (q (q (q (w 0x30d4336871f808e 0x25d4070897908ea 0x3dc2b280fd053e 0x2fa413088df097a) (w 0xa5c168813f0012 0x13743064261853a 0x2a2c49d853f08eb 0x21164b889168e93)) (q (w 0x211441b8b070fe5 0x2ff43784845864e 0x3594422870110eb 0x38744b18529065a) (w 0x38452a8b9b06c2 0xa5c07b80fd12ea 0x211614f813f04c2 0x1d2462c89ff000d))) (q (q (w 0x336c1b1819b025e 0xa7414f84bd108a 0x2fa400482d1052e 0x1d2613088df027e) (w 0x45c46185450b45 0x8bc2bd82850616 0x80400381451afa 0x3f407b800901c2)) (q (w 0x4fc3a4808711be 0x98414f8963094a 0x18dc3f645a3852e 0x21c2c380870a96) (w 0x96c2bd8742908b 0x397c4588d650bce 0x1423a1c087108a 0xfac0e18199079e)))) (q (q (q (w 0x10340a280af0166 0x1ec3ee86930af2 0x1e8c0b98163099a 0x3840d9874f0d6e) (w 0xb400f80f717d2 0x7e09f874904c2 0x7c3a186370fe5 0x4fc07e8749010e)) (q (w 0xa7c4b1851b094a 0x3f420f85a3052e 0x129409f8749010e 0x13dc4bf401f853e) (w 0x14a42938007111e 0x13da028c009046e 0x144382440d894e 0xb4414b829f003e))) (q (q (w 0x98446f802d01fa 0x2fa00fc13f0e92 0x15cc38240518792 0x4fc07e8749003e) (w 0x1ce4207401f853e 0x3f414b829f094a 0x7c2b5813f0e92 0x167413f81a4817f)) (q (w 0x18342ec89530672 0x156c54f840d0e96 0x11dc4968713111e 0x1d2400f80bf11be) (w 0x4fc00480f704c2 0x2cb41f4401f852e 0x14b437d895311da 0xa5c4b18739119e))))))) (q (q (q (q (q (q (w 0xfa205fc29f11be 0x15b437d803311da 0x2fe14f80bf0802 0x4fe019840107d1) (w 0x1e7c347816d04bd 0x9e409f88ed0daa 0x13409589790472 0x84c6338571022e)) (q (w 0x237c0e1855d066e 0x1334721413f8802 0x1e7c07c8cd10ade 0x100407088ed1aca) (w 0x6f449f874a834b 0x1a3a130c40102ce 0x1ec34886951122 0x3c13f826102c6))) (q (q (w 0x156c209859c84c3 0xecc087892b007a 0x694130403d840a 0x16ec01e826f12f2) (w 0x254c29685db087e 0xa5c14f8289027e 0x3c00182d101c2 0x15b405f88df003e)) (q (w 0x2a8c080403d8ad6 0x238473e40bf9542 0x38419a8d770b5e 0x1ce40ae8979010e) (w 0x15bc29689531892 0x7c00188df0ae2 0xa7c01e8963053a 0x157c11c410f852e)))) (q (q (q (w 0x2fc0358595021e 0x84c0078003053a 0xf44b1852d12a6 0x7c14b88df053e) (w 0x1a3c1928a04807b 0x21c3cf882b0daa 0x25bc023406b81b6 0x2fcc4e9410f9516)) (q (w 0x9b424f8087027f 0xcc0d9822f12a6 0x21c2bd803d053e 0xa5c00788df097a) (w 0x7c10b824d053a 0x390c1f4415d85a2 0x285437d41a58066 0x4fc0d2426191da))) (q (q (w 0x3b0a09fc08704da 0x122c0d289d304c2 0x51411882690c1a 0x163408b813f12a6) (w 0x934043815d176a 0xa5c14e84bd0af6 0x3c00182d101c2 0x7c10b81b311be)) (q (w 0x4fe01e829f0066 0x25c043857b0285 0xcc070813f00f2 0x15dc46f8565053e) (w 0x7c001810108ce 0x2f3209fc979053a 0xa7404b847b097a 0x7c00782d1052e))))) (q (q (q (q (w 0x1c120a1c13f11be 0x4fc07c829f0af6 0x51209fc14312f2 0x15c2bd824d0402) (w 0xb4414b829f12c6 0x15e00f8217007a 0x2f5a0a1c47b0a89 0x18340a8830b07b6)) (q (w 0x50c54884ab0256 0x59c1b1803d003e 0x54403480be82bb 0x3c001812b15c2) (w 0x237c297814300d3 0x179c19341a582ce 0x151407c819f04c3 0x6940a2852700d2))) (q (q (w 0xa7414f815d12c6 0xf446f801f052e 0x1a60b38363010e 0x4ac030810b0295) (w 0x1a42b28d77037a 0x237c00f816706c6 0x13e257804e80d3 0x237c0078003017e)) (q (w 0x15fc10d8aae8217 0xf5c0ed85d9046e 0x15fa0a5c3890796 0x18342ec8557046e) (w 0x2fc0ad814b0c16 0x5520a5c00f0006 0x58437a41558436 0x3a820adc88114e2)))) (q (q (q (w 0x1f3a0adc15b0112 0x42c0a5415d8bce 0x7c168829d053e 0xf409f823b11be) (w 0x25bc73e8d3e8217 0x52c73e87d28297 0x1a409f80e10916 0x52e085803d12de)) (q (w 0x544088844101bd 0x44614b829d02a6 0x4fc11d85290afd 0x42c14b8963007a) (w 0x18f41ac4151853e 0x56c0af41a58f26 0x384185811711c2 0x19c088415b8426))) (q (q (w 0x5444a9815b0256 0xf400f82970296 0x42c034813f11be 0x6940358c4680cf) (w 0x80c1b080af1076 0xebc2b981450402 0x13455780330a92 0x2a44185805300b6)) (q (w 0x25bc28d80670436 0xa5c14f810b12c6 0x1a401e813f003e 0x20d412d87a680b7) (w 0xc14e8c4880cf 0x16e02d806b803e 0x42e37f8e9f0ddd 0x203436c828f0ffd)))))) (q (q (q (q (q (w 0x44456e8d1a8223 0xc440708d770216 0x4fc02d88e112de 0x22409c4111807a) (w 0x22a421087d302ce 0xbfc0708111021e 0xf409f805b0602 0x1f4c14787d0821f)) (q (w 0x1bca088c4cd0d96 0x1bd437486bd029e 0x43c1978d770222 0x43e09f805b01c2) (w 0x42e37a89e50215 0x29c43c98e4312ed 0x4e626687dc8223 0x1f443e9848f0221))) (q (q (w 0x42c09c84cd0fc2 0x14420e410b8066 0x6f403080b50afe 0x80c100810b02ce) (w 0x30c44b1852f0a52 0xa5c087832d0672 0xbfc18088df01c2 0xf409f823b00b6)) (q (w 0x146035829f003e 0x2aa02dc9e50de9 0x30c403082030402 0x59c6bb81bd0256) (w 0x2fec406410b89f6 0x4ac470410f945a 0x4e60a18d768223 0x1ac0de808d0215)))) (q (q (q (w 0x7c14b829f12c6 0x1ae03482ff00a2 0x1a403583390271 0x1ac54588a880d7) (w 0x59c03482ff0602 0x202458480da80d3 0x25bc5e680471022 0xcac70e899d1892)) (q (w 0x25c25e803d0006 0xb4400f800f11be 0x1ae14b829f053a 0xd8410085790289) (w 0xf414f896300d6 0x69a035c29700a2 0x35f43248097821a 0xcbc1b18b9b11be))) (q (q (w 0x2fc02781a68217 0xc08581c30aaa 0xcbc1b188df001e 0x1ac5cd8c351892) (w 0x7c0018297053a 0x36c404404f91be 0x42e22c83a280d7 0xeec0858b5b07d5)) (q (w 0xc2bc80bf0706 0x7c02888df001e 0xf541f5413f853a 0xe0c1dd810b00be) (w 0x17e0078003017e 0x1e7c37d8a050d1d 0x15e402f40bf810e 0x4fc17f830111be))))) (q (q (q (q (w 0x42e14e801f00a2 0x23b472f81631aa1 0xc442ba8579017e 0x23404a830b12f2) (w 0x42c03c805300aa 0x14400f80e1053e 0x7e027808700d2 0x1e7c415825b1829)) (q (w 0x21c4768e3f1352 0x258c28d80871cbe 0x12940278979052e 0x15c0288575053e) (w 0x1442bc803d003e 0xb6c6298614803f 0xa5c14f895318b6 0x179c175404f803e))) (q (q (w 0x14640787f50fca 0x39f202bc5e71719 0x2b14381406982ce 0x202a04ac78d0dba) (w 0x12dc36840bf966a 0x4fe46f8d008217 0x2ea20a5c98b1015 0x203a0a7c1f911ce)) (q (w 0x1f9437a87f5098e 0x16142d341518d5e 0xd04685881082b7 0x1a2c41c8c80834b) (w 0x11c0a5877e8407 0x9be2008ec88297 0x298a13cc6210e05 0x300a08dc11b0892)))) (q (q (q (w 0x280c61b829f00b2 0x2b7449283110d8a 0x1662b686d904b6 0x46c657856d0dfd) (w 0x46c37d427f864a 0x1ba213fc5d304fe 0x46e043827f0236 0x9fe2a5856d0f45)) (q (w 0x1e7c13f85730f41 0x174c746427f8ba6 0x15e470b8978851f 0xbfe2e9879f0af6) (w 0x33ea180c1eb1529 0x30dc09482071716 0xa7c22386171406 0xcc45b043a38bce))) (q (q (w 0xcd41d143af8ebe 0xa7c1808d39075e 0xa3c3d082ff0ee6 0x1d5c374879f04fe) (w 0x174c2f385d70d8e 0x30ec0dc427f8236 0x280c143812919f6 0x179c14f8447066a)) (q (w 0x15ec02c8978851f 0x9fc08d8087051e 0x19bc25f40598bce 0xb4c19a8a6b1406) (w 0x1642f3829f088e 0x21c50940598236 0xa3e2eb80590ec6 0x1d6c3ae84050589)))))))) (q (q (q (q (q (q (q (w 0x1b9423d8ca485ff 0x1d72180c5d7088e 0xebe61c83a38af2 0x58a038c3a700e1) (w 0x2dbc1478301075e 0x175c22380590dca 0xa3e223864a80b3 0x284c3b1847b1511)) (q (w 0xc062eb84470dca 0xa3c4bc80890745 0xc042eb844716de 0x33ea147c5d70dca) (w 0xc0614f896913d2 0x102453285bf19a9 0x39e44eb8dd31346 0x304c34787d903f6))) (q (q (w 0x2a5461d8a7905ae 0xb4c37d807b0112 0xa7c2e9844709d6 0x1e427c83790bce) (w 0xaec5fc86d885a7 0xd64639825b0662 0x27d21d1c31103ce 0x79c6cf8be3146e)) (q (w 0xb4c3af866f152a 0xa7c223867112f2 0x1af2169c4f90bce 0xb5c4eb80e102c6) (w 0xb4c2f3829f1876 0xe9e22385e70602 0x25e40b183a30df5 0x2a5416b821901c2)))) (q (q (q (w 0xb4c1d38a031292 0xa3c14f830109f2 0x179c223808700b2 0x16613f811b0ba6) (w 0x1e1208dc9070cfd 0x1dfa13fc5d30af2 0x37cc351847b1c66 0x25e413f86e70ef2)) (q (w 0x1e142b687890af6 0xd9a02cc0590ba6 0x324a13fc1a304e2 0x284c404812708f6) (w 0x174c37d85d30c26 0xd8c19788a8851f 0x30840f08c1a85a7 0xb821d1c2db05ae))) (q (q (w 0x26b40178a4317d2 0xb4c2bc894b1c5e 0x2e2170ca550386 0xe843f087cf0ba6) (w 0x33742be87dd0fb2 0xae45a88e1d174a 0x2fc458f81e103d2 0x1bba1d3c2db05ae)) (q (w 0x2faa1d7c289178e 0x35741d782d511fe 0x1f8436583110aee 0x2e946a7836119ba) (w 0x36a1d7c77904ce 0x31d42e485c119ba 0x7ac0f08beb0fb2 0x15ec29843c9875e))))) (q (q (q (q (w 0x2b6415c85db0762 0x3243d588df04d6 0x39ac37743db85aa 0x59c3bc834d0336) (w 0x38442bb866f1c92 0xd9c2bd8361118e 0x3841d783c907b6 0xa3c41543a7874e)) (q (w 0xe9a1d7c5d31c12 0x17b403543a78afa 0xd343bf880b1cb6 0xd9c0e18dff0346) (w 0xf6e2e987e48793 0x2034209c2030de9 0x232429a444992f2 0x66c233834d1cb6))) (q (q (w 0xd9c0e183c90892 0x7bc72a89ad1386 0x25e402385750af2 0x7be168802b03a2) (w 0x269c1b3822f183d 0x38441178c2a8793 0xb544d3836306ce 0xc444da8b228893)) (q (w 0x42c3bf44598efe 0x59c0d1819717ea 0x384023809f0892 0x12962de86c0893f) (w 0x129e0b380470cd9 0x373425b89070ce9 0x59c53a84bd82ce 0x1a5c4838702897f)))) (q (q (q (w 0x66c07084be89ef 0x129425384bf89ee 0xd846d68ba90aea 0x25e40f7849f01c2) (w 0x38425f44a782ce 0x15e43378e4902ce 0x129c70884590aea 0x127c16a8289008e)) (q (w 0x1162253c97903de 0x116616a8289008e 0x1a7c3e2854b0f81 0x17ec2fc848b09c6) (w 0x1fcc2e9898a897f 0x12fc3c688311056 0x27642bc845908ce 0x15d42ed8c830b76))) (q (q (w 0x297c1888e110402 0x127c253836306ce 0x7be4bc88df03de 0x116647c8bbd05ed) (w 0x127e11e8cb109d1 0x129e33f8c810dcd 0x68c22c84bf893e 0x13a61178e1c88b3)) (q (w 0xc4422c836703f2 0x11664ec828903a2 0x19d434c8e230d99 0x68c25f452d8d7a) (w 0x12fe1b08363049e 0x25e425f82b508b1 0x7bc16b82db03a2 0x2ef451182f488b3)))))) (q (q (q (q (q (w 0xd0c1b142f5893e 0x127a297c19b097f 0xbd41888361049e 0xb5c14481d112f2) (w 0x116429781ef05b6 0x33646568e1c8a6b 0x297a2aac1a3134e 0x129a2afc36703f2)) (q (w 0x155429a84a791f2 0x74416b897908b2 0x11662ba81ef05b6 0x14d602385731241) (w 0xd9c4d382b509d1 0x9d470e44e986c6 0x69470e456583f2 0x1bd436882d70512))) (q (q (w 0x23b40a541a58efe 0xd344048c830aea 0x6940e181e703fa 0x65c16d856506c2) (w 0x11640f782d709d2 0x14d20a5c979008e 0xae41b08599049e 0xb6c0e8814b056a)) (q (w 0x11643bf81ef05ae 0x1bd41018979008e 0xb6c0e88459101a 0x52e4bc804703de) (w 0x1bbc0d2cb4d1589 0x59c0f7c19b0d96 0x11c3e9877908b3 0x14d61d389790296)))) (q (q (q (w 0xf5417c81170299 0xd3457085e31d36 0x11dc49680df0fc2 0x8041508c8308e2) (w 0x157c1888e11045e 0x237c29a836314be 0x1f4c23d87790f56 0xe9c4bc80470296)) (q (w 0x11641b345358512 0x36b429a44598ef2 0x52c02387d308b2 0x362229ac3a712f2) (w 0x14d416a856583a2 0xe9c4bc814b1b72 0x179c17587d08a6b 0xf0c23387df0f9e))) (q (q (w 0x31d415d89b30a1e 0x269c274822f1496 0x68c1b183670892 0x11c0a587d30a6a) (w 0xd8a0a5c3a712f2 0x68c1d3ccad0792 0x189430f87d30fc2 0x292a1e1c8df0fba)) (q (w 0x9fc0d183670af2 0xe9e46f83a684ff 0xaf422080c301b9 0x307a061c5c9067a) (w 0x17a06ec27b04ea 0x64c67e405f811a 0x17e46f813100be 0x2fd435787230fc9))))) (q (q (q (q (w 0x3ec38f877f0da2 0x25e410e8e5b00be 0xd0460f81e103ce 0x67406180dd06c2) (w 0x25bc2ba8b3b074e 0xb5c01583c304fe 0x27c0a588df05aa 0x14c42b9864080bf)) (q (w 0x25bc15a8aa70762 0x52c02f84e90346 0xd0413a83608187 0x237c061895281bb) (w 0x13a40d1896f01ba 0xbe2061c14b00be 0xa2430887891182 0xc4402f84e9032e))) (q (q (w 0x52c061827b06c2 0x1b445e28bf48263 0xc4409886250efe 0x65c061827b06c2) (w 0x17c14484e90346 0x17e0a58611013e 0x7444bc82f5094d 0x30e16d82d70512)) (q (w 0x30c2ba84590fa5 0x25e41b083110686 0x17c16d81e103f2 0x3622061c14b0c4a) (w 0x321434841319b72 0xedc24f825d0b06 0x4c039892d07ba 0x13846248ce9094e)))) (q (q (q (w 0x4340e381c308ce 0x4340988575034e 0x16641a186050c06 0x79c4bc855f06c2) (w 0x7440f081e503f2 0x1ce061814b00be 0x64e64185291ca1 0x1de436584b70ddd)) (q (w 0x59c1a18193043b 0x320c100836706c2 0x30c07080731752 0x64c5d44073838a) (w 0x69a061c1c505b6 0x1bfa0c9c10d1892 0x64c07d87ef0e46 0x1b643c4810d0d6e))) (q (q (w 0xb5c14489b48327 0xd8418883430326 0x7940fc89790abe 0x15d441680c303c2) (w 0x17c03987dd0f12 0xd840cd834c80e7 0x7140f081f90abe 0x12f43c440c38386)) (q (w 0x64e0b384f70c3e 0x25e40c985750439 0x59c0cd834d0c9a 0xb6c07081c50386) (w 0x1cc0a5896f0186 0x137c3ee419380be 0x1f1420287d6843b 0x1f342028e9a84ff))))))) (q (q (q (q (q (q (w 0x11c410e827f0c3e 0x1cc4b781931116 0x1ce0e381c50296 0x64e349825f12f1) (w 0x9fe16d80e1096d 0x66c3e3881d0dfd 0xd8215ec16712de 0x359c5c4834111ce)) (q (w 0x15e452f82bd14d2 0x17c0a587dd0afa 0x38dc5c442bd80e6 0xbe653482f58af2) (w 0x2df43ed85731711 0xd8411f8ad70416 0x31d46dc8341169a 0x25e453482f90ef2))) (q (q (w 0x367217cc07300be 0x2e9463a83c38b92 0x1c60f8ba887bb 0x15dc2be83dc8883) (w 0x10e217cc07305f2 0xa646b882d50762 0x1c0c03d80948533 0x25e452f81670336)) (q (w 0x25bc10e86970afa 0x1cc15e861f05f2 0xd8a02fc14b00be 0x2b142964073918e) (w 0x52e48b8836812b 0x2560b180951945 0x7ba15ec56f00bd 0x31d20f7c1670346)))) (q (q (q (w 0xd8c1b382fd04ee 0x25e402f81ef10f6 0x11a0f7c2bd0ef2 0xaf40f787d304de) (w 0x17c2b8805f12f2 0x2bcc0cb8a5c80bf 0x15cc52541ef8676 0xaf65ee8297180a)) (q (w 0x15dc2be864d07b9 0x56a17cc05f065e 0x203c14485bb0bca 0x202440586c111da) (w 0x15e42ba8c131496 0xcbc02383610fa6 0x56e17c897900be 0x2fa4521887d056d))) (q (q (w 0xbc46c823113fe 0x7c16d8c9903f2 0x1f4c15bc5791496 0xcbc1b088a30f6e) (w 0x1f1415b43dd80be 0xd841ee86250fba 0xcbc45182f902b6 0x31640a2415b80be)) (q (w 0x5161b08e551826 0x25a405c845707b5 0x13c16b82d50aa2 0x202433781450656) (w 0x203446f8579180a 0x20442ba880b0bbe 0x1f4c4b78979008e 0x56c4b78979008e))))) (q (q (q (q (w 0x7a446e42b780be 0x308402782d503c2 0x17c0ad88df056e 0x9141828c4882b7) (w 0x7a460f832906c2 0xe8c00f82d503c2 0x17c122c8df1842 0x144c21c42b782b6)) (q (w 0xb5400f82da85f3 0x18542888d92860b 0x8a4170813087b7 0xf6c64c8b9b0462) (w 0x68c15b8979003e 0xc140e8815b05a6 0xcbc2a842e180be 0x15d42bc8c050ebe))) (q (q (w 0x25e4170889f0262 0x56c16981a3056e 0xb8602f830503a2 0x33a40638575144d) (w 0xb5c2338c490262 0x744170829f1876 0xb4c23d81a3060a 0x17c0ad82b712f2)) (q (w 0x1f3c137844e8263 0x339c22b85df1892 0x1f844b487db0fb2 0x15bc5bd856b0ada) (w 0x100402782d7187e 0x4c4596830511be 0x22cc602415b80be 0x277c60f83290ad6)))) (q (q (q (w 0xc145968c3f02b6 0x17e098805f11be 0xb5a098c56f0fc1 0x1f642e987cf08ae) (w 0x15b45bd896907d2 0x56e2b7805f053e 0x56c2ef8b430fc1 0x15bc5bd856b0fb6)) (q (w 0x10bc07d845c82b7 0x8ac4be426f8732 0x220c377422b83ea 0x2b744bc42b78d96) (w 0x6e41bb896885c3 0x30dc4be8399836a 0x8ac66b896887b7 0x390400581f50196))) (q (q (w 0x45c15b87928197 0xcdc14f83351206 0x270a15bc05f0392 0x38415b857d0af2) (w 0x236215bc29f0386 0x231c2b18b730cc6 0x18621eec1c50576 0x2a5221cc0cb053e)) (q (w 0x10e4095834f1cb6 0x56c72082b700be 0x57a21cc29f07ba 0x15145a1866f0aea) (w 0x38402f812b069e 0x45c14f83dd056e 0x57e720843901f2 0x1a742be817305c1)))))) (q (q (q (q (q (w 0x1c44333864f0e2e 0x21c21c80f902be 0x3904065815b00be 0x241c340415f8622) (w 0x20ec65383590dd2 0x116c1f58409080a 0xb8607080870202 0x13fc17080f919f5)) (q (w 0x15fc4b485b30876 0x268c10b866f12f2 0xe6402a805d001e 0x32c02f815f1292) (w 0xa7c0ad8e410622 0x15e469c8c7480ab 0xadc14f83dd00aa 0xf6a02acc3b1c82))) (q (q (w 0x390402a82871876 0x1760e48b6c80ab 0x1a420adc1a90169 0x96c12c882d191e) (w 0x794182415f8f82 0x2bc01a81a8856f 0x86416b42e18162 0x34f461b875f07bb)) (q (w 0xccc1c244398392 0xcbc1c244398872 0x57c663805488b3 0x16cc21d86030dfa) (w 0x7e40f381fd0cde 0x1e846368a9503a2 0x25e41c2832f066e 0x57e21c88171a7a)))) (q (q (q (w 0x78463683370709 0x57c21c8d3d152a 0x57c1ee8c3682bf 0x27b43d041fd9a7a) (w 0x202a1eec6b5022e 0xf7402383631b0a 0x1bf407e80f70fda 0x280c308897d07b6)) (q (w 0x1c6a1eecd3d050e 0x10e602f83630112 0x20b4044856f0fb5 0x10e43d0886b0486) (w 0x7441038a03022e 0x25e461b83dd1286 0x1bf469e815f03fa 0x7f614383da82bf))) (q (q (w 0x7ac0fa822b043d 0x29944b4866f0372 0x5b426641f59a7a 0x30ec22c81fc8457) (w 0x8ac02a43db9a7a 0xce436787970de6 0x85c4bc83db070a 0x7f4070815f0bd6)) (q (w 0x30ec54a82d703ea 0x10440d4422b9a7a 0x33ec05580af01f2 0x281433786890876) (w 0x25e40fc81fb03ce 0xcdc6f4800d0f2e 0x1bcc3fc8333065e 0x221c029804d070a))))) (q (q (q (q (w 0x3c005822b1292 0xb5c0fe831103ea 0x34f43088c3b152a 0x57e0af85eb05da) (w 0x7d63b985ed0f41 0x23220fdc25b1b51 0x33c43fa415f82be 0x39bc2f58e728457)) (q (w 0x2a0404343db899e 0x7060e0808687bb 0x131221cc19d1b7d 0x6642c7443b8712) (w 0xe2e1c58a0688b3 0x112222dc1730d7d 0x228c221444985a6 0x127e5f68a508887))) (q (q (w 0x21a175c5cf05d5 0x17545d642c98592 0x12ee31384ba897b 0x384a240c1750901) (w 0x189c65744c5843a 0x3560c880d489bf 0x34a17fc76705fd 0x2a440aa40d3870a)) (q (w 0x13a61768a1e82ab 0xd6227bc61314fd 0xb6a1acc351010e 0x14a40f3857906e6) (w 0xdfe1bf838a86e7 0x1daa1c5c3a70891 0x2244bc43a7951e 0x144e294866e8a23)))) (q (q (q (w 0x14b63d985eb0f81 0x14d619b83331831 0xe3430583d716f9 0x16f429485270a6a) (w 0x229433784371906 0xe1469e8377116a 0xe1469e88731192 0x1db45b38762886f)) (q (w 0x160e0448ac48abf 0x32b404f816717ea 0x7bc368805f14d2 0x93c43188b68b0b) (w 0x14de29b86cc8b1f 0x130c1f38c5d0fc5 0x16564a289788987 0x57e0af829f1191))) (q (q (w 0x168e346807d1665 0x169e19788a31411 0x1a1c3bd819f18dd 0x74418245af8fc6) (w 0x93c47382411712 0xd045d2836112f2 0x1a5a2ecc1c30392 0x68c35d87030fe2)) (q (w 0x189402f881108f6 0x201c2ec85e58c3e 0x132c33945d98a02 0x59c02f83f717ee) (w 0xa0a265c1a308f6 0x326461f81f91b86 0x237c1828b9b065e 0x53e0e2814e8bf3))))))))) (q (q (q (q (q (q (q (q (w 0x132e02f84cb0991 0x2e6c0fc82490505 0x2fec26445fb860a 0x180e312805f07be) (w 0x132c301819d0695 0xd2e223862502ce 0x32b4473814f0881 0x237c1a582d306ce)) (q (w 0x1664039434b8a02 0xb4c1b1888b0576 0x14042ec834b0bca 0x2c4c4bc4441826e) (w 0x222c127864300e6 0x237c169836306ce 0x59c5e144cb826e 0x20ac23d86bb0996))) (q (q (w 0x110430f86251022 0x17660f089788997 0x34a22f2c16702c5 0x1bec301c5291906) (w 0x179230cc5f91666 0x17e430186b301d2 0x180a2f2c4470c32 0x179423d88090bf6)) (q (w 0x180a2f2c13f0c4a 0x68c13d88091736 0x1796312813f0bca 0x11fc2b98acd0c1d) (w 0x17ee0d1819d16f2 0x149c2fd857b14d1 0x1724553833d1622 0x149e22385e5038a)))) (q (q (q (w 0x4fc0a7c603029d 0x17ee1b385e5995a 0x1104265852705a6 0x26ec58983048883) (w 0x25e456b824f16fa 0x3741a08ba506c2 0x132e22081c30392 0x204423d8bc30d75)) (q (w 0x110440381670996 0x1652220c61f0c4a 0x132e18281d1048a 0x24b2293cc171359) (w 0x1fcc2fc8595881a 0xbe22fcc8df0f5e 0x132c0d342f98756 0x119c2fc43ab813e))) (q (q (w 0xaf464d44cb8346 0x2e6c06e827b04e2 0xeac265896f0d16 0x1f921d5c61f0c4a) (w 0xeac23d84cb88de 0x2b1437a43ab8c4a 0xeac0b386250efe 0x1bc22fcc1370882)) (q (w 0x59c233877b158a 0x17e409b84410756 0x884126857e8757 0x24b40018be906fe) (w 0x3242de85631892 0xf7c16a82db1752 0x4fc30188df00be 0x8861b0834117ba))))) (q (q (q (q (w 0x179440884670fe5 0xb4c2f2c367100e 0x187c31284410756 0x187c31285e48757) (w 0x3745a589788883 0x17622f2c05f174a 0xf7c0d18221169a 0xb6a2fcc14f00be)) (q (w 0x784338860f9c92 0x1bd404487470cd2 0x144230cc05f0bf2 0x15cc4e9862904e2) (w 0x2f740b3805f07be 0x179430c813f1622 0x1bc403e86868a23 0x17c28881a308ce))) (q (q (w 0x68c73187028a23 0x110428886199022 0x110630f862500be 0x25e4288c57b1621) (w 0x68c2fc8b4d0b46 0x19a22d1c05f07be 0x15ec09f866f1c72 0x15dc0ce827117ba)) (q (w 0x22403e87470d16 0x17942d186f500be 0x25e22d1c05f0c32 0x1cc15d8beb1b66) (w 0xd8c40385fb1116 0x17c22084470b46 0xaf2220c61f0c4a 0x7e460d85a71232)))) (q (q (q (w 0x18645cd832f0bca 0xeac220830505a6 0x237c02f86250c3e 0x1fc34943ab826e) (w 0x2e6c4bc82bd122a 0x1bfa220c05f0366 0x183a2d1c05f00fa 0x4fc337866903c2)) (q (w 0x9c45ee85f98af6 0x1bfc04489790aee 0x11042d1869301ba 0x15dc2fc444180be) (w 0xa45bc45a3974a 0x15fc724853d13de 0xf7c16d8ba90b7a 0x1bfa2fcc60300be))) (q (q (w 0x1e242208167158a 0x23ec4bc460f8756 0xc140d98b9b03a2 0x11061d584410c1e) (w 0x1a4c03e81671b91 0x183e37f805f0346 0x113612782670899 0x4dc220860f12dd)) (q (w 0x22437f44418756 0x7445f589790482 0x17ec44580730576 0xd8c1b38807049e) (w 0x4dc1d5844105a6 0x187c36c413780be 0x25bc69583ab8dba 0x201c0fc85fb027e)))))) (q (q (q (q (q (w 0x110609b82d306ce 0x183e2e48beb14d1 0x1b541a584670d99 0x19d403e813f03ce) (w 0x1b7430786bd00be 0x68c30f81370336 0x35e44bc434b8882 0xd2c1a08ba506c2)) (q (w 0x17c0cd86bd0dba 0x187c22081d1026e 0x7e4226813e8697 0x1bd41b0807d089b) (w 0x2cec30783430d16 0x18941a5896f0da2 0xd2e0e8813700be 0x183c1a1844d06c1))) (q (q (w 0x1bfc349896f00fa 0xd2c36c81970336 0x4dc02f81d10882 0xd8456b8b7c8697) (w 0xd045d280dd1752 0x110618281c90386 0xb6c09f810d0bf1 0x113618284410bf6)) (q (w 0x7bc3688b670db1 0x59c09b805f089a 0xc144b784410bf6 0x71428841ef8696) (w 0x7bc2fcc5a30a23 0x7be1a5830512de 0x17ec0b385090d79 0x14bc22085550cea)))) (q (q (q (w 0xc1416a813700be 0x7bc1a582db01c2 0x183e03f8c648bf7 0x187c34b87f31056) (w 0x1fbc5d088268c33 0x186630c86930fd2 0x25e423385ab06e6 0x17c1008ae30bb6)) (q (w 0x11241b384cf05aa 0xeac6958ba90336 0xc140f781370bf6 0x201c09f434b8696) (w 0xeac0cd8d2b0696 0x4de09b81ef0bf6 0x17c09b8089083d 0x27ac5f5897908ce))) (q (q (w 0x26cc03985990a1e 0xd9c117813f0576 0x27ac6e0824106c6 0x2fac4bc85990a1e) (w 0x1cc0e889b30576 0x93c1b1822f027e 0x113a0f7c2d306ce 0x20d43f788270bc6)) (q (w 0x5c4147434b8f12 0x1acc3fd8b470df6 0x11ec227882b0d1e 0xa3c2d786f0851f) (w 0xdcc1a589a710fe 0xb5410085db0b56 0x119c1b381f918b2 0x17c09b82d303de))))) (q (q (q (q (w 0x1e14307877a851f 0xdcc1a5828f0cfe 0x119c16a85db0b56 0x7e462c820112f2) (w 0xd9c0f789a715c6 0x7be09b805f05a6 0x113c36a827f0df5 0xb54144887f139e)) (q (w 0x68c0b381370186 0x30e0f784670336 0x21fc4e7844f10c1 0x8ec06189c30512) (w 0x119c0cd8167026e 0x12dc37840c383de 0xa3e430844f0d9a 0x4dc061897919ba))) (q (q (w 0x7bc233819b02ce 0x1a6452786728187 0x1bca1a5cc7b01d2 0xd2c37d870309ea) (w 0x38416b8289139e 0x11ec09b84670186 0x17c0f7819b0346 0x119c65185088187)) (q (w 0x17c061867f0dce 0x7bc0d1816708f6 0x7bc6a2805e8187 0x32742b98c568697) (w 0xd2c1fb80c30e06 0x368c02f434b80be 0x17c0cd81670a6e 0x12de2688b1e883f)))) (q (q (q (w 0x7bc233841f0695 0x25e423380948697 0x66c0d1816708f6 0x17c0f786e700fa) (w 0xd2c373807d096e 0x17c06181ef02ce 0x7ac0d289788697 0x19d433f8bf504fe)) (q (w 0x17c1ef80c30696 0x66c0d18167099e 0x15944bc40c383de 0x68c061830503d6) (w 0x69602f83df03de 0x29541b08329027d 0x7bc12781a483df 0x696061830503ce))) (q (q (w 0x69406182450289 0xb5c0658c48828b 0xca461f804f0aa2 0xc140d281450656) (w 0x13a2061c8df0186 0x25e423384a71aca 0x4fc0e88e5b03c2 0x2e6c1a081a30442)) (q (w 0x4dc1b0836717ba 0x2e945c441458186 0x239c0a78b11027e 0x2e942938a8a834b) (w 0x7e42e4813f1afa 0x5140d283050b32 0x516061852f11be 0x68c0d2cad708e9))))))) (q (q (q (q (q (q (w 0xb4c19781f903d6 0x8860a280c3060a 0x93c1ef81a31b11 0x297a122c05f12f2) (w 0x7440f682450716 0x30c110814f028a 0x11042aa8282848b 0x8840a7824505aa)) (q (w 0x144409f42458186 0x8840a78245174a 0x180c09f42218186 0xd845ee8b9b0682) (w 0x30e06181450442 0x5163458839165d 0x396c40485e901b5 0x4dc4bc844d008e))) (q (q (w 0xd0409f86030186 0x168c5cd8bdd06c2 0x1dfa06dcbdd1736 0x17e44bc80470b0a) (w 0x902110c0c3026e 0x4fc22681d10bca 0x53c2fc89790442 0x53e06d824f0186)) (q (w 0x30dc09b804700a1 0x92415e8d7d065e 0xc140fc88df0186 0x1d12028c14f01b6) (w 0x19ec3a686e31332 0x37402f80510e8e 0x33c28b845d0ae6 0x2a2c09f82311486)))) (q (q (q (w 0x1d0400f832f186e 0x30c12482bd1afa 0x36c18281f911be 0x5541df4051829e) (w 0x290c028857f155e 0x35f409f8c370462 0xcbc0fc8249057a 0xf7c06d814f060a)) (q (w 0x2d1a028c8df00be 0x11743bf87e50ba6 0xbc53c85ad05a2 0x7240e185511386) (w 0x11c4048811101a 0x4dc0618051179a 0x30ac30a402f8b32 0xd32067c0511386))) (q (q (w 0x32c0b3877f14fa 0xd841b387210dea 0x7140fc81e50aa2 0x11c02f802f019e) (w 0x4dc0618051179a 0x30c5e680470fea 0x1124653402f826e 0x1bd407b84cd02ce)) (q (w 0xb5416d80e11632 0x11c3db805f005e 0xbe0618137179a 0x2d3c34581970891) (w 0x342c36885731016 0xc14144877f0dea 0x2044406805f05aa 0x30c09b8bcd008e))))) (q (q (q (q (w 0x36e01780cf80a2 0x11743f285e7168d 0xa746c9877f05f2 0x204440682d10542) (w 0x30c09b8bcd008e 0xf2206eca7300a2 0x5a41b186d10676 0x80c0b188df02ce)) (q (w 0x3cc35786f50112 0x1c8406e82d701c2 0xbc06d81d103da 0x17c5e68047101a) (w 0x15dc017c0c3026e 0x37651e85da81b7 0x14436b86690572 0xc1416a802f0af6))) (q (q (w 0x7e65938360829f 0x237c5f480db1562 0x15ec0a78299060a 0xc140fc40db805e) (w 0x80e1338b8683f3 0x13b404c81970cd5 0x80c1b381f902ce 0x1c84444866707e6)) (q (w 0xa6406d857719fa 0xb5416d80c9029e 0x15ec028805f07be 0x19aa064c02f0186) (w 0x1c8444486671852 0x3084445816719ce 0x17c14c813f1a9e 0x3240f481e100a2)))) (q (q (q (w 0xbc061857b0cde 0x1544660859881b7 0x324017857b01b6 0xbe017857700a2) (w 0x1bd402f80c31b95 0x2fc2064c0c30efe 0xf7c16b83a116a2 0x1344017800300be)) (q (w 0xf7c5168eb10986 0x4dc0648047179a 0x36e02f807d0186 0x32406d8d171cf9) (w 0x135a06dc051026e 0x36c028813713ca 0x17c1ef80c9145a 0x11c5a68b308193))) (q (q (w 0x4dc02f83df179a 0x32418281d10186 0x4fc619809681b7 0x85c1d18c2103c2) (w 0xb4c01788df01b6 0x25e06483050186 0x2fd42a88d751c81 0x2f3446c8047038a)) (q (w 0xc028813700be 0x30c182809f005e 0x7ba064c09705a6 0xc1406481e104e2) (w 0x213c46540c9812e 0x92c0318113015e 0xaec36b813f0b7e 0x14446f859903c2)))))) (q (q (q (q (q (w 0xbc04580c90006 0xd9c0ce819706c2 0xd32031c09704e2 0x18c463824d0422) (w 0x22c1b08367032e 0x25c017805104e2 0x42c5fa40638192 0xb6c22480e1032e)) (q (w 0x2412057c77f013e 0x23644d681c50386 0x18c5e68047015e 0x30c09b80970192) (w 0x146017800300a2 0x18e00182491359 0x1fc63284cb194d 0x11c406868b1012))) (q (q (w 0x11240398ad9179a 0x59c1b3806305aa 0x4dc46f805f00a2 0xbc005800f0186) (w 0x11240b380ae80a3 0x33c0284063860a 0x512039c0510af6 0x11c406805f03a2)) (q (w 0x14403981eb179a 0x17a04bc0c3026e 0x2f3402381d11b8a 0x30c028807303d6) (w 0x160c37a40af826e 0x4640b240c982ce 0x3241b340cf8112 0x1dfc02f80af049e)))) (q (q (q (w 0x79c04b8e3d0da2 0x237c017800b0006 0x1cc0f58bcd008e 0xbe09b80c300a2) (w 0xbc0f7824f1b89 0x79c0f58bcd008e 0x30c028807303a2 0x1672017c05f026e)) (q (w 0xeb42b685691496 0x14601784010706 0x93c1b08e1f1565 0x115c37a8073998e) (w 0x176c21f805108fe 0x17c11d8ab5021a 0xc140e8856b187e 0x2cb402782d705a6))) (q (q (w 0x25e46f802f0802 0x1c0a057c571005d 0x25c023862100e6 0x10fc23f8457179a) (w 0x2ad408685db00a2 0x74402782d7015e 0x2cb41698c3f0ad6 0x100446f805f060a)) (q (w 0x15ac0174051805e 0x1cc479883080e7 0xbc200878d1b66 0x1dfa04bc05f00a2) (w 0x11a061c6f51a22 0x30c40540478c42 0x74404b804700be 0x292a04bc07300a2))))) (q (q (q (q (w 0x163a061c02f0ada 0x160470883611b66 0x11c418878d00be 0x30aa064c02f0802) (w 0x36e017827704fa 0x36c1b083111369 0x1cc41880c90217 0xbc20080470f1a)) (q (w 0x25c16a828900a2 0xb54144810a808f 0x11c04b80510efe 0x1cc7088dba80e7) (w 0x1a2c03f80510efe 0x17c023809700c6 0x1442b5880a80a3 0xbc506802f008e))) (q (q (w 0x1460d18a9a808f 0xd9c11782fd027d 0x18e017836310f6 0x1ce01782730185) (w 0x119c14784cd0dcd 0xf41688b991b82 0x59c200805f01c2 0x9dc09f819b0382)) (q (w 0x18c139897904fa 0x1cc06d802f008e 0x9cc4bc8b4d1a5e 0x14402f83df049e) (w 0x1bc201ec02f008e 0x25ec04a80738ba6 0x1ce03986fa812b 0xf7c5a680951cbd)))) (q (q (q (w 0x17c057897910fe 0x59c028847b0802 0x11c031819b0382 0x2cb40274051805e) (w 0x13e017840111be 0x11c027846700a1 0xd32027c02f0ada 0x26cc4b18c490196)) (q (w 0x18c0cd802f0802 0xac01e8361008e 0xf602782d705aa 0xbc01e85711569) (w 0x13c16b82d50056 0x70c05789c28057 0xbc027856d0056 0x1a44575880a8057))) (q (q (w 0x1df2017c9b51062 0xbc3bf878d10a6 0xf669e806a805f 0x11e2e983af0f09) (w 0x13e3ec83c50d65 0x1466f88d210d5d 0x1dc202fcaef12a5 0x39c3b040638bc2)) (q (w 0x123c26940958d5a 0x2be19c89f6812f 0x1bbc3e881270ef1 0x32609384348187) (w 0x181a06dc1590f11 0x1754425410b94a6 0x1fd440487630efe 0x44e752868e821b)))))))) (q (q (q (q (q (w 0x4de21782a30b71 0x1b9209fc9a51d7d 0x1bd20a2c6fb1d5a 0x3a24415414f84f2) (w 0x7be7198e7083d7 0x33fc4f7823512a5 0x2fc3e941f9916a 0x17543c240bf8fea)) (q (w 0x3a4436a42118eaa 0x33fc11a89ee842f 0x8c622d86ae8443 0x130211ac3191985) (w 0x9163cb86a501ce 0x37ea124c9251021 0x17840a240f581ea 0x1d8a0a2c6f30e06))) (q (q (w 0x331437a42318462 0x9e624787e08497 0x9fe3ae8b2b0d51 0xa0e37f80890fb9) (w 0xa3e3fa85e11021 0x8d604382350f31 0x1f4214cc5c510f1 0x15242e1427984f2)) (q (w 0x8ac5b38cf68577 0x33fc1c242bd88ce 0x1a41b142d18066 0x1a630882d10916) (w 0x2154171846f12b9 0xa7c55f8d6f07b6 0x8ac4648033086e 0xcbc03442d188ce)))) (q (q (q (w 0xaf2034c3851192 0x8ac1ed82d11922 0x8ac4b2806908ce 0x11ac572406988ce) (w 0x2dec2b7842b0052 0x1a6019838500d2 0xaf665389db161d 0x3be077802b0075)) (q (w 0xb463fc85ef0f05 0x25e46c584e50fcd 0x15dc2368b451bce 0x232430b82d38056) (w 0x2c5c23642f98066 0xbf60e289b30a62 0xb4453d82f90691 0x232417e85bd0ac6))) (q (q (w 0x380217cc0331cae 0xbe41a5cabb13ce 0x122c2f787f50d9e 0xb444478a7b1192) (w 0xbe601985bd0ac6 0x232401985bd0695 0xd3627289368697 0x1dfc1a582d30691)) (q (w 0x185c17e82f90d8a 0x29ec4648e570916 0x16f42b182d1111e 0x10f40ed42d38066) (w 0xb4453d888f05a6 0xb4601985bd0ac6 0xcc16883b11905 0x1e8c1f9879285a3))))) (q (q (q (q (w 0xb46168887e85a7 0xc217cc3f30f11 0x38e2018c5c113d6 0x2a8c550892d0a7a) (w 0x155c2de8563112a 0xcc43f89ef1192 0xec417e434985a2 0x154c1a489ab1366)) (q (w 0x27bc67f88951192 0xcc168887f0442 0x1c0088df885a3 0xfc467142fd801a) (w 0x2cca1a4ce7d07a2 0x1512136c26904da 0x35821a5c32f0672 0x28ec2b3438b8aee))) (q (q (w 0x1514255860d0ae2 0xd2c2bb8cd30466 0x1be431943a182ce 0x24c68643a38dda) (w 0x2bdc6bf883d0166 0x4a406b80af1c6a 0x15dc2c686f9000a 0x1692049c6ed0672)) (q (w 0x2e4c0f1854d10e2 0x15dc049864f011e 0x21c6bb83390b1a 0xe413686ed0df2) (w 0x59c0e183a10746 0x1bf2049c26d1736 0x15b437f80af8d56 0x1bc444c844f0df6)))) (w 0x1c0c6fd80f51aa6 0x35dc00580870072 0x22c327816715c6 0x45c577011e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241320050),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,133049497895026),(12,16949685328359529442341665865445228578),(13,1012658830855564870146263875615),(14,62870636630567371377090700),(15,102816619585687),(20,133605495595214),(21,1581239),(23,41875428505725462450766629659897880608),(24,133606435209397),(25,1982587),(29,14362787926),(30,8929278100447098306656),(31,900811744359817350),(35,76170813101868127225569312),(36,65427452166176),(39,569514683359254693258908262431),(40,1008892088638775327),(42,133603213631566),(43,8928800651257706111055),(44,58033051563499017048899616),(45,138553498247198),(46,9335142475223409205418),(47,9335079442970366541992),(49,1135007169910628406),(51,9298239982621621100591),(52,15705235579),(53,8929260082743611441248),(56,31738066265497961972989986),(57,126458199466014),(58,8892357587952868016288),(64,66498631664601462463430801),(67,1572993),(69,41875225560306164481763488004804190238),(73,626454183802085492401566392350),(74,819738701105192983),(75,37782879903088132489699359),(77,117659958960218),(82,16241279009),(84,62871263855890825760309384),(87,1053911040201203742),(92,68727664984177),(94,282270278373146871828672757766),(95,8634085146068741914638),(96,360331405865246737),(97,113262180548635),(100,36876185511350615042121759),(101,133603213631635),(103,2914851301864727879702),(105,623994323983012554901987754010),(106,544756488992145071750031548561),(109,594267438040075155719097417759),(110,134156526600360),(118,8412728728487013326993),(119,14362820694),(130,1080990368768385136),(131,133056611483762),(132,1925166),(133,139104597278893),(134,8486511182489720979552),(135,1080987069696835665),(136,9298167922280885215325),(137,1035927979517992976),(141,56220363535608104033181718),(143,117570471193471488694116358),(144,355825057190502431),(145,73446855664506345412321311),(146,122407096840658888262115334),(150,102265051635847),(152,138554639351886),(153,132496453001231),(154,508960089508945952),(155,1094498968694907027),(156,12886179873),(157,123159665287320),(159,76169189382993650471133209),(160,107212048482320),(161,123707944304673),(162,1135033562149421086),(165,1135040162104877170),(167,138553498542110),(168,1089994269488513120),(170,8929287110392716681355),(172,3357663238224448061471),(173,4543774792309250191219802957250696),(174,1089988771393232974),(175,133606367748219),(176,17594266632206),(177,17594266599438),(178,17044175241230),(190,85772108693537),(195,8855446047466539458593),(199,139104530219218),(201,72541969292395322546577434),(207,14362001441),(210,5132043908951743726118014855422096),(215,2028404386284037923462673126735878),(216,194621209362531),(217,1080966727188471920),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,123158188392481),(223,873793445264703622),(224,132506251960449),(231,107214464712872),(234,2089335797133173826439968242941962),(237,9335151502765642449052),(239,72846193360510444545245341),(245,1135033562149388407),(247,569507428808289400993008443424),(248,132506251698290),(250,1053947878404218944),(252,76473524235190092762087592),(253,72544183090809514660061227),(254,8965964399369407094918),(257,878308042290372783),(262,2170465435547780508135207559380998),(264,1035930181091385402),(267,1035927980323299356),(268,8965959893570219761815),(270,1135039061318180942),(271,1053937981860438154),(272,139104530170029),(273,1053944579064422538),(274,508950193299922958),(275,7383104141735320859482716518301739),(277,128657893843040),(280,67706561197861988341112846),(281,123158188458017),(282,554655170651310261786093281305),(283,1089998668676251814),(290,475414917845687994584991531039),(292,76170591209447962200899616),(293,1008919572671488015),(297,1026944424931246237),(303,211686776753045521),(304,16241393751),(305,1139544309005426861),(310,810745251450986526),(311,8966158069548157690003),(316,1135020362305347662),(319,510086307918688286936800813088),(321,1080977167783157775),(322,1080969475564880016),(323,1094478076094898315),(325,562982392705753130),(327,138553498493024),(330,7084031653450363699214),(332,1139544311152943261),(338,837769598330101906),(339,1089973376620331187),(340,1089971177462849682),(341,810742502202245148),(342,265742616665235481),(343,58033051509449222906961949),(347,102816619503751),(349,8744265651027836411951),(350,1008912431550955553),(352,35968457975834282608156703),(354,8412728721889943617693),(356,68009973402059636387094657),(360,1523835),(361,8855365002463449587776),(368,4543774792309250191215954465226887),(373,70376462442583),(375,304567404733485990960005644319),(378,76472195880441959140409512),(380,8855274878243026100282),(382,8412553066109837049979),(383,68009899592553247575490614),(384,1094498968627798199),(386,12550856870),(403,16241393782),(420,1010197762295234404173017006112),(421,1139514622124163105),(422,8597205120342162858031),(425,851243555451494426),(426,4612194960923368480800),(428,35738154827808),(441,127008761110697),(442,125359158288584),(445,14647165200672710262850),(446,8892357587951122882713),(447,1139544861915750605),(448,581027579957010502),(450,16913350779),(453,11745058846),(456,15705383139),(459,995362593965752394),(460,73449143448125039587704966),(461,968389382498336903),(462,131956428775454),(463,963883583378350214),(466,108807677701377810869059622),(467,1135035761172635702),(468,126458200121478),(469,1135039057962737692),(471,76170813101831291438325792),(474,1067478470845194434),(478,4353823444802960932889),(479,121509860958346),(480,128656552321162),(481,1139542662825124021),(483,36876480659243698424832029),(488,70375254392864),(493,1053947874176147489),(494,133049564938337),(497,481935193277063238),(498,43985767317518),(499,43985767284750),(500,12885901430),(506,783669768019501082),(512,16980517057),(514,8412728724089973891266),(515,3357699267022003896351),(516,8412670175645416308881),(517,1085491220020060320),(518,1139534414541709485),(519,1089997568023724154),(520,8412728724089973784721),(521,67706266013937359898664998),(523,76472970819354333076275345),(524,117659959230487),(528,1008912432088178718),(532,12470512451469814947858),(536,117661972979858),(537,1089989321216409735),(539,15704932475),(540,869298093518168209),(541,9335147007963584798933),(545,9335115465721481019580),(546,1035883993750577169),(549,4390716941745265041422),(551,70376932302935),(552,837755294745616406),(553,581020982618742806),(556,8301958157414907936913),(559,1026944424528675010),(561,70730425237371955458736175),(562,549489187821797402),(566,1139544312159985846),(569,121504625598496),(576,38689980096168726517506073),(577,549489738181656650),(578,4868253717377428188883566316748847),(579,76171182140358783877128334),(580,53332488495136),(589,133056612008054),(591,8855401027965893673072),(594,9335147007963584495793),(598,1013430876330533009),(600,355810211233259546),(601,62128916791313),(602,138553499295900),(605,4169256924873861881881),(606,463901001544753174),(607,139101174235293),(610,623994323983012571395333406780),(611,517963990765395993),(612,463918595744325646),(614,355810211233259542),(616,83015275634702),(617,3948017612972643278879),(618,7158178969948368552070),(619,576514084792041504),(620,70376932171831),(623,1040393640692121632),(631,16242229475),(632,16242262243),(633,1035951069798907937),(635,596756619291345008390839214096),(641,76473265967241366862971018),(644,355801964828868625),(649,128658498674857),(654,508966138433773641),(656,4280162589091381600311),(657,4501523500931586908202),(658,117655731068958),(661,139104395558942),(662,15705071739),(664,1080992019110232232),(665,4501415414540529909789),(666,1139535512979595432),(673,70376462540859),(674,105563586494497),(675,71335294344902334478671910),(680,9298249016216269521063),(687,8855446061757975937056),(689,16376553667),(691,1080994218401956012),(710,846779546028187787),(713,106114483200145),(714,9335079445720152367277),(715,8412557569709464420508),(716,134156526600359),(717,130307833077937),(723,9334921798841533825192),(724,36876591452328370083913778),(731,69520097636370898410143791),(737,4169450602749730758703),(739,869282699550007326),(741,123708011577497),(748,100616656707630),(750,1080966172666748955),(755,16241320023),(761,1094478075692204180),(763,355820106770759697),(767,1089933784067055643),(768,58829174300702),(775,4169428079254035619857),(780,41875550215046827903602671711924379695),(781,4612194978517701885969),(782,8855473083357954695207),(785,1139544312562589917),(789,1053959972763656298),(790,806209208176656406),(791,14315123789751604543522),(792,122406174417886809864421391),(793,9335079445720152088721),(794,15089887040847405711394),(795,133049497894999),(796,14499591230488700059682),(797,14647165183078376472610),(799,3187043),(800,1139542662825083061),(802,3285347),(806,106115489980585),(807,80273610948638),(808,1085473625283199030),(809,4612235510914348630090),(810,15052993570294320398402),(811,1139540460647653546),(813,1035908187906162790),(814,3285357),(815,16241918070),(819,1080944184179867760),(823,15705358563),(824,1859759),(828,391843406298734618),(838,810742502202146832),(846,684627416971264024),(847,1026944424126046402),(853,68727396507755),(863,247715573772001294),(864,9335151511563211866289),(880,1080977166776877137),(900,819735405792378934),(902,837749804301860922),(904,864771402066083904),(907,927821796849270862),(912,1008886590141939808),(913,391845605254864921),(915,68725987041312),(916,8188248129),(918,3948067152569081397327),(919,66498631741153310279942292),(920,1008927826928795800),(922,1135006073687965820),(933,9335079445721091948704),(937,549489738181656602),(943,8633923006042299809964),(988,409875396927135769),(995,8855450571410420662287),(1012,1080951879016120401),(1027,11611144321),(1037,70376932401207),(1041,837755294745616398),(1054,125359158337730),(1055,216198623455862801),(1056,4353895526037841174575),(1057,950361788171845811),(1059,8264979067335235330075),(1060,53331683188767),(1061,70376663769147),(1062,1080943081916342302),(1064,463901001410535466),(1066,508942495779250208),(1067,1080949679992873053),(1068,70376462573655),(1069,12483256427),(1070,409860003831472142),(1071,3579078213603831308302),(1074,6862670706971515273230),(1075,123154966519841),(1076,8965991420966902775942),(1077,508942495175229478),(1078,2914833287466285522969),(1079,409860003831472150),(1081,139104530088114),(1082,117655461937174),(1083,963850593868234838),(1085,132504104542368),(1087,16912957563),(1090,9335133469124001595504),(1092,1134987379708313724),(1093,9298028310144358809756),(1094,76472970819346635488239761),(1095,9335079445721964413122),(1098,16980418780),(1099,963875885588340800),(1100,117659958960158),(1101,1135024766056366199),(1102,16376012969),(1104,14315123807345938333762),(1105,16980418748),(1107,1139516821147631770),(1109,9298239976027773534337),(1110,6752183951195412414550),(1111,14430003350),(1114,139104530219186),(1116,1049461867137515550),(1118,8892357570357997478059),(1119,1135039057694302232),(1121,1026944423119003793),(1122,138552894521368),(1124,15704998011),(1126,64685131768267484426321934),(1128,1089999759597133854),(1130,1008892084880662555),(1131,16309330130),(1132,1035923583082487942),(1133,8855279414832968810608),(1135,229),(1136,138553498763357),(1137,623992508675596551167242788890),(1138,8264988119618695200826),(1139,1139544312495521969),(1140,1035927975893524519),(1141,8855405529915917942896),(1142,16241320039),(1143,97309933518862),(1144,4722929492202868924445),(1145,481917598876090382),(1146,1008906376451637281),(1147,7121280982050149761170),(1148,8855274904080005603375),(1150,563012083009683516),(1152,4353724365610353369110),(1155,211686776753012753),(1156,4353895502947090292758),(1157,3948067134974747598862),(1158,1139544862318485724),(1159,508932599234830350),(1160,463901001410535438),(1162,869293696008462448),(1165,1139544860908855483),(1166,1080959577744744497),(1167,1080943079768596527),(1169,481939042305957930),(1170,562985691509030944),(1171,936862535503896711),(1172,1103507266723184834),(1174,125359426732226),(1175,138554908754100),(1176,7084387452663326171179),(1177,1002758937318736161087940681743),(1178,7564079388915934544008),(1180,9003105611335123452051),(1182,126455515504777),(1183,8892357587952331268290),(1184,100616656568455),(1185,1094477526070509718),(1188,1094477526070542490),(1191,123709823721632),(1193,1026919683100868776),(1194,53199119357155448965939336),(1195,138551351009344),(1196,76473561164692741804105885),(1197,927847080649941007),(1199,67626475421728),(1200,6715398548333900587023),(1202,131957099815024),(1203,391830761847865369),(1204,1094498968359362743),(1205,563003285842771994),(1206,1013430876196315281),(1207,138554573062273),(1209,63228026216470),(1211,67078129066049),(1212,1425454),(1216,1026944423790395545),(1217,3948017612972643049501),(1219,134702725243050),(1222,133053390217246),(1223,531478088182710294),(1227,128648162664478),(1228,3948040130970779901969),(1232,139101174456480),(1234,1135009369000501275),(1235,106114214789265),(1237,9335147001362890719400),(1239,9335147001363830374557),(1240,54408192786748712834834463),(1241,15570804917),(1243,106115422724249),(1244,70377133752379),(1246,1008885488951754782),(1247,127005875183751),(1249,1035928531555958952),(1250,70377133752411),(1251,1139544861982597307),(1253,125358487208082),(1254,4501415414540529975325),(1256,927847086018904097),(1258,123708011675801),(1259,1022419930287661190),(1260,138554170097787),(1261,106115020071065),(1262,436899193714614286),(1264,414381199000559647),(1265,851282596369686674),(1266,138544975421470),(1267,53332488495133),(1269,133605830877365),(1270,391848903789723673),(1271,139104530301148),(1272,3948013091778883608607),(1273,37783101309053013278023727),(1276,576527830432210975),(1277,8486511180287073796192),(1278,4169446095851568226321),(1281,1094478076094898330),(1285,4722659247085215547417),(1286,1974318),(1287,8486340029209193005143),(1288,576514083986726944),(1289,576529478290464800),(1291,4501442453732627988506),(1292,292759816382890001),(1293,1099011914909532372),(1294,1089970077414260850),(1301,4759723889612741337113),(1303,123617277192009961460531234),(1305,4612167953620597465117),(1307,1728663),(1308,9298240005718076661856),(1309,123708816728209),(1312,6752183937996037775386),(1313,1139540462862344379),(1314,391843406298734606),(1318,1040449725516931207),(1323,1139544860908806301),(1328,1085473625619144864),(1334,138550679920694),(1335,15906685155),(1336,508960090381475872),(1339,1053939631262097546),(1341,9335079443521531822237),(1345,1139544311555612853),(1348,7896026202244900970510),(1349,1139516821147566234),(1350,1139544311555866836),(1353,9335146993667181863087),(1354,133603213631654),(1355,72544182690003443488702478),(1359,1139544862318362829),(1360,125358755643586),(1361,125358017364121),(1362,4501275802401184669725),(1364,1139539913106481325),(1365,139102986395829),(1366,8929070911221921120426),(1367,1090000867967975594),(1371,1139531665762648237),(1372,8486322008206566809616),(1374,563012083009585200),(1376,123160135016604),(1377,106115489833105),(1378,265729972281516046),(1379,16242073746),(1380,16376455337),(1381,106994436554917855330123818),(1384,128106997809320),(1387,8855504605810728960144),(1392,8412728729037172129949),(1393,106114617516192),(1394,9335147008512400982216),(1395,819754099772031030),(1396,16309305557),(1398,14363025554),(1400,1013430876330262673),(1401,106115020095645),(1402,1094478076094660755),(1404,70924339134486),(1405,7121294492848293650486),(1406,133605830910133),(1407,294663884419202946561789394975),(1409,127005807689782),(1413,123159731503128),(1415,123155772473377),(1416,1139542662556590248),(1417,91812442529806),(1418,1103514961828012178),(1421,133603750527158),(1423,127005875363990),(1424,8634085135073625366571),(1429,4169256924873861890073),(1430,132504104689837),(1433,98967590600734),(1434,481935193277063182),(1436,8486511180284925698087),(1438,1035941169831927838),(1439,9335079445721024839840),(1441,1139544311555645623),(1442,1139544312159944886),(1443,68727396507707),(1444,508942495175196686),(1445,79170139185167),(1446,113259361722383),(1447,4612194984014454841361),(1451,1892398),(1452,837768498281513018),(1454,98967590600794),(1455,819708464736944157),(1457,508942496047685664),(1459,62128917176352),(1463,126458199982199),(1464,1135030814645682332),(1466,73450730012249808406995078),(1467,968374537145409671),(1468,1099001469213524120),(1469,1974499),(1470,139104530301116),(1471,435806883542358030672054009992),(1472,1135040162575319229),(1473,106115422920864),(1474,9335151511563211866284),(1478,576525630670856271),(1479,1080992561818869790),(1480,6494042137350181625991),(1483,16912441374),(1485,139101174456496),(1487,139101174366381),(1488,3800421136337515962385),(1489,139104060137653),(1490,139101174358189),(1491,123160135041180),(1494,4353895502396998934550),(1495,133055269232670),(1496,355801414670401553),(1497,129204831051806),(1499,106115422748829),(1500,8892199938323725557814),(1501,8855364996965891448886),(1503,508963939007725616),(1504,7121262966551994310710),(1508,927841582420713487),(1509,106114214731921),(1513,4722929486155488034848),(1514,8929287110393790283914),(1516,1053965470590263392),(1517,100617059221639),(1519,409857804741091353),(1522,8486470661086043488339),(1523,1134992876326101017),(1526,1080949682677350433),(1527,8929093430319905046642),(1530,869283245211238416),(1535,11744690206),(1540,118209782366361),(1541,128655343706227),(1542,8412728729038178762909),(1543,123708011675793),(1544,4612194984014454849553),(1548,124806650757288),(1549,8412557571359201657000),(1550,1026919682631073959),(1553,9298240005716869087344),(1559,4612194984015327404061),(1563,1094478076094898346),(1565,133603213631623),(1567,8412557571358731853959),(1568,6457018031068129869854),(1570,9335151511560124752044),(1572,123705192759430),(1574,1080943078694838302),(1575,118210050842771),(1584,1080980472493310064),(1585,1067448780742549642),(1588,810742502202212376),(1589,76170960549679793349034042),(1590,1053941280395296874),(1591,3357663238223441420305),(1592,846779546028318867),(1593,1026919682631098536),(1594,927840490828922958),(1595,8486430115490425069607),(1596,4243233079294842822703),(1598,85214298890262),(1600,216198623187427345),(1601,16980533480),(1603,1008919573410086987),(1604,481918149437243418),(1605,517946946456313882),(1608,1695790),(1610,963853886832238615),(1611,8633913996085943459883),(1613,1008905284121591904),(1615,6419876808651683659807),(1616,4543735173391551892811294102880392),(1619,123155504037921),(1621,1035926881885814886),(1625,133055269953655),(1627,8486470663288825241750),(1628,73145325262447478772727855),(1630,4612194984015327404091),(1631,1139544311555645621),(1633,4722659249834464370713),(1635,355810761995763743),(1637,133056007389208),(1641,869298093920878737),(1644,1139516820207960209),(1647,102266326073402),(1650,100616455266439),(1653,562985691509096480),(1654,56825306493165181198278796),(1655,9335061411529963667552),(1657,8855491059272215289915),(1658,8412728714190879137937),(1659,128656685883470),(1660,355820107844632593),(1661,1094498968627724434),(1663,139104530170044),(1667,8412728722440572125337),(1668,12953452577),(1671,7600923311622351831078),(1672,3947959048583153762335),(1674,535987736466440234),(1678,1080949679992332315),(1685,123708011618461),(1686,76169927045596515364372512),(1688,8264573734020775796768),(1689,67707446794699912522235935),(1690,7600923351755667136544),(1694,16242262139),(1697,6863008500583537827867),(1700,3947895998188370518033),(1702,9335147005211651268781),(1706,508932599234945041),(1708,138554572234864),(1709,851283145185796126),(1714,133056343752823),(1715,1080962878159519856),(1717,12483256350),(1720,16309354677),(1723,123158188490785),(1725,3948040130970779901981),(1727,133053121749022),(1728,126456051982451),(1729,6862891410292029530143),(1731,76473265980772509730488508),(1733,126456320450662),(1734,1080990362393010288),(1735,1053948423999193194),(1738,1139535513248047272),(1739,9335101967019038744765),(1740,128655343706142),(1741,10469466139),(1742,9335151511563211907253),(1743,8966144558197707735208),(1744,3948017612972643278877),(1746,4612194984015662800913),(1748,8855491099955487432747),(1749,138554169581598),(1750,1080963428250927248),(1752,927843781712404495),(1755,1053968764628787306),(1758,1139539363686260893),(1767,579403090403642558215566393375),(1770,837738256677683232),(1771,1080925489730166817),(1772,9335151502765776666776),(1774,16241868923),(1776,83569393803297),(1777,1035927980054863896),(1779,102266796204086),(1783,13893058683),(1784,85772108308513),(1785,3210089279036695240729),(1786,129205099520078),(1787,7084387429021678559246),(1788,837749804301860987),(1790,132504104444049),(1791,106114214764689),(1795,83572548182049),(1796,126458199466074),(1797,1135033564296872055),(1798,134156123922601),(1804,7084207325725359611937),(1805,1080992019110355112),(1809,3209945155602215018513),(1810,1008919579114192929),(1811,869298643206905946),(1813,1035933474257379361),(1814,7600409871577010921494),(1817,4612194978517702271008),(1818,626456299680560257235109888134),(1820,76473524226181793592975512),(1821,9298212957725321977899),(1824,133603213631638),(1825,1089997567486255182),(1826,4390798024131817627662),(1830,73148498557346151113310342),(1831,9297996736012726255648),(1835,16174760059),(1836,8855473099305840435367),(1838,6641602578033477296143),(1839,8590934134),(1840,8891740514528763576351),(1842,69520318997304185065316385),(1844,864741160529649691),(1848,126456051982426),(1849,1053965470992777249),(1850,4169446081556575019022),(1854,70375254491168),(1856,878307482668359705),(1857,3357573164031870754841),(1859,123158187950113),(1865,1035941176207663182),(1866,1053968768856678506),(1868,4169401060405050335257),(1869,8412728721889943888029),(1873,1080990366620901488),(1878,70376932302903),(1882,17594266632214),(1883,83015275634714),(1885,1035951071812313184),(1888,869298093920854161),(1890,1008911882129981473),(1892,1135030265225158734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c42be83ad0839 0x22c05980ab07aa 0x9b401c80930716 0x30bc35e408b82ce) (w 0x33d437f86fd0916 0x1be42b8857701da 0x1ba404987030dda 0x22e045816715c6)) (q (w 0x37c2049cd7f1cbd 0x3d637a8233065a 0x2bc0f1c46700e5 0x15dc2b8857b0dfe) (w 0x2be1a5870301ea 0x8cc37686f91185 0x3d6057816719a6 0xd2e6bf8b77175d))) (q (q (w 0x2bc07a8cd30a89 0xcac59940af82ce 0x9c457183650652 0x23f42b886fe81eb) (w 0x1bcc37e8325092e 0x18cc381432b8aee 0x3d437486f90656 0x3d46bb86bd0dda)) (q (w 0x22a195c167015e 0x24a045c0af038a 0x24e04382970536 0x1bf41a58b8d17fd) (w 0x4a4379864f0be6 0x3d404380930612 0x16342bb8dab02ce 0xcac06c808b1ab6)))) (q (q (q (w 0x31042434093815e 0x1b411c8c710ae2 0x24c1368b33041e 0x356c2bb81670b1a) (w 0x14ea036c32b0116 0x34f446882070c02 0x32fc37786fb130e 0x19c42be857b170a)) (q (w 0x15c42bb86fd0392 0xd44aa40939ab6 0x2ccc638864f011e 0x1b42c6809304da) (w 0x2bc045832b1ab6 0x253c494403582ce 0x28ec22f406d8956 0x119c20c88748117))) (q (q (w 0x9bc33785b8811f 0x1bea049c2a1085e 0x15bc5a640af8af2 0x1a3c264868481eb) (w 0x1e443ce888e84db 0x1b4c364888e852f 0xc5c3c9429b8956 0x5dc33e43098d96)) (q (w 0x350c3b0432b8eae 0x1f442d487de8697 0x1b621c5c0330f9e 0x126a0b6c6ff02da) (w 0x15ec1fa43a18056 0x2ebc2f38d65033e 0x5741c543a18742 0x5742bc840e82bb))))) (q (q (q (q (w 0xac1448d3d0742 0x2aa408585bb08ce 0x8b4183830b022e 0xfa2085c3370c1a) (w 0x2364182415d8056 0x72c0e1892d0012 0x15e4206857d0717 0x8540aa8bd48743)) (q (w 0x55619b840d0ab2 0x10340e5800f1259 0x31c4107830b025e 0x42c25583370afe) (w 0x1f3a097c3a102aa 0x1f7c3d5845f05d6 0xe8e20681cb0fa2 0x1eba1d8c1cb0b29))) (q (q (w 0xec43d987c100ae 0x21c1d081550746 0x151426640578056 0x1cfc23480e10dda) (w 0x15c22f802b115e 0xe84097857b0746 0x103401580870396 0xe2a02bc10b0956)) (q (w 0x103402b856d0ae2 0x32c116850280af 0x15c61b82871406 0x12143d14057866e) (w 0xe540ee850a8217 0x145ba412f8c26 0x1e1c273878482ab 0x8b64738b9a83bb)))) (q (q (q (w 0x1e8c34981770dfd 0xcae19586e4850f 0x174c1c5c5790f3d 0x8ca1cac02b0f2a) (w 0xe5432f43a18056 0x7d472f43a38056 0x21c1ef80550aea 0x7d61d183950056)) (q (w 0x39a21cac12708c9 0x249c16d43a38056 0xb61f5802d0763 0xf161ef80551965) (w 0x5721e4c02b0379 0xf141ef80550066 0xb401283b0878b 0x1a4c03d86fe805b))) (q (q (w 0x57e0af80328763 0x20a437d84c70d65 0x1dfa1fac7fb0fd6 0xebc72f42498492) (w 0x393c3be440d81de 0xb82124c249081a 0x93c48f809101aa 0x8e4188802e8123)) (q (w 0xf2414283d507a6 0xac1d68409071a 0x237c2b789790012 0xbe00185750446) (w 0xac043891d0491 0x92206ac3c503ea 0x24d40c8812d0122 0x7d4015808701aa)))))) (q (q (q (q (q (w 0xf3c1e58979078a 0x59c05683c88123 0x9c16883cf0122 0x16fc017802d0042) (w 0xbd446f8c1d0aa2 0x7b42b785990572 0x79407b82d70512 0x15f40fa83c519ca)) (q (w 0x16fc017802d0782 0xae417a8c1d0aa2 0xb5c46f85990512 0x7b40f285750ade) (w 0xc0fa80f719ca 0x20aa010c57d078a 0x174c3c2802786aa 0x1ada017c0ef020a))) (q (q (w 0x24637f85dd13da 0xf1406ac2d102b9 0xac02383e8825b 0x138c0b380ef05a2) (w 0xb42bc847706ea 0x16f400484ff080a 0x19bc2d8402d8b7e 0x10c401685790aea)) (q (w 0x352016c471000a 0x119c01685791aca 0x3ba016c467078a 0x3f42194047808e) (w 0xb6c72c82d68323 0x15bc2bc80fd0736 0xf1461d819083cb 0x2a0c5bc81f88323)))) (q (q (q (w 0x359401785bd1c72 0x6440f28021025a 0x15e42ba866f11be 0x15f44bc856f005a) (w 0x1e9c4a081f8805f 0xe8c50b848b091e 0x1e5c2ba866f13d6 0x185c47680550ee6)) (q (w 0xb43cc879d07be 0x108c01585790f3e 0xbc0fa80fd0736 0x390421940d581aa) (w 0xbc0fa80fd01aa 0xe842378020805f 0x1bf2010c02d005e 0x15ac0af402d90ca))) (q (q (w 0x35612d8bbe805f 0x1aea096c57502bd 0x363a0c8c6ad0bc2 0x4e20f2c0870c42) (w 0x2d9c36541ed8056 0x88e68384e283eb 0x21a11cc42715f1 0x365c2ed42498802)) (q (w 0xb860738450850b 0x33aa17ac467021d 0x15bc01442c38586 0x415f85d70076) (w 0x123c024439b8ba2 0x2b9441580499ce2 0x11ac2e8800108c2 0x175c01d84671012))))) (q (q (q (q (w 0x17542b682bf0736 0x60427b86d48737 0xe6c0b3818b1cca 0x119c404846f1bc6) (w 0x15b415f85d70076 0x9dc1b3418b8baa 0x175423384f284ef 0xafc2eb803b08de)) (q (w 0x16cc21789e28737 0x27ba1d0c5bd031e 0xe84337855708e6 0x174400082ed0c26) (w 0x20542eb803b1542 0xe8e15f85d50f7a 0xe8c67f8a7b03b5 0x175c01d846b08c2))) (q (q (w 0x16f42ea87bd102a 0x133c15f85d10002 0x119c40443a38736 0x17542eb803b0746) (w 0x284c40443a3857e 0xe8c41584670736 0xec2ea86131ce2 0x33fa1cdc2bf0bae)) (q (w 0xd5438843a18742 0x1e5a1d1c8890cce 0xcfc00843c19c66 0xcc00b433f8676) (w 0xf260738906878b 0xf2e00083dd064d 0x6741b18bcb17dd 0x1a54052825e879f)))) (q (q (q (w 0x1b6a1e7c751079e 0x1c041e789b70bfe 0xf4e4b6892c879f 0x68c38083c90d29) (w 0x203c41b832f06c6 0x1dbc1e283dd0c3e 0x20cc1e786b90056 0x52a1e7c0a50ea2)) (q (w 0xf141ee880f0802 0x320438043cf879e 0xd840d1824f0d2a 0x15cc41481d906c6) (w 0x1036015876f0ea2 0x1dbc38080e7019d 0x1e2c2ba87df0056 0xd0c36d8751079e))) (q (q (w 0x1b6a067c40d1996 0xcc18883430a66 0x2004067882f0416 0x52c1e787510f16) (w 0x32e2206c3dd101e 0xd8c1b081a3049e 0x52c067882f081a 0x1e2c3a883dd101e)) (q (w 0x5a067c3c5079e 0xcc0678017810e 0xf740a5880e819f 0xf3e0d08222878b) (w 0x397a1eec577019d 0x21c66143c5878a 0x4394440d86a2 0x203c16480ce881f))))))) (q (q (q (q (q (q (w 0xcf46c3441d8796 0x20cc50e8abd106e 0x1e94139826b04ce 0x207c127859b081e) (w 0xf2c40780cf0f92 0x33e1f6882f1a7a 0xd9c1e584e1101d 0x34f400083e9019e)) (q (w 0x207c44783c4819f 0xf2c40780010f92 0x107422843c59a7a 0x1ae4073810708ce) (w 0x2940d0819b0e02 0x33c1e284e3057e 0x41f483cb101e 0x2f7c38040019a7a))) (q (q (w 0x1f2440f874a814b 0x33e1e5880f0296 0x1ae40cd80a50db5 0xf2c40783831302) (w 0x33c400881f0f92 0x408383ad010e 0xac00b400187ba 0x601980010ede)) (q (w 0x5e015857b0e75 0x397a052c31909bd 0x378435740cf96de 0x52e5a28000820f) (w 0xe0e31284010d6d 0x1aea1e2cdff18d1 0x21c1c6210706 0x1f43ae41238246)))) (q (q (q (w 0xcbc62243cb8cfa 0x91c4c343dd84e6 0x2e6c13585a707ba 0x91c107805c848f) (w 0x104a123c02b1526 0xf764bc86251672 0xf743b6861d059d 0x18943b143dd92f2)) (q (w 0xe0c35743e98eda 0x1bcc48386888707 0x1741148360881f 0x58202ec32f0056) (w 0x2e6a114c67912c2 0x17602e832f04c6 0x16f45c2846d0459 0x100402e832f0056))) (q (q (w 0xa241ee8e7c845b 0x4f42b988a702a2 0x179c20084dd034e 0x91c20c848b0076) (w 0x1742d38b9b04f6 0x8b4015836302ce 0xaa209ec5c9065e 0x4f43af821f0016)) (q (w 0xcbc01585c9155a 0x4f6116805d048e 0x4f42d3889d1735 0x68c5bc415180ba) (w 0x7145cd836315ae 0x4f44e3824702a2 0x1fd209ec401065e 0x1d7a0a8c7ff0c4a))))) (q (q (q (q (w 0x2ab452182470a7e 0x2aac197822d0056 0x318a0d3c05d027a 0x2ab40d38b150016) (w 0x4f448d8a431556 0x91c197802b045a 0x3ac3b6413d80ba 0x26f437f41a78d6e)) (q (w 0xd8c0b3802b0452 0x684015803b065e 0xcbc1b1819d022e 0x195a10fc13d048e) (w 0x16442d3875f0606 0x87c197827d0ad6 0x87e123805d1736 0x2d342bc8ab9059d))) (q (q (w 0x19f42eb80f102c6 0x3c46aa876c8453 0x8a60158229120e 0x8fc42880af1699) (w 0x25e401582290dca 0xa245458207049e 0x156c5d340af914e 0x22f402f82b9138e)) (q (w 0x2a2c45380af04fa 0x59c0d0819d043e 0x4f44db8b9b06c6 0xcbc451824700ba) (w 0x2c8202ec02b0076 0x25e42008da90c4a 0x59409387fc80bf 0x1f6c4468690815f)))) (q (q (q (w 0x205c3e0808900f6 0x79631281e4827b 0x87e0f2847b1015 0x119c16780eb0075) (w 0x15b435a882503b2 0x184c0f88291043e 0x202c043802b0ed6 0x87e3c3882d03ca)) (q (w 0x21ec5308b8318d9 0x21c416821f0382 0x17210fc1e51016 0x39c057422988ce) (w 0x1e1c015876b027a 0x87c30f88310452 0x1bf404381e51016 0x794405847b0d6a))) (q (q (w 0x1dfc3108e3a815f 0x82c11d808700be 0x2cd43be405f815e 0x136c1e9867f00fe) (w 0x2cfc3a5877907da 0x82c04387770f06 0x4f604389a1015e 0x2d720f2cb83010d)) (q (w 0x2ee463480eb12e6 0x21c01581f110f6 0x8b62cf8b80843f 0x2be4211862d0b71) (w 0x19bc30e822d0002 0xac3b6803b0c26 0x308c2bc861f010e 0xac01d861f034e)))))) (q (q (q (q (q (w 0x4f4233847b087a 0x8b60438363065a 0x20ac488807b0e05 0x21c01587710d2e) (w 0x8744fe8702848f 0x1a5c40182470af2 0x80413d822d106a 0x201c127821f1156)) (q (w 0xac01d80af06ce 0x4f4233847b010e 0x1f3210fc0871706 0xffc34f8c610c3e) (w 0x11c423b821d09c6 0xfdc59a8802845b 0x91e30f869700fe 0x1a4c03f8b350ffd))) (q (q (w 0x9ec11682470fd2 0x21c26788ab038e 0x28ac2058c7480ff 0x2ee4634856d1956) (w 0x2bc23d807f10f6 0x119c01d821f03ca 0xd9c403813d0056 0x187c349407f810e)) (q (w 0xa3410641e58d2e 0xb2c0e981d70526 0x1db210fc613059a 0x21c01587710c3e) (w 0xa4c097820c845b 0xb3416782df05ca 0x1dd43c0861301d6 0x1a8a097c1d90416)))) (q (q (q (w 0x1e140f8812f08f6 0x119c01d412f8416 0x15b40ee812f048f 0x38ec30f878903e2) (w 0xac09e807f192e 0x1fe057820b010e 0x4be64d86210e69 0x2984200887b1706)) (q (w 0x1294556413d810e 0x25bc197864106ca 0xac03f805f027a 0xed203fc207010e) (w 0x16f45be8cff0ac6 0x17432088a3155a 0x21c015896f065e 0x7761148086827b))) (q (q (w 0x7c63e6861f0f89 0x1adc37f83b10d7d 0xf2435d42638c3e 0x79411682630e06) (w 0x206430f882084c7 0x1c0c30f86fe851b 0xaa623384188527 0x6840b381dd04c5)) (q (w 0x21c103813d0346 0xf24373413d80fe 0x6840d186a30cfe 0xac09e8c9700be) (w 0x59c057820b010e 0x68c08d413d80fe 0x2bc105808700be 0x20aa02fc07f02ce))))) (q (q (q (q (w 0x1ed208dc8090c42 0x10040e087cb0c42 0x18844024263810e 0xac431c42b99042) (w 0xb3c0fb83a50cc2 0x20ac0ec8c7909ce 0x184c000821f0ada 0x16040578209035a)) (q (w 0x100403f81c10572 0x241a0fbc087027a 0x2a2a10fc07f02ce 0xb2e0b3808718fa) (w 0x4f40ec856d0235 0xa04310868a85bf 0xca457e836103ee 0x1fc09e8263010e))) (q (q (w 0x9946638ec883ef 0x7cc31d86470ade 0x15b433781f7025e 0xb7c16682cf0562) (w 0x21c1a88613165a 0x16040578209035a 0x17c10f82cb0572 0x704103807f027a)) (q (w 0x194202fc13d00fe 0xac0e087630c42 0x188458540af810e 0x119c200812f918a) (w 0x17c078803b01ce 0xac03f813d015e 0x70409e405f810e 0x17c0a7407f80fe)))) (q (q (q (w 0x21c09e840100fe 0x1fe1c1808680bf 0xac3b186210ee1 0x3d411f40af810e) (w 0x17c0438281049e 0x15b44288caa81eb 0x187c35d413d9772 0x79441f8292835b)) (q (w 0x7de1b1808683e7 0x25bc0fb81a303e5 0x3d4127805f010e 0xa9c6078dac83e7) (w 0x8ec043802b094a 0x21c11481f301ea 0x2c53b41f783e6 0x1b043208aad162a))) (q (q (w 0x82625280870056 0x176c03f82e11171 0xd8c0ce819702ce 0xa9c2e48dad10a2) (w 0x7dc1f484a50412 0x17c11d80870056 0x3d60f980f5049e 0x3d40f9c361010d)) (q (w 0x7de154816281eb 0x21c01581670342 0x1cbc1c642098526 0x87e16283ad15c2) (w 0x98e415861f104d 0x826043820906cd 0x8e1028023073d 0x87414980890411)))))))) (q (q (q (q (q (q (q (w 0x3c416742058af2 0x764233803b0413 0x8b4149820504c6 0xa24043802b0c26) (w 0x58c1678960840b 0x8ec043802b0c26 0x320c289818e84cb 0x34415a82a70573)) (q (w 0xac07a832f13c6 0x34446b8953010e 0xcbc1a089e3054e 0xad4043802b040a) (w 0xae44a9420581ea 0x278c15380d111ae 0xad4015832f054f 0x3d4102822f010e))) (q (q (w 0x87c1c4892c8597 0x278c44580cd018a 0x31615a80870056 0xac03d816b1511) (w 0x11ec14980cd810e 0xcb41d581e508ce 0x22ac0e3827b018a 0xd7411782cb03e2)) (q (w 0x3d415a8087040a 0x21c0e08366818b 0x4f210fc0c5040b 0x87c127822f04fa) (w 0xad402f80870056 0x283a062c0c501ea 0x15bc764413d897a 0xea10fc14f0112)))) (q (q (q (w 0x12f407380f1025e 0x21c015856d0236 0x53c06280af0512 0xa9a097c0c50492) (w 0xac4b7832f0682 0x4bc0a7c2b5010e 0x2062c0f5018a 0x184429140f58a46)) (q (w 0x76410f8242825f 0x17c057856d0236 0x46e1b38086815f 0x1bea057c205015d) (w 0x17c057824f107e 0xac2b68ab90ada 0x81604380af0502 0x8140ec883f0dc9))) (q (q (w 0x2bc140824f1572 0x21c015856d00be 0x17c057824f047a 0x17c47740af8492) (w 0x122c6d08b5c840b 0x1e24312877e843f 0x1b6431286d0845f 0x7ce10281f28493)) (q (w 0xa4c1d584670199 0xd8c0d1819b03ca 0x2bc4b7808713aa 0x20c430f882c819b) (w 0x14e41dc87fe84fb 0x87413e805f0c22 0xcb461142a7815e 0x7641318579010e))))) (q (q (q (q (w 0x2b2a165c0af045a 0x6bc148863f0096 0xa2c17d82f70c5e 0xa9c2a782cb0f12) (w 0x17c30887c3106a 0x9f414681f30622 0x15e40eb81d30356 0x2bc11681d904c6)) (q (w 0x2bc0f2805f121e 0x6ae30f87fe8097 0x12c0d1820506cd 0x12e057896f010e) (w 0xac0d380eb0359 0x90a075c22d010e 0x320a025c05f0096 0x40d3c8b50722))) (q (q (w 0x326a0d6c2f70522 0x8ba0d7cd670c4a 0xac30883e9035a 0xc4405780c500be) (w 0x21c0f9804b065e 0x93c0118236835b 0x11dc121823f03a2 0x31402f81a708ce)) (q (w 0x8e0d685790096 0x365457388b501e9 0xac308802316b2 0xcbc18880c500be) (w 0x7cc025833d0682 0x242c6554023810e 0x3d65ac8ae718da 0x8fc55c825d0c39)))) (q (q (q (w 0x17c043802b0486 0x181425681d3815e 0x8ec011857f0bb6 0x21c0f9804b015e) (w 0x68c0e94023835a 0xac07a820106ce 0x12c19e8341065e 0x8c0d6808703e6)) (q (w 0x34552864e81eb 0x2d641558011000e 0x8c27d80f50a52 0xcbc188805f0c22) (w 0x12c19e83410686 0xe02011c08703e6 0xf341f5840f071e 0xec20c860d0ace))) (q (q (w 0x423384e109ba 0x68c0668b4d034e 0xac4ea836302ce 0x8c03c80af018a) (w 0x1bb459f404b810e 0x1a0c59f40cd8526 0x2d34066807b03ca 0x2bc1ae827b019b)) (q (w 0x3d604381c70046 0x6b60f2807b0525 0x1ec37d88510dc9 0x74e043802b04ba) (w 0x19fc073829104c9 0x19dc55c86730cfa 0x69c197800103a6 0x68c5a68579035a)))))) (q (q (q (q (q (w 0xd9c2e581670f8e 0x21c015804b01ea 0x8c05780c500be 0xf0c72e868c8097) (w 0x2bc04381a3035a 0x4ba07ac04b0046 0x31d459f88a30622 0x2ccc45a80890002)) (q (w 0x2d6457381cf1832 0x21c01583c30b4e 0x8c05780c500be 0x2b4202fc0f50096) (w 0x2244d9821d08ee 0x17c14988ab06c6 0x12c01180af010e 0x9d41b3404b81ea))) (q (q (w 0x21c0d681a300bf 0x21c66c80cc81eb 0x2e7c043412f8396 0x2bc011804b01ea) (w 0xd0409781a3034a 0x21c02581c301ea 0x12e01180af0476 0x1ec34586250761)) (q (w 0x9ec0d740f5873a 0x2392097c08704ea 0x39c75a81170232 0x6740cb807f0492) (w 0xac1f4836502ce 0x39c1674119810e 0x8bc5e5829100fe 0xd0419781af00ff)))) (q (q (q (w 0x2ce445a80010232 0x184c12585790cde 0xe7401583e9018a 0xf0c01180f5025e) (w 0x2bc025808712de 0xcbc03f8d668233 0xac1f486130682 0xd841ce896f010e)) (q (w 0x19bc30e88b50002 0x46431287dd0af2 0xe7404480f5025e 0xf0c0158023018a) (w 0x21c057804b12de 0x202431288268047 0x1fe08e81508097 0x68c3a5841707a5))) (q (q (w 0x16f470689aa815f 0x18943db40c5916a 0x17146ce40f58f8a 0x1e2430f878c8233) (w 0x91c30983bc825f 0x43de829103b2 0x1ddc47b85b90ae6 0x4c1bb83790046)) (q (w 0x696043802b0eb6 0x6942b5822903e1 0x6963538023010e 0x8e20d3c1ab1005) (w 0x13ac29840eb81d6 0x7146b8803108ee 0x9ec2b986188357 0x201c1b381ab1156))))) (q (q (q (q (w 0x3ac0008575043a 0x133c0118087088e 0xac233803b034e 0x136c3a540eb810e) (w 0x16f427c853d0c0e 0x69e043802b168a 0x103c46684c71679 0xd0c20c80cd02fa)) (q (w 0x119c23b803b0886 0x69c00085730056 0x2cfc04380af0046 0x694075874b07da) (w 0x3342ab892c819b 0x3360d280eb0046 0x169c5ac8311078d 0x225445187f90536))) (q (q (w 0xe1c0e381cb0ece 0x69c00080cd039a 0x21c015861101d6 0x8c2b581a50046) (w 0x3ae2b58022819b 0xfb43398ba10d51 0x1d2c0578b3f0d66 0xec07588bf0ae6)) (q (w 0x69406686b108ce 0x33601180870056 0x19cc34d8419120d 0x68c0b3802b08ce) (w 0x8a0d2c0cd010e 0x1afc14941a78ae6 0x23e42db41ab835a 0x4f20d6c0870056)))) (q (q (q (w 0x6ac4f780010522 0x106401d8167035a 0x1eaa09ec0870056 0x2d1449683f508a6) (w 0x106409e855714de 0x7740cd802b0076 0x137446f80230aea 0x7040d281a70356)) (q (w 0x3340b380870346 0x2b143aa413d88ce 0x1b0c372896103ba 0x8ec015813d045a) (w 0x21c0cd81a302ce 0x33623d80cd0382 0x92209ec8730001 0xc441a18291139a))) (q (q (w 0x18445cd8361045e 0x3ac1f4896f02a2 0x696043802b019a 0x20d3c02913dd) (w 0x25bc2ba81a7034a 0x69601180cd01d6 0x13f40d5c5571541 0x25bc01181a5035b)) (q (w 0x69606680eb01ea 0x3d44b781ad0045 0x8ba07ac0cd01d6 0xd0c1978249078e) (w 0xfa44b786110622 0x21c01580cd01d6 0x18341ba8546835b 0x25bc46f846b035a))))))) (q (q (q (q (q (q (w 0x3ac1f481d90046 0x93c043802b019a 0x69c00084ef01ea 0x15cc02581a501ea) (w 0x544011896f0aea 0x239a07ac0eb019a 0x184c10441a588da 0xec0ec839d0522)) (q (w 0x8bc01181a50002 0xfa44b780f500ba 0x21c01580cd01d6 0x6942b9804a834b) (w 0x69606680eb0046 0xc440158c8b07d1 0xd841a18249023a 0x3d402e822f034a))) (q (q (w 0x3340a8808712de 0xd3402540f581d6 0x42368b451906 0x8c1f4861301ea) (w 0x3ac043896f0056 0x12e5068023819a 0xea066c4671929 0xac066846712e6)) (q (w 0x275420084a50002 0x190457340eb810e 0x1004133864d0056 0x3ac043802312f2) (w 0x193432081ae81d7 0x3ac011897904ce 0x21c1b080870802 0xaac1568b5881d7)))) (q (q (q (w 0x2e942d38c6915ce 0x193401583c31b7a 0x8c4bc89d50802 0x10040758151010e) (w 0x10041ce80eb810e 0x2e944bc40f5810e 0x208ec0870046 0xac5998119011e)) (q (w 0x275407584010c9a 0x21c011897901ea 0x8c4bc8577023a 0x3ae0118108811f) (w 0x119c5ae85210075 0x166c44786070b76 0x239c3a58001075a 0x80c0d7857b11be))) (q (q (w 0xac139826b06ba 0xcf41a0802312f2 0x3d60758087011e 0x31b41a1821f0555) (w 0x25e42be8c7501d6 0x23c1a0833d0046 0x264126411d810e 0x30740068007015e)) (q (w 0x15f408e889518e6 0x73c07a802312f2 0x21c047833d0682 0x366c1a9808e8133) (w 0x21c04783430002 0x31406889e2815f 0x2640e380af0572 0xcbc19e83410056))))) (q (q (q (q (w 0x2660758087011e 0x71c06283530001 0x10040a78341035e 0x3ac047833d0132) (w 0x1004124807f010e 0x21c04783430132 0xac20083e880ff 0x1fc1238099810e)) (q (w 0x1a82057c0870056 0x172c37280af0e46 0x2b9c361826b0132 0x8c4bc802b00fe) (w 0x23c19e83430682 0x8c5ab407f810e 0x59c2848cde8133 0x1b9c06681a30cfe))) (q (q (w 0x25e413583670342 0xcf41a08b590046 0x1fc3aa8401045e 0x21c047832f0056) (w 0x25e42b8829300ff 0xab4097408f8046 0x15f45d8821c815f 0x33445f802312f2)) (q (w 0x794116808f0342 0x25bc043811b0346 0x25ba062c07f0096 0x1fc13388ab1a56) (w 0x21c062826b0096 0x22aa075c02312f2 0x11dc29882671366 0x314135807f12de)))) (q (q (q (w 0x2640118979010e 0xb2405740998096 0x11ec45f809906c6 0x8b44b7802b08ce) (w 0x25e404380eb0756 0x23c03f804b0046 0x34f2025ce5f0047 0x2c002843710d2)) (q (w 0x21e0aa800080ff 0x2712047c0231371 0x177c35d40998046 0x177c3ed40af8d6a) (w 0x177c41240c58fc2 0x33e01180ce81d7 0x1e8a07ac02309b1 0x8c2c540918122))) (q (q (w 0x1db45ef86d88237 0x5cc339411d8ffe 0x5dc34d412f8cee 0x206a097c12f0312) (w 0x17843f0414f8046 0xc6275803082a3 0xf0c5d181ab00b9 0x16cc0004155839a)) (q (w 0x6862da80008313 0x13c20d2c8690001 0x16ac00041ab8b3e 0x6be011835a835b) (w 0x39f20e0c02307a1 0x16f400041c78046 0x73e2168000839b 0x16220e9c42f0001)))))) (q (q (q (q (q (w 0x8c2fe41d78046 0x796011858683bb 0x20f8c02309ad 0xa8c00041f3853e) (w 0x80e15080008403 0x2102c02306ad 0x8c508420992d2 0x87e4f78000843b)) (q (w 0x2114c9430001 0x8c4fc422d8876 0x8de50d8000845f 0x211cc0230a85) (w 0x2d0c000424795d2 0x9360118a0a8493 0x2131c59f0aa1 0x22d4000426595ea))) (q (q (w 0x9f6011885884e7 0x2145cc3b0001 0x2a54000428d986e 0xa4e5be80008523) (w 0x214fc59f125d 0x167c55742a19272 0xa9e67f80008547 0x2156c9af0001)) (q (w 0x33ec00042b99506 0xb2e23680008593 0x120216fc0231095 0x167c6b242e18046) (w 0xbde2cf8e4285cb 0x217dc02311e1 0x167c72643039c82 0xcf62cf898c8653)))) (q (q (q (w 0x2014c0290001 0x2c6c00043419a9a 0xd464738000869b 0x2175c02305d5) (w 0x367c00043539292 0xd6e546800086af 0x20c7c18f0001 0x188c000435d8ac6)) (q (w 0xe062cf8ddc86eb 0x113a10cc2190001 0x35c400043838046 0x167c011806a870f) (w 0x167c011863680d7 0x15602a8000871b 0x2b1a019c59f0065 0xe6400043918b3e))) (q (q (w 0x7f60fe80008733 0xf6011859f0079 0x21cec59f1a79 0x27ac00040cb8196) (w 0x9be1378000873f 0x2110c2210001 0xa6400043a59356 0x7e60fc80008533)) (q (w 0x9821a4c0230691 0x512130c0230b3e 0x8c08641458046 0xeae01189fa821b) (w 0x2049c0930001 0xe840004137826e 0xeb60118bd28743 0x21d8c0231d59))))) (q (q (q (q (w 0x167c19343018602 0x46400040238046 0x69e0d380008233 0x1e82000c0310001) (w 0x1e5c374877313e2 0xc9e2e6804a8063 0xed613284d50615 0x3fa1decd810095)) (q (w 0x1c40f243c388de 0x714588407183ae 0xf2624581c6878f 0x41a1e6c56112b1) (w 0x173416f4107831a 0xbae1758760831b 0x1d8c0c08b5f038d 0x1b0c23786a108ce))) (q (q (w 0x81c1db82a28303 0x604175803a876f 0xbae319867c8303 0xcc233838d0075) (w 0xf440e3876287a3 0xd8c3ab43dd8916 0xe405443e982f6 0x52419d8afb1782)) (q (w 0xfa435087570cfa 0xf740ba817b02f2 0x1b941e887630302 0x2a63b3875b107a) (w 0x1b920a4c1750dc9 0x12ac0c0c6c302d2 0xf7635081490ec6 0x5bc0b582eb0ec5)))) (q (q (q (w 0xbae372875b0ece 0x5e437243dd87ba 0x12fc3ab43f58ec6 0xf7436184ab11ea) (w 0xd0c1f443dd82ce 0x59c37288f50eae 0x1d6c3b386330ec6 0xfdc17586c287ef)) (q (w 0xbac0c086a085d7 0xd0c036860a8303 0x5cc3b187571476 0x1a840c086e502ea) (w 0x59c3ad876705d6 0x12fc195406d87ba 0x1b920c0c06d02ce 0x19f40c086c302d6))) (q (q (w 0x29b4025406d80da 0x1d8c076867c8303 0x5a40b7816b0d42 0x1b0c3ad87670dca) (w 0x3b403684b481db 0x5a423d86a081db 0x3b607686c30dca 0x23d43ab89db1781)) (q (w 0x23d43ab416981da 0xbae06c8bc102d7 0x2cc037898102d1 0x59c3ad8767015a) (w 0xd7c0b540b381da 0x51e0768167028e 0x59c47a83670ead 0x1d9c1ea8981014e))))))))) (q (q (q (q (q (q (q (q (w 0xcec5e040a78eb6 0x20f4040816b02d3 0xbac076875b0ece 0x2cc05380ab19ea) (w 0x3b40b3875b0ece 0xd7c5e58afa8103 0x20405188f50eae 0x1d6c0b380ed19ea)) (q (w 0x11644c040a38ece 0x2d40b48cec814f 0xcfa055c0ed02ce 0x2ac050835f1796) (w 0x31c05388f50eae 0x3b43ad87670e12 0x59c08a80250146 0x2a401440a18102))) (q (q (w 0x2340298103029a 0x94050800b00c2 0x2040768167022a 0x1d5c67a88f4804b) (w 0x3b43ad87671782 0x1bc4c0814680c3 0x59c3ad8767016a 0x1be01280a301da)) (q (w 0x1bc07680d900c1 0x1d9c4614025804a 0x1be07680618eb6 0x33d2040cafb02d5) (w 0x2863b380ed0eb6 0x9401c808101d9 0xfa437240258142 0x28401281670ec6)))) (q (q (q (w 0x2d3c5818768804b 0x1d741f6803b0992 0xf3c271876d08d2 0x5e44b0876306fa) (w 0x2bec57187370dca 0x59c3ad876706c6 0x19f4076806d0ee2 0xe6012832b004a)) (q (w 0xe41fa84a91301 0x19f4076875b0ece 0x5c43724025804a 0x94350806f0cfa) (w 0xe40a487628073 0x8a012c0250d42 0x106428440399b02 0x1be34f8e9a80db))) (q (q (w 0xbfa040c467019d 0x119c23884190a12 0x18433e86e5004a 0x119c03640a188f6) (w 0x940b1406d8eba 0x65423384190dca 0x1842be89610142 0x2840ca806d0dca)) (q (w 0x1b9401280610cfa 0x1b60cb8bb680c3 0x69a050c46716dd 0xec2e8855d0ade) (w 0x12c051c2bf0bae 0x2a6168804a814f 0x12a055c0a30045 0x60c0a040b387b6))))) (q (q (q (q (w 0x106c14b829b0012 0x12a05ac415127e 0x38643db40c79bf2 0x366004800f0026) (w 0x1e44364817f0d4d 0x1d2c25180b481db 0x59c23d80ed00ea 0x72c1a38d770802)) (q (w 0x8c14940b58802 0x28e2ae80a3016a 0x12a05ac3c90441 0x395c05340ed9192) (w 0x2d43bf40a785da 0x15740538293066e 0x882051c0ab0146 0x2ac05180a786ea))) (q (q (w 0x2ae71588088147 0x5205ac2bd0379 0xa200ac72102f2 0x174401141038aea) (w 0x51e1d980ac8283 0x12a0a4cdf10de9 0xc9c3b44169867a 0x1db42b683bc82d7)) (q (w 0xcc1e8876307e6 0x1d742bc816a82ff 0x940e0803302fe 0x1d820b5c3d10ec6) (w 0x157c3ae417f85be 0x1c9c41a4183804a 0x72e07e8bda834f 0x12a14bc32d06c9)))) (q (q (q (w 0x4b4025429b80e6 0x23420483ea857b 0x36ac025408d91be 0xbfe1c2804a85d7) (w 0x193a195c87f0095 0x5d43514015802a 0xec437d433d8dce 0x1a4025433f8dca)) (q (w 0xd7e1cd8210868f 0x237c04543638af2 0xdd646f84048117 0x26021cdc8df1259) (w 0x237c00843cf91be 0x3646f800c8023 0x2a82003c8df000d 0x237c41e43d191be))) (q (q (w 0xf7646f8aa287b7 0x10421f4c8df14f5 0x237c4e543f591be 0xffe46f8c1a87ef) (w 0xab2202c8df187d 0x237c12942ad91be 0xb1646f82c484a7 0x31ca204c8df19e9)) (q (w 0x237c606440b91be 0x104646f8ae0881f 0x165a1abc8df06ad 0x237c1be441391be) (w 0x105646f8e9a86fb 0x307220bc8df0c65 0x237c1d2441b91be 0x7e646f81f8874b)))))) (q (q (q (q (q (w 0x230a17ec8df05f9 0x237c111441d91be 0xf4e46f83d28447 0x77a03ac8df00e9) (w 0x237c03741df91be 0x62e0c5804a80df 0x8ac015857b0755 0x10841388360883f)) (q (w 0xd862108360884f 0x304459981550e05 0x1bf41b0824f04ce 0x1bb42b885770dfe) (w 0x109c33b84210c9a 0x556373857d0dde 0xc1201ac03510cd 0x7260e48361880a))) (q (q (w 0xea21ddc3bb07ed 0x17ac3d843a988aa 0xdac09086ea8843 0xdb41ca442786da) (w 0xdac090439586de 0x194a215c7a906da 0xe52216c36f06da 0x21021cac6eb0bde)) (q (w 0x1eec2ea837106d6 0xdc621087be86d7 0x109c3d4857906d5 0xafc1b1436b8e7a) (w 0xdc42bb836a86c7 0x10b43e543718096 0x17542bd87ba8843 0x1d621b5c36b06e2)))) (q (q (q (w 0x1d64017836b02ba 0x15b43dd85d306d6 0xbc3ac415d8f5a 0x2a7c1e8402f86d6) (w 0xdb41cb8371839a 0x5743d8836f06d2 0x119c3da87b10842 0x872017c15d005e)) (q (w 0x119c3da83f3020e 0x1f0c015878f1812 0x1d6402a81f3005e 0x1454148410786d6) (w 0x1d6408383010cde 0x331c375410786d6 0x1540f982d503a2 0x41c2bb873d04b6))) (q (q (w 0xdac3ac802b0f1e 0x1cf2017c02f0f86 0x145411441078af6 0xbc1ca877482bb) (w 0x876019802f8f62 0x1eec10e8327005d 0x1bac2158579005f 0x102a017c02f020e)) (q (w 0x14b2083c1c9056e 0xa41b8421d8ae6 0xa4615b80068453 0x1a7445681731d6d) (w 0x1c441648c09088e 0x4a408b89d70c9e 0xa440f9802b0256 0xa461468331066a))))) (q (q (q (q (w 0x6d2134c2691721 0x6d610d8215080a 0x79c56481ad05a9 0x5c437441ad86e6) (w 0x4be09786a50d02 0xb263768e810d4d 0x1a5a16ac24706b5 0x5d40b888110116)) (q (w 0xda63e6870317ce 0x1b821b5c5730709 0xdb60e381c10922 0xbc0b189331d69) (w 0xd6e116835a86df 0xc44197840d0f45 0x1bfc1418a4486e3 0xe5e23c8410872b))) (q (q (w 0x24a202cd8d0095 0xb7c3ff440b8aea 0xdc46ac804a8823 0x99637f812904ca) (w 0x1ffc13282df0f11 0xdc623387ee84cb 0x236c3c444218bae 0x138c1ea814d0822)) (q (w 0x35c00283cf0952 0x4c21082650d6e 0x88e1cb8222829b 0x6860e7843f0341) (w 0x80c00984e306ea 0x1fba0e7c14d0eda 0x4c0e7840f12ce 0x177401587a302e6)))) (q (q (q (w 0x5343b683df00aa 0x17dc34941cf8dfe 0x1f7406585dd083a 0x1e8c37f8013039e) (w 0x1adc0a6876d0056 0x102423c803e839f 0x4c002811505b2 0x73c07980d70406)) (q (w 0x103201fc14d0eda 0xc6420640d78622 0x3a8c02541158f12 0x3a420587ee829b) (w 0x1ffc6378eb50fba 0x1e2434986b70dfe 0x6540b386ff0bba 0x25e2074c03f0332))) (q (q (w 0x6cc02a820719f2 0x1e8c074812906a6 0xfc0cc86930336 0x4a406b83b481d3) (w 0x28644bc8013000a 0x1a4c0cd87a30d6e 0x3a43b680cd0332 0x33637f803f032a)) (q (w 0x1db40668e830f11 0x59c0ca86b701d2 0xfe37f87ff007e 0xcc37f85dd1481) (w 0x1e8c3c48319007e 0x65411140cd8056 0x177475b80cc81af 0x98401f40cd8dfe))))))) (q (q (q (q (q (q (w 0x1fbc47582d681d3 0x2c066829d01d2 0x140948e34819b 0x1bfa002c00b0026) (w 0x1bfc2ee857b0326 0x1401f8033080a 0x1fbc04580cd106a 0x1401580130122)) (q (w 0x1623d80cd106a 0x1adc14380130811 0x1e8c37f800502e6 0x5043b640058056) (w 0xdc2002c03f000a 0x2f7c3b6400b84c2 0xee41138922807f 0x191432e81b10123))) (q (q (w 0x80c09e40cd8cb2 0x10a402585d70eda 0x124c24a8423019a 0x28cc4c18465106a) (w 0x1bfc68e86d9016e 0xee44b28501000a 0x1ffc0058573105a 0x38404340b78fba)) (q (w 0x1ffc3dc8eb50fde 0x2c37f8d1d0db2 0x2dc0028bed0d6e 0x119c08240b788f6) (w 0x33415e80b6819b 0x11ec35b87ff007e 0xfe00286ff0db2 0x474065826f093d)))) (q (q (q (w 0x11ec35b80b7007e 0x1600586ff000a 0x2e079820305ad 0x80c3ff813d034d) (w 0x1bfc01587a302f6 0x160e98005101a 0x1adc00289ed0fdd 0x1bfc01587a30016)) (q (w 0x2e017820c800b 0x228201fc02f06f5 0xbc32a40b7805e 0x3a60178124819b) (w 0x18c208ec02f03a9 0xbc08f4125805e 0x2f601780bc823f 0xd2200dc02f0035))) (q (q (w 0x279c3d1402f805e 0xce419786d910ae 0x4a41e482a68253 0x2452094c727106a) (w 0x1e8c34983671706 0x133c0b38187030a 0x59c14b81858db2 0x245470341878252)) (q (w 0x59c0c28b83136e 0xd4a0c2c1870252 0x6143ff41878522 0x1e8a0c2c467101a) (w 0x1ffa0c9c80d1bae 0x119c0c9880d0252 0xbb40774129830a 0x65615f835e830b))))) (q (q (q (q (w 0x5220ccc02b15f5 0xac47b405180a2 0x1d60ef80748293 0x6120cdc17904bd) (w 0x6540254185875e 0x6c61c687ee834f 0x19fa0e7cac50d8d 0x31ac3c441d587fa)) (q (w 0x83623380ee83bf 0x12a111c38d01dd 0xe74025422785ca 0x9be4ec804a84cb) (w 0x2312148cd990095 0xcc193429d86d2 0x1c0c14e813e85b3 0x2f6c3b8846f0d76))) (q (q (w 0x3f42bd81ea827f 0x391408d413f827e 0x1a5c3e6841c8237 0x5ec09c81771022) (w 0x4c20bbc02b0f4e 0xd640b180670112 0x7cc18882d701c2 0x19e4bc802b0f4e)) (q (w 0x7cc14581fd05ad 0xd4a033c0670263 0xb5c070821918fa 0x19e381806703e6) (w 0x19e03381770e05 0x1ada0bbc3810095 0x5ec0b9880d0812 0x1bfc3e2816d050e)))) (q (q (q (w 0x24c43d0416d8f46 0x1c0c0bd87a682e7 0x22bc23480fe8433 0xa1e0c787cc81ff) (w 0x196c2e9846710ed 0xd262b687dc853b 0xf9a1afc2d90fb1 0x1dca1b4ca970dc2)) (q (w 0x25e21b8c797024e 0x360c37343759a62 0xe065cb804a86f7 0x5d465385c71be1) (w 0x2bca0bac4cf02ce 0x329c1e28df102ce 0x164c26781751be2 0x5d66f884cf194e))) (q (q (w 0x5da1cbc1910095 0x4c07f41778ba2 0x3fe015808b0012 0x61c380011c35) (w 0xab428d8a3903c9 0x20343db83870002 0x3fc64d81410676 0x93c140827b04ea)) (q (w 0x5d401580251a12 0x423380508003 0x42338ca68003 0x5bc64d400188de) (w 0x52028c2ab1666 0x4ba003c007001a 0x2042006c5450116 0x7fc02040158432)))))) (q (q (q (q (q (w 0x32020c0ad0162 0x423782330592 0x362ab821e8003 0x2fa020c1470081) (w 0x1741c2408b8496 0x39cc4648001015b 0x133c73940b1899e 0x18ac058804a817f)) (q (w 0x2c605f80010056 0x12c015846f0c55 0x101c3c340bf80d2 0x2c44db8dce81ff) (w 0xac3b580bf0fda 0x23220a3c7fd0dfa 0x51c07f40ad815a 0x2fc3f680b10ffa))) (q (q (w 0x2fe37e802b0ed6 0x2b207fc4b30d21 0x51e02580ad80d2 0xac0a3857b1d29) (w 0x15e474a804a828f 0x13320b7c0ad0056 0x1f6c0a389790162 0xac3b580e702de)) (q (w 0x2c637e80bf0d6a 0x58a05fc39d064d 0xb441c64147969a 0x5d6107897882df) (w 0x12a0ffc0991021 0x2264025420f9c12 0x9ee26681088433 0x2032115c22b0095)))) (q (q (q (w 0x146c06a4281814a 0x7fe0ff87f481ab 0x12a155c0b11015 0x211c3fa433b86d6) (w 0xebe292804a86d7 0x2902003c011000d 0x175c35543b581c2 0x1d8c40688111016)) (q (w 0xf2607a80ee878b 0x1f421e7c3830155 0x7ec120415182a2 0x3d40cf41fb8486) (w 0x21bc0708b1e87ab 0xff60ac8b5687cf 0x101e1738635005d 0x1e8a204c24b1ce9))) (q (q (w 0x2bc4097440b968e 0x1e9a06bc16701ae 0x1a3a205c7730816 0x103640486b3082e) (w 0x103e18c83b510dd 0x3ba091c3190245 0x174439443838706 0x1b8406d87dc8823)) (q (w 0x105e208876281b7 0x3ba210c14f1775 0x123450b416f82de 0xc5431a80cd084a) (w 0x215417482e706b2 0x1de438a80c30d52 0xfe41fd825b0faa 0xb4437080db07e6))))) (q (q (q (q (w 0x15b42bd89791a66 0xeda061c16f08de 0xf9412d823f0aae 0x203412583d10116) (w 0x25e442487b70fa6 0x30c16882230af6 0xf9c64f408b8ada 0x3361f987890187)) (q (w 0x1f743bc80a50fc1 0x33637080cd01b7 0x5be3bf82811021 0xa063be83ad0f19) (w 0x200a061c0c30ffd 0xa0406183fd014a 0x2960b780cd01b6 0x1d82061c14f0ee1))) (q (q (w 0x108406183ad0822 0xb4404580a5082e 0xbe43bc408b8ada 0x3361fe87dc8187) (w 0x36e4bc831116c5 0x88436582990749 0xfcc0e3848b0922 0x2b2437080c3019a)) (q (w 0xd141d240cd839a 0x34cc066884882df 0x294066c57b12f2 0x25aa052c56d0116) (w 0xfcc41a885f07c2 0x15cc2624281824e 0xa0413c87e10632 0xb4442486e10186)))) (q (q (q (w 0xa062b6808b019a 0x15cc40582c30d55 0x2044406876310de 0x294140877f0fea) (w 0x22e2b6808b019a 0x242052c2d90f09 0xfc33280c90b42 0x36dc40984d3091a)) (q (w 0x12c2c082d10b9a 0xfe16883ef07e2 0xb44048c2f70095 0xee409983e4819b) (w 0x33401f82df1b6e 0xfe2f8856b014a 0x336052818d1055 0x2174047813305ed))) (q (q (w 0xfe01f80a5019a 0x2434047c66f05a9 0xd7411481c70916 0x4ce72780cd839a) (w 0x327a0c6ce610fc1 0x3340c642818aee 0x22c01f81330246 0x33616c87fa807f)) (q (w 0x83a099c03f0116 0x6363d982d10452 0x1ab2043c0fb010d 0x1fdc38e840708de) (w 0x8fc12a825119d6 0x15c44bc80890416 0x1df40c688030fa2 0x22c099856b0ffa)))))))) (q (q (q (q (q (q (q (w 0xb4401f820f007e 0xa04052403f8116 0x2fc3c240fb86be 0x3240708be4817f) (w 0x12c6db80c990de 0x72c04882d1017e 0xbdc4bb413385a2 0x4cc4bc81590fba)) (q (w 0x22c16880fb017e 0x22c1688227007e 0x1e3205fc08b019a 0x46c02540cd9c66) (w 0x1e246d880fb84b6 0x1e1406181090267 0x341e8418d85a2 0x1eac12d8d2d0397))) (q (q (w 0x15dc4bc81590fba 0x382c02542998052 0x4d408242c38e4e 0xf7435441058096) (w 0x1f842e9800d05c2 0x122c08287d90f56 0xa640778727038e 0xfc04582d1031a)) (q (w 0x115c16d4105817e 0x4d60fc818f03c2 0x25e40778029019a 0x30c3c381330e5a) (w 0xb443c287790f12 0x12a066c66f073e 0x32641880c9027e 0x3242478a7119e5)))) (q (q (q (w 0x19bc1cf82d1026a 0x33464f8029019a 0x1f8413c8cbc8193 0x36a099c7db0fba) (w 0x1f7409982a7026a 0x19bc1cf80290192 0xb5416140c9819a 0xb44082866f0192)) (q (w 0x32605f803f0116 0x46a066c3b51d69 0x22407d40db84b6 0x1f443ff810901f7) (w 0x41616887fb0dc2 0x2de08f851d016d 0x216042839306d1 0x126404280b70199))) (q (q (w 0xc640f8854b093a 0x1df401481351006 0x1f443ff80fb12f2 0x1fec38e87f70dc2) (w 0x19bc1cf87fd05a2 0x2fc064820f020a 0xfe04582d1007e 0x1f4c3bf8d310211)) (q (w 0x15c41ba4085807e 0x204205bc7d30efe 0x1fd40148135081e 0x10244bc8383073e) (w 0x202c01e80b7101a 0x20241b580850cde 0x22c168803f0efe 0x22c16883bc807f))))) (q (q (q (q (w 0x8440254085807e 0x12a05fc2d1016f 0x48c0f540c99ce2 0x33c01481cb05be) (w 0x32405f834d05a2 0xfc04582d1010a 0x3a4c04b81ea819b 0xa41d082df1d2a)) (q (w 0xb4406780bf0cde 0xb4406680850192 0xfc086803f0116 0x158463a403f8116) (w 0x22ba042c6410c1a 0x22e00480130786 0x1d843ae83fd0ea9 0x2a42eb820c812f))) (q (q (w 0x3260158097017f 0x1a247608dff1c4d 0x58c03e886f08a2 0x1f671684cd12f2) (w 0x7341d08285054d 0x34445ab40cd8056 0x11bc35440fb8556 0x15cc07382c701f6)) (q (w 0x7c203ec0c900fa 0x1df4247856d0186 0x1dfc01480cd0f1a 0x1f402540c38192) (w 0xb441e482d10186 0x50403ec02b012e 0x25c015816a812f 0x2c45ec407d80fa)))) (q (q (q (w 0x2c60cc8ec0812f 0xf5203ec57900f9 0x1f401280c38002 0x99c05a800680fb) (w 0x59c1b3826b04e2 0x4130819e800f 0x25e2f68096816b 0x15cc01588c900f9)) (q (w 0x1f401583bc80fb 0xc4456140c9812e 0x238c0cd81dd0cfa 0x25c3b8848f0a96) (w 0x1d843b189790556 0x3ee015876d0696 0x63c13981d30549 0x4640bf8b6f020b))) (q (q (w 0x1f4337802b01f6 0x25c03e81a70192 0x3ee04b804a8193 0x1b0c058857d0795) (w 0x2174188831f0c9a 0xac3b080c90ee2 0x107c247809703ba 0x1dc42a587610192)) (q (w 0x2c6015876d0556 0x2dbc05881190209 0xac3b480fb0b9a 0x1f40d3807d0cde) (w 0x406740b1812e 0x25c01580b10193 0x3ee2bb80b180fa 0x2172082c07d034d)))))) (q (q (q (q (q (w 0x25e42ba87611792 0xac08280b101f6 0x55c4748242821b 0x48e25e8d8a823f) (w 0x17bc17882f3023e 0x15d425887d0823f 0x25e4086811f0bde 0xac03e80b101f6)) (q (w 0x436015810d1bce 0x1f4086802b0191 0x403e80ce823f 0x3ec09189788267) (w 0x40cf80f100fa 0xbc4086802b004a 0x2246fa40fb823e 0x40cf80f102ca))) (q (q (w 0x25e407d802b004a 0x2c4086811f0aee 0x2f2207dc5710163 0x4143b0885d0ade) (w 0x2c401580fb12f2 0x3ec015813281f7 0x3ec2b5809681f7 0xac05b40978162)) (q (w 0x2f2058c07d012e 0x20c16782cd0562 0x2da022c04503b2 0x1de205bc02b00fa) (w 0x1e243bf857516ce 0x2f605880ad012e 0x10e42c989db05f9 0x19fc19e887f0686)))) (q (q (q (w 0x1dfc05e837b02f2 0x2b42b580b1012e 0xb4405b40978162 0x1d84140875c8163) (w 0x15d4058802b020a 0x1f401580c905a2 0xac05080ed05a2 0x52203ec07d012e)) (q (w 0x25e139818f01a2 0x19dc37f861b0e05 0xd8c02540a18de6 0x1f401586e51bde) (w 0x174403e81688163 0x2f66b5804a816f 0x32603e802b1766 0x176a068c35106cd))) (q (q (w 0x25c0e680d10a1a 0x27945384097816e 0x1f437786ff01a3 0x1f437a80970162) (w 0x10044ec818a812f 0x33204bc0c9012e 0x12c0ca88990052 0x1c0a058c07d0056)) (q (w 0x1bfc37980b113e6 0x1b9c1558d990dde 0x25c37240b180fa 0xbea04bc07d0056) (w 0xe740a740c98942 0x3262a580c8819b 0x3ee01582cb0329 0x2dc07d807d0179))))) (q (q (q (q (w 0x15cc0ca40bd8656 0x210c0c740bd817a 0x15e405840fb84e6 0x3ec337857b12f2) (w 0x2dc05e802b0232 0x2de06486fe8163 0x2dc35e81970141 0x2c403e86e70e06)) (q (w 0x1bd405e82ab012e 0x2862b5809780fa 0xa42058c2d1034d 0x2860ca80a100fa) (w 0x28205bc9d9034d 0x7204bc0970ada 0xe1c1ec835704ea 0x10f429883f50972))) (q (q (w 0xf4c4d38b710052 0x3b200ec47b083a 0x7a44bc40a1817a 0x27611d809c8193) (w 0x2362076c23b0afd 0x19c44bc41058476 0x46611d89c2821b 0xa8208fcc7112f1)) (q (w 0x8ec49e41238476 0x4fe11d875e8267 0x25e20a0c1b312f1 0x5544bc414989aa) (w 0xd601a8978829f 0x25e20aac26912f1 0x1c4bc4135826a 0x55e000819e800f)))) (q (q (q (w 0x25c0ab85d70141 0x25e03e802b0dca 0x2b401584670431 0x25e03e8097017a) (w 0x1b92050c56d0161 0x1f6015807d012e 0x72a04bc0990f2d 0x12bc00640998052)) (q (w 0x28ec2a240ad87ba 0x11ec05ec39b025e 0x5a623d82c882cb 0xd54381416582ca) (w 0x94c06b41798dfe 0x25e04b87a681af 0x2c20bfc2450f31 0xfc37340b18ae6))) (q (q (w 0x4e20c5c07d0ee6 0xfc3b9418d81ae 0xc8c038419580fa 0xad432040718a96) (w 0xafc07dc27301f6 0x1e1a0ccc1770162 0x66e02580b110b6 0x65637385790329)) (q (w 0x2d8c18882bb0525 0x6640ca866e833f 0x37543bf41958162 0x65605f81950f1a) (w 0x6540ab85d70335 0x6645ab866e832b 0x256c6fb419b8162 0x1f40cd8579007e))))))) (q (q (q (q (w 0x69e0cc80b10cde 0x2c40cc85790cdd 0x1bfc0cf86ee8333 0x6640d9c6e90dea) (w 0x66c0bb807d034e 0x9bc0bbc2d10186 0x2c405b41998162 0x5dc20540b782ee)) (q (w 0x11bc0bf419b80fa 0xafc0cd88970dd2 0x12a0bfc07d032a 0xafc0bf8001112e) (w 0x1f40bb80b113b2 0x45608a86b682ff 0x2dc0bf8579007d 0x2de2bc80b68337))) (q (q (w 0x1bbc0d3c05b14e1 0x2de0bb819b016e 0x20d437f846f0229 0x6642eb803b016e) (w 0x2de0bf8177057e 0x1f423782350d5d 0x1bd40bb8811032a 0xafc05b83c50076)) (q (w 0x30a05bc0b102ee 0x2dc058817713b2 0x2de03e8d348163 0x28605080bf0161) (w 0x5ca058c467044d 0xef407d40bf80fa 0x2843b882d10cde 0x1d5c2ba83550af2)))) (w 0x1db403e80250eaa 0x30e2b78c910142 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(2,8855261394934149546010),(3,123158254698529),(5,264949393471234821048244518918),(6,1139539913106628722),(8,98967590600851),(10,1135030264285593633),(11,127005874454574),(12,16949685328359529442341665865445228578),(13,123615579857358102141861919),(14,41875550215050154146932281893469692018),(15,102816619585687),(16,13893034119),(17,966771),(18,12214255649),(19,623991297203883063285142380576),(20,121510464962674),(21,1581239),(22,8633913922418194497550),(23,15053106169082507026464),(24,8633941019883402051631),(25,1007731),(26,8264983553889412587550),(28,15436529779),(29,14362787926),(30,1053968771675218016),(31,8265069188804061167647),(32,62870046262691171625173126),(34,19608425387555504962285767212813959183),(35,9298194958724136624160),(36,8486321997766038659104),(37,999542),(39,569514683359254693258908262431),(40,8264952087524081369121),(42,102816619053134),(43,1139534413333717165),(44,58033051563499017048899616),(45,138553498247198),(46,139102583791803),(47,106114483224721),(48,123707273224246),(49,1135007169910628406),(51,1135009922716500082),(52,15705235579),(53,1035951067785748576),(54,106115422724241),(55,1013423728632537245),(56,20771479611374521566702923727726051362),(57,126458199466014),(58,1085491218274844829),(62,1581242),(63,1053948977983152251),(64,126458938179706),(66,5132043911673007542493080876023886),(67,8486470661088258187378),(69,14430003382),(70,64080706301457851414093963),(71,1139539364021977202),(72,1035941172181098574),(73,8634044614227690414194),(74,819738701105192983),(75,138551350968384),(76,9335110965420791185522),(77,117659958960218),(78,927820147581829167),(80,1523767),(81,139104395567159),(82,126456320385082),(83,1139543211976794226),(84,1523830),(85,1035951072483262497),(86,9335110953872630423666),(87,1135035759159369752),(88,126458937688179),(89,1053947873840603169),(90,942113),(91,927843782115057696),(92,68727664984177),(94,1013416581672402977),(95,1053944571681431595),(96,360331405865246737),(97,13893058742),(98,1135035762783248462),(99,837749804301860982),(100,100616522227758),(101,102816619323506),(102,15704416311),(103,126458199982202),(104,9297667973239122690078),(105,623994323983012554901987754010),(106,8596691698438227107887),(107,8301967184957678002209),(108,123158390112289),(109,35969712561610622752907278),(110,134156526600360),(116,14942272545964605792262),(117,1053968765031506022),(118,1080992568866095151),(119,14362820694),(122,8187994167),(127,8633724806971932811296),(129,129207449084018),(130,1035920284480225327),(131,842273747176349831),(132,1925166),(133,594269252609549336162911911983),(134,1859630),(135,1080987069696835665),(136,9298167922280885215325),(137,1035927979517992976),(140,1035928531555909679),(141,35969712561610621612056590),(142,255045873156951779398740230154),(143,846779545893888046),(144,355825057190502431),(145,9003065053097269018671),(146,14942074387581001416719),(148,1080982120619196528),(150,13893034107),(151,105563317993505),(152,103366643867762),(153,126455045496879),(154,626465972304746412616809594926),(155,1017931725836279922),(156,12886179873),(157,123159665287320),(158,139102315233394),(159,8633923006042299793455),(160,1080966727187955758),(161,123707944304673),(162,138553901629470),(163,7600707102555347607574),(164,7158178967747667476526),(165,1139539913509093490),(166,1080990366620926064),(167,1008912423295762462),(168,138552290533454),(170,6383339152709354840110),(171,704545),(172,3357663238224448061471),(173,4543774792309250191219802957250696),(174,8523418181985845297266),(175,15704973435),(176,17594266632206),(177,17594266599438),(178,15101067297),(180,123708145926177),(181,12214755382),(182,131954281152545),(183,9334903776195881705586),(186,102815948431406),(188,76171181365643433117745182),(190,85772108693537),(192,138550679879734),(193,1080987069697146934),(194,9298194958719639838752),(195,842273747042017394),(196,134155586650226),(197,1008919578711375904),(198,1013423728632528929),(199,139103389237362),(200,138548666654744),(201,1080987068757049377),(207,626432118433662489287721345056),(208,117109934940274),(210,7158178972145177116786),(211,76170591286026749394288670),(213,15705333875),(214,127005875314802),(215,35737886392352),(216,1080981566501314672),(217,5132043908650176421522012046098462),(218,71031550081333810429223058),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,123158188392481),(223,873793445264703622),(224,6510215200),(227,6510313504),(228,102816619602055),(230,16980549746),(231,58034195013916011658469390),(234,6862837375895211745338),(235,62129655382064),(237,9335151502765642449052),(238,563017030879117372),(239,76171182126821592151851066),(241,126458937663518),(242,62129655578672),(245,1135033562149388407),(246,12282200097),(247,569507428808289400993008443424),(249,102816619585650),(250,7600761182039121854492),(251,8301854571866511106062),(253,72544183090809514525769742),(254,6936818045460558168178),(255,138553498452064),(256,102816350888050),(257,100617327632498),(258,35738154893344),(260,1017928977057505394),(262,15101018198),(267,1035927980323299356),(270,15503745147),(271,139104060407922),(272,139102986281074),(273,117660227420275),(274,508950193299922958),(275,126458199490675),(276,9335137987018555408498),(277,128657893802080),(278,9335133493865563725938),(279,67078128787487),(280,67706561197861988341112846),(281,123158188458017),(283,1099002568255373426),(284,7718363195),(291,15168348274),(292,1139534963089530994),(293,1008919572671488015),(294,292764215570333721),(303,211686776753045521),(305,9298240003516101091443),(306,15704440947),(310,69520835334965726346870798),(313,139103388975218),(315,132504104575136),(317,1058389345289101334),(318,7718395991),(319,510086307918688286936800813088),(321,1080977167783157775),(323,1017928977593892978),(325,102816619225202),(326,846779546565165170),(327,138553498493024),(329,139104060145778),(330,7084031653450363699214),(331,869297544232173725),(333,126458199490590),(334,8486515664096163053687),(335,138554908246131),(337,1062978718233084019),(339,139102986403954),(340,123707273183255),(341,128657894416490),(342,1139517370970382450),(343,58033051509449222906961949),(347,102816619503751),(348,1139534962821079154),(350,13893034102),(352,35968457975834282608156703),(354,1013424278388080797),(357,1139539913844637810),(360,1523835),(361,8855365002463449587776),(364,942183),(370,126458199466099),(373,138554169540638),(375,304567404733485990960005644319),(378,1080982121894510673),(379,1035941171979771982),(383,16913350774),(384,1017931176080760946),(385,102816619348082),(386,12550856870),(388,7600923335263932358715),(403,8188223591),(404,69521167655616869062197363),(413,16913326198),(415,126456052006942),(416,9335110950026084720754),(419,15705235574),(420,127007418351694),(424,1139542662556557426),(425,842273747041992818),(426,4612194960923368480800),(427,963869287847886962),(428,35738154827808),(429,76473413581747248604823666),(430,16376160370),(432,102816619528327),(438,1080977166776401949),(439,122407096755090495409217558),(440,864793387331739675),(441,127008761110697),(446,1085491218274820249),(447,1139544861915750605),(448,16912400414),(449,117660227420263),(450,16913350779),(453,113812339212352),(454,8188223575),(456,14161166451),(458,72543149739887109530312736),(459,138548666613784),(460,56524034345510701504708722),(461,15101165762),(462,15704481907),(465,5111761489372904341708802294669344),(466,1139509673315336306),(467,1135035761172635702),(468,126457998794886),(469,1035951071812337760),(471,117655932395550),(472,8188125239),(477,950373334452945035),(478,126456052007027),(479,121509860958346),(480,58033051536480717282738208),(483,139104328925365),(485,7600878292668978028559),(486,76473561025081153355620509),(487,8486511185784228995105),(488,14430077122),(493,14832771266),(494,13691797657),(497,481935193277063238),(500,1139532215182966941),(507,14161641618),(511,842273747646120104),(514,1080990362594336880),(515,170157800778005888907665418252958143086617),(518,76473044466653610939449360),(521,842272097908883612),(522,1013424278388351133),(524,117659959230487),(525,98967590600871),(526,123708078530705),(539,15704932475),(546,1035883993750577169),(549,4390716941745265041422),(561,70730425237371955458736175),(577,549489738181656650),(580,53332488495136),(600,355810211233259546),(605,4169256924873861881881),(612,463918595744325646),(614,355810211233259542),(616,83015275634702),(661,139104395558942),(662,15705071739),(666,1139535512979595432),(737,4169450602749730758703),(739,869282699550007326),(748,100616656707630),(750,1080966172666748955),(775,4169428079254035619857),(800,1139542662825083061),(813,1035908187906162790),(819,1080944184179867760),(823,15705358563),(828,391843406298734618),(853,68727396507755),(902,837749804301860922),(904,864771402066083904),(907,927821796849270862),(912,1008886590141939808),(915,68725987041312),(916,8188248129),(920,1008927826928795800),(937,549489738181656602),(1041,837755294745616398),(1062,1080943081916342302),(1066,508942495779250208),(1077,508942495175229478),(1078,2914833287466285522969),(1085,132504104542368),(1090,9335133469124001595504),(1100,117659958960158),(1101,1135024766056366199),(1130,1008892084880662555),(1136,138553498763357),(1145,481917598876090382),(1152,4353724365610353369110),(1156,4353895502947090292758),(1170,562985691509030944),(1195,138551351009344),(1197,927847080649941007),(1199,67626475421728),(1211,67078129066049),(1223,531478088182710294),(1227,128648162664478),(1228,3948040130970779901969),(1232,139101174456480),(1234,1135009369000501275),(1235,106114214789265),(1240,54408192786748712834834463),(1243,106115422724249),(1247,127005875183751),(1256,927847086018904097),(1262,436899193714614286),(1264,414381199000559647),(1273,37783101309053013278023727),(1286,1974318),(1303,123617277192009961460531234),(1305,4612167953620597465117),(1307,1728663),(1313,1139540462862344379),(1314,391843406298734606),(1318,1040449725516931207),(1323,1139544860908806301),(1336,508960090381475872),(1364,1139539913106481325),(1371,1139531665762648237),(1374,563012083009585200),(1376,123160135016604),(1380,16376455337),(1398,14363025554),(1407,294663884419202946561789394975),(1415,123155772473377),(1417,91812442529806),(1429,4169256924873861890073),(1433,98967590600734),(1434,481935193277063182),(1436,8486511180284925698087),(1438,1035941169831927838),(1444,508942495175196686),(1445,79170139185167),(1446,113259361722383),(1451,1892398),(1457,508942496047685664),(1459,62128917176352),(1463,126458199982199),(1469,1974499),(1471,435806883542358030672054009992),(1473,106115422920864),(1479,1080992561818869790),(1483,16912441374),(1485,139101174456496),(1494,4353895502396998934550),(1497,129204831051806),(1501,8855364996965891448886),(1508,927841582420713487),(1519,409857804741091353),(1530,869283245211238416),(1540,118209782366361),(1541,128655343706227),(1544,4612194984014454849553),(1572,123705192759430),(1574,1080943078694838302),(1575,118210050842771),(1594,927840490828922958),(1595,8486430115490425069607),(1598,85214298890262),(1603,1008919573410086987),(1604,481918149437243418),(1608,1695790),(1613,1008905284121591904),(1616,4543735173391551892811294102880392),(1619,123155504037921),(1621,1035926881885814886),(1627,8486470663288825241750),(1653,562985691509096480),(1655,9335061411529963667552),(1659,128656685883470),(1671,7600923311622351831078),(1674,535987736466440234),(1700,3947895998188370518033),(1708,138554572234864),(1715,1080962878159519856),(1723,123158188490785),(1725,3948040130970779901981),(1734,1080990362393010288),(1740,128655343706142),(1741,10469466139),(1746,4612194984015662800913),(1748,8855491099955487432747),(1749,138554169581598),(1752,927843781712404495),(1755,1053968764628787306),(1772,9335151502765776666776),(1777,1035927980054863896),(1779,102266796204086),(1785,3210089279036695240729),(1790,132504104444049),(1796,126458199466074),(1809,3209945155602215018513),(1810,1008919579114192929),(1817,4612194978517702271008),(1848,126456051982426),(1849,1053965470992777249),(1859,123158187950113),(1865,1035941176207663182),(1866,1053968768856678506),(1868,4169401060405050335257),(1873,1080990366620901488),(1882,17594266632214),(1885,1035951071812313184),(1890,1008911882129981473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577123 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f407dc3270f3d 0x8e43cf411585a2 0xc5400c885482e7 0x1c9440983590626) (w 0x36dc2e6825b0416 0x15d405080a91b1a 0x6608a80a51922 0xc2052c3270df5)) (q (w 0x19bc64882730512 0xc603e85750032 0x8f409282570375 0x278208ac11d11e6) (w 0x1f43cb87730176 0x45403e83711d6a 0x123c0ee831d0636 0x10c01887a70a96))) (q (q (w 0x174c07780930e22 0x1e8405f87990f2e 0x1c3c3cd87a30f3e 0x84168807d0ee6) (w 0x15d400c80a91922 0x2340ea40318186 0x91c1d483bb0382 0x1e243bb866f031e)) (q (w 0x174c07780930e1a 0x345205fc0210f0a 0x1d4a08ec86b0a0e 0x3a4092836f0176) (w 0x6ec0fd80838106 0xc840f285050a3e 0x152c24781df0646 0x1df412d80bf0f1a)))) (q (q (q (w 0x1e1c3c487850efe 0x3244168870b0f02 0x3fc40540bb8152 0xfac03c823e817f) (w 0x82c64881c107da 0x2342318c91017e 0x80c0db83a90776 0x63c139824706ba)) (q (w 0x2ec3378021039a 0x96c06185750032 0x20c205fcc910062 0x3e416d40e9924a) (w 0x1aec0718eb481ff 0x21ac08a81d101fe 0x82c41087330086 0x26941ac8313062a))) (q (q (w 0xe8c1aa8c9104b6 0x24c648802100fa 0x2fc02380e9004e 0xc405d8c9104b6) (w 0x30c2ba80190152 0xea41dd808c804f 0x10e010818f048e 0x10c41a83191911)) (q (w 0x352400286930cce 0x1f146d4882d0bba 0x324401880bb004e 0x15d433780c30042) (w 0x21340e040058032 0x9cc10181b70086 0x1bfc37a83550e06 0x1437386e90dda))))) (q (q (q (q (w 0x8403e866f0032 0x15e464885750186 0x661598070800b 0xd740dc81b70311) (w 0xb442338222804f 0x119c11b4031800a 0x10e0e6822d0cde 0x119c02340718af2)) (q (w 0x1401880710152 0xeba002c5790aea 0xe340ab403188ce 0x1c61e78156808f) (w 0x11f456483cd02dd 0x2360e682ad07ba 0xb4403e857900e1 0x5a406b4093800a))) (q (q (w 0x30c03e81ed0126 0x1b92002c56f000a 0x28403e8757007e 0x2dc0844093800a) (w 0x2d9c37740bb800a 0xfc05fc6ff0dea 0x5e205dc0050176 0x5c0b940c38366)) (q (w 0xa543c940d780fa 0x3a64ad807d000a 0x1e643d082d301ae 0x2ec0c5809300fa) (w 0x302c02540d7800a 0x17345ab86fa81ff 0x1406b803f01fe 0x35428c40ff8176)))) (q (q (q (w 0x74437983e3071e 0x12c2e686fb1a1e 0x1bf41f980ff0416 0xfc37786ff0dea) (w 0x302c0d5818b01ae 0x35600280bb00fa 0x3bc06bc0290269 0x1402582b90ba6)) (q (w 0x1f400b879f05a2 0x3fc1e087a681ff 0x1e4c3cc80170cde 0x2ec03e803f0f46) (w 0x5e06a8093000a 0x4341e380d700e5 0x366402581a716ae 0x5c37786ff0dea))) (q (q (w 0x35404980050176 0x1e8416980e8802f 0x2ec03e803f0f32 0x1ba2049c017000a) (w 0x5c04986e70186 0x5e002807d01aa 0x1f43bc830906b1 0x119c00b4093800a)) (q (w 0x30e16882270177 0x35616880bb0705 0xd6c0c286ab1055 0x2ec084866f104a) (w 0x5c06a88270f0a 0x256c0e740c38186 0x1403e87730dd2 0x2de00280b681ab)))))) (q (q (q (q (q (w 0x5c3c285d30419 0x37cc3ec40d78152 0x3bc0c285d3081a 0x133c002809f08ce) (w 0x2a406b80c3002e 0x49c12f868e813f 0x2ec0778e090ba6 0x2a406180d7013e)) (q (w 0x27e00b80a903c6 0x1eac14e82ef0095 0x1e443bb87c50dda 0x27c004800f0026) (w 0x30c00b800500fa 0x25da061cb57013f 0x1f43ab876d1bce 0x15cc04f40a18142))) (q (q (w 0x286050804b02be 0x208a06ac41d01a9 0x35e00286e71b62 0x2d8c18b84b10d79) (w 0x96c04980d71b36 0x5c061841d01aa 0x1aa471186848127 0x89433940d5800a)) (q (w 0x2d3406a844b1be6 0x2d3401640d5800a 0x24c23d80d5000a 0x3bc2b980b704b6) (w 0x27c00b80c30176 0x5643ff402d8142 0x1e243ee86ff0186 0x1f32016c005005a)))) (q (q (q (w 0x173c5b1818f0632 0xb4423380ef0096 0x1e443bb87c516ae 0x27c016837906ee) (w 0xf3a00bc07d002e 0xb4400b815700fa 0x24e20e8142805b 0xb600b807d005a)) (q (w 0x1f40de847b025d 0x2d5c016409f802e 0xb4402340a1813e 0x15cc0164047802e) (w 0x27cc74340bb813e 0x2840028e251d8a 0x23400a80bb1ce6 0x5b40168d77008e))) (q (q (w 0x5c03e8233013e 0x5c03e809f0126 0x1f40b480d8805b 0x283400bc02d002e) (w 0x11e002803e805b 0x2a42e9846f01dd 0x11ec03e80470f3e 0xb402380b6811b)) (q (w 0x13c3cf404788ce 0xb400280a90ba6 0x1f402380ef011a 0x13e237869a808f) (w 0xba420382511249 0x1c0c37b86df19d6 0x1bd405485cd0452 0x1bbc03e86e90dce))))) (q (q (q (q (w 0xb402786fb000a 0xb62338017008e 0xa6a027c0a70a55 0x15b41688047005a) (w 0x15b41e7402d802e 0x59c0ab813900ea 0x5c03e82d1005a 0x11e576818e805b)) (q (w 0x1406c803f0dd9 0x16016807d0f22 0x24002829d018d 0x15b4016800f0026) (w 0x5e1768005802e 0x12016c24f03ad 0xcc4002403f8666 0x23610a800480fb))) (q (q (w 0x12049c21b0009 0x4ac002409f834a 0x29e19680048143 0x12054c3070009) (w 0xc3400240b78616 0x30e19c80048177 0x12063c30f0009 0x5d400240d583e6)) (q (w 0x366197800481af 0x12074c2010009 0xcdc00240ef8426 0x45619a800481ff) (w 0x12092c2090009 0x92400241279552 0x4be52180048257 0x1209acb9b0009)))) (q (q (q (w 0x26dc002414387fe 0x5a6146800482b3 0x1208fc11f0009 0x33bc00241238246) (w 0x5be181800482db 0x120b9cc4f0009 0x104c002417586a6 0x4fe09f800482ef)) (q (w 0x1620a0c1410009 0x1540024059802e 0x5e629a800480ab 0x120bfc2b70009) (w 0x7c0024185860a 0x6261cc8004803f 0x120c5c1fd0009 0x15c00241118222))) (q (q (w 0x4de09b800480af 0x120caca570009 0x17400241998602 0x1fe03f800480bb) (w 0x120cdcb830009 0xa2c00241a58682 0x5260a48004834f 0x12036c06d0009)) (q (w 0xa5c00241b79342 0x53e00b814e8373 0x1201ac0350009 0x57400241bd8392) (w 0x41e083800482bb 0x120e4c3610009 0x6d40024187830e 0x72e4428004836b))))))) (q (q (q (q (q (q (w 0x12065c0cb0009 0x4a4002406780ce 0x1609880048253 0x61200bc0170089) (w 0x57c02540458bb2 0x32606481548263 0x7d20aac1090455 0x4a4014819506da)) (q (w 0x7340c780e915da 0x42433783bd04e6 0x1fc02341cf9922 0x73c03fc03300d2) (w 0x7aa0e7c1090cde 0xbfc7518e9303de 0x73e0e78c910212 0xd601a814f0dd1))) (q (q (w 0x2dbc00381090165 0x552003c1cf0002 0x1e50680071d76 0x4c2059c3e902a5) (w 0x41c0a4414f8212 0x3fc08f40d781ae 0x32419440118022 0x2a4060801f0d1e)) (q (w 0x32ac1f983b901fe 0xbdc6db86fb0ff6 0x50408480230b9a 0x1141e3801101ae) (w 0x20aa008c033044e 0x173417b87fb1c66 0xcc0a080110096 0x4650680071922)))) (q (q (q (w 0x389401a82e5045d 0xf2011c0330002 0x42464880230022 0x34a008c0070056) (w 0x61c08b831111c2 0x108c06b817502d2 0x9cc0cc8125010e 0xf7c06a81090cde)) (q (w 0x1c0088a0d00aa 0x4603f8384800f 0x1b0c3b8832506b1 0xf2a011c75700c2) (w 0x20201ac1610cf2 0x1c084810d0022 0xb92022c14f007b 0x116003804508ce))) (q (q (w 0x19bc02284670331 0x1e01e80070212 0xf608a807d0835 0x26a022ce330ec5) (w 0x1d8a03ec89b00b2 0x1fe02585d70382 0x12c03ec07d0075 0x1e5ab8006810f)) (q (w 0x26e4d3805f18e9 0x5aa060c19d036d 0xe601c8573019a 0x2ea064c4cd000d) (w 0x66c04d40bb8a82 0x19dc6268c108137 0x18402240cd8dfe 0x1db43b08a330d86))))) (q (q (q (q (w 0x1163b5875d0ee2 0x612030cb130309 0x2d9c3cc40d383ce 0x1c5a06bc7a30f26) (w 0xa8a083c72116ce 0x2340938559077e 0x2360b981070392 0x38402584cd05ed)) (q (w 0x5cc04680030652 0x15cc0198405000e 0xa7c06e408d8072 0x1aa06ec17f037a) (w 0x12c08882f714e2 0x41c00f8093018e 0xcc0b980dd0652 0x101401c8573011a))) (q (q (w 0x1ae23385730066 0x1ac2b98033044d 0x23616c86fa80d7 0x2a2035c06b0ae6) (w 0x11740df801f01de 0x4841c78391149a 0x5b43208c9b190e 0x6ac1b98b671016)) (q (w 0x2a6003817301da 0x124404280c30d95 0x1f441e881c70916 0x1c07681ab06e6) (w 0x1ac01c80a90fa6 0x173c5b387e4810b 0x9f43ed40a98096 0xe7404280a90f9e)))) (q (q (q (w 0x2adc1e8408580d6 0x1f746bd86d907d2 0x359c23587ff105a 0x3b41b981cb0c82) (w 0xe40d881ab000e 0x214406806b073a 0x1e9c1e08798810b 0x22403040a98056)) (q (w 0x2152077c25b01bb 0x6612d83590032 0x1f6a054c0ef0151 0x1f8401587930032) (w 0x2a400385010e2a 0x21403580070072 0x1c9400c882a8153 0xe740258db70b9a))) (q (q (w 0xe401580a901ae 0x2a6042806b000e 0x35e01582050f45 0xbe4068819005d) (w 0x20640178a2f01ad 0x1e8c12a88350e56 0x35e3ee80070056 0x35c23784070d6d)) (q (w 0x2064003825104aa 0x1e8c41a87dd0e56 0xba06bc80d0056 0x1cac00380d70036) (w 0x1fba00dc8350fba 0x2a400d882d04fa 0x6e0358039010a 0x106c04484d105b9)))))) (q (q (q (q (q (w 0x50c09f803f18ea 0xabc363402f80ae 0x1e9c08587a1083a 0x1e8400380d3005e) (w 0xe4035801b0056 0x1fcc38c8018810b 0x12c2e784670fda 0xbc280839d010a)) (q (w 0xe4035801b01a6 0x119c3e74019800e 0xe7400c804b0b9e 0x1c076801b00d6) (w 0x19046b3401980d6 0x2cd2017c0570396 0x28cc36c841d05ea 0x12c2e787ef0ffe))) (q (q (w 0xe74069802f106a 0xa0c202882d0fba 0x1c01c801b0032 0x2fc00cc06b073a) (w 0xbe01f86408037 0xc201fc0571666 0x6c00c806b073a 0x3ea00dc56d0033)) (q (w 0x992018c39d0056 0x7440c240578ad6 0x7c06382070486 0x1ae1c88cb6803f) (w 0x224003801f02e6 0xe400c805705ca 0x328200fc0070036 0x196c0508053009a)))) (q (q (q (w 0x1ac01580fd01f2 0x1a3c0c28133003e 0x5cc2e6824f04b2 0x15ac018805705ca) (w 0x1c01c801b0032 0x244003803901ba 0x6c00c856b073a 0x642b5839d0162)) (q (w 0x6c04640198036 0x6e2ba80198032 0x6a406180a10165 0xaf400c401f8082) (w 0xac1c540318072 0x15e400c40418b9a 0x209c12d8060809b 0x100c06f801e80a7))) (q (q (w 0x119c237838900ca 0x8401583d1005e 0x64235803902e6 0x98c0e28104803f) (w 0x1ec347801f030a 0x6c020805300f2 0x173400381730cb6 0xb9400c80390042)) (q (w 0x642b78031009a 0x6c02680a48037 0x2d401c8019025a 0x2c3c02f80508033) (w 0x26c464d401b82ce 0x5640dc8ca704ea 0x269c0b3819b0036 0x564653401f82ce))))) (q (q (q (q (w 0x7e00f8b0f0043 0x66c58789a70035 0x171c010401b82ce 0x1aa200dc1670036) (w 0x1e8a010cc771202 0x1e4c3cf86810c1e 0x11fc1d98b7e8063 0x7340ed80ff06a2)) (q (w 0x30c05d86088073 0x27c04e81a10072 0xb2c04c8007004e 0x9e00c81cd0296) (w 0x7340d480c31bb1 0x1cc201cc0190132 0x14f4061821f1582 0x2640138093016e))) (q (q (w 0x9e01c80190296 0x1c11981470365 0x31f401340398032 0x8cc01c80070366) (w 0x9e00c80990832 0x10600c81cd1bb1 0x1dc10f83db02b5 0xd4401b813b0a7a)) (q (w 0x10407f80c302f2 0x26420c80390296 0x9c00180190596 0x724080816e8007) (w 0x640d280cb0132 0x9c2b58002804f 0xc1bf839a8007 0x1e4a001c019039a)))) (q (q (q (w 0x1a94374875710da 0x1334070816e804f 0xde00c8055000e 0xe635482e30eb9) (w 0x8cc0038855004d 0x25a020c0190252 0x1d5c026c79f0baa 0x254171806280a3)) (q (w 0x46a029c0c90322 0xb0475d87691776 0x96c04480530096 0xe400380190252) (w 0x1a6c17186e480a7 0x104028805300af 0x10611985730006 0xe02028c233004d))) (q (q (w 0x15ac02040539766 0x8142fa895e8083 0x13343e987e10e52 0x242437d4061800e) (w 0x18600380610dca 0x18401c80c900ad 0x144020841916de 0x15cc00180070466)) (q (w 0x9e01380068083 0x1c028c08903ed 0x3a4c15482cc80c3 0x1c030875d18ee) (w 0xc02985730082 0xc03080388007 0xc02b8041004e 0xe02080bd004e)))))))) (q (q (q (q (q (q (q (w 0x8cc00180370dd1 0xc445b186fe8073 0xe401b80050ad6 0xc00380190466) (w 0x69c0658c48800b 0x64001800502de 0x1611980268007 0x8a4094819f0461)) (q (w 0x9e00380890032 0x1aa43ae8b2b0691 0xc1a384190192 0xe60028233000e) (w 0x1c094802704fd 0x58a020c56d0032 0x15e2eb80539792 0xe4020803b0832))) (q (q (w 0xe60028233000e 0x2af2020c0c50095 0x1dac3b887631776 0x64094825b15fe) (w 0x18e1a3856d000e 0x640038b2b0251 0x1d7435480050466 0x8cc00180630ada)) (q (w 0x1ca2031c039000a 0x15c00384cd018a 0xe4031803b0832 0x1411980070006) (w 0x18e00183468073 0x8cc03180271d25 0x12a013c039000a 0x1c26680e7015e)))) (q (q (q (w 0x1ae1d3804a80cb 0x12475d406580ca 0x102024c06503d6 0x9c02480419d26) (w 0x9e01c82330006 0x1d72024c4190191 0x10645b780490042 0x8cc0038039004e)) (q (w 0x8a40d94021800a 0x4a2013c019000e 0x640038b8f0b86 0x9c381856d0073) (w 0xc03185d50df6 0x1b9437a86ef0466 0x14aa024c021000a 0x2cac17586ff0146))) (q (q (w 0x1a6c37280491132 0xc11980050042 0x1843c94005800e 0x119c0024021800a) (w 0x32467b87288093 0x12420c80030042 0x12401d841900ae 0x8600280bd000e)) (q (w 0x64595804f0dfd 0xbac372869b000e 0x12423388988093 0x1401086e9017a) (w 0xc09880058006 0x19bc22b815c8043 0x6406a812b027a 0x8cc01b80048093))))) (q (q (q (q (w 0x13c1198026809f 0x1cc2b681b2804f 0x64003804f004e 0x152013c0210466) (w 0x120a01cc0190072 0x108c379805b132e 0x57c02a8b7b024a 0x6403386f50072)) (q (w 0x2e3c2e186fe8073 0x1bd401c80730ada 0x9c033804f0dd2 0x15400180070042) (w 0x119c010c019000a 0x8405e8036804f 0x1643794039800a 0xfc027c0670096))) (q (q (w 0x57c00380ed01a6 0x15b414d403f8032 0x840af80bd007e 0xe43788003000a) (w 0x48c5764003804e 0x35400381cd027a 0xa002c0490032 0x15e400140218aea)) (q (w 0x1d5c1d8879e804f 0x6400183df00aa 0x12440ca82168073 0x3aec73884890916) (w 0x10c034803912ee 0xc1ef8055039a 0x6401080270252 0x23a01fc0030ade)))) (q (q (q (w 0xfc00c80270042 0xfc0b28232807f 0xfc4ab8038807f 0x12ec1cb4039804e) (w 0x532021c181000e 0x93437240499ab2 0x12412d80430d36 0x10a024c00716de)) (q (w 0x6400183df00aa 0x15e59580068087 0x6ec247808302c5 0xba417383230ec6) (w 0x96c0d783590046 0x8e3b28707000e 0xba4173800b0239 0x8c07280e310aa))) (q (q (w 0x152c02b87650ed2 0x3a540f58de31ce2 0xc1ef80550086 0xcfc1c280070032) (w 0x1240948021070a 0xc1ef80550072 0x15bc013803f0032 0x2f411940038006)) (q (w 0xa415340038006 0xc02e80d90032 0x8607380c88017 0x39c00580c902a1) (w 0x123c74c40238096 0x3a4c0f58e711d76 0x15cc005802b0046 0x64001856b0252)))))) (q (q (q (q (q (w 0x15cc001802b028a 0x378c1cb40238016 0x15cc005802b0046 0x65c08940238006) (w 0x93c12e80a706ca 0x6044ee811b0d86 0x1da43b187611776 0xac01186e51792)) (q (w 0x4a400385730016 0x8e00c80030ad6 0xe5c0a88df3000d 0xac5b7803b0096) (w 0x263c37a40278006 0xec0058027167a 0xac0118b6f0832 0x119c011c5730006))) (q (q (w 0x2d340d1809a804f 0x1c13d8a450053 0x9c20c803b0046 0x7201cc0030056) (w 0x1bfc307867717ea 0x1c01c86ef0df6 0x8c26785730016 0x15ac01580270076)) (q (w 0x1b92011c0030032 0x1064003802300a6 0x8e001802b004e 0x26c0cb8bdf0d95) (w 0x1c3e88da50d0a 0x1f6c00187d30fc2 0x58a013c0230016 0x843ee80270052)))) (q (q (q (w 0xc2b6800701ce 0x9e71986ac8043 0x1adc01380510d5d 0xac01086a90d76) (w 0xc2b680070016 0x1bbc00580d08043 0x66c02f8b32804f 0x1bd406681a3134e)) (q (w 0x1bf438186ff004e 0x8c00580070dde 0x112013c0030ada 0xac2b680270042) (w 0x8600180230016 0x25435d87270d5d 0x2c01584cd01ce 0x20aa013c003000e))) (q (q (w 0x144013402981d6 0x104001802b000e 0x8c00580030056 0x37f436140278042) (w 0x26640258a330226 0xe601587610056 0xe9c01c80810ec5 0x9c3ae87710ed6)) (q (w 0x84076800b0056 0x9e01180070006 0x1b9437d8dab0761 0xc0158021004e) (w 0x15e4005c0230016 0x63c1eb83f68043 0x4dc06c82a70526 0xc02e85750cde))))) (q (q (q (q (w 0x8e010800b0032 0x39c1448bad0051 0x185c6d58437015e 0x15d40118021000e) (w 0x1b52013c04b0016 0x36940898bdf00da 0x3aec2ea86fb0ff6 0x9c0f58de31d46)) (q (w 0x8c01580070556 0xc00585750ade 0x2f7c3fd40298042 0x378c2ea86fb0daa) (w 0xac014806f004e 0x9e01080030016 0x2c2ba802b00d6 0x1d8a005c0230006))) (q (q (w 0x2dbc3b0872708ce 0xac01387710016 0x2e01180210006 0x6a010c9a706ad) (w 0xc005801b803e 0x2e5c0b88190803f 0x10541f6804b04da 0x15ac00e817d169a)) (q (w 0x59c00385730aea 0x940ab85d700ba 0x7c015800b0002 0x8200ec0190006) (w 0xcea010c19b00be 0x940ab85d700ba 0xc015800b0002 0x9dc03a81768047)))) (q (q (q (w 0xc0cd801f10f6 0x5f2013c00b02ce 0x9c076802100de 0x64003801d0046) (w 0x7c005800102ce 0x2d2440640018006 0xe3cc8b390496 0x2912005c395000d)) (q (w 0x9ea00ec00712b6 0x5c33c401f81e2 0x9040788019000e 0x96c00f8c770fb2) (w 0xec003800b003a 0x1224001400b96de 0x60c01d8007003a 0x15d400681b30916))) (q (q (w 0x64003846f07ba 0x12a001c5730002 0x3a4a006cb6702a2 0x1c026800d15fe) (w 0xeaa006c0190252 0x2eec06d4017851e 0x1d5c0c08bc90ed2 0x640948017001a)) (q (w 0x602006c145000e 0x514006807d0016 0xe2ba80030ae6 0x35416b8a370279) (w 0xd3a005c0030032 0x6d40e281c3030e 0x3cc07b818b0232 0x400382d7030a))))))) (q (q (q (q (q (w 0x2c2b9801901aa 0x2001c56b0006 0xe001800b88f6 0x4e400080190159) (w 0x15ac0c9400d8006 0x942eb8096802f 0x76006800302ae 0x542eb828f0171)) (q (w 0x5ec0128157001a 0xc00b8003003a 0x942eb800d0702 0x622006c00302ae) (w 0x400c80f301ee 0x3540c3809305ae 0x132422240158032 0x2d2c01883ed04da))) (q (q (w 0x15cc20e82c513a2 0x55c0b38007031a 0x400a800d06fa 0xf72001c0030272) (w 0x88407f829307ae 0xbc0e68ac9074a 0x2006c0190002 0x1f404b401588de)) (q (w 0x1f43944017802a 0xc0068385002a 0x15b4001800d002e 0x3a42378046802f) (w 0x76000801904e6 0x4400e8015010d 0x4600180170cde 0x4200bc66f0039)))) (q (q (q (w 0x13c378401d806e 0x3540008c09000a 0x7400c800302be 0x17ac74340058022) (w 0x12c00280031ce6 0x140ab80250bae 0x1c400c81ac8023 0x14001801102be)) (q (w 0x26fc01e818a803b 0x174c05582d7030a 0x1409c81570002 0x7400c801101aa) (w 0xc008815f0096 0x15cc00640038016 0xb409a40058ada 0x4a4081812f0a92))) (q (q (w 0x17400c856b021e 0x2e00080030182 0x14005822901d9 0xc00c805d000e) (w 0x15d42bc8016800b 0xd46d54005800a 0x1403f80030056 0xc015803b021e)) (q (w 0x1bec30786fe8017 0x2d3452286770dde 0x66c02f8176801b 0xc0ce8159134e) (w 0x340c040118002 0x6c00a803b16de 0x1c00280030056 0x1e2b580110ae6))))) (q (q (q (q (w 0x5400581c111a9 0x1c001800102b2 0x5444c8011021e 0xe14001804b0056) (w 0x7fa003c005000e 0x23842378b6f038e 0x14015800102b2 0x6c00180070ada)) (q (w 0x5406740078006 0xac2ba8579070a 0x11ec00280070006 0xe1bc80018002) (w 0x2002c0090001 0x3c000400786ee 0x2e00980008013 0x1eba006c21d0001))) (q (q (w 0x415f80f50116 0xac0778790801f 0x199c3d5800f0eb6 0x2c000800d0dda) (w 0x165ab80050012 0x17342ea81250eb5 0x260008003000e 0x1ecc01985e1050d)) (q (w 0xe00380030002 0x143de80090096 0x15ac29640058002 0x12a003c001000a) (w 0x142b687bd0012 0x1ef2002c001000e 0xc02580090af2 0x1000a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h79 h92 h95 h108 h109 h119 h123 h124 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4130 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),Z2040,Z3220⟩,⟨Z314,Z1228,Z2286,Z3903⟩,⟨(R Z560 u79 79),Z1479,Z2594,(R Z3978 u79 79)⟩,⟨Z790,(R u98 Z1732 98),Z2859,Z4057⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,Z2062,(R u63 Z3267 63)⟩,⟨Z382,Z1277,Z2345,Z3923⟩,⟨Z631,Z1513,(R Z2671 u60 60),Z4000⟩,⟨Z822,Z1795,Z2926,Z4074⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u108 (R u98 Z2158 98) 108),Z3495⟩,⟨(R u1 Z426 1),Z1350,(R u63 Z2392 63),Z3943⟩,⟨Z707,Z1541,Z2733,Z4022⟩,⟨(R u82 Z903 82),(R Z1903 u109 109),(R u124 Z2995 124),Z4094⟩⟩,⟨⟨Z275,Z1200,(R u124 (R u108 Z2252 108) 124),Z3794⟩,⟨Z512,Z1399,(R u108 Z2479 108),(R Z3962 u79 79)⟩,⟨(R (R Z748 u31 31) u143 143),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2799,(R Z4040 u109 109)⟩,⟨Z948,Z1962,(R u63 Z3127 63),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z2044,(R (R Z3225 u125 125) u128 128)⟩,⟨Z320,Z1235,(R Z2302 u173 173),(R Z3908 u109 109)⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u179 179),Z3984⟩,⟨Z794,(R u98 Z1739 98),(R (R Z2883 u55 55) u184 184),Z4061⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),Z2088,(R u63 Z3274 63)⟩,⟨Z399,Z1285,Z2370,Z3928⟩,⟨Z650,Z1527,(R u124 Z2682 124),Z4008⟩,⟨(R Z826 u79 79),(R u108 (R u98 Z1827 98) 108),(R Z2935 u185 185),Z4079⟩⟩,⟨⟨(R u1 Z211 1),(R u119 Z1162 119),Z2186,Z3560⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u155 155),(R u63 Z2399 63),Z3948⟩,⟨Z717,Z1547,Z2753,Z4027⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R u124 Z3004 124),Z4098⟩⟩,⟨⟨Z282,Z1211,(R u108 Z2256 108),Z3817⟩,⟨Z519,Z1411,Z2512,(R Z3966 u79 79)⟩,⟨Z778,Z1659,Z2804,Z4044⟩,⟨Z960,(R (R Z1984 u55 55) u167 167),(R u63 Z3137 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1052,Z2052,(R u63 Z3232 63)⟩,⟨Z333,Z1248,Z2333,Z3913⟩,⟨(R u108 Z604 108),Z1500,(R u119 Z2627 119),Z3988⟩,⟨Z814,Z1763,(R u119 Z2889 119),Z4066⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u82 Z1115 82),(R Z2112 u109 109),Z3325⟩,⟨Z403,(R u18 Z1290 18),(R Z2376 u109 109),Z3933⟩,⟨(R (R Z667 u79 79) u109 109),Z1532,Z2696,Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u98 Z1839 98) 108),(R (R Z2959 u123 123) u125 125),(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1184,(R (R Z2193 u44 44) u171 171),Z3632⟩,⟨(R u65 Z452 65),Z1381,(R (R Z2456 u44 44) u176 176),Z3952⟩,⟨Z721,Z1606,Z2779,Z4031⟩,⟨Z917,(R u98 Z1942 98),(R u63 Z3031 63),(R Z4104 u109 109)⟩⟩,⟨⟨Z289,Z1216,(R u124 (R u108 Z2261 108) 124),Z3868⟩,⟨Z531,Z1466,Z2539,(R Z3970 u79 79)⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2841 119) 127),Z4049⟩,⟨Z969,Z2016,Z3177,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4145,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,Z2056,(R u63 Z3239 63)⟩,⟨(R Z348 u79 79),Z1265,Z2341,Z3918⟩,⟨Z621,Z1504,(R Z2644 u123 123),Z3995⟩,⟨Z818,Z1789,Z2897,Z4070⟩⟩,⟨⟨Z184,Z1126,(R u98 Z2148 98),Z3488⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R Z2380 u109 109),Z3937⟩,⟨Z681,Z1536,(R (R Z2724 u55 55) u181 181),Z4018⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,(R (R Z2964 u123 123) u125 125),Z4090⟩⟩,⟨⟨(R u65 Z237 65),Z1190,(R u108 Z2205 108),Z3703⟩,⟨Z497,(R (R Z1391 u92 92) u123 123),(R (R Z2460 u44 44) u176 176),Z3957⟩,⟨Z737,(R (R Z1630 u31 31) u160 160),Z2788,Z4036⟩,⟨Z935,(R u98 Z1949 98),(R u124 (R u108 Z3111 108) 124),Z4108⟩⟩,⟨⟨Z300,Z1224,(R u108 Z2267 108),Z3899⟩,⟨Z548,(R (R Z1470 u31 31) u157 157),(R u98 (R u82 Z2577 82) 98),(R Z3974 u79 79)⟩,⟨Z786,(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2849 119) 127),Z4053⟩,⟨(R u82 Z997 82),Z2025,(R Z3199 u190 190),(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4132 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2041,Z3221⟩,⟨Z317,Z1231,(R Z2297 u173 173),Z3905⟩,⟨(R Z564 u79 79),Z1490,Z2596,(R Z3980 u79 79)⟩,⟨Z791,(R u98 Z1735 98),Z2874,Z4058⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1075,Z2064,(R u63 Z3268 63)⟩,⟨Z389,Z1280,Z2367,Z3924⟩,⟨Z632,Z1515,(R Z2673 u60 60),Z4004⟩,⟨Z823,Z1796,Z2930,Z4075⟩⟩,⟨⟨Z194,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3496⟩,⟨(R u65 Z434 65),Z1351,(R u63 Z2394 63),Z3944⟩,⟨Z711,Z1542,(R u119 Z2739 119),Z4023⟩,⟨(R u82 Z906 82),(R Z1904 u109 109),Z2997,Z4095⟩⟩,⟨⟨Z276,Z1202,(R u108 Z2253 108),Z3800⟩,⟨Z513,Z1400,(R (R Z2485 u111 111) u128 128),(R Z3963 u79 79)⟩,⟨(R (R Z749 u31 31) u143 143),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2800,Z4041⟩,⟨Z949,(R (R Z1979 u55 55) u167 167),(R u63 Z3128 63),(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,Z2045,(R (R Z3226 u125 125) u128 128)⟩,⟨Z329,Z1236,Z2329,Z3909⟩,⟨(R u108 Z595 108),(R (R Z1497 u95 95) u125 125),(R (R Z2620 u55 55) u179 179),Z3985⟩,⟨Z795,(R u98 Z1740 98),(R (R Z2884 u55 55) u184 184),Z4062⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2093,Z3317⟩,⟨Z400,Z1286,Z2371,Z3929⟩,⟨Z652,Z1528,(R u124 Z2690 124),Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2947,Z4080⟩⟩,⟨⟨(R u1 Z212 1),(R u119 Z1168 119),Z2190,Z3582⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u155 155),(R u63 Z2401 63),Z3949⟩,⟨Z718,Z1548,Z2755,Z4028⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3016,Z4101⟩⟩,⟨⟨Z283,Z1213,(R u124 (R u108 Z2257 108) 124),Z3823⟩,⟨Z522,(R Z1418 u60 60),Z2525,(R Z3967 u79 79)⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2834 119) 127),Z4045⟩,⟨Z961,(R Z2006 u111 111),(R u63 Z3138 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z2053,(R u63 Z3233 63)⟩,⟨Z336,Z1251,Z2336,Z3914⟩,⟨(R u108 Z606 108),Z1501,Z2630,Z3992⟩,⟨Z815,Z1765,(R u119 Z2891 119),Z4067⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4162,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1119 82),(R Z2115 u109 109),Z3327⟩,⟨Z404,(R u18 Z1299 18),(R Z2377 u109 109),Z3934⟩,⟨(R (R Z668 u79 79) u109 109),Z1533,Z2710,Z4015⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1840 98) 108),(R (R Z2960 u123 123) u125 125),(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1186,(R (R Z2195 u44 44) u171 171),Z3635⟩,⟨Z459,(R (R Z1388 u92 92) u95 95),(R (R Z2457 u44 44) u176 176),Z3954⟩,⟨Z722,Z1619,Z2781,Z4033⟩,⟨Z922,(R u98 Z1943 98),(R u63 Z3035 63),Z4105⟩⟩,⟨⟨(R Z294 u66 66),Z1217,(R u108 Z2262 108),Z3895⟩,⟨Z541,Z1467,(R u34 (R u18 Z2551 18) 34),(R (R Z3971 u79 79) u109 109)⟩,⟨Z783,(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2843 119) 127),Z4050⟩,⟨Z970,Z2019,Z3185,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,Z2057,(R u63 Z3242 63)⟩,⟨(R Z350 u79 79),Z1268,Z2342,(R Z3919 u79 79)⟩,⟨Z622,Z1507,Z2647,Z3996⟩,⟨Z819,Z1790,Z2901,Z4071⟩⟩,⟨⟨Z185,Z1129,(R u98 Z2151 98),Z3489⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u63 Z2385 63),Z3939⟩,⟨(R Z694 u142 142),Z1538,(R (R Z2726 u55 55) u181 181),Z4019⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,Z2965,Z4091⟩⟩,⟨⟨(R u65 Z238 65),Z1191,Z2211,Z3756⟩,⟨Z498,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u108 Z2472 108),Z3958⟩,⟨(R (R Z745 u31 31) u143 143),(R (R Z1631 u31 31) u160 160),Z2793,Z4037⟩,⟨Z936,(R u98 Z1950 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4109⟩⟩,⟨⟨Z308,Z1225,(R u124 (R u108 Z2268 108) 124),Z3900⟩,⟨Z554,(R (R Z1471 u31 31) u157 157),(R u98 (R u82 Z2583 82) 98),(R Z3975 u79 79)⟩,⟨Z787,(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2850 119) 127),Z4054⟩,⟨(R u82 Z999 82),Z2028,(R Z3200 u190 190),(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1021 u92 92),Z2042,Z3222⟩,⟨Z318,Z1232,(R Z2299 u173 173),Z3906⟩,⟨Z565,(R Z1494 u95 95),Z2603,Z3982⟩,⟨Z792,(R u98 Z1736 98),(R (R Z2880 u55 55) u184 184),Z4059⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z2070,(R u63 Z3272 63)⟩,⟨Z391,Z1282,Z2368,Z3925⟩,⟨Z633,Z1516,(R u124 Z2678 124),Z4005⟩,⟨(R Z824 u79 79),(R u34 Z1802 34),(R Z2933 u185 185),Z4076⟩⟩,⟨⟨(R u1 Z205 1),Z1156,(R u98 Z2161 98),Z3498⟩,⟨(R u65 Z440 65),Z1356,(R u63 Z2396 63),Z3945⟩,⟨Z713,Z1545,(R u119 Z2742 119),(R Z4024 u109 109)⟩,⟨(R u82 Z907 82),Z1905,Z2998,Z4096⟩⟩,⟨⟨Z277,Z1208,(R u108 Z2254 108),Z3813⟩,⟨Z517,Z1402,Z2488,(R Z3964 u79 79)⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z1656 u95 95) u128 128),Z2801,Z4042⟩,⟨Z951,(R (R Z1982 u55 55) u167 167),(R u63 Z3135 63),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4137,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1039,Z2046,(R (R Z3227 u125 125) u128 128)⟩,⟨Z330,Z1239,Z2330,Z3911⟩,⟨(R u108 Z598 108),(R Z1498 u125 125),(R u119 Z2621 119),Z3986⟩,⟨Z796,(R u98 (R Z1745 u66 66) 98),(R u119 Z2886 119),Z4064⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2100,Z3318⟩,⟨Z401,Z1287,Z2374,(R Z3930 u109 109)⟩,⟨(R Z665 u79 79),Z1529,(R u124 Z2691 124),Z4010⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 (R u98 Z1836 98) 108),Z2948,Z4081⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),(R (R Z2191 u44 44) u171 171),Z3602⟩,⟨(R u65 Z449 65),(R (R Z1366 u31 31) u155 155),(R u63 Z2402 63),Z3950⟩,⟨Z719,Z1551,Z2757,Z4029⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),(R u63 Z3029 63),Z4102⟩⟩,⟨⟨Z287,Z1214,(R u108 Z2258 108),Z3854⟩,⟨Z524,Z1447,Z2537,(R Z3968 u79 79)⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2837 119) 127),Z4046⟩,⟨Z963,Z2011,(R u63 Z3139 63),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4142,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,Z2054,(R u63 Z3235 63)⟩,⟨Z342,Z1260,Z2338,Z3915⟩,⟨(R Z612 u92 92),Z1502,(R u119 Z2633 119),Z3993⟩,⟨Z816,Z1766,(R u119 Z2892 119),Z4068⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,(R u82 Z1120 82),(R u34 Z2122 34),Z3328⟩,⟨Z405,(R u82 Z1319 82),(R Z2378 u109 109),Z3935⟩,⟨(R (R Z670 u79 79) u109 109),Z1534,(R (R Z2721 u55 55) u181 181),Z4016⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z4085⟩⟩,⟨⟨(R u65 Z232 65),Z1187,(R u108 Z2198 108),Z3641⟩,⟨Z463,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2458 u44 44) u176 176),Z3955⟩,⟨Z723,(R (R Z1627 u31 31) u160 160),Z2782,Z4034⟩,⟨Z924,(R u98 Z1944 98),(R u63 Z3036 63),Z4106⟩⟩,⟨⟨(R Z296 u66 66),Z1222,(R u124 (R u108 Z2265 108) 124),Z3896⟩,⟨Z542,(R (R Z1468 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),(R Z3972 u79 79)⟩,⟨Z784,(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2846 119) 127),Z4051⟩,⟨(R u18 Z972 18),Z2020,Z3187,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4147,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1071,Z2058,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨(R Z352 u79 79),Z1273,Z2343,Z3921⟩,⟨Z628,Z1509,Z2653,(R Z3997 u109 109)⟩,⟨Z820,Z1792,(R Z2911 u128 128),Z4072⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u108 (R u98 Z2154 98) 108),Z3491⟩,⟨(R u1 Z423 1),(R Z1337 u92 92),(R u63 Z2388 63),(R Z3940 u79 79)⟩,⟨Z701,Z1539,(R u119 Z2727 119),Z4020⟩,⟨(R u82 Z901 82),Z1888,(R u124 Z2992 124),Z4092⟩⟩,⟨⟨(R u65 Z239 65),Z1192,(R (R Z2222 u111 111) u123 123),Z3765⟩,⟨(R Z507 u66 66),(R (R Z1393 u95 95) u123 123),(R u108 Z2474 108),Z3960⟩,⟨(R Z746 u143 143),Z1646,Z2794,Z4038⟩,⟨Z937,Z1955,(R u63 Z3125 63),Z4110⟩⟩,⟨⟨Z309,Z1226,(R u124 (R u108 Z2269 108) 124),Z3901⟩,⟨Z558,(R (R Z1473 u31 31) u157 157),(R u98 (R u82 Z2586 82) 98),(R Z3976 u79 79)⟩,⟨Z788,(R u98 Z1730 98),(R u127 (R u119 Z2852 119) 127),(R Z4055 u109 109)⟩,⟨(R u82 Z1000 82),Z2031,(R Z3201 u190 190),(R Z4128 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z2043,(R (R Z3224 u125 125) u128 128)⟩,⟨Z319,Z1233,(R Z2300 u173 173),Z3907⟩,⟨(R (R Z587 u44 44) u140 140),(R (R Z1495 u95 95) u125 125),Z2609,Z3983⟩,⟨Z793,(R u98 Z1737 98),(R (R Z2881 u55 55) u184 184),Z4060⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z2076,(R u63 Z3273 63)⟩,⟨Z395,Z1283,Z2369,Z3927⟩,⟨Z634,Z1525,(R u124 Z2681 124),Z4006⟩,⟨(R Z825 u79 79),(R u34 Z1811 34),(R Z2934 u185 185),Z4078⟩⟩,⟨⟨(R u1 Z206 1),(R u119 Z1159 119),Z2170,Z3547⟩,⟨(R u65 Z443 65),Z1361,(R u63 Z2398 63),Z3946⟩,⟨Z714,Z1546,(R Z2751 u125 125),Z4025⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R u124 Z3003 124),Z4097⟩⟩,⟨⟨Z281,Z1210,(R u124 (R u108 Z2255 108) 124),Z3814⟩,⟨Z518,Z1406,Z2499,(R Z3965 u79 79)⟩,⟨Z777,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2802,Z4043⟩,⟨Z952,(R (R Z1983 u55 55) u167 167),(R u63 Z3136 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1051,Z2051,(R Z3229 u128 128)⟩,⟨Z332,Z1247,Z2332,Z3912⟩,⟨(R u108 Z600 108),(R (R Z1499 u95 95) u125 125),Z2624,Z3987⟩,⟨Z797,Z1746,(R u119 Z2888 119),Z4065⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),Z2106,Z3319⟩,⟨Z402,Z1288,Z2375,Z3931⟩,⟨(R (R Z666 u79 79) u109 109),Z1530,(R u124 Z2693 124),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2958,Z4082⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R (R Z2192 u44 44) u171 171),Z3613⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u155 155),Z2435,(R Z3951 u109 109)⟩,⟨Z720,Z1552,Z2762,Z4030⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),(R u63 Z3030 63),Z4103⟩⟩,⟨⟨Z288,Z1215,(R u124 (R u108 Z2259 108) 124),Z3866⟩,⟨Z529,Z1456,Z2538,(R Z3969 u79 79)⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2840 119) 127),Z4047⟩,⟨Z966,Z2013,(R u63 Z3140 63),Z4120⟩⟩⟩,⟨⟨⟨⟨Z88,Z4144,Z88,Z88⟩,Z1063,Z2055,(R u63 Z3237 63)⟩,⟨(R Z347 u79 79),Z1262,Z2339,Z3917⟩,⟨Z618,Z1503,(R u119 Z2639 119),Z3994⟩,⟨Z817,Z1769,(R u119 Z2895 119),(R Z4069 u109 109)⟩⟩,⟨⟨⟨Z173,Z4166,Z173,Z173⟩,(R u82 Z1121 82),(R u108 (R u98 Z2145 98) 108),Z3357⟩,⟨Z406,(R u82 Z1322 82),(R Z2379 u109 109),Z3936⟩,⟨Z671,Z1535,(R (R Z2722 u55 55) u181 181),Z4017⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R Z2962 u123 123),Z4086⟩⟩,⟨⟨(R u65 Z233 65),Z1189,(R u108 Z2200 108),Z3644⟩,⟨Z486,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2459 u176 176),Z3956⟩,⟨Z735,(R (R Z1629 u31 31) u160 160),Z2787,Z4035⟩,⟨Z934,(R u98 Z1948 98),(R u63 Z3037 63),Z4107⟩⟩,⟨⟨(R Z298 u66 66),Z1223,(R u124 (R u108 Z2266 108) 124),(R Z3897 u79 79)⟩,⟨Z546,(R (R Z1469 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),(R Z3973 u79 79)⟩,⟨Z785,(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2847 119) 127),Z4052⟩,⟨(R u18 Z985 18),Z2021,(R Z3198 u190 190),(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1072,Z2061,(R u63 Z3266 63)⟩,⟨Z353,Z1274,Z2344,Z3922⟩,⟨Z630,Z1510,Z2654,(R Z3998 u109 109)⟩,⟨Z821,Z1794,Z2912,Z4073⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u108 (R u98 Z2157 98) 108),Z3493⟩,⟨(R u1 Z424 1),Z1341,(R u63 Z2390 63),Z3942⟩,⟨Z703,Z1540,(R u119 Z2730 119),Z4021⟩,⟨(R u82 Z902 82),(R Z1900 u109 109),(R u124 Z2994 124),Z4093⟩⟩,⟨⟨Z244,Z1199,(R u108 Z2250 108),Z3771⟩,⟨(R Z509 u66 66),Z1397,Z2476,(R Z3961 u79 79)⟩,⟨(R (R Z747 u31 31) u143 143),(R (R Z1653 u92 92) u95 95),Z2795,Z4039⟩,⟨Z941,Z1958,(R u63 Z3126 63),Z4111⟩⟩,⟨⟨Z310,Z1227,(R u108 Z2271 108),Z3902⟩,⟨(R Z559 u79 79),Z1478,(R u98 (R u82 Z2587 82) 98),(R Z3977 u79 79)⟩,⟨Z789,(R u98 Z1731 98),(R u119 Z2855 119),Z4056⟩,⟨(R u82 Z1008 82),Z2039,(R Z3202 u190 190),(R Z4129 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
