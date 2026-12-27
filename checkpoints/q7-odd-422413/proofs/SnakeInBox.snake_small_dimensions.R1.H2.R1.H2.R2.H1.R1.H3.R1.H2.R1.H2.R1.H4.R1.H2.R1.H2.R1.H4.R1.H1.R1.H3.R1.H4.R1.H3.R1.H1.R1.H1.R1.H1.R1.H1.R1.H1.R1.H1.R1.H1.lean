import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1951275 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68723839311925) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 8117414157133615939732) (lf 62128917192783) (lf 16846250171) (lf 123159127523406)) (node (lf 128655344124076) (lf 12765570287955624935450) (lf 3473723) (lf 128655344124076)) (node (lf 133603213631667) (lf 194621209362531) (lf 3441009) (lf 133603213631667))) (node (node (lf 13892722831) (lf 139101174472877) (lf 64329148424243) (lf 117659421818926)) (node (lf 10805813393) (lf 50033618231379) (lf 1139548160517701820) (lf 126458467762266)) (node (lf 166029477404710) (lf 68725987057741) (lf 3342661) (lf 166029477404710)) (node (lf 16443220149) (lf 66528037642343) (lf 3473785) (lf 16443220149))) (node (node (lf 12080873621) (lf 178126521466952) (lf 68727329415221) (lf 138550679928886)) (node (lf 160532187676712) (lf 122610110881943) (lf 8657969217) (lf 138553901154406)) (node (lf 62125695688721) (lf 6376054863) (lf 3391835) (lf 62125695688721)) (node (lf 35737953558553) (lf 199018853261410) (lf 85771570872336) (lf 35737953558553))) (node (node (lf 972865490711134344) (lf 44535523139599) (lf 13872528070710125199416) (lf 131954281152576)) (node (lf 126456052383911) (lf 53332287234073) (lf 3326245) (lf 126456052383911)) (node (lf 106114751733905) (lf 12987084341976450695256) (lf 3457383) (lf 106114751733905)) (node (lf 103916399648923) (lf 131957302050988) (lf 85772107743256) (lf 103916399648923)))) (node (node (node (lf 4764917767) (lf 106115557187765) (lf 132507192107217) (lf 117658213859356)) (node (lf 10805764239) (lf 53331750395921) (lf 14020102025498824900668) (lf 133054732320846)) (node (lf 4094042157) (lf 122060556427418) (lf 3375425) (lf 4094042157)) (node (lf 133053390700723) (lf 1612345848116297798) (lf 3539313) (lf 133053390700723))) (node (node (lf 97316511015049) (lf 1581121) (lf 1666395090623021106) (lf 102266795671606)) (node (lf 12953329817) (lf 63228026183699) (lf 2056431) (lf 136354072559706)) (node (lf 11879702695) (lf 123709890977949) (lf 3457359) (lf 11879702695)) (node (lf 31339772698647) (lf 66528037642281) (lf 3375485) (lf 31339772698647))) (node (node (lf 47832447000599) (lf 12027736546106405347334) (lf 13724936103172250435636) (lf 119859250413626)) (node (lf 12081004712) (lf 14497276054) (lf 3293443) (lf 138554169589866)) (node (lf 62126769446929) (lf 1843423) (lf 3375457) (lf 62126769446929)) (node (lf 66524816023605) (lf 16846266603) (lf 105562780467216) (lf 66524816023605))) (node (node (lf 50031738724379) (lf 12322848423588720623630) (lf 136905574121688) (lf 1687630)) (node (lf 7046832169) (lf 136904298930329) (lf 3457327) (lf 7046832169)) (node (lf 8855234388183685070992) (lf 123710025179345) (lf 3359083) (lf 8855234388183685070992)) (node (lf 138001394393243) (lf 16175194343) (lf 1245208) (lf 138001394393243)))) (node (node (node (lf 5033287691) (lf 103916399665309) (lf 132507057856689) (lf 128653330300956)) (node (lf 14966546583) (lf 62128917192721) (lf 139105067245757) (lf 123159664394326)) (node (lf 1548461) (lf 1810525) (lf 3506497) (lf 1548461)) (node (lf 7852171315) (lf 131407277777063) (lf 3506547) (lf 7852171315))) (node (node (lf 7674638256168252833928) (lf 1441222253865304112) (lf 137455330025650) (lf 117659958689846)) (node (lf 15101075617) (lf 1761367) (lf 8658067577) (lf 131956428636256)) (node (lf 11745419407) (lf 138553297944732) (lf 3293523) (lf 11745419407)) (node (lf 1396146124410372118) (lf 136904835915945) (lf 3359103) (lf 1396146124410372118))) (node (node (lf 14429905047) (lf 58829979623499) (lf 139104933028021) (lf 131953878499386)) (node (lf 56628003266567) (lf 53332287348821) (lf 3449251) (lf 136355683172466)) (node (lf 106114751783081) (lf 14967038159) (lf 3490145) (lf 106114751783081)) (node (lf 66524816023577) (lf 62129722712109) (lf 119856431841296) (lf 66524816023577))) (node (node (lf 14698127515) (lf 130856783577295) (lf 16980599027) (lf 1884262)) (node (lf 15637749927) (lf 136354006220952) (lf 3326259) (lf 15637749927)) (node (lf 63225475784723) (lf 123709890896033) (lf 3506539) (lf 63225475784723)) (node (lf 1548349) (lf 16040943823) (lf 123155503644696) (lf 1548349)))) (node (node (node (lf 25839664226315) (lf 139100906021021) (lf 1085498367919390896) (lf 138548935098396)) (node (lf 122056529363086) (lf 132506252353681) (lf 139104664395965) (lf 133055269191766)) (node (lf 15906250925) (lf 53332555816989) (lf 3195205) (lf 15906250925)) (node (lf 12685058227) (lf 15571148966) (lf 3375481) (lf 12685058227))) (node (node (lf 5570453523) (lf 12953551024) (lf 2007157) (lf 128655075131446)) (node (lf 106113677861009) (lf 12617996333166656897094) (lf 8658034801) (lf 128658296356966)) (node (lf 35737416622121) (lf 6510338135) (lf 3473751) (lf 35737416622121)) (node (lf 12282380438) (lf 136355549880488) (lf 3473791) (lf 12282380438))) (node (node (lf 48932092846089) (lf 7315497035) (lf 2039929) (lf 113262583201856)) (node (lf 127005875314855) (lf 66526426882073) (lf 3383707) (lf 127005875314855)) (node (lf 132504104607919) (lf 53332555800657) (lf 3342691) (lf 132504104607919)) (node (lf 1414163272303001626) (lf 13429734148749316948012) (lf 131951059927056) (lf 1414163272303001626))) (node (node (lf 1286173) (lf 130856783569038) (lf 16846315755) (lf 2031736)) (node (lf 15772016813) (lf 51133398278171) (lf 3506487) (lf 15772016813)) (node (lf 11289920813158069854226) (lf 1013431976714698912) (lf 3342701) (lf 11289920813158069854226)) (node (lf 68723839311931) (lf 16040714415) (lf 133051108442136) (lf 68723839311931))))) (node (node (node (node (lf 1543626759) (lf 35738221912093) (lf 13577380161132188991536) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 53331750412305) (lf 16846119099) (lf 126457662455886)) (node (lf 15704899756) (lf 12765570287405265141786) (lf 3506491) (lf 15704899756)) (node (lf 102266796671155) (lf 1892455) (lf 3457393) (lf 102266796671155))) (node (node (lf 13892968591) (lf 139101174472861) (lf 1666395641519816786) (lf 123156980039726)) (node (lf 12953329821) (lf 63227623530515) (lf 1139544861982818492) (lf 128657491050586)) (node (lf 166029477404686) (lf 68725987057693) (lf 3211591) (lf 166029477404686)) (node (lf 16443154581) (lf 66527500755017) (lf 3539321) (lf 16443154581))) (node (node (lf 1237015) (lf 47834058006599) (lf 68727597867093) (lf 1523770)) (node (lf 1417385) (lf 14899937495) (lf 8657838145) (lf 131957099724906)) (node (lf 62126769446957) (lf 15101321435) (lf 3490139) (lf 62126769446957)) (node (lf 66524816023607) (lf 199018853261386) (lf 95667175669776) (lf 66524816023607))) (node (node (lf 972865490711117960) (lf 44535523106831) (lf 13872528070710125068344) (lf 133053792796736)) (node (lf 1384489) (lf 66526963769369) (lf 3359023) (lf 1384489)) (node (lf 132504104607913) (lf 12987084341976450695248) (lf 3506535) (lf 132504104607913)) (node (lf 138001394393267) (lf 138554371817644) (lf 100065759117336) (lf 138001394393267)))) (node (node (node (lf 92919001391241) (lf 106115557187757) (lf 132507192074449) (lf 119857237147676)) (node (lf 14966595735) (lf 62128917192777) (lf 14020102025498824769596) (lf 136353267253326)) (node (lf 7315267629) (lf 1126021967399051418) (lf 3408193) (lf 7315267629)) (node (lf 1482805) (lf 1612345848116297766) (lf 3359091) (lf 1482805))) (node (node (lf 114910844559503) (lf 35738222010417) (lf 138005152948403) (lf 105565330604086)) (node (lf 15100813465) (lf 12470512451469814947858) (lf 2056415) (lf 138553095848026)) (node (lf 11879702671) (lf 139103322218653) (lf 3490127) (lf 11879702671)) (node (lf 1396146674501828646) (lf 13282196222757367775272) (lf 3391869) (lf 1396146674501828646))) (node (node (lf 12282175639) (lf 5436416071) (lf 139104933028083) (lf 123157785346106)) (node (lf 1368103) (lf 122060287959190) (lf 3326211) (lf 133057014022256)) (node (lf 106114751783085) (lf 14967070935) (lf 3408225) (lf 106114751783085)) (node (lf 66524279119897) (lf 137454927315179) (lf 1179664) (lf 66524279119897))) (node (node (lf 50031738707987) (lf 12322848423588720590862) (lf 16712106216) (lf 1753174)) (node (lf 7046897705) (lf 136354476007638) (lf 3506479) (lf 7046897705)) (node (lf 8855301943827497320592) (lf 123710025113761) (lf 3391851) (lf 8855301943827497320592)) (node (lf 12550824091) (lf 16175194319) (lf 113259898847256) (lf 12550824091)))) (node (node (node (lf 95118293082253) (lf 139100906021045) (lf 132506789224625) (lf 131951865233436)) (node (lf 14966513807) (lf 132506252353743) (lf 139105067180221) (lf 126458199326806)) (node (lf 1417357) (lf 53332555817045) (lf 3522881) (lf 1417357)) (node (lf 4094107701) (lf 15973810407) (lf 3178869) (lf 4094107701))) (node (node (lf 5570224147) (lf 1441222253865271344) (lf 16376553650) (lf 119858981978166)) (node (lf 106113677893785) (lf 52232775721043) (lf 8658067569) (lf 133055940280416)) (node (lf 1071953480082833550) (lf 138553499295900) (lf 3359063) (lf 1071953480082833550)) (node (lf 100617327796375) (lf 136905372803241) (lf 3383707) (lf 100617327796375))) (node (node (lf 117659959230615) (lf 58829979639883) (lf 136355885498548) (lf 136351925076026)) (node (lf 56628540137479) (lf 53332287348809) (lf 3482023) (lf 138554706460786)) (node (lf 97318524493969) (lf 1827031) (lf 3514795) (lf 97318524493969)) (node (lf 66524279021593) (lf 68726792478765) (lf 123154966773776) (lf 66524279021593))) (node (node (lf 120409073885339) (lf 122059751022734) (lf 16980599019) (lf 1917034)) (node (lf 11879653513) (lf 136354476007576) (lf 3359031) (lf 11879653513)) (node (lf 63225878470707) (lf 123709622460577) (lf 3178861) (lf 63225878470707)) (node (lf 35738222026805) (lf 16040943791) (lf 126454038577176) (lf 35738222026805)))) (node (node (node (lf 43433863553039) (lf 106115557138589) (lf 1085498367650955440) (lf 105564793733166)) (node (lf 122056529330318) (lf 131956429430990) (lf 1139548161054703836) (lf 136353804124246)) (node (lf 15906349229) (lf 68725718605853) (lf 3227973) (lf 15906349229)) (node (lf 12148170901) (lf 130857454854310) (lf 3408249) (lf 12148170901))) (node (node (lf 99516339658901) (lf 12953551008) (lf 68727597867123) (lf 131953610063926)) (node (lf 123708011454617) (lf 12617996333166656897046) (lf 8658034785) (lf 131956831289446)) (node (lf 26941189333009) (lf 6510338127) (lf 3490135) (lf 26941189333009)) (node (lf 12282282134) (lf 1925227) (lf 3506559) (lf 12282282134))) (node (node (lf 119307817394327) (lf 6241787981) (lf 66528306077753) (lf 117660629778496)) (node (lf 127005875364007) (lf 66526963769429) (lf 3490065) (lf 127005875364007)) (node (lf 132503030849681) (lf 70925010280529) (lf 3359079) (lf 132503030849681)) (node (lf 172627352576026) (lf 13429788193594314162220) (lf 133050571571216) (lf 172627352576026))) (node (node (lf 121506840682651) (lf 1712209) (lf 16846315739) (lf 2064508)) (node (lf 15772115117) (lf 50033349713947) (lf 3522871) (lf 15772115117)) (node (lf 102816619602099) (lf 1013431976446263456) (lf 3285391) (lf 102816619602099)) (node (lf 33539064504349) (lf 1974385) (lf 136349643374616) (lf 33539064504349))))) (node (node (node (node (lf 2617368583) (lf 68723839311917) (lf 13577380161132188794928) (lf 1277980)) (node (lf 10805797015) (lf 62127843434513) (lf 2072701) (lf 128656685744206)) (node (lf 15704998060) (lf 138003542139035) (lf 3522875) (lf 15704998060)) (node (lf 133053122248883) (lf 57731273482311) (lf 3482023) (lf 133053122248883))) (node (node (lf 113261375783055) (lf 139100905906333) (lf 1666395641519816754) (lf 131953073193006)) (node (lf 15100813469) (lf 63228026216531) (lf 1056863) (lf 131956025983066)) (node (lf 1360113478899384334) (lf 68725718556701) (lf 3359055) (lf 1360113478899384334)) (node (lf 1098981675319574676) (lf 66527500754985) (lf 3187075) (lf 1098981675319574676))) (node (node (lf 47830433718291) (lf 56630687948871) (lf 68727597867061) (lf 113262180548666)) (node (lf 1482921) (lf 122060287959190) (lf 3162371) (lf 133056611369066)) (node (lf 62125695672337) (lf 15101321431) (lf 3539291) (lf 62125695672337)) (node (lf 66524279136281) (lf 199018786078794) (lf 100065222246416) (lf 66524279136281))) (node (node (lf 1269787) (lf 43435743043599) (lf 13872528070709319761976) (lf 136352327729216)) (node (lf 7046766631) (lf 136904298930391) (lf 3408175) (lf 7046766631)) (node (lf 132503030800529) (lf 12987084341976450662480) (lf 3309929) (lf 132503030800529)) (node (lf 12685107355) (lf 138554573168812) (lf 102264782405656) (lf 12685107355)))) (node (node (node (lf 11275468937) (lf 106115557187741) (lf 132507192074417) (lf 123155772080156)) (node (lf 14966595727) (lf 53331750363153) (lf 14020102025498287898684) (lf 138552290541646)) (node (lf 7315365933) (lf 1126021967399051418) (lf 3440961) (lf 7315365933)) (node (lf 3825639475) (lf 1612345848116068390) (lf 3391859) (lf 3825639475))) (node (node (lf 7674638256168252850316) (lf 11806492703664571351088) (lf 16779215091) (lf 1490998)) (node (lf 12953329809) (lf 12470512453668838203410) (lf 1958111) (lf 126458870415456)) (node (lf 16040468655) (lf 138553499295962) (lf 3162451) (lf 16040468655)) (node (lf 1396146674501828630) (lf 136905372803303) (lf 3416479) (lf 1396146674501828630))) (node (node (lf 14429659287) (lf 7047028807) (lf 136905641320629) (lf 126456320278586)) (node (lf 56628003282983) (lf 14899929238) (lf 3350935) (lf 136355548954736)) (node (lf 97318524526737) (lf 14967070927) (lf 3440993) (lf 97318524526737)) (node (lf 35737953443865) (lf 1941613) (lf 113259361976336) (lf 35737953443865))) (node (node (lf 50031738707979) (lf 12322848423038629232654) (lf 16712106200) (lf 1785946)) (node (lf 11879653543) (lf 123159866687640) (lf 3522863) (lf 11879653543)) (node (lf 8855301943827497287824) (lf 123709890961617) (lf 3441003) (lf 8855301943827497287824)) (node (lf 16845856947) (lf 16175194287) (lf 117657945423896) (lf 16845856947)))) (node (node (node (lf 11544002701) (lf 103916399599773) (lf 1085498367919587536) (lf 133051376877596)) (node (lf 87971266216078) (lf 123709085573265) (lf 139104664527069) (lf 128657222615126)) (node (lf 1941677) (lf 53332555817037) (lf 3547567) (lf 1941677)) (node (lf 7852204085) (lf 130857454854310) (lf 3309941) (lf 7852204085))) (node (node (lf 3422773267) (lf 106115557105825) (lf 137455330025650) (lf 123157516910646)) (node (lf 106113677893777) (lf 48934106587207) (lf 8658067553) (lf 136354475212896)) (node (lf 1450033) (lf 1826911) (lf 3408215) (lf 1450033)) (node (lf 100617260679318) (lf 131957033582760) (lf 3408255) (lf 100617260679318))) (node (node (lf 1253401) (lf 50033081278475) (lf 138554908754100) (lf 138550948364346)) (node (lf 100617059377319) (lf 66526963769431) (lf 3514795) (lf 138555109113976)) (node (lf 132503030849705) (lf 1827023) (lf 3539297) (lf 132503030849705)) (node (lf 1531963) (lf 68727060930637) (lf 126453501706256) (lf 1531963))) (node (node (lf 14698373275) (lf 130855844044942) (lf 16980599003) (lf 1966192)) (node (lf 15637815465) (lf 1794139) (lf 3408183) (lf 15637815465)) (node (lf 63225878437907) (lf 1013431976714764496) (lf 3244397) (lf 63225878437907)) (node (lf 35738222026797) (lf 16040911055) (lf 128653061865496) (lf 35738222026797)))) (node (node (node (lf 43433863536647) (lf 139101174472885) (lf 1085497268139327664) (lf 1425454)) (node (lf 122056126677134) (lf 123159329751184) (lf 1139548161054703804) (lf 138552827412566)) (node (lf 15906218125) (lf 68725987057749) (lf 3260741) (lf 15906218125)) (node (lf 16443154611) (lf 15973802150) (lf 3424633) (lf 16443154611))) (node (node (lf 10470228117) (lf 106115489988768) (lf 66528306159701) (lf 133053121708086)) (node (lf 123708011454609) (lf 12617996333166656798742) (lf 8658034753) (lf 133056342933606)) (node (lf 35737416622097) (lf 6376087639) (lf 3539287) (lf 35737416622097)) (node (lf 100617260679318) (lf 59930565173323) (lf 3539327) (lf 100617260679318))) (node (node (lf 720660063086346376) (lf 7315529805) (lf 70926621024313) (lf 119859653066816)) (node (lf 100067236446375) (lf 53332287332377) (lf 3178789) (lf 100067236446375)) (node (lf 106114751766673) (lf 106390194929471084095537232) (lf 3408231) (lf 106114751766673)) (node (lf 172627285393434) (lf 139104396091627) (lf 136349106503696) (lf 172627285393434))) (node (node (lf 103914386186389) (lf 53331750412365) (lf 16846315707) (lf 117661569302606)) (node (lf 15772115119) (lf 12765570287955625001034) (lf 3359035) (lf 15772115119)) (node (lf 133602945179827) (lf 63229100089443) (lf 3375473) (lf 133602945179827)) (node (lf 33539064438813) (lf 62129722695729) (lf 138548666662936) (lf 33539064438813))))) (node (node (node (node (lf 4764852231) (lf 68723839311901) (lf 13577380161131920359472) (lf 113260167282716)) (node (lf 14966595739) (lf 62128917192781) (lf 14020102025498824900700) (lf 131955220676686)) (node (lf 15704998062) (lf 137453853442267) (lf 3350935) (lf 15704998062)) (node (lf 133053390684339) (lf 57731273482279) (lf 3506545) (lf 133053390684339))) (node (node (lf 10035389090457605750792) (lf 9298010295745849426076) (lf 1666395641519685682) (lf 138550143057966)) (node (lf 10805780625) (lf 50033618214931) (lf 25636634718) (lf 133055537627226)) (node (lf 166029410222094) (lf 139103322218715) (lf 3440975) (lf 166029410222094)) (node (lf 1499191) (lf 66528037642313) (lf 3219847) (lf 1499191))) (node (node (lf 47830433718279) (lf 56630151012359) (lf 13724936101522781667380) (lf 117660227125306)) (node (lf 1482925) (lf 122060287959190) (lf 3187075) (lf 136355146301546)) (node (lf 62126769446953) (lf 15101321423) (lf 3318163) (lf 62126769446953)) (node (lf 35737953542169) (lf 16040960235) (lf 102264245534736) (lf 35737953542169))) (node (node (lf 32437539397651) (lf 12322848423588720623686) (lf 136905641238745) (lf 138551351017536)) (node (lf 3825606697) (lf 123709622509721) (lf 3440943) (lf 3825606697)) (node (lf 132504104607889) (lf 12987084341976316444752) (lf 3342697) (lf 132504104607889)) (node (lf 16845873339) (lf 16175194347) (lf 105563317338136) (lf 16845873339)))) (node (node (node (lf 1812062219) (lf 139101174472891) (lf 132507191877809) (lf 126454307012636)) (node (lf 10403111055) (lf 62127843385361) (lf 139105067245789) (lf 119861129461846)) (node (lf 1450157) (lf 137453853434010) (lf 3473729) (lf 1450157)) (node (lf 4094074931) (lf 1612345298024710182) (lf 3424627) (lf 4094074931))) (node (node (lf 7674638256168252850312) (lf 1441222253865304120) (lf 137455330025650) (lf 113261912113206)) (node (lf 15100813457) (lf 7852499029) (lf 16779165918) (lf 128657893703776)) (node (lf 131403519221927) (lf 123160135155868) (lf 3277139) (lf 131403519221927)) (node (lf 1396146674501730326) (lf 132506789404841) (lf 3539325) (lf 1396146674501730326))) (node (node (lf 118209782161559) (lf 50033081294923) (lf 139104664576181) (lf 128655343566906)) (node (lf 56628540203047) (lf 1777753) (lf 3416479) (lf 138554572243056)) (node (lf 132503030849709) (lf 1827035) (lf 3473761) (lf 132503030849709)) (node (lf 66524816023593) (lf 68727060930667) (lf 117657408552976) (lf 66524816023593))) (node (node (lf 12550643867) (lf 131405666967695) (lf 16712007896) (lf 1835104)) (node (lf 11342766217) (lf 1117015867454570648) (lf 3162419) (lf 11342766217)) (node (lf 1466419) (lf 123709890961569) (lf 3457387) (lf 1466419)) (node (lf 1126003273486450842) (lf 16040943847) (lf 119856968712216) (lf 1126003273486450842)))) (node (node (node (lf 1171471) (lf 139100906021037) (lf 1085498367919587504) (lf 136349911810076)) (node (lf 122056529363094) (lf 132505178595473) (lf 139104664527037) (lf 131955757547606)) (node (lf 12685025453) (lf 68725987057755) (lf 3178821) (lf 12685025453)) (node (lf 7852236853) (lf 130857454854310) (lf 3252619) (lf 7852236853))) (node (node (lf 5570256915) (lf 106115489988768) (lf 16779206834) (lf 126456051843126)) (node (lf 123708011454621) (lf 52232775721031) (lf 8658067521) (lf 138553498501216)) (node (lf 35737416622125) (lf 6510338139) (lf 3424599) (lf 35737416622125)) (node (lf 12282380454) (lf 136355080093864) (lf 3441023) (lf 12282380454))) (node (node (lf 48932092846103) (lf 58829979607051) (lf 138555110105268) (lf 1572928)) (node (lf 127005338443943) (lf 53332287348761) (lf 3547567) (lf 127005338443943)) (node (lf 106114751783057) (lf 1843297) (lf 3162467) (lf 106114751783057)) (node (lf 172627352576050) (lf 68727060930605) (lf 128652524994576) (lf 172627352576050))) (node (node (lf 119859250954395) (lf 1071978771065200782) (lf 16980598971) (lf 1982578)) (node (lf 12550791341) (lf 51133398278219) (lf 3424567) (lf 12550791341)) (node (lf 11289668611578937106450) (lf 1013431976714764448) (lf 3309933) (lf 11289668611578937106450)) (node (lf 35738222026781) (lf 16040911023) (lf 131951596797976) (lf 35738222026781)))) (node (node (node (lf 11745239183) (lf 106115557073053) (lf 1990771) (lf 113261375242286)) (node (lf 10805813401) (lf 131955422773392) (lf 1139548161054572732) (lf 123159932829786)) (node (lf 1433647) (lf 53332555767837) (lf 3293509) (lf 1433647)) (node (lf 12685058197) (lf 1908841) (lf 3449251) (lf 12685058197))) (node (node (lf 12080840853) (lf 12953452704) (lf 66528306159669) (lf 136351656640566)) (node (lf 8265006124671490523280) (lf 12617996332616565440534) (lf 8657969249) (lf 136354877866086)) (node (lf 62126769446959) (lf 6376087631) (lf 3359067) (lf 62126769446959)) (node (lf 35737953558581) (lf 1630362445917470794) (lf 83572547584016) (lf 35737953558581))) (node (node (lf 972865490711134356) (lf 1695823) (lf 13872528070710125199448) (lf 123158187999296)) (node (lf 126455515512999) (lf 66526963769417) (lf 3309861) (lf 126455515512999)) (node (lf 132504104607917) (lf 12986944728738600517712) (lf 3424615) (lf 132504104607917)) (node (lf 12685107379) (lf 139104396091565) (lf 138548129792016) (lf 12685107379))) (node (node (lf 6936696433977169445004) (lf 53331750412361) (lf 16846250203) (lf 119860592590926)) (node (lf 12483674284) (lf 12765570287955625000986) (lf 3391803) (lf 12483674284)) (node (lf 133603213615283) (lf 194620672491619) (lf 3408241) (lf 133603213615283)) (node (lf 68723570860061) (lf 70926084153393) (lf 100066027552796) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x188e2e981410c45 0x186e0a081490c35 0x186c2e1813f0b91 0xa0419d82668b87) (w 0x1b5e2cf84e68c37 0xe8435a46d98abe 0xb8c2f946db8d5a 0x1b7e2d985088dbb)) (q (w 0x1b3435882e30bed 0x144e26b85128dc3 0x1b7635f86dd0d59 0x1434371c59f0b39) (w 0x16742cf85808dcb 0x16760a482328b03 0x1532373c5b309c5 0xe8422f46e98b3e))) (q (q (w 0x13642d884a68dd7 0x1bbe2d985988ddb 0x16c2378c5b30a91 0x129c2a486f38b66) (w 0x13f237bc3650deb 0x1bee2a486f98b66 0x1bf635d82910ba9 0xe3c2b0c4d30ac1)) (q (w 0x1bce37985988dff 0x1b7c2714701894e 0x1bbe37784f289c7 0x15f2381c0f10771) (w 0x1c1e2d887058b66 0x136a384c54906c9 0x33c09044db8aa6 0x1c36373857c8e17)))) (q (q (q (w 0xc64309470f8242 0x16ec25347118d4a 0x1c5614883648e27 0x5e426e85a509dd) (w 0x14404e41798182 0x1c5e0e181aa89df 0x100a2adc7050ab5 0xf3c1d084650b02)) (q (w 0x1be428447058962 0xd24058809a8e33 0x1c7614984148e37 0xf2a38fc44b0861) (w 0x16b42a5472187ba 0x8c04c47238b56 0x1c9e2a985508e4b 0x161429447298a22))) (q (q (w 0x1cae0b1823e8a53 0x13ac295c5530a55 0x134626884f68e5b 0x1cbe2d585ad0a15) (w 0x152429fc5b30a7d 0x1cce039866c8e63 0x13fa39ac4d50a05 0x1cd42a147378b5a)) (q (w 0x1ce625b86b68e6b 0x16a2399c7330c85 0x45c113473b8a7e 0x1cfe11d823f0e7b) (w 0x138412084cd0a41 0x16de2db84a68e83 0x1d0e19f83410d1d 0x19aa3a2c4d309d1))))) (q (q (q (q (w 0x16a23a3c66f0672 0xd0433546e78dce 0x13ce2d984f28e93 0x14223a5c6e508c5) (w 0x13e23a6c1af09e6 0x167c29b474f89aa 0x14ce2d985328ea3 0x16142dc47538b32)) (q (w 0x494274c4a709d2 0x1d5e025805c8eab 0x494276c4d709d9 0x1d6e0a5823c8eb3) (w 0x196c31881c30d35 0x18c416a863e8ebb 0x14cc2a4475f8c6a 0x1d8e2d685aa8ec3))) (q (q (w 0x1ad23b2c0f10191 0x1d9e31a865f0386 0x135626a855106c5 0x3223b4c1510191) (w 0x1db6313876b8296 0x1db63b681510c4d 0x133606084cd09c1 0x1daa270c44b08d9)) (q (w 0x43c11c476b82a2 0x1d923b8c20b0edf 0x1dce236846f089a 0x19b23bac20f03dd) (w 0x194a3bbc66f066e 0x1d4336477985aa 0x1df60ac82388ef7 0x12ba3bfc72306cd)))) (q (q (q (w 0xd1c257478188ea 0x14962d985248f07 0x16b42a047858a92 0x1a5c1d686928a83) (w 0x12d425886b48f0f 0x12e425f86b48f13 0x197c25d86648f17 0x130c25e86b48f1b)) (q (w 0xebc1cd478d8f1a 0x18d425d863e8737 0x13de36b84f68f1f 0x1b5e110815f0479) (w 0x4bc3c8c199036d 0x1e443b547938ed6 0x1f4020479581b6 0x12c3ab8097033e))) (q (q (w 0x1f605d823b0692 0x1d5e35e82a50d41 0x1e5e0fc81f70c31 0x129c11886df0b61) (w 0x101a3ccc2070dbf 0xdf4357455b8ab6 0x1e760cd80408f37 0x1e7e35684bb0d7d)) (q (w 0x61a3d0c3b7082d 0x4ca3d1c19d0856 0x16ea3d2c0d502a2 0x12ec36645bb8aa6) (w 0x160a3c5c78b0d62 0xc6c34f458389a6 0x15a23d3c60d0d6e 0x7fc0ed45698b66)))))) (q (q (q (q (q (w 0x1eae09e82328f53 0xf8a3d6c59f0b1d 0x105a3d7c417022a 0x43c11e47b187c6) (w 0x162e2d9858a8f67 0x1e822d9c3cd082d 0x27c04b47b587c6 0x1cbc11747b7809a)) (q (w 0x1ee62cc84648e5f 0x19a23ddc6f90b31 0x1bec1b347bd8676 0x1efe3b1859a8df7) (w 0x40a38cc71903b1 0x13123e0c1ef0222 0x426e87c38b4a 0x10f423147c58182))) (q (q (w 0x1f1e2d6858c887b 0x1f260d686ef08c5 0x1f2e2c685ad0ab9 0x8c23e6c43b0cf5) (w 0x23e7c12309c6 0x40a262c4c7098a 0x1f4608384c78ee2 0x15fa3e9c7370ab9)) (q (w 0x10e4244457f8ec6 0x6bc37784648fab 0x1f5e08781048ddf 0x13fc3ecc5ad09c9) (w 0x1f763eb81328fb7 0x1f7e0e081c30bf5 0x58c3f0c2270471 0x1f9606180c50fc7)))) (q (q (q (w 0x49a3f3c17303b9 0x135c28247e9819e 0x3fc08a83ca89af 0x1fae067838e8a0b) (w 0x106237cc6f90b51 0x70c11947ed853a 0x1fc61d084648fdf 0x1fce21c81f1093d)) (q (w 0x195c3fac1c30cf1 0x19ba3fcc62d0fef 0x1fee13c87bd8f7a 0x127a2c6c7d90b19) (w 0x15ba3ecc3110872 0x68422945858b0a 0x7623fec4a10936 0x16b42b547ff82e6))) (q (q (w 0x128227ac4f50ad7 0x167c2b64801879a 0x163e21183bf0b1e 0x48a401c4d703ad) (w 0x1694296470d8e1a 0x8c30e452d8a2e 0x201e02485f0900b 0x1192404c43b0d19)) (q (w 0x12942ce480b873e 0x2036107849e8b3b 0x1896312813d0bb1 0x1892407c11f027e) (w 0x12943f846258b86 0x204606581ae8fe3 0x1992409c3cf0919 0xf3c2024665838a))))) (q (q (q (q (w 0x157e2cf855e902b 0x105420c80f5076d 0x205e05283788b3f 0x20660d784f70241) (w 0xf0240dc16f0379 0x15bc2018121070e 0x133c269857d09ca 0x13f427f850109b2)) (q (w 0x12940ff83cf03b6 0x134e3ac85a2899f 0x5aa26cc2d908c5 0x11ba0b5c16d0186) (w 0x71440c416d873e 0x3d423744fd819e 0x13f60a084fc89ff 0x133a2b7c5850785))) (q (q (w 0x23c18744cf8282 0x9c413984a90b47 0x133e26786728eb3 0xfe41f886710c3a) (w 0x181413c867b07ea 0x1c404783270c86 0xc3c183806500ea 0xa4c33a82950b96)) (q (w 0x101240cc3350eb2 0xf3c0a0881d8e1a 0x19ec3398017100a 0x12a423a847f04f2) (w 0xa4c2e586751032 0xcd43ac827b052a 0x133c33a4759894a 0xfd41f583f10ce2)))) (q (q (q (w 0x48c373848c899f 0xf92373c4a5079e 0x19cc40cc3cb022a 0xa4c33a81410dce) (w 0x19ec0ff84cf04e2 0xcd41838311064e 0x1b9e3a28122899f 0x76c0a0881f8a02)) (q (w 0x19ec14981ff0cea 0x133c254847504e2 0x18742e586430c0a 0x84032807500e2) (w 0x1c6c04b80170046 0x133e05883350eb2 0x208614a802104e5 0x208e1fc802304f1))) (q (q (w 0x20961f5829304e1 0x19e2413c4810795 0xb9431685e909fa 0x19c40218051009a) (w 0xcd41fa82cd0586 0x33c26987f089fb 0xe4c07880dc89a7 0x20a633887f1873a)) (q (w 0x17a433c81c509a6 0x13416782e50c5a 0xcd416682c300a2 0x13f413c80170c3a) (w 0x187441286750282 0x19ac41085cb1046 0x134e19a866d067a 0x13f6336833d0cd5))))))) (q (q (q (q (q (q (w 0x19b419f84d30cd1 0x43e185169043 0x66411d45178482 0x156c1c547c38306) (w 0x115a2adc3a1019e 0x20ae11d84990342 0x19a22adc4a50ab5 0x75a416c66d067e)) (q (w 0xb94161482f8df2 0x118c3dd81d89063 0x7fc33b843b02e6 0x190c3e181c50862) (w 0x1d431685e91056 0x14402682cf00ca 0x181433d82c3061e 0xca419382cd0cf2))) (q (q (w 0x208441884a9094a 0x208418383350162 0x19f23ddc4a9066a 0x134c3a1867f067a) (w 0x1d2433447438f76 0x208606f81b68e93 0x8ea3a0c7410181 0xc1a415c23f022e)) (q (w 0x20d619a8833864e 0x1d2241bc335060d 0x133e3a184cf0f76 0xfac2e6813d0c3d) (w 0x1d64269461f8c4a 0x12d4261866689a7 0x161e2a985868e87 0x10da38cc7190461)))) (q (q (q (w 0x1eee23e87598302 0x118a41cc0db0739 0x10ec379c4a70de6 0x20f637a83609077) (w 0xbf441fc5410b69 0x12d418b8841894e 0x95428b4843866e 0x1d2c1174255849e)) (q (w 0x1d40f7474b897a 0x18cc1528630908b 0x105a423c34f06a6 0xf3c1df484982c6) (w 0x20961a388249097 0xd92426c3ad0835 0x8ea427c2bd0ec2 0xa8428b48518166))) (q (q (w 0xe7c20d4517854e 0x7441198465026a 0x105408c83e290a7 0x11f425748558836) (w 0x21661a882cc90af 0xd8242dc3170601 0x1642398c2ff0e62 0x21762a184230aa6)) (q (w 0x154242fc0a70135 0x29c04a45518b0e 0x1d3e3a7853a8b0f 0x14de29b86e906c1) (w 0xe6a374c3191079 0x9fc1b2439b81b2 0x218e0b0823e90c3 0x8ea432c0ed01bd))))) (q (q (q (q (w 0x16ec29d48678446 0x16d425345bb894e 0x21ae191883c90d3 0x2142436c3171079) (w 0x16b42da486f841a 0x121c2d5c4a70b56 0x148629082408b5b 0xd722dac22310a1)) (q (w 0x14ea2d8c5b10de2 0x135c2de453b8aa6 0x21c625381dd0de3 0x16f427dc51509f5) (w 0x9c20d6c4a7035a 0x7fc0ec451584f6 0x21d605d823a90e7 0xdd243bc2810809))) (q (q (w 0x31406f487985ca 0x1c1c253487b836e 0x21f61d8846e8e0f 0x121a28dc51b0481) (w 0xe7243fc4010afe 0xed2381c3930e06 0x10e4245488181e2 0xb3402782f29107)) (q (w 0x147c12048858586 0x10dc0ce84568a3f 0x16c42534887885a 0x14b629682408b63) (w 0x129a2a1c5530a85 0x8e22a9c1d90de2 0x5bc0eb46f183e2 0x129c41f82fe9113)))) (q (q (q (w 0x222e1cf8416907f 0x186a446c24504cd 0x44407f461b848a 0xeb420a488f83be) (w 0x224e1f783ca9123 0x8ca44ac1d10e95 0x8a431248978382 0x208e1aa88228c4b)) (q (w 0x1baa43cc34510f1 0x8a430f46eb8972 0x216e19b885a8c3f 0x213a38ac4bf0e29) (w 0xcdc436484f8672 0x1cc619b873090db 0x1e6244cc34704e1 0x13240004799896e))) (q (q (w 0x626580008993 0x302265c4dd0181 0x146412040c189be 0x90628e824089bb) (w 0x129a26fc5bd094d 0x16942ab44a78b72 0x13762d384dc8a33 0x90228dc5970a35)) (q (w 0x151c29842418af6 0x13262a384c88a3b 0x13c228fc5470a3d 0x141c00044f18a0e) (w 0x141e25a886c8003 0x106a298c2531119 0xf8c08c80c3076e 0x1a443943b78b3e)))))) (q (q (q (q (q (w 0x155e3df86ea8a8f 0xe8e1d183a50e81 0x10121d2c6ed0a11 0x1d4c15d457b8e0e) (w 0xfa4257459788c6 0x16962c284a68b3f 0x13322d3c06f03dd 0x115c2184205840a)) (q (w 0x16e62bf84888863 0x11922dec3a50465 0x1282372c2330dca 0x13c1634753841e) (w 0x21b607681b68f7f 0x149a439c1f10479 0xbfa293c4230f5a 0x16a4245473b8e76))) (q (q (w 0x165e0248596911b 0xbf444dc5430ac5 0x227612982450712 0x122a44fc135047d) (w 0x1cee0ff80690e76 0xbf421183bd090d 0x108417f43bd8ec6 0xaea2a3c48b0a8e)) (q (w 0x7142cb48a18092 0x228e12182548b2f 0x118a2b2c51f0ac9 0x144c2cc822f0fe6) (w 0x15da299c53d0a66 0xf6608683d90a3e 0x1cea452c27b06f1 0x10c04d473b8636)))) (q (q (q (w 0xf5c1ea8740914f 0x8fc09a840687ab 0x45c0b443d788b6 0x11923a0c23f0476) (w 0x117c2be859907ae 0x82c11e43d78b32 0x104c11f48a982be 0x22b638384009157)) (q (w 0x22be1a383f1095d 0x151a458c43908d9 0xbf22a3c31b00d2 0xfc041485d90ba) (w 0x210612988408107 0x15e22d8c2810b61 0xf3c2434579899a 0x216c01b82aa9167))) (q (q (w 0xfbc1c940379086 0x11940ca84468557 0x113c217444788be 0xaf401982ac916b) (w 0xab629680338572 0xd82296c4cd0acd 0x1c8e24585678e46 0x10ba45bc43b1165)) (q (w 0x85c08148b98872 0x22f60bf842e9177 0x1b7a45fc5090465 0x91415c48c183f2) (w 0x231608781029187 0x231e41380fb07c9 0x8ba464c181036d 0x16ca3f9c6f30fe6))))) (q (q (q (q (w 0x59c11f45b3826a 0x233626a87129197 0x2622b2c5650755 0xb3c23648cf802e) (w 0x12ba469c83d11a3 0xf9c25748d587de 0x23660fc822e91af 0x127a46dc45108d5)) (q (w 0x115246ec4510426 0x89425048df8342 0x23861d9846e844b 0x238e1da80c508a9) (w 0x12ba26ac27b09a9 0x9ec20d48e58902 0x230e15288c291cf 0x9ec20c45bb8b76))) (q (q (w 0x23ae226846c91d3 0xd92397c72f0915 0x113445e48ed8e52 0x23be1ef849c917b) (w 0x2082478c20b0471 0x7fc2a348f38302 0x23d607a83b48a8f 0x37a47bc43908d5)) (q (w 0x112247cc3b3075a 0x23ee21184290322 0x1012450c2d71141 0x2412448fd8aa2) (w 0x122a004c2bb0572 0x137429142498876 0x50c0a384cc89bb 0x51e0c681788287)))) (q (q (q (w 0x8e41cf81350805 0x2d411d418d88d6 0x1c4c2a183008a47 0x24060cc818291ff) (w 0x1652481c3ad0725 0xb541b249058a3e 0x242629d8590920f 0xa4438a8551080d)) (q (w 0x243615282ba9217 0x2062487c2a50571 0x5bc0db491188fe 0x5dc27885209227) (w 0x13c6228846c82ef 0x5a248ac4d703b5 0x11542354917821e 0x246e23c84ae9233))) (q (q (w 0x23f438a491d87e2 0x61c0db48fd8522 0x24861918722923f 0x2352491c04b0135) (w 0xa43a0492588f2 0x186030809b01e6 0x18fa079c06905fd 0x7fc246492783a2)) (q (w 0xe9c1d483d49253 0xea62718122874f 0x138e0e48201045d 0x132e09b81390995) (w 0x24ae0f981c7045d 0x24b609b81390181 0x1cc2497c075061d 0x66424f49318632)))))))) (q (q (q (q (q (q (q (w 0x24d61e484ae9267 0xd2403780a50131 0x1e163c28268926f 0x8ea223c905088d) (w 0xe8437249058436 0x46425046e5827e 0x24ee07880e09273 0x48a49ec0ad047d)) (q (w 0x1a43d4493f8282 0x1ea437c88129283 0x32c1ce46f983fe 0x251606581249287) (w 0x1dfe148877f1025 0x238e23788e308d9 0x612211c7cb0845 0xf3420247cb833a))) (q (q (w 0xe7c06586ee928f 0x1e824a4c393073a 0xf024a5c0c3029e 0x1c3440a494d8b0a) (w 0x212e42586b68e1b 0x8ca14ec29d0835 0x30c082474d8e9a 0x25463ee80e1129f)) (q (w 0x60a4a9c47f095d 0x255621b842d033a 0x1ef24abc0db0375 0x7043a649599046) (w 0x256e3ed81d68e9b 0x33c3f484f70361 0x25764aa86768fd3 0x1dda4afc0510e8d)))) (q (q (q (w 0x1d1a2d1c3350b46 0x168c4b0c335059a 0x258e1da846a8b47 0x255433b86fb0fcd) (w 0xc44167827b0c86 0xb0c139806500ea 0xcd4316830f060e 0x1d1c3de8051094a)) (q (w 0x168c337877712c2 0x5cc3f488288b47 0x2564021895f0c5a 0x11ec33b80170952) (w 0x168c2418643100a 0xcd43a382cd0eee 0x168c25487fb0f7a 0x11ec4aa45a3866a))) (q (q (w 0x3140c381b88df7 0x1dde0dd80df0e8f 0x12ba3dec471095d 0x3343e247e788e6) (w 0x15441b340cd81a2 0xcbc24f40d1902a 0x1fa60b9842686cf 0x100a3fdc3f111c9)) (q (w 0x11b41cf84390b72 0x13b409045b988de 0x254a414c555100b 0xc44184495387e2) (w 0x257e3e3842692b3 0x1f9a2adc1410ab5 0x11d4187496187e2 0x259e0b981aa92cb))))) (q (q (q (q (w 0x23c244bc13f112d 0x6c092496982be 0x25b61f3850492d7 0x237a4b7c1ff0c25) (w 0x256c09348df8932 0x25c6225842c92b7 0xf8245dc8bb03dd 0x244a4b9c49d0232)) (q (w 0x135c09081d70196 0xfac257491389da 0x25de06786ac92eb 0x1f824bcc0cb0241) (w 0x3143f0c0c301da 0x1d324bdc1b701be 0x1d023a6c4a50092 0xdf41e0497d81ea))) (q (q (w 0x260619e866c92ff 0x1092457c473115d 0xe741da498386fa 0x261e1428406930b) (w 0x137a4bbc9770c69 0x26260fc88039006 0x4123a9c4770ea5 0x44411e498b8222)) (q (w 0x263e07b80c8931b 0x2646152843b0e75 0x252a4c9c11103dd 0x26561ef894b87da) (w 0x1a1a4cbc04b0c59 0x18624ccc2830522 0x26a4cdc3170632 0xb324cec3490156)))) (q (q (q (w 0xb8c2f0499f86a6 0xb8c2f749a18c2e 0x14416649a38d52 0x17fa4d3c353134b) (w 0x269c31649a98632 0x26b61ee84169357 0x172a4d7c25304cd 0x120c18749b1803e)) (q (w 0xd4c4dac0751367 0x26e618b8730936f 0xd4c3bd89b30cd9 0x182c19186aa9367) (w 0x2024344499b9336 0x1b1621d86c49013 0x26ee2ef843b0bb5 0x3224dec44b0939))) (q (q (w 0x14dc48649bf821e 0x120c1a7830e8a6f 0x270e104823a9383 0x271624e80fd07c1) (w 0x8f24e3c2090191 0x3f433949c98256 0x1e9e4cd87a69397 0xdda4e6c3e10939)) (q (w 0x23f24e7c311059e 0x220423549d185c6 0xd8a4eac45513a7 0xe8420149d78502) (w 0x276e107823893b3 0x27761d683e9082d 0x11dc22882130939 0x278613d88cc93bf)))))) (q (q (q (q (q (w 0xe224f1c2530601 0xf3c45644238846 0x1cb409248ad8966 0x165e16c859693cb) (w 0x12ba4f3c3110941 0x12b413a49e987ea 0x12ec36a427384e6 0x197a13ac7890d6e)) (q (w 0x1c7a39cc7430e72 0x7042de471f88e2 0x2c41bd47438986 0xdf437f84a68f13) (w 0x23fe03488fe8dff 0x27ae32982d90bc9 0x27b62f482d90cf1 0xa7e011801f053d))) (q (q (w 0x17c24f7c1170191 0x1ad24f8c2d505b2 0x27ce4f885fb05ae 0x27d634882e30bd9) (w 0x19f24fbc9f30d36 0x19aa4fcc5eb05ae 0xb5c2fa49fb859a 0x44411c45f58d5e)) (q (w 0x52c110823893fb 0x28061f987e693ff 0x18a501c9a513ed 0x78c0db4063801a) (w 0x242421441e3923e 0x4ca502c2a5121a 0x27ea503c0f501e2 0xecc3d849fb80a2)))) (q (q (q (w 0x13040a4857a9413 0x26f623889bc8af7 0x27da505c1290471 0x322506c2cf08de) (w 0x208c3344a0f82f6 0xc4418587a69423 0x1b9e37384a69427 0x8ea2b2c2430ac9)) (q (w 0x1c043754a15841a 0x133e26785a28e03 0x224a269c4d30b45 0x11dc46e489388f2) (w 0x22461f4889091bb 0x13ba50bc0510cd5 0x2cc48244ef86a6 0x286e05c88629433))) (q (q (w 0x10da4f8c9f113e9 0x11dc25749f588f6 0x20562598814943b 0x22f23f3c3e70fcd) (w 0x11c44b848bd88fa 0xd361a68952943f 0x204a124c4b10491 0xcf448648138966)) (q (w 0x254e1f389ac921b 0x230a298c33f0a61 0x12c427148c3867e 0x26b625f89d689c7) (w 0x16ea4ebc4c3045d 0xfa448145bb867e 0x1be625986f89443 0x1592504c0c31411))))) (q (q (q (q (w 0x12e43804565848a 0x20ee258883a8e03 0x16c243fc4b310fd 0x12dc39745b1897e) (w 0x23f625f88fc8e5f 0x2482488c3f11221 0x12fc3bf4921896a 0x34625980d08eff)) (q (w 0x20f24e8c4bb13a1 0xd0444e4a238986 0xf5e25c83d6913b 0x16e2299c4bd0a65) (w 0x12f442945b98966 0x228619c88a090a7 0x26b2487c33d121d 0x12e445b49ad8676))) (q (q (w 0x225e2608896916f 0x16c24fdc35313f5 0xcfc42045b18676 0x230625b88c09083) (w 0x1b924c4c4b71311 0x12cc38646e58982 0x289608a83e08e1b 0x914141801b04d5)) (q (w 0x81c3974a278672 0xa8615082549453 0xe2a515c1a10191 0x87411c4a2d86fa) (w 0x1a3414185de945f 0x170414186069463 0x28d608a81049467 0xe3251bc0d50191)))) (q (q (q (w 0x6640c34a39848a 0x1a3412286c09477 0x28fe0cc81b8947b 0xd72520c1990865) (w 0xc32521c2b905ee 0x36c4e9430d8622 0x291e11080c8948b 0xbb2524c333060d)) (q (w 0x262c11c4a4b80a2 0x293e1dc8394949b 0x19a2528c3f70739 0xc444524a53848a) (w 0x1b041d086d4914b 0x295e10f80c894ab 0xd243374a598436 0x2976178837a94b7))) (q (q (w 0x248252fc3190ba1 0x11ec2574a618876 0x25a532c34f14c7 0x2c411f4a678096) (w 0x219e051886694d3 0x78a1d5c52d0755 0x28c482452d81da 0x29b60be843294d7)) (q (w 0x1a02537c1a108d5 0x20e2538c5d3050a 0x7fc1244a7387ee 0x29de09481b694eb) (w 0x19aa53cc3cf11f9 0x24343484a7b93f6 0x29fe3598a7d8d3e 0x2a0634c843b0d39))))))) (q (q (q (q (q (q (w 0xf123e6c7cd0ced 0x11c445a4a8384a6 0x2a1610589c6916b 0x1152160c2c105d9) (w 0x40a543c46b0f76 0xf40d24a89818e 0x6960b18238807b 0xc1a545c3e70795)) (q (w 0xc441834a8d8686 0x23be22988ee951f 0x2462548ca890861 0x31407680f51192) (w 0xf5614783d49527 0x23ce47980ed1191 0x293a3e6c7cd0cf1 0x52c4784a9581b6))) (q (q (w 0x1b3c21d86ca952f 0x2a6e1048a0a9533 0x1e0a54ec1510471 0x160c2034a9f87f2) (w 0x15fe2bf88149543 0x160c40a4aa39026 0x5740b08a0e954b 0x15462a88814954f)) (q (w 0x114c554c4770939 0x2ab616c890c9557 0x114c554c3e11551 0x2aa607e8aa8955f) (w 0x1152558c909084d 0x283a559c18102f6 0x2ad60dc81bb01b2 0x92255bc0d90739)))) (q (q (q (w 0x122a55cc4b10b56 0x1bb42d488b99172 0x2af61d989189577 0x2462446c6ed1119) (w 0x1243774abf8762 0x1e0a377c1c505b2 0x12a4481478387ea 0x11dc10981ee9583)) (q (w 0x11ac24b84169587 0x2b1e2828106958b 0x11aa564c6d90249 0x1e141af4acb8822) (w 0xa0c3c2c01b04a6 0x9c42d1866f0cd2 0x19b420982cf06de 0xc44235846d0ce6))) (q (q (w 0x128c255847308ea 0x18742e58acb093a 0x8e40b3877d0476 0x10942c681209597) (w 0x2b3622880c88b1b 0x8e40af81a51596 0x1034566846a9597 0x69411c815f1596)) (q (w 0x23de1cf88f69597 0x2b2c566c21d148d 0x2b46225846a959f 0x171c32283190f09) (w 0x193c300864b0c92 0x94c34f47858b46 0xfb40804ad38d02 0x83c23584971092))))) (q (q (q (q (w 0x58c56589530442 0x6aa424cacf0766 0xdf406783c109ea 0xfa41c941ab82e6) (w 0xf043c785a489eb 0x6ae1be85a30356 0x169625d82e31079 0x1ab436e879f1079)) (q (w 0x16942fc46dd8b46 0x19b22d2c5a30d66 0x254e302866f0632 0x1ab2565c4bb0ded) (w 0x192c35786b30356 0x2b3e24984168357 0x33c09084f712cd 0x1acc31a864b0d5a))) (q (q (w 0x8e20d5c1ab0b66 0xe2a27bc4a9159e 0x1d142af84a708ba 0x33c0d5812109ce) (w 0x18d42d186ad06fa 0xe4c35786b50d66 0x1c7433441ab8c3a 0xcfc058823b0926)) (q (w 0x116c1c5445d8952 0x13442af842512ce 0x48427284e70f8e 0x1a840b9837d019e) (w 0x1a9c32486330d52 0x87411d445b8d46 0x1c7640f81da8b67 0x1cb6091872d04d1)))) (q (q (q (w 0x1cb400b80770131 0x9ec149866904a6 0x8ec1118493082a 0x187425484ab0162) (w 0x13dc09a815908ea 0x116c22e867308ee 0x212427a81ab0c3a 0x11cc23a84770952)) (q (w 0x13dc0ac813508e2 0x1176058823a8357 0x56423888211476 0xe4c23b84f702c6) (w 0x6ae0d5866f0952 0x2834344890d0cf9 0x10c025805104f2 0x5c06582530376))) (q (q (w 0x150c09181210602 0x140428187450a76 0xe4c41044938b46 0xd5c24981dd02de) (w 0x13b44bc81b68927 0x12ec43884df02de 0x168c24983190c2e 0x2ab42f0449386ae)) (q (w 0x27405486090086 0x7c400b823b09de 0x1d4427689130246 0x185425d85b709be) (w 0x124c03280690c2e 0x137a249c3570b46 0x1cb606784ef900a 0x185c2ff860f0976)))))) (q (q (q (q (q (w 0x1b42402c3570b46 0x7743c784bb02e6 0x13943a28737094e 0x1afa40fc3570b46) (w 0x16924b3c63f019e 0x2a41ed86dd12fe 0x7f4264823b0aee 0xbfc0ed803903e2)) (q (w 0x1cdc2b5825104ae 0x21a447f88710a86 0x144b384bb0e26 0x1a440f81230242) (w 0x124c27a88050632 0x19cc1ab85a307f6 0x12a42558849090a 0x58c09a847108e6))) (q (q (w 0x13dc0ac81ab0c3a 0xa0c3c2400590ce 0xe62e383570c8a 0x1623b80050c85) (w 0x7ec43880670199 0x1a84489816f03fa 0x32c1ca845b1042 0x13b409181210032)) (q (w 0x1aa430584bb09be 0x219c00286490ba2 0x11cc23a84a91092 0x59c0b1813508e2) (w 0x6ac1ab85a30c3a 0x1627b815908ee 0x8f200cc4b3094d 0x48430e4067815a)))) (q (q (q (w 0x33606581350252 0x1b9a040c32d0101 0x14ec53f41ab8036 0x7f615287e883f7) (w 0x1982128c43911a1 0xf0212bc80f0b86 0x70c2de445b879e 0x132626784ae8927)) (q (w 0x9aa27bc15d0479 0x2c404c4577848a 0x21ec21845a58692 0x170e18e851e8b7b) (w 0x812330c1d113ad 0xc7429042058402 0xb7c43046dd8642 0xc8619085c28dcf))) (q (q (w 0xeaa2e1c41f123d 0x283c0db40eb81d6 0x1e1600f80988757 0x11aa3f4c3230c11) (w 0xba42364805875a 0x207e48a84de901f 0x2332430c149130d 0x1824191887b8506)) (q (w 0x22e63b188b8922b 0x1c6a4b3c0770b49 0xc8c466471b80a6 0x12cc2d186910522) (w 0x275e0cc877c92f3 0x1724f3c3cd13cd 0x3ca02ec19f001a 0x4542504a3b8632))))) (q (q (q (q (w 0x2b3e0218094955b 0x138256ac0a9047d 0xc644664ad785da 0x2b6e2558aac95b3) (w 0xd7256ec3cd0781 0xc5c2454adf85be 0x2b8e1e689dc95c3 0x1062572c1411029)) (q (w 0xde2573c3dd07ce 0xc1a14cc0af0532 0x25140dd4ae988ea 0x75c01a8146928b) (w 0x220c469414783b6 0x274c0ce89d49107 0x2bae1be842891a7 0x2b42576c3111079))) (q (q (w 0xc4446648f591ea 0x2bc61da88da95df 0x7722bcc57907b5 0x32c04a80651036) (w 0x135c0918121002e 0x5b4203481b89da 0x2bd62be82cf15e7 0x273e55c89cf0e01)) (q (w 0xf0a57bc13f1181 0x35448f4af984a6 0x116e2b4845a95f7 0x172287caa50a1d) (w 0x564410405d818a 0x6c0914569875a 0x21ec3454aa5827a 0xd5439c883d05aa)))) (q (q (q (w 0x1aa243dc34f0f4e 0x1c2257ec6d5062e 0xb5433c47098506 0x1fbe09e87ee95ff) (w 0x19da580ca0f14ed 0x21ea581c043121a 0x1a2a43dc5cb013e 0xd841b182d50506)) (q (w 0x2c1e0f886de960b 0x6e243dc0a710f5 0x12ac4434b0983d6 0x21ee43d866e9617) (w 0x19da441c5ab1105 0x9742434b0d886e 0xb4436e852106c6 0xa443674b0f85a6))) (q (q (w 0x1fae12287ea9623 0x2c4e44182070c09 0x1ce458983230c09 0x1ce633d809f10f6) (w 0x277243dc34f0c15 0x195a4eec11b022e 0x94421347398e72 0x14ec3d682bb04a3)) (q (w 0x19ba589c7130b6e 0x4f436f47398e72 0x2c5e16a883c962b 0xd8458cc2d50bb9) (w 0x28cc4834b05960a 0x28c44834b1b8c2e 0x2c1458d83230daa 0x18dc1d6863a920f))))))))) (q (q (q (q (q (q (q (q (w 0x173414085d8963b 0xec406449999332 0x2c861d980c8963f 0x1ce2591ca9b0191) (w 0xb5436647398152 0x2c961b183610522 0x6dc591c0d51645 0x2ca625986b0964f)) (q (w 0x11b2595c2ed08dd 0xb5c2f34b2d85da 0x2cc6141867e965f 0x2cce1b08365062e) (w 0x233441e828313f1 0x2cde18b8536966b 0x2cb2446c3171119 0x178a59cc0c9033a))) (q (q (w 0x179a2f1c7df124e 0x1742332c7df0cca 0x35409947df8506 0xcbc250492782a6) (w 0x195a59ec1151677 0x32259fc66f0986 0xb543744b41842e 0x10be24b842e8dd3)) (q (w 0x19c406782450dfd 0x19cc3f886770c5a 0x25c625589709687 0x1a1a5a2c1150205) (w 0x20722bdc5cd0af6 0x20762e886a50036 0x1c1c2028ad90c25 0x266412b857b103a)))) (q (q (q (w 0x18741e68b4507ba 0x180c1418ad88af7 0x207632c865d0b92 0x77c4de457b8af6) (w 0x15ee2bd89df030a 0x1f3e09e801b0f9d 0x17324dec67f0ba2 0xa9442049df962a)) (q (w 0x176c2eb8319168f 0x2b9a58acb150b82 0x233409a862504f6 0x1f3c2e083190dbe) (w 0x18744de89df162a 0x7bc0f8871f103a 0x1ce41aa84ab0af6 0x29c043834f013e))) (q (q (w 0x8cc0d481248af7 0x2c4c26f851309da 0x5bc4b886b3054a 0x6c09e86350d3e) (w 0x7bc0f887ce8353 0x197c34085d30352 0xd3c04380a70af6 0x187439c83550956)) (q (w 0xc6458d41a9967e 0x4f4249457b960a 0x124e317868b0b9a 0xb5414188ed0fdd) (w 0x1f3e35486330ba2 0x1f3c2bdc6f50af5 0x124e3c6861d0926 0x124c2bdc57b0cb9))))) (q (q (q (q (w 0x6c1d444938f1a 0x1d9c2e987ab027a 0x29c249865f0d02 0x1e3430e8355013e) (w 0x1f6441e41a98352 0x239a1d4c4ab0de6 0x5941b28493873e 0x6a61a781a882cb)) (q (w 0x1d9e33a813f10ed 0x1fbe2e6813d09dd 0x266412b882906c9 0x3c423782cf053a) (w 0x32c30e84ad01da 0x207459e8a0e903b 0x6c2e4481d8956 0x13b411881250cb2))) (q (q (w 0x95c1b285550a26 0x11bc167829d1332 0x85c06480ed01e2 0x1874256881d03e2) (w 0x1d5212bc0cb02f6 0x1a042e9813d0036 0x187412b87558cbe 0x6e40dd8b3f0196)) (q (w 0x27c1a7808b014e 0x95e0d4873906aa 0xf3430e87070ecd 0x3b4078829d1556) (w 0x2aac08a87ef0192 0x6043c6861d095a 0x6ec06581b902f6 0x1e342bd81b903be)))) (q (q (q (w 0xa740658754853b 0x27c04580a70376 0x6a430e873906aa 0x6a61a782570f1a) (w 0x174212bc2d50751 0x1eaa14ec5df062e 0x81c36743a5874a 0x147c496457b8c26)) (q (w 0x19aa3aac27d0e0f 0xb220d4c3530352 0xd8a164c043059e 0x6040dc47678622) (w 0x1fbe1038ab88f1b 0x9140678ac90719 0x15da40ec39f0d5a 0x13ba414c0cf13ca))) (q (q (w 0x239e48f88778196 0x6a425684ab158d 0x23b60b785528353 0x26f633f80690c0d) (w 0x76609287db03b1 0x1f6e25684ab0795 0xca4efc0d9123d 0xad41af424b8496)) (q (w 0x14ac3938a3b04d6 0xc6427284eb0a82 0xc54189851e84d7 0xd7e1d6846e856b) (w 0x121c245825d07b1 0x13ae48186c087b3 0x2bca4f2c4ad118d 0xe72564c2cf06b2)))))) (q (q (q (q (q (w 0xf744134af381da 0x2c4e22680c8960b 0x2d0258aca0f1041 0x6740644b1b8426) (w 0x2d060618102967b 0x2d2625689030ce1 0x12825a5c39d0ce1 0x25545a14b4d87c2)) (q (w 0x187425684ab0a0a 0x2d3e078891e9687 0xea2270c46f09c2 0xbac02f4b518456) (w 0x222644481b896a7 0x2432274c4e9024d 0x1f6417f4b55859e 0x1f6625582a5084e))) (q (q (w 0x154a55bc4ad156d 0xd3c33f4b5782e6 0xd543344b5986aa 0xa84169835c96b7) (w 0xbfc42d82a704c2 0x20a436042a1862e 0x2d7e256839c96bb 0x18ca5b0c34f0cd9)) (q (w 0x2d142504b63869e 0x1ae43ab88410622 0x2d2a5a2c2f50956 0x12b4277872d0196) (w 0x1afa5a5c61d0986 0x2d2c3164b65944e 0x1bc4d483009697 0x21dc0dd49a980ca)))) (q (q (q (w 0x2d9e30e84c30096 0x2d2a5b4c04b1611 0x9fc56f4b4b96ce 0x814587883c95bf) (w 0x1b2c2168439111a 0x1bb415287270b52 0x1a9418b88410e26 0x1b3c36186970d0e)) (q (w 0x4e409f84c30956 0x454445838c961f 0x1a8406782450192 0x129c2b084ad069e) (w 0x278420d488b8986 0x27862618135095a 0x2d2451cc0cf1471 0x222c18b89e1073e))) (q (q (w 0x15842568a09117a 0x240c2618135094e 0x222e1aa8669095a 0x12b451c84930a61) (w 0x1aac36484eb0927 0x158429584ad1116 0x130c3898669094e 0x13ae09a8355069e)) (q (w 0x1b023d7c4ad0f5d 0x1a843ab8841062e 0x1ebc1cf8a390d72 0x158425684eb1206) (w 0xd3c2618669094e 0x23a2275c13506aa 0x18f40bf80c9022a 0x2c7442381ef0a62))))) (q (q (q (q (w 0x94c4f088411352 0x2d8c31c8641062e 0x4fc255866909d6 0x14ac25681351412) (w 0x130c1aa87130a86 0x49c13188cc89d7 0xe7c3c380cf071a 0x18c434e831713c2)) (q (w 0x1584275868f0cfa 0x130c26f84a709da 0xd541a78b0f027e 0xc4440083c2871b) (w 0xa9425388410b0a 0x1a1c35286cb04a6 0x13ae25586c30d2e 0x124c1e18ae31689))) (q (q (w 0x1c4c295866d04a6 0x124e25385850ac2 0x211c1e189e71081 0x124c5b1863d04a6) (w 0xd3c25584a70b0a 0x13ac33486730cd6 0x4d4261838d12e2 0x18741aa834f027e)) (q (w 0x124e1d6864c871b 0xe365a5838d0c85 0x70c16a880b13c1 0x1a3434584eb862e) (w 0x166433e867f0c5e 0x1b1a318c4c30dda 0x166435186c909d6 0xca275c4c30dda)))) (q (q (q (w 0x278428e83210486 0x1114221839f125a 0x70c16a86f308ca 0x1c4c29d86ab0d52) (w 0x1d5e26186ed0b32 0x156421c82051119 0x12ac1e28381085a 0x107c26184a70b0a)) (q (w 0x70c16a84648703 0xa9442145598986 0x1aa436a86d104a6 0x2c2c3d7839f0ab2) (w 0x1bb42cc813509d6 0xd3c58786310986 0x1d7c28344eb86aa 0xe023c3cb630c82))) (q (q (w 0x5bc5408717019e 0x1941cf81ef08c2 0x94c18b885b13c2 0x1a5434e869b0eba) (w 0x18c43c384eb0d1e 0x1bb42a184fb0b32 0x130c255871309be 0xd541a78b0f0272)) (q (w 0x130c0e182568703 0x24b238bc67909d7 0x72441e86e7056a 0x18bc3af863f0752) (w 0x130c389872716c6 0xad438b866a856b 0xad630e838106aa 0x156418b839f13c1))))))) (q (q (q (q (q (q (w 0x1bb427585990caa 0x18a432886490ca6 0x130c1c682b50cd6 0xd3c30e8b4b027e) (w 0xe06122838e856b 0x19ec1c6c31713c1 0x129c2b08a39073e 0x2d241aa86690986)) (q (w 0x19ac31689e516c2 0x2b7c3aa835c871f 0x1bcc39384450886 0xc5c0e182d50e26) (w 0x1b3434b86870d4a 0x4fc261863b0d9e 0xb5441d875689d7 0x2d8c34786a90386))) (q (q (w 0x1afa31fcb590d56 0x290a35fca390ab2 0x1b5451e826705aa 0xe7c20d838d04f6) (w 0x14ac09a84ad0d7e 0x166438987270a76 0x130c25385610dda 0xdfc28c84ca8d7f)) (q (w 0x3ec06484290316 0xbfc03281ef02de 0x1b543688317054a 0x12ac1cf83af0ab2) (w 0x1c1a0c5c3830776 0x243c21f83150486 0xb5421e86f306ba 0x9ec36a86d30386)))) (q (q (q (w 0x2c2c0c5841b071a 0x14ec09a84ad0d7e 0x166438987270a86 0x130c2db87ad0dda) (w 0x147c12780368317 0x10ec221892d0a3a 0x2b7c1cf8461088a 0x1a6c3ae8317071a)) (q (w 0x1c9c2cc818b0d3a 0x1e1c38986ed0a86 0x13ac261863f0c62 0xd5430e8b4b071e) (w 0x1fc201bc2b5069e 0x4fc33a418b895a 0x12b425580370e42 0xde15a8b4b0c3a))) (q (q (w 0x156451c84930ca5 0x129c1cf85990ac2 0x1944261838d0dda 0xdc321424f827e) (w 0xad600b8126806f 0x137c04a80cb09da 0x12c2618b690376 0xdc0d4861d0c86)) (q (w 0x130c583403786a6 0xa9421686ca86ff 0xd5434384ab1082 0x1a944468439062e) (w 0x231c361438f869e 0x4fc3678697071e 0x187426184ad06fe 0x266c441438f83e2))))) (q (q (q (q (w 0x130c0f88215087f 0x2d84590838c842b 0x10fc1a782150422 0x19ec1a781f10986) (w 0x1aa2108c38f06fe 0x18b210acb630386 0x144c116838f8fea 0x10fe0f884c309be)) (q (w 0x124e1aa834f09d6 0x1bb42cc85590cf1 0xe34335839f0986 0x10fc33d863f0f0e) (w 0xdc30e82110926 0x20143264211869e 0xb3c2d8872d0ca2 0x8b40e1865308da))) (q (q (w 0xc5c26f84390a26 0x192432a824f111a 0x84433586290c8a 0x18742618355069e) (w 0x1562108c03703e2 0x2c6c3e782d502ca 0x12b45ac8b630d52 0x13320b2c34f0986)) (q (w 0x9f41178521037e 0xb4426f88cd0a26 0x20f431d84c305a6 0xd3c34387110986) (w 0x4dc09f869706aa 0xecc56241bf8272 0x8b609a80c9095a 0x1444371872702c9)))) (q (q (q (w 0x130c10a822f0a1a 0xc20b2c34f03e2 0xe3c1174015802a 0x2bfc1b085550a26) (w 0x130c0b286050632 0x52018c1f10432 0x8bc005851109aa 0x1d7406485cf0632)) (q (w 0xd3c018868f0c12 0x4d409e81bf045a 0x84c10c821706fe 0x7c40d4861d0986) (w 0x1bb457a85b08017 0x2c32140158502 0x2e1a98211006e 0xdc02581df0371))) (q (q (w 0x2d6a005c6430016 0x754018c4c31686 0x754018866a806f 0x9fc37b40318016) (w 0xb443aa416585a6 0x7cc41e88cd02ca 0x7e433d41bf8986 0x137c0b784d703ae)) (q (w 0x2c261804b0372 0x25c433b42118062 0x254032866d0fb2 0x6ec0658125002e) (w 0x1c4c2a181b902de 0x16dc3d684df09da 0x8561a7804b0986 0x2b9c250827b15dd)))))) (q (q (q (q (q (w 0x1f12116c4ab07ba 0x49c036806b003a 0x6ec06581f310e2 0x137c27681b902de) (w 0x200c09c81370986 0x130c5ad82150cda 0x12c0dc816f069e 0x12c40d84de80db)) (q (w 0x8ac44441378986 0x135c34582d50752 0x2d420f9c4c309be 0x12c44442158986) (w 0xb5410a84df09ae 0x85609f84c30d9a 0x95c3548af90d8d 0x8b418884a1079a))) (q (q (w 0x1614255822b037e 0x6fe09a84c3094e 0x6f404a80cb0569 0x200c40f816f00ca) (w 0x6fc116c4df09da 0x130c09b81f3042a 0x1b4025834f06aa 0x6a430e80310422)) (q (w 0x1ec2018c00b0cd6 0x1a8a036c4170236 0xae209bc6c9062e 0xc542b2826705ee) (w 0x542038ac90626 0x14ec29584590502 0x6fe376857d0e26 0x130c01b804b0459)))) (q (q (q (w 0xc430e81f10cd6 0x19bc1a981a90016 0x14c41ad88c28017 0x1fac2b1852b0a76) (w 0x1134235403186fa 0x2e0058656806f 0x105a0d4c3190c05 0x45444941f38236)) (q (w 0x181403481da8423 0x8ec0f8820f0c86 0x8ea10ac0a910ce 0x1cdc10a422d8152) (w 0x200a10ac00b10d2 0x192435381f102e6 0x2a41a78b630476 0x95e107822c849f))) (q (q (w 0x93a15ac0cf1459 0x85610a800b04ae 0x2abc127c1630191 0x4640814257841e) (w 0xd6e1a9866a85ef 0x18ec343837f8062 0xd3c352438d897e 0x1aec36184bf071a)) (q (w 0xe3625f88490d96 0x1e3c25d837f0d15 0xdfc1a786a886ff 0x57c081437f8976) (w 0x1b421d4c9db071f 0xe343cf86c706fe 0x85430e800b0976 0xdfe1a7869e842b))))) (q (q (q (q (w 0x13ba10ac2150cdd 0x2a411f838d826a 0x94c5b1443f819e 0x18bc31c837d078a) (w 0x124e434856b087e 0x10fe249843f0c79 0x7c40ff88510c1d 0x1af436081731006)) (q (w 0x10fe21f864d0c6e 0x124e2358a8908a9 0x2c10a84c7087d 0x231411e443f8c3a) (w 0x13561be8a828997 0x1aaa275c20b0191 0xd4c34e450d869e 0x1b2428684b50062))) (q (q (w 0x190436086d30d1a 0x2a0c1bf4031896a 0xe7c1c5855d0ad6 0x1ab4067837d0926) (w 0x1a0435786350d66 0x85421f82750062 0x114c24f40318c3a 0xc60c58030842b)) (q (w 0x62e2e789150d39 0x1b2436188490d8d 0xe2e25a867a86ff 0x32221fc0c50769) (w 0x12ac4aa449382be 0x144616a86f28a1b 0x171a018c50d0061 0x19e2286c64d144e)))) (q (q (q (w 0xf7c59d45198976 0x157620385d88ab3 0x158e2568af3047d 0x2a2b2c20f0475) (w 0x1b3a018c031098e 0x1bda263c4bf096a 0x23c406446299332 0x19f2318c4ad1412)) (q (w 0x16cc064463d8316 0x1afe11d82210c7f 0x1b46076804b0375 0x5a2369c23f0d7e) (w 0x1282383c0c5018e 0x2a436947178ece 0x232a369c00b0062 0x2b54005472d8172))) (q (q (w 0x8d4025805c8eab 0x58c0af872d0192 0x8b400580310eaa 0x286406447558016) (w 0x8fc11d811710c6 0x12c51f47578172 0x8fc08b8757044e 0x2c01880b90476)) (q (w 0x1b443a046d38da6 0x3b40dd46d1847e 0x1b4605486d08eaf 0x2c01887550da6) (w 0x6ec027863c8da7 0x18c4064827501e2 0x8e439c87b10412 0x21bc256823f11e2)))))))) (q (q (q (q (q (q (q (w 0xc41d4838f0e5a 0x6e21c7c6d30016 0x12c368823f154e 0x13ac11d43a98152) (w 0x18c643184eb9386 0xea239cc77102d1 0x2c01886d3071e 0x3b406440318cde)) (q (w 0x2d5c45c85da871f 0x174425a806910d2 0x171c2e285df0b82 0x20145ae43a98956) (w 0x233425a82750c82 0x4d430e82830036 0x1a222edc66b0f4e 0x12d4369cb571576))) (q (q (w 0x1914317868d137a 0x1e9c25583a90bb6 0x2d5c55d86b28753 0x207423545db8956) (w 0x1a42ed8275100a 0x1adc2e9869f0036 0x1a0431a864b0c1a 0x6840cc87a70752)) (q (w 0x19ac35f80c91432 0x7c430e8353069e 0x1cb409a823b022e 0xea6005823f02c6) (w 0x6fc18c8b190b61 0x17642e085d1097e 0x17fc414860e837f 0x18cc41486a08e5b)))) (q (q (q (w 0x18ec41486ba8eab 0x1cb43aa8ad9097e 0x2b620dfc1bf0036 0x1a1c3038b59097e) (w 0x218c4cc8563037e 0xd3c35f866b01c6 0x16d411f813506a6 0x6fe43180c881c7)) (q (w 0x8ec10e823f022e 0x18741d480e28ac7 0x185a071c66f0016 0x184c00a85b105aa) (w 0x1aa403482a08b6b 0xb3c16a846d0daa 0xa862a1872706ba 0x98414088ff0d49))) (q (q (w 0x48c263801d0542 0x16d438984df09da 0x1de42d8401d898e 0x131c00e8651002a) (w 0x1a344de86d2803b 0x1e9c00e86450c5e 0x12ac50c81a10332 0x19ac1a784c703e2)) (q (w 0x5458c401d86a6 0x131c2ec829d0b62 0x1a2a00ac4c70356 0xd7421c82d508d6) (w 0x1a345ac8317111a 0x266438980150e4e 0x74064886301ea 0x7c41a9834f0cd6))))) (q (q (q (q (w 0x8fc09a823b022e 0xea4263800b0c3a 0x1a42ed401581c6 0x28640cc87a70c1a) (w 0x7634f86b703e2 0x32443181ab0ba5 0x4d408b834f003a 0x18d4340800b0c3a)) (q (w 0x1ac435b84b30c96 0x8fc1d480e3002a 0x2c054800b0476 0x760ae80c8802b) (w 0x2a4071c9c30191 0x5456a816302be 0x83c46341ab8016 0xc425680a90476))) (q (q (w 0x5600580150356 0x261a018c3231359 0x66406441ab8db6 0x8ec0dc82a1822e) (w 0x54054804b047e 0x58c36843a98016 0x541d48a1b15aa 0x25fc307400b8016)) (q (w 0x295c4df823c802b 0x8ea1d4ca190166 0x1bda2d8c23f13de 0x25e42e745b58522) (w 0x176e304869d0d2e 0x8e2005c3550015 0x114459646bf82be 0x17ac171868a8da3)))) (q (q (q (w 0x1cb605a84f68da7 0x1cb41ef815f0fd9 0x1c5a3aac223095a 0x1d5438bc1191332) (w 0x1d5611184ab06ae 0xa0c2ee82e30b7d 0x1d761b083630da6 0x15623afc10f00cd)) (q (w 0x25122acc2210956 0x8ec11c808b026a 0x28c3aa823c8ecf 0x1d56110875f06aa) (w 0x27dc2ac899906c9 0x1c5c11c455986ae 0x1d7c3aa85591092 0xd4c1a784ab0442))) (q (q (w 0x2c37a80c906aa 0x2bb22acc357023e 0x674424849f13ee 0x22c05681b90e0e) (w 0x156410e82390476 0xd5c08f800b0956 0x22c3ab455986a6 0x218a38bc23b0472)) (q (w 0xc6459a4755815a 0xd4c5ac86070b9a 0x297c519475786aa 0x1bd43ae83650506) (w 0x1d54433834f0eae 0x47c00583550ab2 0x212431446f586ae 0xd542ac87550dea)))))) (q (q (q (q (q (w 0xb3c27089f68deb 0x31438b820f0dea 0x47c00583530ab2 0x8843af44e186ae) (w 0x138627086568ab3 0x1bd62fe82e30da9 0x1a723abc2e30bd1 0xd5c3d3834b0fd2)) (q (w 0x1de619186168697 0x1e1e30383230d19 0xd941b083171461 0x57c59e85688f5f) (w 0x184a3e2c46d08de 0x1bd23e7c6cf0646 0x1a723ecc75d062e 0x1b523f4c5fd05ae))) (q (q (w 0x1f643d747798ef2 0x178401885f68f5f 0x1a5c1a589ac8063 0xd2e3f4803105ae) (w 0x2a1a3ecc1df036d 0x1b823f5c0c50766 0xd841b186d30502 0x27dc41e46d386ae)) (q (w 0x8ea3fac7a70dc3 0x1cac400c0a314b2 0x1dfc363480b8146 0x1b1a3bfc5dd0d9a) (w 0x1bda40dc6cd01a2 0x8fc4cc80f5141a 0x28c40588010eaa 0xd4c1ab811f0016)))) (q (q (q (w 0x1e9c41e475586aa 0x2cb2414c357103b 0x7c424588438872 0xd3c3aa8828908f) (w 0x8e42d588469053 0x20a416787e90f8a 0x1e9c1a9811f0016 0x1f161a783570eaa)) (q (w 0x1b82414c17d0191 0xd4c08f800b0f8a 0xd3c1ab87550f4e 0x22c06681ba8f8b) (w 0xe2423c23b0472 0x33411f403983ae 0x3363c88a3f0116 0x2b40dc816f0071))) (q (q (w 0x46c11f87db0116 0x7c406680c9022e 0x155427684d7108e 0xd5c3aa87a706c2) (w 0x157201cc34f06aa 0x2b409a801b1332 0x7c411d82390ece 0x13b42c187630916)) (q (w 0x10e42aa854f0a96 0x1fa4236839f0696 0xe41678a0d13f2 0x1e9c1a9811f0016) (w 0x1f141a783570eaa 0x1dc455a403986aa 0x2b439c40cd8116 0xe4542823b0472))))) (q (q (q (q (w 0x1b8201cc7c5023e 0x1d543d3803906a6 0xd5c08f800b069e 0x6e40c089d48073) (w 0x8fc04580cd0376 0x1b8406287eb1526 0x3140618717044e 0x2c3aa87a70072)) (q (w 0xd4c1a78357023e 0x33653580c88073 0x1a6a1a5c791123d 0x122a2aec5dd16ca) (w 0x1ce634e869b1502 0x195a3aac0ed0fb1 0x1fa01cc4e10072 0x57c4cc403f807e))) (q (q (w 0xfac138407f82ba 0x29e23b3c27b09c3 0xa7409b86a50282 0x148a09bc485062e) (w 0xabc22345238446 0x1c04145825b0dc6 0x2b2c41e85b70742 0x1f6e1f387208f8b)) (q (w 0x11f444347eb88e6 0x1a9459b86ca908f 0xfbc472485b8d9e 0x222655388209107) (w 0x1bda445c47b110d 0x504386488d8502 0x22e623c88d69127 0xa7435589a31665)))) (q (q (q (w 0x3223d7c75d0f5e 0x87c39648bd8436 0xb0c23383928e5b 0xe72474c4a90866) (w 0x12a447482cd0366 0x57c0f9823891d3 0x4dc58841f38952 0x4de1b28361053a)) (q (w 0x1cb405a88bd0475 0x3460a080d091e3 0x1e1a381c3f50e05 0x23fe1b083650502) (w 0x277a165c2cf0595 0x1afc0644915818a 0x25e64b48b1492e3 0x12bc54483911231))) (q (q (w 0xed448c499b9106 0x1baa4d1c82102f6 0x177437e85d91376 0x3640f1859e9353) (w 0x26f60b18239018a 0x8e24efc0c51579 0x58c50749e18fb2 0x1afa4f2c23903de)) (q (w 0x1bb43dc46bf8442 0x128c20880048f73 0x87411c819d093e 0x286e22589d293cf) (w 0x8e251cc3a10f71 0x28f60db882101da 0x114448f80f101bd 0x2222521c46f08da))))))) (q (q (q (q (q (q (w 0x3b4507488982c2 0x295e4ed81b90376 0x1ec253cc8e90b3d 0x2a1e0618163075e) (w 0x25e2553cb4f0839 0xec41cc4aaf93be 0x5bc4014ac581b2 0x2b6608c81689593)) (q (w 0xf2a43bc13510ed 0x2bfc3354adf87ca 0x1c1c0d0823895c7 0x322577c45515cf) (w 0x3d411f4af582c2 0x286448c80b30752 0x2bfe4ea891e95f3 0xe841488141080d))) (q (q (w 0x2c2e10f80fe960f 0x3fa587c1871041 0x171a588c23f02ba 0x200c3264b159006) (w 0x2c6e40186529633 0x1b2c3618a991305 0x1b161e786c49307 0x242a58ec0d90191)) (q (w 0x1f3c41e4b218282 0x23fe376854911fe 0x220c23e81811521 0x36407a83949523) (w 0x19cc19188b6872b 0x19ec33a86770c0a 0x1524483863c9667 0xa443e7463d8dda)))) (q (q (q (w 0x166441e86f71352 0xb542ed47cf8dda 0x176e22c83570f9e 0x172a27bc20b09ed) (w 0x2a1c40049078522 0x8a401c88b907d2 0xd7c53c82ec966b 0x1fd61ab87f494f3)) (q (w 0x26942cf847b166a 0xd5c114803914f2 0x2cd60af89fc94f3 0x202c4bd817d0192) (w 0x1f8a59bca79023e 0x25ec0be8b370186 0x1f8e08f8a791016 0x1bda405c91309bd))) (q (q (w 0xfa44fb863d0a2a 0x167c56089bd1002 0xd5c3f182290072 0x14561148039134a) (w 0x29ac11f8163161d 0xc8c51948018146 0x29e641e86f71462 0xb3c206841304e2)) (q (w 0x8a401c846d08d6 0x2c3c0cc8239033a 0x47c400897b0fca 0x1bd419189a0966f) (w 0x152453c875d0deb 0x1bd437b475d8dda 0xfac138827b119a 0x47c4008b370eba))))) (q (q (q (q (w 0x14543f182290072 0x221c25483948a2b 0x14543a08ac5047e 0x274237ac0a3023e) (w 0x23dc49047e3879e 0x18440ff8141080e 0x193c36486c30bae 0x184c00d88928d93)) (q (w 0x266419187870b82 0x244c40a896e8f0f 0xf4c09d81789003 0x12340c880350bb2) (w 0x122c0eb81db1026 0x200409a823903e2 0x266420f81a70f0e 0xc8c068413b89ae))) (q (q (w 0x4ec2e386010ca2 0x6c49f40d19332 0x3442ef868d0d9e 0x13b42c187630d92) (w 0xd942aa854f0a96 0xb5c34b40d19332 0x4d4203813b8bee 0x1d8c24581f10472)) (q (w 0xd8c2a7854b0b06 0xe440dd80851426 0xd5c3f48a0d073e 0xb0c21c82290072) (w 0x266406882cf08da 0x1bd449284af13d2 0x8a401c8ac50e82 0x1b22068c11f0a2a)))) (q (q (q (w 0x64636185d70522 0xe462e082910c25 0x25040ff88130d49 0x171c148865087a7) (w 0x184a361c39107a6 0x20041e985c10282 0x2b9432843d389ae 0x135c36183d30b8e)) (q (w 0x3940c7817887a7 0x7740ed812107a2 0xa442028407054e 0x1b3c51d80690282) (w 0x177c35586190d3a 0x1d8c0c883d30caa 0x13b426b853f0b06 0x15542a4854f0a96))) (q (q (w 0x1e9c20f81a7026e 0x9dc4cc40e586ae 0x17d434a417984f6 0x152c2c1876307a6) (w 0x5e41b185550a9e 0x11b421581b90112 0x1e9c07282cf0fd2 0x344254847b11d2)) (q (w 0x24941ab8ac50e82 0x47c28a82290072 0x14442c40d18dea 0xe44f4847b0fea) (w 0x280c53c40e58452 0xe41ab80d101ca 0x2caa068c6f50452 0x1942072c1bb00a2)))))) (q (q (q (q (q (w 0x137c2be8b071226 0x2c6458a8b1b0dda 0x3b40db816f01ca 0x1d040f8813501ea) (w 0xd5c051823b047e 0x39608f851501a2 0x19120bcc1ff03ad 0x23fa0c7c6470a1a)) (q (w 0x14541148039123a 0xb5c018419181ca 0x1fa4376818b0a92 0x179416b86468063) (w 0x64401889f88317 0x39448e89a50a2a 0xe42018c2290072 0xa9e37b819190d6))) (q (q (w 0xf462ef85b50d9d 0x20bc24543d3854e 0x10ae1ac839103fe 0x14362f082d70c11) (w 0x10e421588cd0646 0xb3c3f4818b08da 0x1f8406f442b87a6 0x145421580510376)) (q (w 0x3944bd817d02de 0xf4a215c0d1023e 0x20022fac35713ee 0x170430886130282) (w 0x153c26b858302f2 0x5e60c883650aaa 0x177c367814109dd 0x194c0a087e28323)))) (q (q (q (w 0x17942e3864f0ca2 0x155416581788aab 0x1440dd80cb0322 0x8a401c842b0bea) (w 0x3944bd816f0a2a 0xc601880d1023e 0x47c0518b0b0475 0x8a401c89a481a3)) (q (w 0x2464573846a81cb 0x1704590861282f3 0x177c59086ce8323 0x6460c8886b0597) (w 0x6441678aef08d9 0x34408f8179073e 0x2b2a018c0310a2a 0x177c36a86cf0522))) (q (q (w 0xd5c0188a03054e 0x145406882290072 0x1b3c52a82ca8063 0x8fc5358af481a3) (w 0x2c420c8c0ad0e5a 0xc601880ad023e 0x2ae2215c43b0e01 0x3b411f45158646)) (q (w 0x8ec11f873d0752 0x12c0dc81bb02fa 0x66c5a943a98152 0x12c0dc89a5030e) (w 0x1cf20cdc0a915f2 0x66c11d823f00ba 0x17602580a90752 0x64403b847b1491))))) (q (q (q (q (w 0x5bc0ff855280ef 0x6e4321867b0c0a 0x1dc0cd809700ca 0x2a4025809700ba) (w 0x8a401c83570062 0x19e451c86748063 0x25d43ae405d8ce2 0x646176877280ef)) (q (w 0x1440258969036e 0x22e4544878d0862 0x167a0cdc47d0302 0x19b21d4caaf1582) (w 0x10c33b8a170a6e 0x177400d868a8aab 0x191e4fb85548b83 0x1b82327c0250139))) (q (q (w 0x47c0cd80a90752 0xe42cf84830f4e 0x28c1ab80310452 0xf9c47246c3934e) (w 0x1b861a386688d93 0x10208ec11d07c9 0xcd400540418346 0xf9602685e88017)) (q (w 0xe6a37ac04b0bd1 0xcd4264439b87d2 0x15de1a085768993 0xa62396c33f135d) (w 0x130443042998692 0x1d7619b8a3a8e7b 0x1b9a3b9c0c5157d 0xecc2b4433b8676)))) (q (q (q (w 0x1b9e25c89d88ad3 0x22ea3c3c84913bd 0x31c47747e188ee 0x1fa625f890a8fc7) (w 0x14da19cc3391649 0xd041354337866e 0xcee25d833a84d7 0x278a1a0c4b515c1)) (q (w 0xcf4502433f867e 0x66c4de80e2867b 0x8a401c811f06ae 0x14de01886c31152) (w 0xea405680a300ed 0x8a401c80310336 0x1de0548357023e 0x181433c8a610cf5))) (q (q (w 0x1fd60f886c38cee 0x120c2aac7a70aa9 0xea44fb80a300ee 0x8a401c80310336) (w 0x1de0548357023e 0x1a2a400c96913c9 0xa0c134455d8aba 0x28c3fa8800905f)) (q (w 0xc40cd83a913ee 0xd5c08f82290072 0x37c0da48018152 0x14dc11c816303d6) (w 0xc4400811f00ee 0xea44fb80a30fea 0x47c11480390336 0x1de01880a906ae)))))))))) (q (q (q (q (w 0x27dc03b84831039 0xe4018819b0752 0x28c08f83570452 0x93a03bc0e50152) (w 0x22a411d823f0412 0x1de01880770337 0x7bc10581911191 0x824218818108fa)) (q (w 0x2a40dc808503de 0xeaa0c8c18108fa 0x175a0dac7731336 0x1a5a1d4c8131642) (w 0x152c3b183a910b6 0x2782165c2cb026e 0x6d44d18a9301e2 0x64405681790ee2))) (q (q (w 0x8a401c803100ee 0xc3a0dac11f06ae 0xb2a1d4c2290072 0xe641cf80f50de2) (w 0x36402183a90f4e 0x2b405489f70192 0x6d444187711512 0x8a401c80310322)) (q (w 0x1dc051811f06ae 0xb2e0188771156a 0x644051830f0aa9 0xd5c05489f706ae) (w 0x6d401882290072 0xe405687fb0c9e 0xea6018811f0452 0x1a1c34188090dd5)))) (q (q (q (w 0x12343628a988757 0x1aea245c77f0916 0x206a29bc6cd1306 0x26a22aac5dd0522) (w 0xe8435c45d78522 0x15542eb8815080e 0x7bc09a816f0a6e 0x1b8c24581f10472)) (q (w 0x15342c585830ec6 0x4dc2a4854f0a96 0xc3c06883570f4e 0x64405680a30752) (w 0x8a401c803100ee 0xd5c05481b513ee 0x21458440d18596 0x8e2068c03101a2))) (q (w 0x31454980f103c6 0x28c2fa81791346 0x1dc0c880a9015a 0xc4068811f06ae) (w 0x36b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(2,1139548710609158337),(4,6937391252185562137352696987500616),(5,123160269013145),(10,109416272880022617741680668),(12,233104854622302),(14,869293696008650897),(24,623980117333641088933854691375),(25,6937420966373282454330931436748870),(27,136905507012789),(28,67404366528360639111888943),(30,9002857884217955811480),(31,56826155070416369027842188),(32,16442949781),(46,74962256289160678764904504),(48,4868328015542959110224625135722646),(49,7969750132551123632272),(51,106115489988753),(54,76171219038350535755800752),(59,623994624701730881515884888111),(62,1013416031312617608),(63,7600927850414807457873),(64,623989487689357258621719888020),(65,66497856865312223794495628),(96,222104838832168),(102,106114416181405),(104,41875752999522437151248553619114147887),(113,869297543963803808),(114,64986884071727877090689071),(117,36271648864101102483046444),(121,104575551798932480008347677),(142,138554573168781),(155,479159448174906308112984784706924870041647),(157,8855401009271242760281),(161,1842034374364004401),(163,777460801270952862130995822632),(178,4722803383716385775689),(181,1080969475564880016),(182,16711876713),(187,207996898847108949220239237138),(188,623997044361407792357578227856),(197,7896044216647773003834),(198,911199133549191299052908453996),(199,6774894324722861442214566746865711),(200,623995230308478468729081356449),(205,132504104689824),(210,132504104698025),(212,7084252339178893434944),(213,61149518413207958407889051787993677841),(214,4722789852024635015190),(218,41875347351330364117840074674088427567),(223,869293695673041041),(236,148570638214975554762364370958),(241,9261355500028149792934),(249,1130536013191979181),(253,1062225701984066208323351543830),(254,111829918476942290041921591),(258,1842040971433844776),(264,133606435250349),(266,76473782579687913336307892),(274,9335178530961013186717),(278,12953551001),(288,220457719136328),(292,14020088512500852293692),(293,56831352556529929865878990329846833225),(295,1085473625149415596),(296,13651712074080175407154),(298,27506161805062804009533446),(299,5132063721132004198084110181605548),(309,6145810297780349992262391614906382),(313,13960339598),(314,138555109933185),(332,132506252443793),(334,9298140877039728304144),(335,131955422519439),(336,103915862761640),(339,594258372277186325196034523224),(341,15772483815),(342,56826809247259901320677718976149127238),(346,108203104088588605979025455),(352,1008928926641356951),(356,14429134871),(379,130307832815790),(390,1126021967331410013),(400,1824026575072108616),(411,316947410253454002462005059606),(412,871584749912737490003192111121),(413,1585333595798102089),(414,34760233285634986286137366),(415,12765628834750780792858),(416,14020088509750865256508),(421,1089975026156232870),(422,15772377295),(429,1826902),(431,136905372786904),(435,76473782561663619087958172),(447,8633945489401927565418),(448,13208332681419566997542),(453,16912490593),(454,797207509097373734),(455,98967926177959),(456,8855139796093801996316),(458,1071983717189558441),(461,132506654793897),(465,36573880323514957748928556),(466,4722789856972504424465),(467,37783396483989687744757812),(469,7626810005901695470844333410418766),(475,76171477306280565729444048),(478,4650209049288385189583074884517069763633700946),(488,623994320662247358456526520408),(489,623994321105041276018616942680),(490,309519165997517736970058792977),(491,1020120928945452853645913292880),(492,63140926257732844179407098236942032968),(498,14429642776),(529,35063091988392191936053318),(533,37783396492999085888618584),(535,9335178534810444865714),(536,9298285049412207411378),(542,113643749955256794804297784),(543,131957033582773),(547,62476312257366017395436919340032163912),(557,1860055373164929122),(558,15101075644),(585,1085473625149415592),(595,28455207006),(610,213856219643910),(611,138554572284001),(612,16778797151),(613,1053948428294668448),(614,224853617901608),(615,16040599647),(616,3449143),(617,13892771935),(618,13355960682153648021583),(619,3547451),(620,113643749955257344492765209),(621,3514641),(622,179775788908616),(623,28992077918),(624,132506051018959),(625,1441220608355999797),(628,576512432504356878),(629,106115422814368),(630,3547439),(631,576512432571539494),(632,139104932790453),(633,3383607),(634,16175136999),(635,869297544030847121),(637,3547447),(638,14631485535),(639,136903694622889),(642,1126030764498436270),(643,68725987041368),(646,7895909108658951888924),(647,11843372707404541722672),(648,38690090862204860699959352),(649,3547457),(650,37783396492990289191338013),(651,27506272503542194532073478),(652,16644055137),(653,218258695880776),(654,3318099),(655,222656742391880),(656,224306009833544),(657,139101174210705),(658,3383631),(659,1508769654561849426),(660,3481935),(661,3514703),(662,75869024256230603103805609),(664,100949254004974105169363023),(665,849303340732224389175256293432),(669,3514711),(671,3383643),(672,3416411),(673,3514715),(675,63145348290971402350547985950191345693),(680,13023964328121953026096),(681,4722789854223926706202),(683,14056963983500848717912),(684,139101174341777),(685,2454451367624186462040841685164049),(686,6774938895400274232340153258221615),(687,3449191),(688,3481959),(689,139101174235281),(690,139101174456480),(691,14056995498251604688984),(692,75264524651099022461124785),(693,3416427),(695,233653469536330),(699,12322888959833724805134),(700,37480832969660159670714408),(701,9298239962829606625341),(703,14056981996249687916592),(704,3088753),(705,3481969),(706,3481963),(707,693638465322098830),(710,35063091961341453757964326),(711,35063092006408789468790858),(715,316949224343168704206558650393),(718,11806425166163170754577),(719,137455128600798),(721,1835103),(722,123708011397262),(723,1126003273486450845),(725,25569525854),(726,4722929496601989464156),(728,106114953052320),(729,139101174407328),(730,4722875442960160981009),(731,28186771550),(732,75263601827462591728287792),(733,38689869442725882091987023),(734,623997346814237134598085951662),(736,9150512881256066572303),(737,837770148085809267),(747,511826555561595491127575596423879850655825),(749,343044839871526286853996503250971176738910),(753,1116992773347090489),(781,100949475365906288218857546),(783,8818327372738400362545),(785,8264925050529462878257),(786,1080959577744744497),(788,72543149884024840413495384),(792,106115422748817),(798,5111781303064838606032801769463902),(799,1139516820140916896),(803,2765621835171782715147952896767848235259379804),(816,11806461196059701379097),(818,1116998270905163831),(863,139104395731117),(865,623996742129574512107906072636),(868,132506923548859),(872,9335174020763913461912),(873,7140022271288023457899419850752092),(875,1139543209829310624),(876,2941231),(877,9150621011627119288416),(878,1837537373954220104),(879,576512433712496688),(880,15101321294),(881,3449209),(882,36574175471422335386845231),(883,13577348635934797389872),(884,38690090776634818311151645),(885,13872496542763753201752),(886,27717009502),(887,38690090808156164995727385),(889,4722911482202540408888),(890,12282159128),(891,576514084926324816),(892,37783101309053561691414554),(893,133605361139894),(894,8855473062466563088465),(895,38689869460746878073749542),(896,4464634545523806421080),(897,136355549864143),(898,309521583996834513706558095408),(899,1080963428250927248),(900,124524082223690521447620625),(901,1360143716006101039),(902,37783101309046963883597838),(903,202863116935206),(904,8855419025868775497821),(905,28723642462),(906,12987016787982040104977),(907,1004408832393666729),(908,38688024574646132423393306),(909,8301998709604642652302),(910,2213875027614594449422),(911,139104933011634),(912,1139548160853393643),(913,316950433269001833483577524284),(914,999912928475087002),(915,3514721),(916,2892097),(917,132504104542368),(918,12322906976431257542726),(919,4612208486566060326968),(920,38689205310399632647012378),(921,86322065391674),(922,2842939),(923,3416379),(924,7707939646129764596837884078243900),(925,316950433268988321034756644893),(926,13577312602188029632529),(927,9298028310144358809756),(928,8855306445777454497936),(929,3579091724402445123609),(930,3481903),(931,1089973376687349910),(932,14362984543),(933,4464634531777360658488),(934,28715198242080483931635737),(935,2810167),(936,3449175),(937,1139540462862344379),(938,851283146192593065),(939,83571004678233),(940,137455262458039),(941,869298093920985248),(942,12765583798204147130397),(943,106115489964177),(944,2892119),(945,3416445),(946,128105185640615),(947,132506051010641),(948,869293696008708268),(949,106114953126063),(950,9298028306845622304814),(951,12953551021),(952,12953542829),(953,1135044011537260713),(954,9335178507319298637978),(955,8929260061856581927062),(956,9298275991627162722397),(957,12550627418),(958,132504104698031),(960,139104194642139),(961,137454457462991),(962,999895335282360465),(963,1121529364297031849),(964,1013431976446263489),(965,136355549806721),(966,133603213631638),(967,1117015865105063990),(968,103916131229862),(969,8818412965877379375279),(970,8523265060698026549423),(971,1134992872366907451),(972,563001634830286877),(973,8634085096041432768608),(974,12013764757),(975,1117019166458519654),(976,74962293218737005958398120),(977,138005152481459),(978,8781519474430888452238),(979,1135030266030686301),(980,1414199006430732314),(981,11806492703664302841873),(982,3449203),(983,58491143595840572172175143684769849438),(984,76171219038350535755694252),(985,106115489964192),(986,5111781311226268831380319266767016),(987,999917325313589401),(988,4722911475605470642232),(989,16308986039),(990,139104530317534),(991,999917878961954969),(992,9224425981983864504474),(993,869296994879168672),(994,2596455474971368998528150712074328),(995,3416435),(996,316949224343141665564552216598),(997,134706416238771),(998,138555110080629),(999,343045836833112708384693508018173960241240),(1000,15705055406),(1001,2941243),(1002,14020628948305098670140),(1003,15704998065),(1004,103916399681702),(1005,139105000104171),(1006,8781704123664878059662),(1007,8043428987816060264527),(1008,9335106446426121814170),(1009,76473782579687914745594029),(1010,9298244486775166017692),(1011,139104396075230),(1012,34155991763781452579602449),(1013,16980517099),(1014,72846562344933164710232208),(1015,37783396492988639789719581),(1016,130857387344046),(1017,53174251900062874074449953227469758520),(1019,136352327213111),(1020,136352328237113),(1021,129207516127419),(1022,9335178537559559864540),(1023,11585073225236054728730),(1025,576512433376944178),(1026,136905574195431),(1027,8264825944947636494359),(1029,55313079037223508669497391),(1030,9335178535359059861691),(1031,136905574064281),(1032,1396207697464320022),(1033,14020088508102268911676),(1034,13577366650333239574576),(1035,1013431976714698909),(1036,1135044561158914283),(1039,576512433376944154),(1040,1035928531555958952),(1041,1695919),(1042,16175079631),(1043,130857723322555),(1044,1094475326778867880),(1045,12953428128),(1046,14631419999),(1047,100948885029553636389298190),(1048,136904298971351),(1049,1139548159779520731),(1050,1139548159779496031),(1051,137453719216223),(1052,130857387352239),(1053,4612231017210527285304),(1054,576514084926357592),(1055,4722789871818260496410),(1056,4722848418613416312911),(1057,1121519466880106613),(1058,1126020315983863986),(1059,138555110088891),(1060,139104932995265),(1061,896344759033901351275193958474),(1062,9187564047074940551344),(1063,38689205292383034577305622),(1064,106115489833113),(1065,7626978365444732941555844298317849),(1066,9298244511517399384272),(1067,133606636503227),(1070,287236849347507371761057022026),(1071,999883239983292558),(1073,106114214789265),(1074,126455716888743),(1075,16980123805),(1076,27918336094),(1077,4722929486155689426973),(1078,100617260769449),(1079,106115422724249),(1080,576512433309761562),(1081,106114684551229),(1082,123708011675801),(1083,797228951856201775),(1084,1121520017039089872),(1085,122606016217116),(1086,136904701575337),(1087,37783212016548400826384464),(1088,131957033582759),(1089,129208120230075),(1090,1117015867790123191),(1091,138555244347635),(1092,69520355913327376944447633),(1093,138555110088923),(1094,4722875442960160981071),(1095,12685041838),(1096,1121528814205984976),(1098,4464634531777360658457),(1099,11806425149669825175577),(1100,130856984903887),(1101,2941275),(1102,2170475350252355925755882562535503),(1103,12953321521),(1104,12618009843415447429145),(1105,225331384385924658206408327174),(1106,1013431972687224913),(1107,122056529264663),(1109,1085495617328259232),(1110,4612194984016132948048),(1111,139103993340111),(1112,16711876725),(1113,114852675792886373922201692),(1114,139104529850546),(1115,114852565094406983399596124),(1116,133606837936350),(1118,869298643475431581),(1119,1855553419583356976),(1120,563001634830377008),(1121,103367400792108542938767439),(1122,15704924334),(1123,1135039063466533051),(1124,133603213631654),(1125,132504104468625),(1126,576514084926357584),(1127,122056529362959),(1128,16712106073),(1129,76171514204273412018692263),(1130,137454725947614),(1131,137455128633566),(1132,11806492736650255753272),(1133,139104932921525),(1134,1139547609687875765),(1135,134706416558269),(1136,136905372663977),(1137,9298280542513844240600),(1138,130857656107195),(1139,599219200817055182593475346479),(1141,136905506881717),(1142,6604510890821396422682),(1144,106114147655825),(1145,8966153550553756868782),(1146,9335174031211019157681),(1148,1121528814004191399),(1149,921139219441970303187357958226),(1150,34156139337734042256015377),(1152,103916332564659),(1153,136905372844263),(1154,106115020095645),(1155,79172421296209),(1156,3039575),(1158,12618090910408166268950),(1159,12618090910408166268998),(1160,1135039063265075407),(1161,15975704559553589149743),(1162,1089998115900416169),(1163,1080961229026295952),(1164,1135044011537268916),(1165,133606636609758),(1166,133606435176655),(1167,1089973376687440038),(1169,999899733328863374),(1171,8781474434036165386382),(1172,114852675792881974466011165),(1173,11806492703664504217625),(1174,1819489987075645487),(1175,137453853434043),(1176,38689205305894383349112858),(1177,9335178535359059763379),(1178,130857790431454),(1179,123707608768654),(1180,9335178522162772713645),(1181,128108541165735),(1182,12953452689),(1185,15973802023),(1186,11142657661718971670542),(1187,13577871061738244931632),(1188,589329278888835222493649625110),(1189,9150670557827942441133),(1190,233653469536354),(1191,15704998057),(1192,71939720379227113057017998),(1193,123159933321309),(1194,137455262449846),(1195,127005875363990),(1196,122060488786013),(1197,2213875028714106175502),(1198,137451437211762),(1199,1878064824006098994),(1200,139103993315535),(1201,1121530463741853864),(1202,139103120875674),(1203,8302016724003420602510),(1204,132504104689837),(1205,11142189231282564939793),(1206,1126032413765877934),(1208,1085473625686311080),(1209,76473782561672416254722225),(1210,137455128527055),(1211,8486511180284925698087),(1212,72846267003352858871840936),(1214,72544146228908145673240720),(1215,1630366294275350631),(1216,14630510679),(1218,1080994768090366118),(1219,111225898279992691517685777),(1220,563001634830377010),(1221,15705022650),(1222,106114684657824),(1223,102816418226344),(1224,2596457950851484377201857268244509),(1225,1126002723126616218),(1226,9335169526511208620205),(1227,10268893238),(1228,1080977169931051089),(1230,123705327009934),(1231,1761430),(1233,5111783787408652625982783657197736),(1234,14899929271),(1235,1761463),(1237,1761334),(1238,1585329197751697487),(1240,11745222672),(1241,14429937754),(1242,14899962043),(1243,14698602683),(1244,38690238350585758518755354),(1245,9298248963432396005392),(1247,12081045672),(1248,14698373274),(1249,106115422920864),(1250,626473226745220408669849903276),(1251,869298644482097320),(1252,869298093920878735),(1253,12550791274),(1254,76473782561672416254722220),(1255,306291019551222706700885046178518775087164),(1256,299615645646399760565159534609),(1257,1121530463741853863),(1258,76171514204273412018700455),(1259,1085473625216540847),(1261,139101174456496),(1262,1121528813870096557),(1267,9335137989766461956275),(1268,137454457438415),(1269,9150422813659485626426),(1270,136349643120727),(1271,103915929870504),(1272,1008923974476701785),(1273,1117015863091470423),(1274,16309248178),(1275,1117015867252736089),(1276,7896134288640320413774),(1277,14429904982),(1278,12953452717),(1279,139101174358189),(1280,139103993315503),(1283,1071984816164249742),(1284,76171514199768713148104873),(1285,106115489980583),(1286,1044958273214808153),(1287,842273747646120104),(1288,1433678),(1290,106115422748829),(1291,12282159190),(1292,106115020071065),(1293,9335174031211019157671),(1294,139104194642107),(1295,16980582643),(1296,16712081639),(1297,436900847076180033),(1298,16108069098),(1299,100949106403997718168330257),(1300,4612208486566060294173),(1301,134702859387048),(1302,13208386729564038815782),(1303,139101174407344),(1304,9298086833846011830353),(1305,7600761199081552486428),(1306,15906717882),(1307,824257699600760999),(1308,38690090848697360352739384),(1310,8486371572000851640494),(1311,103916131229846),(1312,134156727591093),(1313,626472924439933508114540060846),(1314,9187577558970112794791),(1315,1139516821281865896),(1317,1008925625824772247),(1318,128655813984432),(1319,9150666055327893749926),(1320,15503581350),(1321,113256610586695),(1322,9298276032309361516649),(1323,9334921798841735151766),(1324,106115557032093),(1325,1826912),(1326,74961702850856957110386840),(1327,8043428987816261165072),(1329,133606636503259),(1330,16309403867),(1331,999899733328871577),(1332,15101075632),(1333,12953493661),(1334,134156727541941),(1335,136904768463029),(1336,8265069165717538734161),(1337,15503646895),(1338,114852565094406981989916701),(1339,100617260769455),(1340,623984045235574551670631940184),(1341,1499222),(1342,846818694760842776950768074774),(1343,846824135148410040490903928854),(1344,9298249001915302977622),(1345,1630361895557619791),(1346,106115557187752),(1347,76171219038350535688724649),(1348,15704957102),(1349,137455128641771),(1350,137454054768859),(1351,137453853433949),(1352,623996742166805838953096601774),(1353,9298280512273448837289),(1354,74962256325246106606100648),(1355,106115422871725),(1357,869297544567840935),(1358,106115489980585),(1359,137454054662319),(1360,15680308985534809243696),(1361,37783101309053563100954672),(1362,1360130522537648145),(1363,4908939882516937836455668756119721),(1364,76473561182700542774075564),(1365,76473708765686720051503284),(1366,1139548159443697837),(1368,1544798451580682290),(1369,1135041808822624435),(1370,1040434330542112918),(1371,127008559784105),(1372,4612231017210527318076),(1373,619043468453849145890615033916),(1374,9298280542513910939817),(1377,1139513522210095258),(1378,136904701305001),(1379,137454926905518),(1380,806214708352221243),(1381,544988887534731344),(1382,139101174472872),(1383,87971266150423),(1384,139104933011688),(1385,8265123242997524987979),(1386,12953452697),(1387,9335174031209945284760),(1388,8855504605810728960144),(1389,1139533316036722861),(1390,199027510304866),(1391,9298285045013825806508),(1393,136353803935833),(1396,139103120883931),(1397,13651108587333000773682),(1398,995365892903387224),(1400,9335174029561080225960),(1401,130857387303081),(1403,4612194976866689835055),(1405,8929061901823508865193),(1406,9298276025712023183453),(1407,623997044361407791257596911796),(1408,6899906539617705623720),(1409,12618662900546392490071),(1410,1139543212849717435),(1414,16778674290),(1415,73148498426729119549341864),(1417,1121531013698519208),(1419,4722911471757179977815),(1422,1040432131317530791),(1423,1121524415823511724),(1425,7121285486199264608423),(1427,7121285486199465959596),(1428,1080987064529297504),(1429,1121523865598214296),(1430,1121530462667980952),(1431,7084234324780115484736),(1432,8043708210992957235217),(1433,940910601112829854800663224417),(1434,16174817453),(1436,75263897376224426096656536),(1437,76473782525634822068994204),(1438,134702188298408),(1439,15033958529),(1440,15704899753),(1443,38689869460740830558609487),(1446,76473782543654718270832812),(1449,74961665921310322167300244),(1450,12618550290764498919446),(1451,38689869402176441069002778),(1452,14966014030),(1453,1826894),(1455,15503974566),(1456,1826906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951275,get4 s1951275 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951275 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c1048b1d03c5 0x8e41ca89168417 0x64425480ad0416 0x1dc01881b506ae) (w 0x191a068c11f01a2 0x6463d380970096 0x152c3b18b330cf1 0x19aa09bc077026e)) (q (w 0x2b8c09b41b585aa 0x82e10684ca826f 0x47c105892f026d 0x34401882290072) (w 0x1d04104852c826f 0x8fa165c23b047e 0xb2c09b817912fa 0x34403b8031023e))) (q (q (w 0xf3c21d85ac826f 0x19cc33a867b0cee 0x82c49787a70cf2 0x8340c8417986ae) (w 0x5e4241823b03d2 0x2a4c064417986ae 0x8ec11f81918412 0x47c09b84f702f2)) (q (w 0x1dc01882290072 0x2c5c335413781a2 0x5e61ab87a70cf2 0x235411f8a931345) (w 0x120450a892f02f2 0x8a401c811f026e 0x1eec06880770062 0x7ac0de40318062)))) (q (q (q (w 0xc6072803080ef 0x172c33c89d10ce9 0x2aac0b183cd0bd2 0x7bc087817b141e) (w 0x2b40188477041e 0x2aaa068c0a9026a 0x3961078a8905ee 0x21407280fb14ad)) (q (w 0xc44ed811f01a2 0x32407a8b2a81a3 0x1c1c4ed80a90ee2 0x47c4ed80d11092) (w 0x346056803106ae 0x1c441c8829114bd 0x8ea072c83d0dee 0x346018820f01a2))) (q (q (w 0x43e383845312e5 0x184209bc0691261 0x1a8a00ac615002a 0xc6435086a712fe) (w 0x21a42b58015802a 0xd5c59d83cd107a 0xc3c08f810f0b3e 0x2b405182290072)) (q (w 0x8e41ab80a913ee 0x1c1c473410f8062 0x17020bcc135023e 0x1b8c13b812508be) (w 0x16dc04480cb09da 0x6e40db843909be 0x20f418889e70946 0x3241cf84110826))))) (q (q (q (q (w 0x5e435f8163000a 0x8a401c810f0952 0x2a44fb80ad01a2 0xc411c813506ae) (w 0x20f41888214800b 0x1423987eb0e0e 0x2b4018811f0472 0x161ab80a913ee)) (q (w 0x171c0a083a10fd1 0x43e328864d0ca6 0x11d40bcc30d1079 0xf3400a41bd81ca) (w 0x1bdc2b5827b154e 0xd5c4fb883d10d2 0x6f411a89650736 0x2a44fb8005043a))) (q (q (w 0x34405180ad06ae 0x5611480390062 0x3220dec37d0ce1 0x14110821d002a) (w 0x5e407240058062 0x8a401c84730fd6 0x2b405180050062 0x161ab80a913ee)) (q (w 0x5641e8475151d 0xc4114803901ca 0x2a44fb80ad0146 0x2143a340e586ae) (w 0x279a0bcc0d1000a 0x27dc06481b915da 0x1404283570152 0x5e401880e50d7e)))) (q (q (q (w 0x19142928708800b 0x12c03040e5831e 0x18611f82cf13ee 0x5e637b89070ce9) (w 0x13b403288cf0245 0x4d432184df103e 0x1411d823f03e2 0x1606882290072)) (q (w 0xd5c48a82ed1485 0xe3411c418f8152 0x247c06580c90442 0xc40688005031e) (w 0x1c1c11c418f823e 0x2b40c781e9843a 0xc40028849023e 0x8841c7891e800b))) (q (q (w 0x1411d823f043a 0x1d62002c03101a2 0x30c08040d188e2 0x1401880d1023e) (w 0x7c449c8238831f 0x20f418888030192 0x47c410816f021e 0x1406880ad08e2)) (q (w 0xd5c05489f70062 0x27a4314410f831e 0xe40568471021e 0x27dc01880050452) (w 0x171a087c3570152 0x91415640e581ca 0x173c2ea85cd02ca 0x14ec41e86f704b6)))))) (q (q (q (q (q (w 0x10bc20e41658e26 0x7c411a880302de 0x2b74250418f88e2 0xcc0c78685070a) (w 0x111c120839f0a5e 0xa0c146867d0d06 0xc6418f855d02ca 0x14ac29d856b0622)) (q (w 0x9ec12d8a330b32 0x1bb43898869107a 0x11c420f84850dee 0x11c42cf897501ca) (w 0xe406880ad0146 0x27dc01880050452 0x43a019c3570152 0xc408f803303d2))) (q (q (w 0x1f9c3144033815a 0xd5c4fb8033123a 0x8a401c80a9015a 0x2a456b8031000a) (w 0xce018800506ae 0xcc1ab806102f1 0xe608f82290072 0x322030c2830b95)) (q (w 0x16cc01c86d70e56 0x6fa01cc0310066 0xcc2d980390ab2 0xc40028a1f0062) (w 0xf3c3574005934e 0x117c1d384888067 0x72c3718763064a 0x20ec2db88691572)))) (q (q (q (w 0x19ba01cc43b03fe 0x39605880d1800a 0x111422181d307a9 0x117c2328403080e) (w 0x596058866e821f 0x5e62a087c70779 0x276a0c7c4751065 0x83c555811504ae)) (q (w 0x1d543a041bf9512 0x39408f823b047e 0x82e17883768397 0x1c1c10ac0ed123d) (w 0x72c072823f0e82 0x15fc45b41cb823e 0x72c07286308483 0x2674014823e84af))) (q (q (w 0x1862014c04b00fa 0x33430242ad80d2 0x19ec32189ed0072 0x19ac2f486790cea) (w 0x8ec11f81170cee 0x72c014825710c6 0x32066c0e501a2 0x36395807d0052)) (q (w 0x19da014c3110415 0xc4433d86791572 0x3411d81f10416 0x3607280d1019a) (w 0x64203ec0e50475 0x3d448c40cd822e 0x23c411340d1818a 0x64443b87908323))))) (q (q (q (q (w 0x8ec08b80cd0e82 0x47c072823f01a2 0x15a42354191801a 0x2c3a0e5c1990342) (w 0x6440e58919075a 0x8ec11f80cd01a2 0x36072811f001a 0x8ec1078215047d)) (q (w 0x2b34072800d0b66 0x36072800d0476 0x1b9a068c32b0c09 0x2a444794191879e) (w 0x85613d8a5c8417 0x47c006820b0c85 0x1f409a81f11016 0x1ee2006c0e5047e))) (q (q (w 0x221a105c9f10db6 0x200c32142578952 0x5bc10781f10597 0x8ec11f80ed036e) (w 0x1f217bc00d01ca 0x3942d982f7148e 0x1a4350400d801a 0x54430e407d8c1e)) (q (w 0x3543ec891e81cb 0x39411c80c50c3a 0x160437540e5801a 0xb5436142f78dce) (w 0xc36337866b0cf2 0x177419c82910aa1 0x1a6c36a86cd0d8e 0x10ec17b431f8d6a)))) (q (q (q (w 0x1ac435786ad079e 0x4d42ed86b70d66 0xbde0ab89f70146 0x21442a587631665) (w 0x1b3c38a85de864b 0xd841b283910646 0x214411c8157064a 0xc8c148887e864b)) (q (w 0x18242e783cf0742 0x1a7434b86950d26 0x55c19282d51502 0x187433788510472) (w 0x3430e823905ee 0x23f405989f285ef 0x177418f83cf0ef2 0x1a6c36a86cd0d8e))) (q (q (w 0x4d40ab82f70d6a 0xbde006861d0472 0xc7e06d83f7149d 0x3430e80e505ee) (w 0xc5c2eb86a485ef 0x20f41e886f70b32 0x1ab2192c9f70dda 0x1adc35986b10856)) (q (w 0x1832192c9f7064a 0x1acc34f864b1322 0x21442ed86b70d22 0x2cc4f84325864a) (w 0xce64cc863d0dee 0x1ac42e981ab0d01 0x2444376857d0672 0x6ae11c8135064a))))))) (q (q (q (q (q (q (w 0x23344f988510ef1 0x1b342ee82910dee 0x3f40d586b50d36 0x187417b823902ae) (w 0xbdc1f98a95001a 0x6ae072800d0c3a 0x17ca0c8c1910ce1 0x17f217bc69305b2)) (q (w 0xc962f085f914ea 0x1a7430481ff0e71 0xdd4188832505b2 0x15f42d4840704f6) (w 0xc9616783a10dda 0x192a0d5c0b10355 0x1ac42f8860d0072 0x2a142ed86b70d66))) (q (q (w 0x1f3c35a433993ee 0x2a405689f70672 0x1e440f143398146 0x36c1fb84af03c7) (w 0x394006861d0672 0x29cc30e40e58356 0x39605880e48357 0x34072877d0c39)) (q (w 0xfa441c861c8673 0x8340f8830c870b 0x29e4337420d8672 0x2b4006861d1046) (w 0x36c0f1430d93ee 0x28c18641e38b3e 0x46c49a87b4861b 0xc3405987e50f42)))) (q (q (q (w 0x83430e83ed03c6 0x3940068339046a 0x54427540e58162 0x39430e81e3847e) (w 0x54418f420d801a 0x19c416a8700861b 0x19d433786790f9a 0x187411f830d0cd6)) (q (w 0xf5a19cc0e5001a 0x92210ac3a1042a 0xddc36586cf0622 0x852192c2cf064a) (w 0xa412442158dda 0x16a410a86cb0d9e 0x39411d81f10dda 0xe432640298672))) (q (q (w 0x1af435d85f30c1e 0x187418680290d82 0x1ce2014c20d001a 0xddc188832513d6) (w 0xa417b85ab059e 0x8ec0f881350672 0x34106861d061a 0x8ec52c867901ca)) (q (w 0x394006861d02a2 0x9ec13883aa8053 0x15f42cc83d7130e 0xe8438086ed1376) (w 0x18c16786710cea 0x4d4113819f0f26 0x8ec0a5815702a2 0x1f344e786768073))))) (q (q (q (q (w 0x86c33a876d0ce2 0x187418683390072 0x8ec0f8800d041a 0x8fc33c80e50052) (w 0x56411f402981ca 0x2632031c61d0073 0x18c014419f82be 0x2322014c00d01ca)) (q (w 0x11f430e84311536 0xa9c33740e58302 0x83630e81570eda 0x15f42cc86db021d) (w 0x1adc35885d30be2 0x298c3d3883d0dda 0x8340be81b7025e 0xa44fb861d02ae))) (q (q (w 0x8360518135001a 0x1ad436685b50bb9 0x18740ab89f7041a 0xc7c05480b1001a) (w 0x836006861d02a2 0x183a10ac3f3095d 0x1bdc43586fd016a 0xe841058a550437)) (q (w 0x1772105c9f70f72 0x20f438a8779016a 0x9261f9891a816b 0x29b2106c20d0471) (w 0x1f1435b42a78342 0x96c147851e85ef 0x204c45681450182 0x17c4357810f03a6)))) (q (q (q (w 0x15f405683d30ba6 0x28c37685990b52 0x1c040ca82f70886 0x27dc0f883a10416) (w 0x21ac05186128183 0x1ab2087c6cf0d62 0x1ad20a2c6c10436 0x43c0a280c1016a)) (q (w 0x1bb42a4841f13ee 0x3430e82490162 0x1a7205ac20d0052 0x2d2060c6b705aa) (w 0x3430e8a730152 0x204c4528400816b 0x8f43b1858303e2 0x119409a859b0b42))) (q (q (w 0x43e1d083cf0e0a 0x8fc09a81910ce5 0x64610f875a828b 0x656186898b0479) (w 0x5120e9c2a70475 0x19d433c80190b06 0x65411f81d30eda 0x39430e8249016a)) (q (w 0x16f205ac029001a 0x215c0c0847d07da 0x41408a894a81cb 0x22e400680e50c3a) (w 0x341c28029016a 0x2c02014c9a5016a 0x6da05aca9702a2 0x8e410481df146e)))))) (q (q (q (q (q (w 0x239205aca97016a 0xdf44a640e587e6 0x6561c384ee828b 0x28d20e9c0c515f5) (w 0xf1c555420b8792 0x6fc107888903d2 0xa44ed8029143a 0xf9c58241bf8f76)) (q (w 0x11dc3f180c91512 0x6fc3ac820f034a 0x8e20d2c02908ee 0x6941078a1d025a) (w 0x1440dd412d8052 0x20820d2c4ef0196 0x4d40d241bf90da 0x69630e800d0472))) (q (q (w 0x2c40dc8ac90c95 0x1874006800500a2 0x364d2800c83d3 0x4b40d281f103d1) (w 0x6fc0b782ca834b 0x4b411d823f03e2 0x1da411f41a5834a 0xa44ff810483d3)) (q (w 0x694500812d034a 0x27fc064412d8052 0x8364128668834b 0xc7a006c00d0c39) (w 0xfdc3de8a1d03a6 0xa6014812d001a 0xa41f488390019 0x744372400d825a)))) (q (q (q (w 0x19c432b86750bd2 0x4b63df865a8053 0xc84102892d0dbd 0x4b2102c83d0dba) (w 0xd02096c2d5059e 0xcda10dc3170ace 0x13c335421f8632 0x8f60378604809f)) (q (w 0xb54147c8850cd5 0xb54163866a854f 0x13c2f442c7859e 0x13e16a82e3058e) (w 0x133436f810d0dcd 0x72415785210286 0x15f451c8701039e 0x20f4143828b0dda))) (q (q (w 0x3432b82a71596 0x1972086c67106ae 0x43433a41438352 0x1ee40fa83a2821b) (w 0x14240e886611256 0x43433c41a98dda 0x72604f8a66821b 0x180a0e7c2450d11)) (q (w 0x5da0fac65b0dd2 0x16b421282a904ba 0x304540820102f2 0x16dc3d688690e72) (w 0x5de34c86ed0b52 0x4b6171812d0bcd 0x1aac30587a70fdd 0x199c096850682f3))))) (q (q (q (q (w 0x806283867a825b 0xc5c1be81771199 0x5de34986990d2a 0xb5416d82df0182) (w 0x340d3812d0402 0xa94575412d86ae 0x19cc33b816f0ce2 0x75409687e10cd6)) (q (w 0x16dc3d68357110a 0xc5c1ec88cc825b 0xb6c16f80c11502 0x16a41ab820105aa) (w 0xeec1f38b050dda 0x221408683fb025a 0x5dc32d412d86ae 0xb5416d82df0182))) (q (q (w 0x2874060c3570402 0x69c00681d501fa 0x2214086812d07da 0xfb442b412d86ae) (w 0x40c3f3884682ef 0x6040f7811102ee 0x19b4086812d08fa 0xaf40e786bc825b)) (q (w 0x7242fe4177921a 0x199c32a87a70352 0xc5418982d506ae 0x9760d485e0839f) (w 0x1c4c29d8b030eed 0x9c433442878cd6 0x221409682868517 0xa1e1ab82a706ae)))) (q (q (q (w 0x195a0e7c1cf0d81 0x7d20d4c6f50352 0x9405080a704ba 0xc4c0d48097013a) (w 0x15241b083150632 0x1ef41f586710dda 0x15241b08643039e 0x43433586ed0a0e)) (q (w 0x2214006812d050e 0x6a61ab82a706ae 0x73e21d81f90435 0x19ac0fac2d50401) (w 0x86c4ca81048437 0x86e09681a9021a 0x190c33b81cf0cf5 0x19ac16a81cf8cae))) (q (q (w 0x1c82096c00d025a 0x86c096825d88e6 0x221408681a907da 0x74426c412d86ae) (w 0xfb43de82008437 0x6a4096810d050f 0xd5c442866b05aa 0x122408583a2825b)) (q (w 0x7e446084e308be 0x1664284831d0876 0x20f412d86ed0b52 0x4b433641a98dee) (w 0x81428e824a825b 0xc742718139125a 0xb5437b883d1182 0x1c4c29d86ed0a12)))))))) (q (q (q (q (q (q (q (w 0xf041158194840b 0x10e41e6851108be 0xb540f8849f0942 0x21a42b586ed0b32) (w 0x1bb428487f2832b 0x92e21d87228457 0xa9c09689591079 0x674499412d86ae)) (q (w 0xaa61f6878084b7 0x1974353873302f1 0x22140ea83570182 0x4b41ab800d034e) (w 0x340e7866c8183 0x1452027c04f0182 0x19dc33d8657040e 0x19c2060c0730c0a))) (q (q (w 0x19dc33d86570352 0x13c15380c10c86 0x13e0968357001a 0x19ec33582a51371) (w 0x6d4032866d0cee 0x3060968357110a 0x81c19182d50495 0x19dc33d86570cd6)) (q (w 0x3040398605110a 0x1ce0968357001a 0x7e421d8a8f0e45 0x190c33b867b0cae) (w 0x1cc06082a708fe 0x13e1ab800d009e 0x1ce16a8357051d 0x16ec37b87670cd1)))) (q (q (q (w 0x19b433b8671051e 0x1ce039810d06ae 0x207a060cb310ba1 0x190c32b8671032a) (w 0x5403941798ce6 0x561ab82a7009e 0x11c40bc404f8f76 0xc4403285070cf6)) (q (w 0xb5430e866d107a 0x19ac16a82870cd6 0x4b4086800d0cda 0xd5c442804f002a) (w 0x190c102865680e7 0x5e20cac2f50cf6 0x11ec032883d0622 0x1874335819505aa))) (q (q (w 0x5420f8073009e 0xd5c442800d025a 0x13c154888a809f 0x13e0868073002a) (w 0x11e408687e7110d 0x26a00ac015009e 0x129438c40218042 0xacc15b8422809f)) (q (w 0x4b619a878080e7 0x1c41938797009d 0x4fc187830700ca 0xcd430e86430cea) (w 0x1e340dc816f0b46 0x208c23d84c90cae 0x2692027c74909a6 0x13f2027c04f066a))))) (q (q (q (q (w 0xcd4166804f00a2 0x9c2027c04f09fa 0x11d441a4179866a 0x155a0d4c5a3032b) (w 0x121c1d0837d00e6 0x19c433b843b079e 0x19d433586790ce6 0x1dda039c4a50cf6)) (q (w 0x20dc24184d31422 0x16a20dac25f009e 0x81c40981cf88b6 0xd3433984c90cae) (w 0x190c0e78928840b 0xf3c1be82050906 0x19cc33886770c0a 0xd34252867b0cea))) (q (q (w 0x73e2d183290622 0x1d240d4804f036a 0x13f4027c335134a 0x13e027898113f6) (w 0x1d2402788250b45 0xfd40bc404f934e 0x6a64d38749009e 0x1d220dac70f1029)) (q (w 0x5040da4205934e 0x187433985cb0196 0xe74411867b0cea 0x168c14a829304f6) (w 0x8141fa812d0352 0x168c3c1847f009e 0x25a027c04f040a 0x13f2096c30509a6)))) (q (q (q (w 0x9c2027c9a7009e 0xb9433c41a98952 0x81619a82c2836b 0xcd416680850611) (w 0x20b42d1833506f2 0xa1e027862c8497 0x19cc33d810f0ce1 0x10c4a483b70cea)) (q (w 0x133c2648305012e 0xdbc16784a5066a 0xb9c2f481c5064e 0x1d2a087c5a3036a) (w 0x19ec302843b040e 0xca419382cf0cee 0xc9c445428f8b46 0x132423f810e854f))) (q (q (w 0x714153828f0cae 0x168c0da82e70bd2 0x43e1258287105a 0x92e2d183350f11) (w 0x43e3a4810f0409 0xa1e19a84d30599 0x43a147ca9f0b45 0xaa627e82a7850e)) (q (w 0x20944f683f50051 0x208c33c82710c3a 0x43c2d183350cd6 0x92c1bd80ab054e) (w 0x43a014c5a3066a 0x95e12b824b82f2 0xace2d180ab05e1 0xacc1bc831100e5)))))) (q (q (q (q (q (w 0xfac1fa83f104ae 0x43c2d183350496 0xcd40c78029054e 0x2552014c2a90b46) (w 0x524551407380ea 0x92e1038812821f 0x1d242d1836f0409 0x20b423d8307040b)) (q (w 0xa9e1438257866a 0x15ec3b188b30c21 0x8cc397850b040e 0x2c432b80a5094a) (w 0xa9c33542338b46 0x5e412b42a79302 0x81c1e785b882f3 0x70431c85ff0c76))) (q (q (w 0x195c052804f0466 0x1d32119c5a30162 0x1a743608627019e 0x11b421c82330c82) (w 0x5e41f583f50c3e 0xc441b785e9050e 0x195c05780ab009e 0xa3c1a6825f0162)) (q (w 0xa42d182a708f6 0xa9c23d830704ae 0x21e43a44179866a 0xa450f81788467) (w 0xa4102823282f3 0x19ac14382058b46 0x9c410242339302 0xfd44714257866a)))) (q (q (q (w 0xcd4119832709c2 0x95c0bc802906de 0xc1a0bcc5a3040a 0xcd40bc82050352) (w 0xb9427e41798466 0x168c19a817906f6 0xb943a441a98052 0xa419a817906f6)) (q (w 0x1cc0e740298b46 0x209425483f5061e 0xde4193804f04e2 0xa42d1833502f2) (w 0x143c2ce40298352 0x1ce014827b0292 0x260433582871059 0x6a6149867482f3))) (q (q (w 0x156a0e7c5a30052 0x172c1be802904f6 0x19cc33b86710c5a 0x13c41186790c3a) (w 0x81601485a3052a 0x1f22119c88b02f1 0xf9421d8173038a 0x190c31682cf0086)) (q (w 0xb0c33c82cd0cee 0x120c02784a5066a 0xdb4183425782f2 0x168c19a82570586) (w 0x19ec11981790052 0x5e42d18335031e 0xcd441885a28467 0xcd4418823284af))))) (q (q (q (q (w 0x81c08742338b46 0x8ce1198748821f 0x9042678a650ced 0x187408781410cae) (w 0x19ec33985cb0c0a 0xc4413d88230cf2 0x19d414a8329064e 0x168c0bc82330526)) (q (w 0x6a4119410f8052 0x8120d4c0290b46 0x8cc02788230fe2 0x5e423d84a90352) (w 0x43c0bc8335060e 0xcd41b8812c821f 0x1ca096c0290b46 0x17a42e5862d0382))) (q (q (w 0xa5433d86730cea 0xa402782330526 0x4b40bc40738b46 0x50400b870c825b) (w 0x19cc30e82790b96 0x9ec19a88230cf6 0x73c2d18029052a 0x1cc32b84cf0466)) (q (w 0xcd44da817880e7 0x168c0ca80728283 0x19437c407382f2 0x19cc18786430c0a) (w 0xca419383110cf6 0x4b40e7814102f2 0x43c17483770466 0x168c03980ab066a)))) (q (q (q (w 0x43e02786fa80e7 0x19dc302843b1451 0x178c08786790cf6 0x20b41948311009e) (w 0x56440c404f8b46 0x195c267823f0a0a 0x1cc416847f009e 0x13e2d1802906e2)) (q (w 0x13e02782570e91 0x20b4039847f060d 0x20b2027c04f066a 0x13c2408335125e) (w 0x24444c0404f80e6 0x19ac143804e821f 0xa4c03989111302 0x13e01485a3009e))) (q (q (w 0xcd4173804d0589 0x1d24027c04f0b46 0x43c027866a825b 0xa42d1812d0526) (w 0x22bc039402980e6 0xa62d180290466 0x1aaa027c6650c55 0x15bc00c4073855a)) (q (w 0x252200cc029079e 0xedc02e410f838a 0x14431681c5021e 0xb9417384b10bd2) (w 0x6d4167804306da 0x19ec16182cd065a 0x12ac254847108f2 0x23b455d405d8052))))))) (q (q (q (q (q (q (w 0xfb4257410f8052 0xa406784e8825b 0x6612980188283 0x43e0ff8069021d) (w 0x1ac20bcc4ff047d 0x6c2e540338066 0x19fc14086a4832b 0x6d60ad81328353)) (q (w 0x73e34084bb0d15 0x20c2102c5190cdd 0x221c1968233868a 0x75453d89548483) (w 0x17120eac05d0562 0x1eda12bc5d5019e 0x12d4346428786a6 0xcc35b428f8d02))) (q (q (w 0x131c59486b68067 0x136026885e854f 0x124a154c029107d 0x58400e42ad82c6) (w 0x6b416486f2803b 0x195c3fb84bd0052 0x10dc0b787bb0c5a 0xace33c842d0872)) (q (w 0xbca15bc36f0475 0xb0c15b832f10de 0x126422582b306a6 0x7543218241085a) (w 0xa415c405d80ba 0x906014836483ab 0xc02159c02906c1 0xa417f42b78052)))) (q (q (q (w 0xb1601482fc8573 0xd72163c02906c5 0xa415e42c98052 0xafe01482be857b) (w 0xc0a15dc0290575 0xa413442cb8052 0x99e014826684d3 0x1e62136c02904d9)) (q (w 0xa441e42db8052 0x6b601481ac85bf 0x1cea173c0290dd9 0xa426f42f18052) (w 0xbde01485b685e7 0x1c4a17ec02910d1 0xa425342ff8052 0xc0e014885c8603))) (q (q (w 0x21c2182c0290b2d 0xa42a3430d8052 0xc7e01488fc863b 0x2302004c0290011) (w 0xa437b43218052 0xcb60148988864b 0x1bfa079c02901e5 0xa451143358052)) (q (w 0xd0601487428673 0x16b21a6c0291199 0xa455c435d8052 0xd8e014855286c3) (w 0x2bda1b2c0291005 0xa436f43718052 0xe1e01484ee870b 0x1b4a1c6c029103d))))) (q (q (q (q (w 0xa45ab438f8052 0x1601480048723 0x20ba018c0290061 0xa43d743958052) (w 0xe8e014886a8737 0x52006c0290019 0xa41d240158052 0x5de0148176874b)) (q (w 0x2232086c0290219 0xa411543a78052 0x8ae46f846a8053 0x10621d4c53b0579) (w 0x8fc11c83730236 0x10ca1d5c4a902be 0x11ac1d983ab1052 0x12ac45583788757))) (q (q (w 0xece216846b0162 0xede33d84b70cad 0xeda1d9ca1f0766 0xeda127c7b1049e) (w 0x12a423c824f03e6 0xecc233844d143e 0x21541b484ae849f 0x103c1b9823e877b)) (q (w 0xf0405883788783 0x287c1de84ad076e 0xef612783b308ce 0xda411b812d111d) (w 0x10dc156841b06e6 0x93c1de83e7076e 0x287c1d9844d08ce 0x93e589842c846f)))) (q (q (q (w 0x57c20c811b0471 0x57c1b5823e8237 0x1134064811b095e 0xdda08dc8e1085a) (w 0x46c25582ad8162 0x12b4156411b846e 0xeda08dc2370236 0x46e33b811b143e)) (q (w 0x2384064815f14d1 0x19dc50f83b711d6 0x10b422685b0846f 0x19dc50f83b70e56) (w 0xab608d823706de 0x22f411d8a410e7d 0x119c11f823b02be 0x11e423e872b10aa))) (q (q (w 0x287c1db82ad0952 0x8dc1b6836f0cee 0x1034115411b8236 0x107c1b7823f0476) (w 0x102c3c4422b8236 0x2a341a1822b08de 0x1482115c343095e 0x90211bc2dd05c2)) (q (w 0xc5416342ad8e52 0xfa442642dd84fa 0xda624184ae85c3 0x466448811905c1) (w 0x2512156c2ad0f55 0x1d8c17e436b89da 0xdce597865e86db 0x13621d9c283058d)))))) (q (q (q (q (q (w 0xa9415443bd8876 0x13444a181b08553 0xa9416543c1895a 0x195c260867487a3) (w 0xf5648482be87a7 0x22721ebc349167d 0x17a1ecc67306fa 0xa4c59f44018f3a)) (q (w 0x13841e9440387a6 0x198a201c3d70806 0x195a205c6b30986 0xcfa206c679097a) (w 0xabc2c7433f8a86 0x15b43d682f911f6 0x5cc2c642af877e 0x100c33442f9819e))) (q (q (w 0x107c08d840c881f 0x179c024862a8823 0x13e2f1804e8857 0xdf429c85851505) (w 0x288433686711186 0xb3c20786730cd6 0x2cfc20682e50cee 0xedc1eb8833081f)) (q (w 0x10be1db87db167e 0x10bc2398475081d 0xf4c59f8411076e 0x14c41be8526881f) (w 0xdf41814411854a 0x2941bb430384a6 0xb0c33543778656 0xa9420783d7085f)))) (q (q (q (w 0x46c50f840a8863 0xf4c218840d076e 0x10c61938a8c8817 0x63c336444388ea) (w 0x2cfc20583b707ae 0x91c00784c48817 0xdd413d872d04d2 0xd415783110b26)) (q (w 0x150c21482cb058a 0x15b42b887ad0a56 0x94c22c837d077e 0x11dc20484ae806b) (w 0x1f4188864d06ea 0x94c2a182cb058a 0x15c41e1407d86ee 0x1214129803500fa))) (q (q (w 0x2cfc08d8a21079a 0xedc20783d30816 0xf74339866d07ae 0xedc0c783b707a6) (w 0x2a2a01acb3f07ae 0x104403ec67308e6 0x19c421784430cda 0xdd413d84690872)) (q (w 0x1044217418f8236 0x9ec33986710cda 0x19ca123c4150e42 0xf9c338866d0606) (w 0xc4408d840b048e 0x63c2478439064e 0x103c1e98b3f006a 0x103c23483b707ae))))) (q (q (q (q (w 0x1f20c7c3d309ea 0x10bc122842306fa 0xeb41cf84390ce2 0xe2444d82ca848f) (w 0x19b4034837d04a6 0x11cc23a86430ce6 0x181412284af08ee 0xe7c1bb8671085e)) (q (w 0x2cfc08d818f075a 0xedc20783d30816 0xf6421742af87ae 0xc44193866d0ce2) (w 0xabc25483e70936 0x63c1cf83ad048e 0xedc1eb811b006a 0x2cfc20583d3081e))) (q (q (w 0xf7c1124035881a 0x100c01a8668831f 0x89617388be806b 0xafa123c2a50571) (w 0xd5425742af854a 0xb5c19242b987d6 0xc0e3d682f68597 0x160c1804375884a)) (q (w 0xefe0a48404876f 0x2d7a087c31b021d 0x6744b143c381b6 0xf5e29d82be87a7) (w 0x2b6a1ecc4ab1325 0x257c17e43df842e 0x2a7458082388807 0x2dc4824409952e)))) (q (q (q (w 0xa5c1f584188817 0x7960f28098881b 0x1282207c56f0601 0xfa420d441188ee) (w 0x2c1764415875e 0x108e2c283008837 0x1042212c3490015 0xde61bc827b128e)) (q (w 0x902148c291058d 0x2a7406444458502 0x3dc4e6819d088f 0x31c22889cc88a7) (w 0xebc06b839688b7 0x14ac17f43af87da 0x103e129840e88bf 0x123203ec3dd00f9))) (q (q (w 0xd143de436d86da 0xf7622f8530868b 0x117e284859910a5 0xb5c12087611219) (w 0x12d4191834c88cf 0x7dc01a83848647 0x10ec17844698452 0xea61d482fe85e3)) (q (w 0x7e41b64487848a 0x75628b81d486db 0x432244c82b0069 0xe22245c4ad07ee) (w 0x121c2af82cf02da 0xe26122837d05ee 0xbca211c4230789 0x32c247c12509da))))))))) (q (q (q (q (q (q (q (q (w 0x128e0b9830c8937 0x1772252c13f0241 0x8fa253c5bf038a 0x11aa066c23b019a) (w 0x169a21fcaff087e 0xd1c00542198432 0xa94128890c8983 0x946254830f0cda)) (q (w 0x11b2261c2d70cdd 0x120c559866d16aa 0x1d4412884af08ee 0x5bc17e82f70f8e) (w 0x9460c086770086 0xcf2263c035142e 0x11dc3368ab311a2 0x10c0b784af06d2))) (q (q (w 0x19c41be81810cee 0x60433b81b3073a 0xafc1378a5286d3 0x1644337853b06f6) (w 0xcf421482cf05ae 0x942137c2a506fa 0xe641d880c90912 0xc3c336826f0ce2)) (q (w 0x5ec0b783690952 0x60433b81b30086 0x1bd404780930112 0xd4128426f942e) (w 0x10e423583b510c6 0xafc29a87c7084e 0x19c43348025048a 0x10c0b783ef07e2)))) (q (q (q (w 0xc3c33682a50112 0x285c0c08677011e 0x120407e809311ae 0x19cc472826f0ce6) (w 0x19ca047c09304de 0x6f607283f7037a 0xb2a0f6c1ed095d 0x78411d42518502)) (q (w 0xde2137c5a50162 0x15f4154867b0622 0x1dec0f0808505b6 0x131c09f82e700ca) (w 0x24dc302826f0cae 0x1bd404782510cde 0x18740c08677142e 0x12fc137866e83c3))) (q (q (w 0x23c0f08251806a 0x9be3c3897883c3 0x19cc13780350711 0x19d451086c90ce2) (w 0x19dc50b804303c2 0x2ac415d41e18302 0x11b415282d70872 0xd2420d866d0cde)) (q (w 0x10a2137c677069e 0xb6e0b782a50606 0xb6c336877b061d 0x19cc33a837d04a2) (w 0xfd41f883eb0ce2 0x78433482790952 0x19dc021816f04de 0x1bd404789a70302))))) (q (q (q (q (w 0xf5421441e1942e 0x914497866d054a 0x12a41fb81bd0ce2 0x285c021816f03da) (w 0x60433b88230cd2 0x13fc4df41bd83c2 0x12b41a4813305da 0x269c02581e1037a)) (q (w 0x23e0d9817b011e 0x6f625684ab15bd 0x16fa0f0c79b0d59 0x91415741ed85ae) (w 0x9be01a82fe84a3 0xd32157c13b0d61 0x12fc00242db8632 0x266453886b085db))) (q (q (w 0x6ec55a88d28607 0x5ec0c080c9157a 0xc43374181811e 0xcf630e82a70063) (w 0x322018c2750061 0x1dc40bd820f0e2e 0x1872018c03106d3 0x1872018c0310812)) (q (w 0xc21bcc66f000a 0x1dc41b4818103be 0x2a2451088c68063 0x2c8c25680c901be) (w 0x3c4160846e86d3 0x2c8c00581b906d2 0xb0601881b70ee2 0x19d433782ed0c39)))) (q (q (q (w 0x2c8c160884906f7 0xb0601881b70ee2 0x187433c84bb0009 0x1dc459182c10cde) (w 0x29da018c031036e 0x12ac24e8a2f033a 0x4120d2ca9d034a 0x12b425582c18796)) (q (w 0x69601881a50442 0x874064842d03a5 0xe262558221092e 0x19c433a83b70dcd) (w 0xf3425d84ad073a 0xc40d283890efa 0x28bc0948a2f026a 0x6941c48a9d0192))) (q (q (w 0x19e40d281150062 0x12ac44381d2834b 0x28fc11d43898192 0xbfa1dac0a90096) (w 0x1d5c16f43d58e4e 0xed40d2867904ea 0xc430e81a50712 0x102453587a68813)) (q (w 0x18740d2838905ea 0x52c4fe41a58062 0xe26443867685eb 0x69630e82f50349) (w 0x1026157828113f1 0x6ec0dc81991415 0xe8c355441b8116 0xd3c1da887b13ee)))))) (q (q (q (q (q (w 0x1e544e981a506a6 0x8ec15387910342 0x16cc4828063047e 0x696337811f0836) (w 0x69417ac2f50191 0x1e9404981ba834b 0x24e25681a501aa 0x696049803101fd)) (q (w 0xe8e07688f5123d 0x7621dac15d1279 0x18340dd80690196 0x188c051808b0036) (w 0x1a041da87410ba6 0x30c1a7869f06aa 0x24c30e86b10c96 0x7c43b741d98062))) (q (q (w 0x22c3a0441b834a 0x7640b781b9076a 0x69406180930836 0x19ea0ecc1a5166a) (w 0x76400284b50d7e 0xed60d280930c3a 0x6c065826b0249 0x1fc34381bb026a)) (q (w 0x176430986970d4a 0xd3c1aa808b0472 0x8842ac886706a6 0x122417682a70ca2) (w 0xc4049861d000a 0x1fe0d281d9076a 0x22e00283650c95 0xa3a092c1670471)))) (q (q (q (w 0x8fa0d2c1cf1092 0x9ae05e81d982ae 0xaf2176ca210ce9 0x3321b2c2d70092) (w 0x12ba066c23b041e 0x24a20dca9f0126 0xfe423b8a1d153e 0x106e1fc841a893b)) (q (w 0x131e11c82491315 0x291424881a115fd 0x29cc11c84c70696 0x10fa20dc41b001a) (w 0x6dc48f819d073a 0x10fe1fc800d0252 0x3448f898511b5 0x11443b544c787f2))) (q (q (w 0x3421f84c7148a 0x11343b5443f82a2 0x10fc41481b7148a 0x19a420d81510296) (w 0x11e4357441b801a 0x1ac43118386887f 0x24f405884c78c3a 0x141fa8865047e)) (q (w 0x131a264c0cb0c3a 0x8fc0618227016e 0x219441089d30922 0x32c30e8005147a) (w 0x2243a044c78366 0x68426344cb81b2 0x6cc2658a3d13a6 0x1405e866e898f))))) (q (q (q (q (w 0x8fc01582708997 0x12bc263861d0996 0xae00684c904f2 0x57411d88290695) (w 0x6dc49e80ad02c2 0x11c4225897282bb 0x16bc3ea818c84e3 0xcc0ff89130b12)) (q (w 0x1ac4051860d0d6e 0x8e409a80050c96 0x247c48e82710162 0x57400682390e0e) (w 0x22a0aec61d0056 0x5bc0ae81f10162 0x57630e802b036e 0x190a0c6c73705f9))) (q (q (w 0x8ec0f8818d03ae 0xac0db816f02ba 0x8fc07689ee8057 0x6ec22e81990162) (w 0x158a0aec02b0372 0x3b43a0418d817a 0xa5444c434b847e 0x188c0658386852b)) (q (w 0x574358802b0376 0x820aec61d000a 0x86015815d015a 0x8ec11f88630541) (w 0x22e0f8808a8057 0x8620d80210cd1 0x12cc340818d0d19 0xa520aec687097e)))) (q (q (q (w 0x2f411f81bf07ea 0x87401e40bd84d6 0x354080403d88a2 0x7411c82210192) (w 0x148c2b180b9007a 0x57405e82a712c2 0x19e200ec021036e 0xaa01ec6750972)) (q (w 0x8401e801d015a 0x36450d8186803b 0xae06281bb0372 0xc2c489853d14fd) (w 0x188c3258051010a 0x124424c82cf0162 0x274c50d846f03e2 0x3c430e834b0472))) (q (q (w 0x7406a80ed01b2 0xac0218021097e 0x14650f891e8057 0xae33a80c50056) (w 0x19d405cc4b30cf5 0xf4010802b017b 0xf4010402b8042 0x740b2874081b3)) (q (w 0x8433a84bf0056 0x3c61fc8838803b 0x19a40788af10191 0x364015801d13fe) (w 0xdc44081b6803b 0x7433d402b82fa 0x7601086750966 0xa2a010c08904ed))))))) (q (q (q (q (q (q (w 0xfac3c882390826 0x6dc4ba87a308d6 0x22413c4037803a 0x6ec01b80c90912) (w 0x8ea01bc01d07d6 0xa4c14540898f22 0xdc078c27501b3 0x8fa01bc01d07d6)) (q (w 0x22a080c0890926 0x61c0af82390756 0x1e8c236816f0192 0x82045c00d12ea) (w 0x22c3c882390826 0x6ec3d1846b0202 0xfac01b800d036e 0x1dda010c01d12ea))) (q (q (w 0x6cc0be819d100a 0xdc17681be806f 0x2014410403787f6 0xdc11c81990342) (w 0x22e4ee80c8806f 0x25d406488f903e5 0x3c40064037806e 0xfac30e8021006e)) (q (w 0x9d40064021803a 0x1e1c48e8a08806f 0x58c39580b7006e 0x741f580210fca) (w 0x2de42482048043 0x8442480f1801a 0x741f580d9003a 0x1fa00eca110cd2)))) (q (q (q (w 0x6fa00ec01d0dc2 0x5ec0188a891106 0x12743344021945e 0x7841ba407f803a) (w 0x25cc359816f0872 0x27a41f888f3037e 0x83c00282390d02 0x7423b8031095e)) (q (w 0x19d203fc07f0c3a 0x1fc06cc66f097e 0x2c9a080c33d00ff 0xdc0808a970302) (w 0x1fe00e803100fe 0x1b84080c03d0019 0x2c4066415d80fe 0x1fe00e807f02ba))) (q (q (w 0x23e0db808f0375 0x2a220aec7bb0039 0xda410486c90efa 0x25a40ae87870192) (w 0x1fc00e8849011e 0x1df458287d082bb 0xdc0bdc3eb041e 0x3403f801d034a)) (q (w 0x740cd80b102ba 0x1b84018407f80fe 0x19a200ec01d00fe 0x4fc112407f87d6) (w 0x5f623b880c82bb 0x1c920c0c0b10069 0x11dc10c418786aa 0x6962418844831b))))) (q (q (q (q (w 0x1320dfc3e9150d 0x12dc46c404d86a6 0x866195881683e7 0xa42115c22b0069) (w 0xd3c497426b897e 0xa4625f844484ef 0xef200ac4bb0029 0x13433542938962)) (q (w 0xa5625882f0809b 0xd2150c3ed0915 0x3f422940e381c6 0xa625e802885e3) (w 0x8a611480350461 0x862118c34906ed 0x120c13b42198692 0x5622c801484ef))) (q (q (w 0xe9a185c4b706d9 0x11dc178432b897e 0xaee29982ba85e3 0x183219ec43902f9) (w 0x3c401b434b80d2 0x24c1bc4037876a 0xdc3c540f1801a 0x12c433d403781e2)) (q (w 0xd0c006832701e3 0x19e21b4c679006e 0xd0c00680f181e2 0xd0c1b48ae9006e) (w 0x2c401b4343806e 0x1aa425886aa86d3 0xd161a2867686db 0xf21bac20f129d)))) (q (q (q (w 0x18a1bbc3691196 0xda41bb801d032a 0xd240064377807a 0x1952006c03706ee) (w 0x67a1bbc6530962 0x12c430b419f86d2 0xdb61b6806900e6 0x8fc04481350935)) (q (w 0x67c031800d044e 0x89e1b4823b06d2 0x89c4e383690475 0x89e0cf83690e56) (w 0x4d41bb836d0e39 0x8ec0f8800d047e 0x89c1a1872b01c6 0x18fc1b4819f00c6))) (q (q (w 0x361b4819f0e56 0xdc006840b0191 0x360cf83690e56 0x340808349006d) (w 0xde06283a3001b 0x2452031c4bf02c9 0xdc00683b115a2 0x8fc2d980c9006f)) (q (w 0x3405c8063019a 0x18c110876e80c7 0x18e33a84b30cf6 0x146006808f00a1) (w 0x2e6306832b0c25 0x340628a5115e1 0xc041318aa0819b 0x4d4031866b0752)))))) (q (q (q (q (q (w 0x6e4021801d073e 0x29bc17282cf0332 0x45c06481a108da 0x123c006823b047e) (w 0x32c0d08a450c3a 0x8ec08b80c90112 0x18c006823f026a 0x121c33840898cea)) (q (w 0x2b14335801d059e 0x8fc07681bb0086 0x34044817905ca 0x32c1cc408980c6) (w 0x226058808881c7 0x2bc406489ff161d 0x40600688f5006e 0x27fc06d80cd0191))) (q (q (w 0x174c311896a819b 0x1ac41808745015a 0x187402880050196 0x28bc044823f00c6) (w 0x287c0e94051803a 0x276c11080c900a2 0x1460068239145e 0x14408080370199)) (q (w 0xde044806306f2 0x12bc0978021137d 0x23c23b803101da 0x2240068051006e) (w 0xc6044837a8043 0x8457f81d307a5 0x23c0db803114e6 0x23c5264037801a)))) (q (q (q (w 0xac124876b001a 0x24c539800d006e 0xbd201bc0310112 0xdc06a800d0056) (w 0x238a015c03114e6 0x172c1e7831f059e 0x19bc33d86750ce6 0x68411c813502ae)) (q (w 0x274c010802b13aa 0xdc006808914e6 0xb2c37a402b8062 0x55c3378999142e) (w 0x234c0d081b90472 0x3941f9891b15fe 0x29cc01b89d30056 0x7412f80310126))) (q (q (w 0x840448063001a 0x43c00c843e803b 0x1adc325869f0c1a 0xe2c00240218d62) (w 0x212405a861d0cde 0x19ea015c01d001a 0xc6006801d1092 0xc433784b50009)) (q (w 0x6e4525846c800b 0x44406489d70342 0x28c3f280a90efa 0x1430e8159047e) (w 0x7400688490056 0x45c0e580c8800b 0x3411d872b047e 0x1600280b1003a))))) (q (q (q (q (w 0x322006c0df011d 0x2cc0c8401d84b6 0x1abc019840e8057 0xc6153869f0d02) (w 0xe3a019c3df0191 0x70c0f9403787aa 0x17f422f86ce80a3 0x6c43a782be80c7)) (q (w 0x3cc39a87fe8113 0x243c02b82be811f 0x94c1344057854a 0x2ce0fb81da8127) (w 0x2ca05ac2210f65 0x18b2059c2f309ae 0x70432e40cd800a 0xf843fe40d58bde))) (q (q (w 0x1aa410d85ee81b7 0x39601a868f0cba 0x2ab2076c285077d 0x32080c21708ee) (w 0x4545558a9f0186 0x11dc4f48217018e 0x2d1c335410f8692 0xc4433686730cee)) (q (w 0x43c07d8669064e 0x269c00280350202 0x1a405941018f76 0x43e21281c88167) (w 0xc9451983190181 0x12d41ae40c185be 0x55e295826c825f 0x195a0b2c2830649)))) (q (q (q (w 0x7844254199800a 0x7ea0cfc6b10d5e 0x22520dbc2ff064a 0x12d41bf41bb93e2) (w 0x2620e1c0350976 0x1e120e4c0a50692 0xecc2e341cb815e 0x74e05580a70c96)) (q (w 0x10c024835b0139 0x17c437786b483c3 0x11dc3ba41f38c6a 0xc4c13f852083f7) (w 0xb7411b82df064a 0x89210bc2ff0e4e 0xab209cc139039a 0x9a0e6c1d105c6))) (q (q (w 0xe9417f805909b6 0x6c141813d02ca 0x91416a82bc804f 0x86e1f681b480b3) (w 0xb7a113c2810645 0x12c4ab42378622 0x96e0ac8ad48493 0xb82134c4770259)) (q (w 0xb64014426d84f6 0xb5c148402983a2 0x5c4151842884ff 0x15cc2ba84c50a36) (w 0x3a41fe83db0af2 0x93400880070216 0x13b45168127070e 0x1f1c180856105e6)))))))) (q (q (q (q (q (q (w 0xdf4211825905fa 0x460ff8360800f 0x3a6167846f13e5 0x5c618a827d0591) (w 0x19da126c1730659 0x21242fb425993ea 0x9f625d84bf0bf6 0x17ba151c4b50bfa)) (q (w 0x152403a853f048e 0x1942df867704d6 0x32422789c484d7 0x276c0ac81510296) (w 0x2aa20a5c20f08ee 0xcba156c159041e 0x52c06d807b00ea 0x6740f784511386))) (q (q (w 0x3f40ac8477041e 0x2c40a880c9055a 0x8e40a880c91386 0x18d203ac0f7041e) (w 0x17c203dc63b097e 0x83c3b740db8546 0x2c413b83668297 0x11dc10788670476)) (q (w 0x1f2c0d2832e82a3 0x219c0a8823b0162 0x54650f820f000a 0xa8e35284bf0d3d) (w 0x14342f7831904d5 0xe1a135c2af05ae 0x19d425f831f04ae 0x19bc1e6866b04d6)))) (q (q (q (w 0x69404388830c3a 0x8ec42488670162 0x3244ed8161026a 0x1d40a5810303de) (w 0x11dc0a888dd0ea6 0x1f2c1078a1f000a 0x1450f815102fa 0x5f6107845c82a3)) (q (w 0x1ab435883a103e5 0x6963c586b512ee 0xf820b0c1610471 0xd540a587530ff6) (w 0x6943c589f7046e 0x5440be80750c3a 0x24ba11bc0050cd6 0x12431d425786aa))) (q (q (w 0xc0c192426b8bee 0x18740d280ad046e 0x15944fb80050cd6 0x1d40be81510f16) (w 0x27dc13e8324834b 0xb7a11bc17d02a2 0x95c2f782ad8632 0x9f411b82830bd6)) (q (w 0x27dc23b85bf0bc2 0x2b4433817d02a2 0xab431942378aca 0x11dc141862f04ae) (w 0xc9400288670bfe 0x8dc024878f0b8a 0x19ac0be815113ee 0x8de2b28005015a))))) (q (q (q (q (w 0x19ac11b88070c69 0x1a0211bc17d000a 0x14ec15e824502f6 0x17c40e281af09f2) (w 0x1ad44bb86ad0c6a 0x5444fb81a50c3a 0x1d4002866b02fa 0x289c2534257846e)) (q (w 0x14e427d8529035e 0x33c12282bd0a7a 0x71415c868a84fb 0xc4419e41c588ee) (w 0x73c34582b308c6 0x13cc393859902f6 0x9f40e281af09f2 0x27dc0d2861d019e))) (q (q (w 0x1d4335817d02a2 0x15940568257046e 0x5ec0b28682838b 0x2b40e2879f0baa) (w 0x5444fb8565034a 0x17aa0e2c25702fa 0x8dc056827d02f6 0x18740e285f304ae)) (q (w 0x5444fb8565034a 0x71603a866b02fa 0x73e1228283109d 0x17140e7817b0c5d) (w 0x7143c78637015a 0x15940d2823704ae 0x544335817d13ee 0x83c0b0417b800a)))) (q (q (q (w 0x40a0a8c1510772 0x5ec03a814b0556 0x496107812502a2 0x5ec23b83e90e41) (w 0x54603a814b0206 0x5860a580750205 0x8e41f78af302d1 0x5ec0a58161041e)) (q (w 0x1d603a8151024a 0x4962f8804914fd 0x52e1dc80dd072d 0x1d6107822d00e9) (w 0xd20a8c4bf0385 0x11f433b41618336 0x1ab425a86c082d3 0x177c25a85d282f7))) (q (q (w 0x66e542803482fb 0x1aba06dc0db0069 0x1b6415a415182a2 0x12d432041a58e16) (w 0x70e01a80050c6a 0x6960d2839f08d5 0xd4024822d01b5 0x267c33541c58386)) (q (w 0x6c402181c5039f 0x1c2c06784e709a2 0x674402817b0386 0x4d40b782750192) (w 0x2dc01a815f02c6 0x60411d415f806a 0x2f40afc03502be 0x8b622e8034838b)))))) (q (q (q (q (q (w 0x1423b87cb12e5 0x9c40c48271006a 0xd4002822d0f16 0xd20afc1c502be) (w 0x57e0af81898472 0x19520c2c41f0309 0x22a0e2c64b096a 0x22e13a8035037e)) (q (w 0x77c01a80051201 0x10dc3c3415f82be 0x57c0b18a090952 0x10da0b1c03504ea) (w 0x9e414741bf82be 0x19ba11bc0170036 0x1cdc0ed8073096a 0x7c411b812709ca))) (q (q (w 0x66c0e281c3019e 0x6fc254847b0956 0x2b40be80a302c6 0xe7c0364073806a) (w 0x158414782b507d6 0x75c4ad85010036 0x5f4039867702e6 0x54401a8235015a)) (q (w 0x7140e180cf03e2 0x1c2a036c1630336 0x75c2808745113e 0x8fa039c03502e6) (w 0x10ca0a8c03500da 0x54408b80c90342 0x57c03680730cee 0x66c0e281f10386)))) (q (q (q (w 0x29bc045406d82c6 0x9d4036817b075a 0x22e08f8a8880db 0x1b401a816312e1) (w 0x8fc01a406d8116 0x19c2045c06d0302 0x33401a41179442 0x45c067862c819b)) (q (w 0x8aa08bc035000a 0x2a0c33641518906 0x190a0a8c1510cd2 0x46c11d81f100e6) (w 0xdf44128151006a 0x484272856b0236 0x45c06686730ce2 0x1b409a81811442))) (q (q (w 0x75a036c0f10116 0x1ce0b98a2d0fa6 0x117401a80b700d9 0xd40368acd006a) (w 0x1b408f8b4080db 0x22e38f867680db 0x2de32884bf0c95 0x45e30984bf0c19)) (q (w 0x46e08f88c50311 0xa9a090c06d0079 0x2f20a8c06d045a 0x38c093416380da) (w 0x75c0b980cc81c7 0x139439b86430cee 0x7c40af871f01c6 0xd408d8163041e))))) (q (q (q (q (w 0x5cc067895a81c7 0x19dc321862d0ce2 0x1407181278e3e 0x58c10781f102be) (w 0x49a071c0350236 0x83c0f8815f000a 0x2c7c01a811b02c6 0x58c10e822101c6)) (q (w 0x1b401e80350236 0x11bc1b78b4c81c7 0x8ec11c815101ea 0x48401a84a900da) (w 0xba4172871a81eb 0x5c002823502f2 0x29a4090803501c6 0x116a071c03501ea))) (q (q (w 0x38c05e80c9043a 0x484254806d006a 0x2f405a803481c7 0x38c03680350162) (w 0x69205ac06d01b2 0x38e1be82f90872 0x1a4151834f0f01 0x19ac172842e81eb)) (q (w 0x49e1c986708243 0x33c07183ff00e5 0x19d433986430ce2 0x46c10781f100da) (w 0x143f880cd006a 0x22c05a811f006a 0x2f4036803d02be 0xa94044406d80da)))) (q (q (q (w 0x484039c049048a 0x10c40b980cf0cda 0x2f433b86710cd2 0x10dc25683ef07e2) (w 0x190c3e1850512da 0x14316806d023e 0x20c403a4089806a 0x2240b080bd0692)) (q (w 0x1cc3354089806a 0x8340b980cf0466 0x19b405e86770ce2 0x11cc23c87f10c86) (w 0x224254848108fe 0xd4002862d0bd2 0x23a039c06d023e 0x1ca044c06903fe))) (q (q (w 0x1f433a40738302 0xeec33c80f10972 0x1ce036807300fb 0x28aa036c07d00d9) (w 0x21d4174880f02f2 0x1cc05d806d0912 0xe2c337406d806a 0x1b401a884900e7)) (w 0x45c06d01b2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(2,1581239),(3,2596455473157795774643870345060390),(4,846849518089030855946956030024),(5,123160269013145),(6,9187514479438271463592),(8,4612231017210392829981),(10,1035949972367810657),(12,563012083009675343),(14,9335178522162168692904),(16,41875611087037464098882064204809633871),(19,38689205251838541088104465),(20,76473782453520594389966873),(21,869290946961055897),(24,76171182126842491329691744),(25,9335056924972766625960),(26,1572993),(27,74962256181087484129321052),(28,132504104591520),(30,16644964481),(31,56826155070416369027842188),(32,16442949781),(38,84122371473494),(39,1116998272919207993),(40,11806479223652350386231),(43,103367400738063147178860569),(44,103367622153040725921095702),(46,133605495619799),(48,79171347423311),(49,68460353539465616126322581170297700417),(51,106115489988753),(54,15100551215),(57,16913268865),(58,139102583791803),(59,842273746773565590),(61,1080987068086100022),(62,16644923521),(63,16175194190),(64,623989487689357258621719888020),(65,66497856865312223794495628),(68,309519769833269771526138683421),(69,16711163951),(73,12322906976431257542670),(89,576510784445046813),(91,1080987068354535482),(92,8855446047464928960540),(94,16913399937),(96,65894057930196373654478936),(104,139103322218524),(106,8043645190834743615543),(108,16107962497),(109,123155503915032),(114,931005870987166365753912754266),(116,1044958269053542487),(117,36271648864101102483046444),(118,111225898279994890541080593),(121,12765561280206010277917),(122,626470204209238353174176440347),(128,1139534413333717165),(134,74962256289212361784426593),(135,824254399857770649),(139,1080987066341269532),(140,1121528813870252205),(142,138554573168781),(146,56829405717592269223790770980137918519),(147,15973810278),(150,137455128527023),(151,563013732344275036),(155,38689205305894383349358621),(156,576496489585778713),(157,8855401009271242760281),(160,576517380843626510),(161,8043645193034236928064),(162,1914093070799691879),(163,777460801270952862130995822632),(165,74962256325246106538983592),(171,1932087675817869326),(174,576522879072927791),(178,576514084523597841),(180,16845856882),(181,1080969475564880016),(182,16711876713),(184,106390194929469434559586381),(187,846824135369716858559388114966),(192,15100813441),(194,100067639189619),(195,113811198836890),(196,12617908353),(197,7896044216647773003834),(198,139100771729565),(199,9335178533709792256157),(200,869290946961080477),(202,79170139185167),(204,1499200),(207,7342856270845887814182767992504394),(212,8855419053355559501905),(213,15503646766),(214,576491542320398358),(218,8892402596457726746766),(219,599230686903766729117231874070),(221,554661820739554943554306932761),(222,1135039063265108140),(228,123705595478158),(229,1013431973694357649),(230,316949223642129366913835540497),(231,1228886),(233,871566008648060506637989437498),(234,6936809416135599331503817682403334),(236,106114617442449),(240,693632411631820823),(241,106115422871712),(242,999903033675743374),(244,869293695874465952),(246,5608458770086332391440),(249,5030592233854947294684041630638118),(250,1134973633061150807),(253,1139516821147631770),(254,111829918476942290041921591),(256,138544975405144),(258,16644833409),(261,16846266554),(262,16175079502),(264,133606435250349),(266,137454725873839),(267,15053119678231719043097),(268,139103322112157),(269,1085463728604979342),(271,316947410253449497213042663446),(274,70373106712624),(275,563012082338488349),(276,175926223011888),(280,139103322177693),(281,16711950551),(286,12550627356),(288,1585337444088873040),(291,12765664863547799822362),(292,127005875363993),(293,114852565058373786924490781),(294,563013179702468663),(295,1126036812349145256),(296,103367400792108542871592982),(298,27506161805062804009533446),(300,14698299506),(301,132504104591513),(302,139104396099819),(307,1504246261309063238),(308,1139543211775582383),(309,8855256894083166822423),(310,1121528813869989969),(311,3506368),(313,13960339598),(315,1794235),(319,12987016787981570269209),(323,118208037339289),(325,130856783577166),(328,1585329197751664719),(329,113643639274792352479641625),(330,37783396492986989851140125),(332,132506252443793),(334,9298140877039728304144),(335,131955422519439),(336,9150661521487938191457),(337,1080987070502019162),(340,4722884447410435317786),(343,8855446079355061403737),(345,1585337444088905816),(347,1558296054712582170),(349,42041906513829067936818363807138512918),(352,1126030764565545132),(354,1558296054712647754),(355,1585337444088905808),(365,576514084724932637),(366,12987084341976249262157),(367,70375254491224),(368,1121528813870252208),(371,3383424),(374,16711999600),(376,76473413397078770611282095),(377,3539072),(379,3440768),(382,3408000),(383,3506304),(384,3473536),(385,1080987069696835665),(386,38690090862199362336251929),(389,563009333223759931),(390,70372704010266),(398,7708172398800220013494626989596701),(400,68723839295536),(402,70375254458448),(405,62128917250127),(406,68723839295538),(410,4722884455657577693222),(411,316947410253454002462005059606),(412,53332488683585),(413,1585333595798102089),(415,15827788350986566361114),(416,436884901674221593),(418,1139541562709696626),(421,8264843959346414444571),(422,70375254491216),(429,1826902),(431,136905372786904),(433,576493741612089370),(434,12618009843414642122777),(437,15975704609030874193934),(440,563012080190840879),(441,8265006119719191371840),(442,1139539361538744489),(448,13208332681419566997542),(450,70373106745392),(451,70371965788198),(452,138555244347506),(454,70372771192858),(456,4722884429816101527578),(458,12322861933837510909966),(461,7140032177226632345236223594332257),(466,576496490189807633),(471,132506654728361),(475,3022976),(480,15533198964176602939414),(481,127008559784111),(488,12765664862997775466522),(491,1932092074401251350),(492,1004405533187612826),(494,38689574294820702671994959),(498,14429642776),(512,7969799672147226075286),(513,576524531696025650),(516,594278926599015239825683587153),(518,1085497266461343889),(519,576520133112717391),(520,1139540462862303419),(522,1085494517749383337),(529,70375925629002),(530,14966702233),(533,7084369463005371957271),(542,113643749955256794804297784),(545,16980386011),(547,869298094256545964),(557,76473782584190414391574709),(558,15101075644),(563,316947410253449496662817054742),(564,35738087718941),(579,4722830402015615115286),(593,576523978181894170),(594,1360149214235320358),(608,122609439457433),(609,123151275712537),(614,224853617901608),(616,3449143),(618,13355960682153648021583),(619,3547451),(622,179775788908616),(629,106115422814368),(632,139104932790453),(642,1126030764498436270),(643,68725987041368),(646,7895909108658951888924),(649,3547457),(655,222656742391880),(661,3514703),(669,3514711),(671,3383643),(672,3416411),(673,3514715),(688,3481959),(699,12322888959833724805134),(705,3481969),(706,3481963),(707,693638465322098830),(722,123708011397262),(728,106114953052320),(733,38689869442725882091987023),(737,837770148085809267),(781,100949475365906288218857546),(786,1080959577744744497),(872,9335174020763913461912),(881,3449209),(897,136355549864143),(915,3514721),(920,38689205310399632647012378),(922,2842939),(923,3416379),(926,13577312602188029632529),(930,3481903),(936,3449175),(942,12765583798204147130397),(943,106115489964177),(945,3416445),(946,128105185640615),(949,106114953126063),(953,1135044011537260713),(955,8929260061856581927062),(957,12550627418),(958,132504104698031),(962,999895335282360465),(979,1135030266030686301),(980,1414199006430732314),(982,3449203),(989,16308986039),(992,9224425981983864504474),(997,134706416238771),(1003,15704998065),(1006,8781704123664878059662),(1007,8043428987816060264527),(1013,16980517099),(1014,72846562344933164710232208),(1016,130857387344046),(1019,136352327213111),(1020,136352328237113),(1021,129207516127419),(1026,136905574195431),(1031,136905574064281),(1032,1396207697464320022),(1041,1695919),(1042,16175079631),(1043,130857723322555),(1056,4722848418613416312911),(1057,1121519466880106613),(1060,139104932995265),(1075,16980123805),(1081,106114684551229),(1086,136904701575337),(1099,11806425149669825175577),(1104,12618009843415447429145),(1105,225331384385924658206408327174),(1107,122056529264663),(1112,16711876725),(1114,139104529850546),(1122,15704924334),(1123,1135039063466533051),(1128,16712106073),(1137,9298280542513844240600),(1153,136905372844263),(1158,12618090910408166268950),(1159,12618090910408166268998),(1169,999899733328863374),(1171,8781474434036165386382),(1174,1819489987075645487),(1179,123707608768654),(1181,128108541165735),(1192,71939720379227113057017998),(1193,123159933321309),(1195,127005875363990),(1198,137451437211762),(1203,8302016724003420602510),(1206,1126032413765877934),(1223,102816418226344),(1227,10268893238),(1235,1761463),(1237,1761334),(1238,1585329197751697487),(1240,11745222672),(1241,14429937754),(1243,14698602683),(1248,14698373274),(1249,106115422920864),(1252,869298093920878735),(1253,12550791274),(1270,136349643120727),(1275,1117015867252736089),(1276,7896134288640320413774),(1283,1071984816164249742),(1286,1044958273214808153),(1287,842273747646120104),(1288,1433678),(1292,106115020071065),(1295,16980582643),(1296,16712081639),(1298,16108069098),(1302,13208386729564038815782),(1304,9298086833846011830353),(1305,7600761199081552486428),(1315,1139516821281865896),(1320,15503581350),(1325,1826912),(1333,12953493661),(1337,15503646895),(1341,1499222),(1342,846818694760842776950768074774),(1362,1360130522537648145),(1365,76473708765686720051503284),(1370,1040434330542112918),(1371,127008559784105),(1377,1139513522210095258),(1378,136904701305001),(1379,137454926905518),(1382,139101174472872),(1383,87971266150423),(1384,139104933011688),(1385,8265123242997524987979),(1386,12953452697),(1388,8855504605810728960144),(1406,9298276025712023183453),(1414,16778674290),(1430,1121530462667980952),(1436,75263897376224426096656536),(1438,134702188298408),(1449,74961665921310322167300244),(1452,14966014030),(1453,1826894),(1455,15503974566),(1456,1826906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1951275 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x812047ca1f0ced 0xf2036c06d0116 0x1b430e818902b2 0x212406c403d806a) (w 0xd422e8035007a 0xd456a80da807b 0x283456881768117 0x4cc50381e101ae)) (q (w 0xd54043866b0546 0x2b541a9834f011a 0x1ec11f853b0116 0x1b430e8349000a) (w 0x76a03dc0351092 0x45c07a807b0a06 0x212410a8349016e 0x8840f880c900fa))) (q (q (w 0xf4107821d0446 0x1b430e83f3006a 0x1b430e876b08e6 0x1ee01a803d043a) (w 0x1f601a8acd0079 0x1f403d83750079 0x1ee05e803d806a 0x1b430e80390069)) (q (w 0x60401e8072806b 0xe4a01ac07b006a 0x53406440398762 0xedc203403d82a6) (w 0x2b3c0d6406d806a 0xd4251817300ca 0x1ee0ca866880e7 0x19da03ec0350945)))) (q (q (q (w 0x5fc33b408b88f6 0x2d62268676811b 0x19da05bc42d0ced 0x10cc33b40bb886a) (w 0x33623c8676817b 0x90206cc41f08a9 0xd415940db806a 0x3c6238867681c7)) (q (w 0x118207ac03508c9 0xd42024117806a 0x48601a848c8237 0x8ba0a6c035058d) (w 0xd421e4151806a 0x57e01a82de82b3 0x6b20b0c7bb0ced 0xd43984163806a))) (q (q (w 0x5e601a82e682ef 0xbda0bdc03505e5 0xd417e417d806a 0x60601a82fe82ff) (w 0x21020c4c0350601 0xd41824195806a 0x69601a830c8337 0x16ea0d6c0350639)) (q (w 0x107c3bb41bf806a 0x71601a83248387 0xcd2102c41f11c5 0xd41a64215806a) (w 0x88e45a86768443 0x1dca115c41f1555 0xd41b1422d883e 0x8d601a8384845f))))) (q (q (q (q (w 0xe3211bc035070d 0xd419b4241806a 0x846108867684af 0x4da138c0350721) (w 0xd41cd4137806a 0x9f601a83a484eb 0x87a086c0350219 0x17433b421f806a)) (q (w 0x50601a814080bb 0xaa2147c03505b9 0xd411242a3806a 0x93e1278676844b) (w 0x119a153c41f0f95 0xd424342a9806a 0xab601a84228557 0xa82159c035081d))) (q (q (w 0xd41ee42a1806a 0xd40108676856b 0xae601a84028043 0xda060c0350181) (w 0xd40594037806a 0x3b601a80ec8167 0x4e20e9c03503a5 0xd40e64139806a)) (q (w 0x7ce01a81f2839b 0x9a0aec03502b9 0xd410b4027806a 0x59601a8164842f) (w 0x6de01a841f036d 0x1a15ec03505b5 0xd40b84007806a 0x49620f8124806b)))) (q (q (q (w 0x192c03c81ad0041 0x5fc3b185410e6e 0x5f2010c6b70d3e 0x79c096407989a2) (w 0x7ea096c77d06a6 0x5c6096820f05e2 0x6b60b881690711 0xdc3578ad3033d)) (q (w 0x26dc3d381890b0a 0x5c409680fd1046 0xde0d680a90146 0x67e3d382210cdd) (w 0x1c0c18181ad936e 0x4b405180ad006e 0xb8c0b2403782e2 0x172c337866907ca))) (q (q (w 0x61c04b87850cf2 0x26ca01bc353006e 0x604142852b0126 0x172c33986690cea) (w 0x16940e580170046 0x4b407e8353006e 0xde18b82208047 0x19bc18189b70cda)) (q (w 0x8cc1a987850cf6 0x61e09681710046 0x2b418180a30359 0x5c40118233030e) (w 0x602011c823025a 0x111a096c31b067e 0xb320b8c20f01ee 0x19ec0b889c3010a)))))) (q (q (q (q (q (w 0x8f40328353025a 0x19a407e86730ef6 0x58a011c0231046 0x20441ce40858382) (w 0xf9433881c107ee 0xab4166837d0086 0x134432b835304a6 0x8c411866902fa)) (q (w 0x2141f241719366 0xd4c0b782cd0086 0x195c0b88169161a 0x8e4d589cb0046) (w 0x622042c0f112b9 0x11dc1f140f1828a 0x51608a83c90416 0x14ec393827514f9))) (q (q (w 0x4c41ce417193ee 0x6b6188815e830f 0x1944325832b0c89 0x79e03482a28397) (w 0x7ee486875102f9 0xfdc0a9801f0265 0x764005415381ae 0x5de152817683b3)) (q (w 0x1a7a105c1f704e1 0x5cc32442718696 0x19d2142c16303f6 0x10402f420d841a) (w 0x2615280088083 0x109c11781970891 0x2020bac17500d6 0x13c40d0805f0122)))) (q (q (q (w 0x11b41a4834f0076 0x24ec481829a8077 0xf40098133005a 0x281c1aa803b0192) (w 0x2c256846f003e 0xd7c14d40138692 0x6e201dc34906aa 0x102025c04b0802)) (q (w 0xec0164041814e 0xf409981131276 0x12b42378a070192 0xd24005801f0096) (w 0x884018403b814e 0xd5413d81bd007b 0x17e1a783490f4e 0x17c016811d0581))) (q (q (w 0x7c25684ab0252 0x1a04010860c805b 0x24ec1af802c8043 0xe74102402d88de) (w 0x6840f7802d036a 0x31c05a819d09e2 0x12c02080910076 0x7c25684ab08da)) (q (w 0xb61a480a70016 0x284433d812d0ce5 0x19407e823d0ef6 0x1e9c181803c8077) (w 0xb3c0af8020807b 0x6843d3880508da 0x8ec4e18a6b043a 0xd3c1a483550b62))))) (q (q (q (q (w 0xa9c46881fa8083 0x17c410481ef0092 0x88434f86350042 0xd4c002866b0956) (w 0x28c3d380870152 0xd540568303069e 0xd4c3688a210692 0x2b62025c0a90692)) (q (w 0x17e24b82390ed6 0x12ac02f8a470941 0x21245968039065e 0x2a405684ad0096) (w 0xd4c0518349069e 0x1d4409286348073 0x12e335817d0182 0xd3c0568355000a))) (q (q (w 0xd2401c89f70146 0x67a01cc0a906a6 0xd241aa8303069e 0x12b405680a31206) (w 0x27dc02540398072 0x2b405480390097 0xd241aa834f0146 0x12a01cc353000a)) (q (w 0xd241a9800506aa 0x8b4020404b869e 0x13aa020c0390096 0x66a025c039045a) (w 0x10240af405f8876 0xe411f40818442 0xd4c1aa808102ce 0x1041a783490f4e)))) (q (q (q (w 0x12c044864a8083 0x17c4152805f0d6a 0x1a7c31a860d0d6e 0xd4c002866b0082) (w 0x1061a783490f4e 0x532025c2a50329 0x15243d486b71462 0x1a42a2853f09ae)) (q (w 0x2a02fc2a501e6 0x1942044c34904b6 0x19543008645044e 0x17e02f8604816b) (w 0x2d6435582270c15 0x8405a805f0d4a 0x2c0f181d90112 0xd241aa87a70082))) (q (q (w 0xd3c01c83530cd6 0x286401581e88043 0x7ec336402b8016 0xd4c335834f0083) (w 0xd2431680490986 0x17a400283530cd6 0xe41a480210056 0x190c4a981e68043)) (q (w 0xd2443386050cda 0x19ac1a7802100ea 0xee4093402186a6 0xa44176402b895a) (w 0xe652d81790a92 0x4e05380130059 0x1744016c14900d9 0x199a02fc65d0d4a))))))) (q (q (q (q (q (q (w 0x5240b78143031a 0xdc03682210572 0xc4422880328113 0x19d40448221053a) (w 0xc0c02f82a50872 0x19ac1cf834906aa 0x1ac2019c34f06a6 0xcc2e9865f005a)) (q (w 0x21f41cf80130606 0xe4167846d08de 0x2884124802106aa 0xd5433483490016) (w 0x21c0488b528027 0xd4c59e81a31586 0x19e2016c0c70692 0x1b8c1c9839f01ea))) (q (q (w 0xce25680e30a9a 0xb54354804b0d8d 0xd4c335834f0066 0x1aba019c01316b6) (w 0xc44019869f0096 0x12ac109802d093e 0x4c5ad866b069e 0xd4c1a4800b075e)) (q (w 0x19e40fa866e805b 0x4c335834f0cda 0xb2019c3530692 0x92401080330ff2) (w 0x263c1a4800b0026 0x3f41a4800b075e 0xaa016c3490016 0x4c0168b5f01ae)))) (q (q (q (w 0x17a41a4800b0706 0x2540988b5e8027 0x19140598606805b 0x2cc30640338cb2) (w 0x18aa01cc65f0c96 0x7740ed817303ee 0x1a43ae854509ae 0x7f2025c31903a6)) (q (w 0x18042ff86171162 0x152416782d50096 0x5e406080330f5a 0xd3c1aa803902fa) (w 0x841a4800b0492 0x4c3358b61054a 0xce04f835300aa 0x5f201cc12916bd))) (q (q (w 0x10c4cb81730782 0x12e02a80130c86 0x19402fc07d0c85 0x22600f8586810f) (w 0x21c04480330059 0x924316804b0026 0x2e02a83490016 0x192c31a820b0c19)) (q (w 0xce138802d8cbe 0xb603481370059 0xb601680b90c0d 0x202025ca2105d5) (w 0xb4019850d0632 0x72a016c66b054a 0xa1202ac64b0316 0x17bc06a804905ae))))) (q (q (q (q (w 0x154019802d0c66 0xeb4074402d8cd6 0x2d62019c66b13ee 0x156519821f0fbe) (w 0x154043c2a90cd9 0x19ac337862d0092 0x7040a4822480ab 0xabc32f86350ba6)) (q (w 0x17a402a803305ae 0xd3c1aa83530cd6 0x1561a4800b0042 0x8d40c9820301d5) (w 0x1a02036c06d044a 0xe7c506408993f2 0x2d60bc857d0e7a 0x2d405cc1ed0ba5))) (q (q (w 0x27dc48182af0112 0x15206bc199095a 0x5c40c040e3956e 0x2ad402180911586) (w 0xd541a780c9141e 0x3ae1a4800b06a6 0x2460dc809107b1 0x1dec337895302ed)) (q (w 0x3ce1a7834900ca 0x6cc07980250129 0xd545af80eb0122 0xd24010800b017e) (w 0x4f4234409194e6 0x3042e9860d0c96 0x29cc30e80e30122 0x2c02a80d70332)))) (q (q (q (w 0xd4c1aa8349069e 0x90c3a880568123 0x524036817d044a 0x17c42e9860d0d62) (w 0x304181869f0d02 0x35c04884591206 0xd541a984ad0706 0x1540cc800b069e)) (q (w 0x5b439e40578692 0x173c25689030d2e 0x734310406d8cfa 0x160c0368a730d36) (w 0xc64141814d0a9e 0x1a442f685cf0cfa 0x66402b86090d1e 0xd541a9834f00aa))) (q (q (w 0x9f202ac3490016 0x15e2e986b503a2 0x9d420a818f0191 0x152413d83030622) (w 0x12ac0bc81c502be 0x15e02b85f080db 0xdaa036c19900da 0x1a042e980430036)) (q (w 0x18940bd81c5036e 0x10200dc11f0606 0x9d400e81b90086 0x5e40af85490622) (w 0x1b406280c700ae 0x12b4255801b1206 0xd6c0d580d70332 0x2c1a7835506a6)))))) (q (q (q (q (q (w 0x71200ec0550692 0xd5423783ad0606 0x2d42f340418692 0x22405c82d70276) (w 0xaea02ac66b0066 0x1242ef82570622 0x17142e482a50a0e 0x17a40b285d10bba)) (q (w 0x2d6c027866b0956 0xd3c1aa80550082 0x741a983490016 0x761a4866f0042) (w 0x10613d82e10605 0x17a402ac049010d 0xd3c335862d0cde 0xd4c00e82ef0082))) (q (q (w 0x1061aa83490016 0x29cc1a7801b0c39 0xb3c02081990096 0xd541a48353003a) (w 0xc4c26e80088037 0x14ec141828d0512 0x2613781c502be 0x1734487826306d5)) (q (w 0x7ec004853b0086 0xe0c137817b038a 0x17bc01385d0803b 0x19bc0cc801d16b2) (w 0x19741a085ee803b 0x22842e240278c66 0x9bc004853b0b7e 0x19bc00e8027054a)))) (q (q (q (w 0x5ac1ad80330706 0xd3c1aa8353023e 0x4d41a480210016 0x2d41b9401d8036) (w 0xd7c157866b0172 0xd2416789f70112 0x2c1a983550042 0x106195866e8067)) (q (w 0xaa4021895704d5 0x12e35886a50bee 0x15402189570c5d 0x19fc34085eb0552) (w 0xc0c1ad804b0082 0xd240058355069e 0x106019801d0c3a 0x11440e085070bf9))) (q (q (w 0x201431680d50192 0xaa2025c225009e 0x179c2e4842b0506 0xf0c337804b0cba) (w 0x84005834f16b6 0x55401981350692 0x7430e8041029e 0x6e1a9866b0036)) (q (w 0xc200ec45b0055 0x72015c7a70102 0x3f4064802b0426 0xd3c255802d01ee) (w 0x761a4835506a6 0x194037805f0c59 0xae00f80a1012a 0x18b43368049043d))))) (q (q (q (q (w 0xe4c1cf81f30c0a 0x7451089f70bd2 0xe409980cb0056 0x841a783490706) (w 0xd4c335800b095a 0x14c00d8153003e 0x197a00dc00b06a6 0x7632e82a51142)) (q (w 0x144c0fd8897055d 0x19ac316804902f6 0x1a7c13f86a4803f 0x17a400e801f16b2) (w 0x9bc29d87270c5a 0x19ac005834f0692 0x8400d861d06a6 0x4d413681b68037))) (q (q (w 0x19ac34f802705ae 0x19ac07481fa803b 0xeb43358049003a 0x5cc21c82b8803b) (w 0x17bc2f28805054a 0xd3c1a4801d0026 0x841a9866b0016 0xa2009c62d0036)) (q (w 0x1084450401b835a 0x14ec371869f01ca 0x9bc0be81fb02c6 0x19ac316804913ee) (w 0x2c2f4401d809e 0xd241a98013003a 0x4e0058021069e 0x6e340801b0d15)))) (q (q (q (w 0x228a00ec0290cf1 0x57c16286b502b2 0x11c022801d0622 0x1b8c15281fb121e) (w 0xc4400e401f82fa 0x14ec00f869f0672 0x7600d826f0a86 0x98c28f892d06d5)) (q (w 0xd418980430486 0x7ec4878339038a 0x7440e386a90d6a 0x14ec393801b003a) (w 0x6e4fb826f02f6 0x71200ecafd0d69 0x5e40ae806304f6 0x1b8c0e882930d6e))) (q (q (w 0x7419c401f82fa 0x27dc00d801f0d6a 0x210c15c401b8cd6 0x243402181b902de) (w 0x6a200ec2a505ae 0xb5c0e2827b0232 0x74337401f8d3e 0x6c00f826f0a76)) (q (w 0x12ac25683530016 0xd2401080130332 0x761ad834f06aa 0x29f40e281fb0351) (w 0x10c59c81b8803f 0x14ec56284c3003e 0x741ad8a2104de 0x8400581990036)))))))) (q (q (q (q (q (q (q (w 0x4c255834f0692 0x6e256835306aa 0x17a2009c3c30025 0x4c005861d0036) (w 0xfdc00dc4af0027 0x19a200ec61d08ee 0x1dec1e8867304a6 0x15040bf401f80ca)) (q (w 0x4c04e801f803e 0x2a401d80988043 0x14335802100a6 0x7407e88230026) (w 0xa61fb8186804f 0x27c01e4027804e 0x18b403c81ae8057 0x843fc80430196))) (q (q (w 0x208c52880fd0cd6 0xaa013c0270052 0xae02980ab014e 0x14c015805b06bd) (w 0x7c01089c10132 0x3f4411866b0026 0x29cc014801d004e 0xf3c078401d8c3a)) (q (w 0x861eb8180803f 0x1f0408180c70309 0x19cc06782148053 0x12ba015c62d0ce2) (w 0xfbc3f8402d82d2 0x85c09c84cc8063 0xd612283648067 0xe6162835904cd)))) (q (q (q (w 0x51a01dc2d701b5 0x135c114815101ce 0x2843c2403d8a26 0x9e01180268083) (w 0x8a2022c1ff0481 0x11e32b85cb027a 0x12e51685610311 0xbb2027c0fd0061)) (q (w 0x19a405e84570032 0x4c406382790306 0xe7408286730cda 0x334045867b0fe2) (w 0x257404284ab0952 0x17a4005809c80a7 0x10c0e780430092 0x5f403284d10362))) (q (q (w 0x32c321817300fa 0x2e1fb839d0262 0x69c0058031020d 0x248c41280248017) (w 0x20c40783b90532 0xc6c18b86050cde 0x1cd412340258622 0x43c01f403183b6)) (q (w 0xfc0348604807f 0x7e4012803100ca 0x17a2012c0050cae 0x181404f80a50376) (w 0xbb433c843b052a 0xac4152802506e2 0x19ec06c81f914f6 0x12ac23f84730cda))))) (q (q (q (q (w 0x30c08981110726 0x3fc1f78505018e 0x29cc32b861d020e 0x190c005862d000a) (w 0x41c10880fe8017 0x2e005805314e6 0x19bc2e582d70011 0x27c05280a10bd2)) (q (w 0x81c02340098cda 0x195c08080af0cf6 0xfd41454025800a 0xaf40ca827b0cd2) (w 0x94018c66f12a6 0x141c180090c0a 0x9dc33682a50026 0x187453d81790a12))) (q (q (w 0xc4336400994e6 0x65410640258c0a 0x40433d831b0496 0x1432b8605004a) (w 0x1bc01f40258cda 0x5e42d48009004a 0x4c53d866d054a 0x19cc0638a7304ee)) (q (w 0x58407d81130222 0xfbc00d40098016 0x6e13b866c8027 0x2c240801302c1) (w 0x260048a730206 0x11dc510804f08b5 0x9740a540138426 0x88a012c0fd07de)))) (q (q (q (w 0x31c081811f004e 0x240628013004a 0x9c04640318016 0x94081811f0062) (w 0x2406280c70026 0xee41cc40138016 0xfa408180c301ba 0x3dc3b2402587ee)) (q (w 0x9e3f88393073a 0xc600980090016 0x2401883ef0049 0x104418882b6804b) (w 0x150c129811100ca 0x60433481030f82 0x19cc51283f507ee 0x23c0c2804f004e))) (q (q (w 0x2433680251442 0x9dc009800b08ee 0x23458640138016 0x72012c02702d2) (w 0x943f8811f0046 0x1dea00ec0090016 0xf3c33480290566 0x19b2012c67b0ce6)) (q (w 0x2c340f5830f0566 0x19cc33a83cf004a 0xfbc1fb83e90cd2 0x7425684a907ea) (w 0x2c00480130cf6 0x6c4021809c8013 0x12b40a080cf002e 0x19d2005c17d09a2)))))) (q (q (q (q (q (w 0xfb433986690032 0x2c30e80fd07f2 0x12a4256830f0cda 0x45c03a87f68027) (w 0xe84208859900ba 0x9a433a8a2502f2 0x2dc21c81df01fa 0x23c33c84ad061e)) (q (w 0x5bc0f580130cf6 0x58431684a9161a 0x1872009c0090ce2 0x5bc0f580130016) (w 0x19c40b08b0d0c5a 0x19a009c4a90012 0x6609f8657041e 0x1fec1f3807b0cea))) (q (q (w 0x3c200ec135095a 0x74339802b000e 0x8dc0a081a7090a 0x1e338861d019e) (w 0xf1433a826500fd 0x19cc015837d003e 0x7633881890b0a 0x195c03380ad03c9)) (q (w 0xf9c03d8675027e 0x1c33d801d0ff6 0x50411b8017026a 0x19c425681a7019e) (w 0x1e009861d0012 0x81404d80a713d9 0x6fc12882cf0086 0x5c13b8a7b0cda)))) (q (q (q (w 0x2a9409f85cb0246 0x1fec1f386690cea 0x1432b84ad0ce2 0x19a4129801a803b) (w 0x7c1e2867507d6 0x19ec00e867306fa 0x16143a281810a76 0x8aa00dc6710312)) (q (w 0x30c08a8111001a 0x1c316801b018e 0x3600480130c3a 0x94402180770139) (w 0x5c13b8a7b0cda 0x4fc25281230196 0x1fec1f386690cea 0x1432b800d0206))) (q (q (w 0x14ec3a280070c5a 0x12b430e81810312 0x1e00486710026 0x110c18889ad0cdd) (w 0x94c3368307001b 0x7c15687270cf6 0x19a433a837d0302 0x3f41fc83ed0ce6)) (q (w 0x243388013000e 0x19b2003c4a9095a 0x19ec12984a1001a 0xdf400f8549055a) (w 0x12a4004867102f2 0x19d433983f90cd2 0x41408883ed144a 0x19ba006c00707e6))))) (q (q (q (q (w 0x12840fb82a101a2 0x135c33d81d7011e 0x2c340b7817b065a 0x344ae81990952) (w 0xfb40828a250222 0x1c32184a907e6 0x344059866c801b 0x1284086866f0886)) (q (w 0x195c196867b011e 0x2574586800502de 0x19400540138c86 0x170c316817300fa) (w 0x30c08880df0026 0x3fc4b683c7018e 0x190c006861d020e 0x19c425684a9000e))) (q (q (w 0x105c33a40078012 0x45411b839f07fa 0x40c46280f10096 0x18b406780070ce6) (w 0x2e30e80090ce2 0x362f482d7037d 0x1094336866f0cd6 0x19a413b834906a6)) (q (w 0xcc32b401386aa 0x11040f8810900ce 0x16a418b812f0242 0x6e2f4813502f2) (w 0x9dc49b83310531 0x29c4538250803b 0x74337801b009a 0x19a403d82770cda)))) (q (q (q (w 0x14ec00b801304f2 0x19ec0c08141046e 0xf3430e80cf04ba 0x4d400c401b904e) (w 0x50430e807b046e 0x231c33a861d019e 0x4c13c40198036 0x2c00c8141002e)) (q (w 0x187400486710c5a 0x19aa005c007158e 0x9ec2f4866f0076 0x9cc260834706a2) (w 0xd54145401384f2 0x4f433a85cb052e 0x4c00b8123027e 0x6040c487270e8a))) (q (q (w 0x1432b861d04be 0x19b4006866e8027 0x9dc1a4842514f6 0x2b1c00580130cd2) (w 0x12bc00380090ce2 0x1354336400b800e 0x3624084830ce6 0x29ec0e1804304a1)) (q (w 0x18b412686568027 0x187403d80130ebe 0x66321825f0ce2 0x4f433a840d0b95) (w 0x4d40028657027e 0x5c0a081230c5a 0x4c316401b84f2 0x19ec33680190282))))))) (q (q (q (q (q (q (w 0x3fc239847f0222 0x6c334800d020e 0x62429d87450b0a 0x2c25581450302) (w 0x24338861d000e 0x3340b481068017 0x19bc01a85e8801b 0xd4c1a484250cd6)) (q (w 0x18b40c0853b095e 0x1c0068ac702c2 0x4e00486710016 0x18b413c80170281) (w 0x1c0068ac702c2 0x187400486710016 0x19a41aa80130cd2 0x36508800b8026))) (q (q (w 0xb0c04282cf0401 0x2572009c353134e 0x69c00cc951019a 0x6e004800b000e) (w 0xc84185810b0079 0x23c33d831703f2 0x1400a86570cf2 0x5ec321801b0c5a)) (q (w 0x75200ac0090cda 0x16416a833b0006 0x7e433d808f0cf2 0x6940eb8657001e) (w 0x2c344ae816f000a 0x135c14780150956 0x6040bd853b0e4e 0x190c009866b048a)))) (q (q (q (w 0x5c0048671001a 0x24ec20e40138cda 0x19d42e5815b0436 0x186c1e6827b0506) (w 0x94c15982b50a56 0x8c339866b0302 0x34009816101fa 0x19b400b80090ce2)) (q (w 0x1c01640138016 0x1c00c40158692 0x6600a80090016 0x7e416782310cf5) (w 0x19402182410556 0x181405281c90136 0x1432b8a7b0166 0xd2400a86430032))) (q (q (w 0x19c400680130cde 0x4e33680170012 0x561a480a50135 0x9542ca803702e9) (w 0xb4401c851f04c2 0x19bc14782d505a6 0x18140218003002a 0x9140df82a504a2)) (q (w 0x269c32b866b0166 0x14ec2958017000a 0x5f43d681810a86 0x25404f85e88007) (w 0x17a200ac04303c2 0x34c1438001042e 0x5412881b10cd6 0x1a430281c90cde))))) (q (q (q (q (w 0x5cc032800f00d6 0x190c001862d00fa 0x134426a867301fa 0x5f42a4853b0b0a) (w 0x4c0bc81810312 0x5c0048671001a 0x2ea000c00b0cda 0x254403e83cb092a)) (q (w 0x5bc32b80050c5a 0xccc12081a503ee 0xc1c03280710c0a 0x190c1a78017061e) (w 0x1c005800104ee 0x29ea001c3570012 0x15841be80cb0702 0x62433987dd12a2))) (q (q (w 0x19c4006808b08fe 0x2c0008277002e 0x19ea007c009000e 0x19bc3028443008a) (w 0xc3c001806500e2 0x9dc1a78643001e 0x7fc30240018002 0xe03280710482)) (q (w 0x8cc13d85770cd5 0x4433a86790832 0x19cc3eb8605003e 0x51423f83110652) (w 0xc18783090116 0x110c33d81810a56 0xd3c0008671001a 0x2400382770c86)))) (q (q (q (w 0x1fb40208332801f 0x7c00186750612 0x11d433987d70cf6 0x97c045814508fe) (w 0x190c1a78671001a 0x24003800b04ee 0x1f412c4003801e 0x5bc32b80050c5a)) (q (w 0x181412081a503ee 0xc187806500e2 0xe13b834f0c86 0x3e12281570301) (w 0x94c00780230cd5 0x400680090ce2 0x19b400580fd0ce6 0x93c1c440118006))) (q (q (w 0x3e406687eb124e 0x19cc33a85cb1362 0x15dc12982810506 0x40038a7b001e) (w 0xc33681810a56 0x24338800d0016 0x94c1ca89b08027 0x2574066867312a2)) (q (w 0x14ac00080070026 0xc33680110302 0x4e004800d0016 0x18140f880a30475) (w 0x1f40b9806903ae 0x5ec26b80050c5a 0x19b400886430026 0x3bc07040158006)))))) (q (q (q (q (w 0x28409989a7005e 0x172c4d881350cd6 0xa04076811b0aee 0xf2c33a829b079a) (w 0x19c412f847304ba 0x104030401786ae 0xf2c33584ab0aee 0x5cc1e680651356)) (q (w 0x7e4196830b0482 0x181400b867b062e 0x19cc00a86570166 0x15f42c2801309aa) (w 0x6040bc81890a56 0x3400380110c86 0x19b400080090ce2 0x19e2009c00b0006))) (q (q (w 0x5611989ab00a2 0x91400782fb0041 0x25c02180150cd6 0x9040328349014a) (w 0x19c40bc850903f2 0x1fdc14f8072801f 0x8cc1a289ab04ba 0x15dc049866b0ce6)) (q (w 0x19ec052821904f6 0x195c0598605001e 0x190c33881810a56 0x4ac4398240801f) (w 0x190c302896700d2 0x19bc008800f0162 0x4001866d0026 0x24003800b001a)))) (q (q (w 0x16940f889c8802b 0x1f40b9806503ae 0x33425740178162 0x540c88105002e) (w 0x5ec26b83490162 0x3c002862d0c86 0x19b4009866f0022 0x2c00680010006)) (w 0x9000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h55 h59 h61 h67 h69 h73 h85 h92 h95 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u79 := (R u97 (R Z3968 u15 15) 97)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1951275 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1513,(R Z2880 u55 55),Z3945⟩,⟨Z720,Z2019,(R u127 Z3165 127),Z4105⟩,⟨(R u85 (R Z1071 u81 81) 85),(R Z2300 u61 61),Z3594,(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1274,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3828,Z1274⟩⟩,⟨⟨(R u79 Z335 79),Z1541,Z2922,Z4023⟩,⟨(R u79 Z805 79),Z2065,(R Z3227 u128 128),Z4127⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),Z2343,Z3641,(R (R (R Z1151 u21 21) u31 31) u55 55)⟩,⟨(R u82 Z1332 82),Z2652,Z3862,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2972,Z4049⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2203,(R u63 Z3273 63),Z4157⟩,⟨Z1192,(R u63 Z2399 63),Z3735,Z1192⟩,⟨Z1400,(R (R (R Z2722 u21 21) u55 55) u61 61),Z3896,Z1400⟩⟩,⟨⟨(R Z616 u92 92),Z1962,(R Z3093 u59 59),Z4075⟩,⟨(R (R Z967 u67 67) u81 81),Z2241,Z3496,(R (R Z967 u67 67) u81 81)⟩,⟨Z1225,(R Z2458 u16 16),Z3789,Z1225⟩,⟨Z1479,(R (R Z2802 u102 102) u114 114),Z3918,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1527,Z2888,Z3950⟩,⟨(R u79 Z755 79),Z2026,(R Z3199 u61 61),Z4111⟩,⟨(R u18 Z1087 18),(R (R Z2324 u101 101) u105 105),Z3614,(R u18 Z1087 18)⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z2615 u55 55) u59 59),Z3832,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z385,Z1606,(R (R Z2938 u59 59) u61 61),Z4034⟩,⟨(R u79 Z809 79),Z2083,(R u127 Z3254 127),Z4131⟩,⟨(R u85 Z1156 85),Z2359,Z3684,(R u85 Z1156 85)⟩,⟨Z1349,Z2665,Z3873,Z1349⟩⟩,⟨⟨Z522,(R Z1769 u33 33),(R Z2991 u50 50),Z4055⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3325,Z4161⟩,⟨Z1202,(R u127 (R u79 Z2418 79) 127),Z3758,Z1202⟩,⟨Z1407,(R u85 Z2735 85),Z3903,Z1407⟩⟩,⟨⟨Z628,(R Z1982 u55 55),(R (R Z3118 u123 123) u128 128),(R u97 Z4080 97)⟩,⟨(R u18 Z983 18),Z2268,Z3540,(R u18 Z983 18)⟩,⟨Z1231,Z2466,Z3801,Z1231⟩,⟨Z1483,(R u127 Z2837 127),(R u97 Z3927 97),Z1483⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1532,Z2898,Z3956⟩,⟨(R u79 Z763 79),Z2031,Z3210,Z4115⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2329,Z3618,(R u85 (R u82 Z1107 82) 85)⟩,⟨(R u18 Z1297 18),Z2627,Z3840,(R u18 Z1297 18)⟩⟩,⟨⟨Z405,(R (R Z1630 u16 16) u31 31),(R (R Z2961 u105 105) u123 123),Z4039⟩,⟨(R u79 Z813 79),Z2170,(R u63 Z3265 63),Z4137⟩,⟨(R u85 Z1167 85),(R (R Z2380 u102 102) u106 106),Z3704,(R u85 Z1167 85)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2682,Z3880,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z557 79),Z1860,Z3004,Z4061⟩,⟨Z936,Z2224,Z3333,Z4165⟩,⟨Z1213,(R u127 Z2425 127),Z3762,Z1213⟩,⟨Z1413,Z2757,Z3908,Z1413⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z2005 u99 99) u101 101),(R u127 Z3151 127),(R u97 Z4092 97)⟩,⟨(R u82 Z1000 82),(R (R Z2273 u100 100) u106 106),Z3561,(R u82 Z1000 82)⟩,⟨Z1245,Z2476,Z3808,Z1245⟩,⟨Z1500,(R u127 Z2846 127),Z3931,Z1500⟩⟩⟩,⟨⟨⟨Z303,Z1536,(R Z2909 u128 128),Z3960⟩,⟨(R (R u79 Z774 79) u95 95),Z2057,Z3222,Z4121⟩,⟨(R u82 Z1115 82),Z2333,Z3633,(R u82 Z1115 82)⟩,⟨(R u82 Z1319 82),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3858,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2965,Z4045⟩,⟨Z820,(R Z2191 u59 59),(R u63 Z3269 63),Z4153⟩,⟨Z1187,(R u63 Z2388 63),Z3721,Z1187⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2699 u100 100) u114 114),Z3884,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z585,(R u34 Z1911 34),Z3071,Z4067⟩,⟨Z952,Z2233,Z3341,Z952⟩,⟨Z1217,Z2446,Z3774,Z1217⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2776 u50 50),Z3914,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z671,(R (R Z2010 u99 99) u101 101),(R u127 Z3161 127),(R u97 Z4100 97)⟩,⟨(R u85 Z1053 85),Z2283,Z3578,(R u85 Z1053 85)⟩,⟨(R Z1259 u17 17),(R Z2485 u128 128),Z3817,(R Z1259 u17 17)⟩,⟨Z1504,(R u127 Z2852 127),Z3937,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1514,(R Z2881 u55 55),Z3946⟩,⟨Z723,Z2020,(R u127 Z3166 127),Z4108⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R Z2302 u61 61),Z3595,(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2594,Z3829,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z346 79),Z1542,(R (R Z2933 u59 59) u61 61),Z4025⟩,⟨(R u79 Z806 79),Z2074,(R Z3229 u128 128),Z4128⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z2345,Z3644,(R (R (R Z1153 u21 21) u31 31) u55 55)⟩,⟨(R u82 Z1334 82),Z2655,Z3864,(R u82 Z1334 82)⟩⟩,⟨⟨Z512,Z1751,Z2977,(R u97 Z4052 97)⟩,⟨(R u82 Z906 82),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u63 Z3274 63),Z4158⟩,⟨Z1197,(R u127 Z2411 127),Z3739,Z1197⟩,⟨Z1401,(R (R (R Z2724 u21 21) u55 55) u61 61),Z3900,Z1401⟩⟩,⟨⟨(R Z617 u92 92),Z1965,(R Z3094 u59 59),Z4076⟩,⟨Z970,Z2242,Z3536,Z970⟩,⟨Z1226,(R Z2459 u16 16),Z3791,Z1226⟩,⟨Z1480,(R (R Z2804 u102 102) u114 114),Z3923,Z1480⟩⟩⟩,⟨⟨⟨Z184,Z1528,Z2891,Z3951⟩,⟨(R u79 Z757 79),Z2028,(R Z3200 u61 61),Z4112⟩,⟨(R u18 Z1089 18),(R Z2325 u105 105),Z3615,(R u18 Z1089 18)⟩,⟨Z1288,(R (R Z2616 u55 55) u59 59),Z3833,Z1288⟩⟩,⟨⟨Z389,Z1617,Z2945,Z4035⟩,⟨(R u79 Z810 79),(R Z2088 u33 33),(R u127 Z3255 127),Z4132⟩,⟨(R u85 Z1158 85),Z2371,Z3686,(R u85 Z1158 85)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2671 u50 50),Z3874,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z544 79),(R u34 Z1800 34),Z2992,Z4056⟩,⟨Z917,(R (R Z2221 u99 99) u123 123),Z3327,Z4162⟩,⟨Z1210,(R u127 Z2420 127),Z3759,Z1210⟩,⟨Z1410,(R (R Z2747 u101 101) u113 113),(R u97 Z3905 97),Z1410⟩⟩,⟨⟨Z637,(R Z1983 u55 55),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u97 Z4082 97)⟩,⟨(R u18 Z985 18),(R (R Z2270 u100 100) u106 106),Z3542,(R u18 Z985 18)⟩,⟨Z1232,Z2470,Z3803,Z1232⟩,⟨(R u85 Z1490 85),(R u127 Z2840 127),Z3928,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨Z287,Z1533,Z2904,Z3957⟩,⟨(R u79 Z768 79),Z2045,Z3212,Z4118⟩,⟨(R u85 (R u82 Z1108 82) 85),Z2330,Z3619,(R u85 (R u82 Z1108 82) 85)⟩,⟨(R u18 Z1299 18),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3842,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1631 u16 16) u31 31),(R (R (R Z2962 u105 105) u113 113) u123 123),Z4040⟩,⟨Z815,Z2171,(R u63 Z3266 63),Z4138⟩,⟨(R Z1180 u95 95),(R (R Z2381 u102 102) u106 106),Z3716,(R Z1180 u95 95)⟩,⟨Z1381,Z2691,Z3881,Z1381⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1866,(R (R Z3015 u106 106) u114 114),Z4063⟩,⟨Z937,Z2228,Z3335,Z4166⟩,⟨Z1214,(R u127 (R u79 Z2427 79) 127),Z3763,Z1214⟩,⟨Z1414,Z2762,Z3909,Z1414⟩⟩,⟨⟨Z654,(R (R Z2006 u99 99) u101 101),(R u127 Z3152 127),(R u97 Z4094 97)⟩,⟨(R u82 Z1008 82),(R (R Z2275 u100 100) u106 106),Z3572,(R u82 Z1008 82)⟩,⟨Z1248,Z2479,Z3810,Z1248⟩,⟨Z1501,(R u127 Z2847 127),Z3934,Z1501⟩⟩⟩,⟨⟨⟨Z310,Z1538,(R Z2910 u128 128),Z4019⟩,⟨(R (R u79 Z775 79) u95 95),(R (R Z2058 u100 100) u102 102),(R Z3224 u128 128),Z4122⟩,⟨(R u82 Z1120 82),Z2339,Z3635,(R u82 Z1120 82)⟩,⟨(R u82 Z1322 82),(R (R Z2645 u99 99) u123 123),Z3859,(R u82 Z1322 82)⟩⟩,⟨⟨Z497,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2966,Z4046⟩,⟨Z822,(R Z2193 u59 59),(R u63 Z3270 63),Z4154⟩,⟨Z1188,(R u63 Z2390 63),Z3722,Z1188⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2700,Z3885,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z598,(R u34 Z1916 34),Z3086,Z4068⟩,⟨Z961,Z2235,Z3397,Z961⟩,⟨Z1218,Z2452,Z3784,Z1218⟩,⟨(R (R (R Z1471 u21 21) u31 31) u61 61),(R Z2779 u50 50),Z3915,(R (R (R Z1471 u21 21) u31 31) u61 61)⟩⟩,⟨⟨Z701,Z2011,(R u127 Z3162 127),(R u97 Z4102 97)⟩,⟨(R u85 Z1058 85),Z2294,Z3579,(R u85 Z1058 85)⟩,⟨Z1262,(R Z2486 u128 128),Z3823,Z1262⟩,⟨Z1506,Z2859,Z3938,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1515,(R Z2883 u55 55),(R u97 Z3948 97)⟩,⟨(R u79 Z751 79),Z2021,Z3177,Z4109⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2312,Z3596,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2597,Z3830,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1546,(R (R Z2934 u59 59) u61 61),Z4030⟩,⟨(R u79 Z807 79),Z2076,(R u63 Z3235 63),Z4129⟩,⟨(R (R Z1154 u31 31) u55 55),Z2348,Z3680,(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1337 u92 92),Z2656,Z3866,(R Z1337 u92 92)⟩⟩,⟨⟨Z516,Z1763,Z2978,Z4053⟩,⟨(R u82 Z907 82),(R (R Z2218 u99 99) u105 105),Z3317,Z4159⟩,⟨Z1198,(R u127 Z2414 127),Z3741,Z1198⟩,⟨Z1404,(R (R (R Z2726 u21 21) u55 55) u61 61),Z3901,Z1404⟩⟩,⟨⟨Z618,Z1971,(R Z3096 u59 59),Z4077⟩,⟨(R u18 Z974 18),Z2255,Z3538,(R u18 Z974 18)⟩,⟨Z1227,(R Z2460 u16 16),Z3799,Z1227⟩,⟨(R u85 Z1481 85),(R (R Z2805 u102 102) u114 114),Z3924,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1529,Z2892,Z3952⟩,⟨(R u79 Z759 79),Z2029,(R Z3201 u61 61),Z4113⟩,⟨(R u18 Z1094 18),(R Z2326 u101 101),Z3616,(R u18 Z1094 18)⟩,⟨(R u18 Z1290 18),(R (R Z2619 u55 55) u59 59),Z3835,(R u18 Z1290 18)⟩⟩,⟨⟨Z403,(R Z1628 u31 31),(R (R (R Z2959 u105 105) u113 113) u123 123),(R u97 Z4037 97)⟩,⟨(R u79 Z811 79),(R Z2089 u33 33),(R u127 Z3260 127),Z4135⟩,⟨(R u85 Z1159 85),(R (R Z2376 u102 102) u106 106),Z3697,(R u85 Z1159 85)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2678,Z3875,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z545 79),(R u34 Z1802 34),Z2995,Z4059⟩,⟨Z924,(R (R (R Z2222 u99 99) u105 105) u123 123),Z3328,Z4163⟩,⟨Z1211,(R u127 Z2422 127),Z3760,Z1211⟩,⟨Z1411,Z2753,Z3906,Z1411⟩⟩,⟨⟨Z638,(R Z1984 u55 55),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u97 Z4084 97)⟩,⟨(R u82 Z997 82),(R (R Z2271 u100 100) u106 106),Z3543,(R u82 Z997 82)⟩,⟨Z1233,Z2472,Z3805,Z1233⟩,⟨(R u85 Z1491 85),(R u127 Z2841 127),Z3929,(R u85 Z1491 85)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1534,(R Z2906 u128 128),Z3958⟩,⟨(R (R u79 Z771 79) u95 95),Z2046,Z3220,Z4119⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2331,Z3620,(R u85 (R u82 Z1109 82) 85)⟩,⟨(R u18 Z1303 18),(R (R Z2642 u113 113) u123 123),Z3848,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1646,(R (R Z2963 u105 105) u113 113),Z4041⟩,⟨Z817,Z2172,(R u63 Z3267 63),Z4139⟩,⟨Z1182,Z2382,Z3718,Z1182⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z2696 u100 100) u114 114),Z3882,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨Z565,Z1867,(R (R Z3016 u106 106) u114 114),Z4064⟩,⟨Z948,Z2229,Z3337,Z4167⟩,⟨Z1215,(R u127 (R u79 Z2428 79) 127),Z3764,Z1215⟩,⟨Z1447,Z2767,Z3912,Z1447⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z2007 u99 99) u101 101),(R u127 Z3153 127),(R u97 Z4096 97)⟩,⟨(R u82 Z1009 82),Z2276,Z3574,(R u82 Z1009 82)⟩,⟨Z1254,(R Z2482 u128 128),Z3813,Z1254⟩,⟨Z1502,(R u127 Z2849 127),Z3935,Z1502⟩⟩⟩,⟨⟨⟨Z319,Z1539,(R Z2911 u128 128),(R u97 Z4021 97)⟩,⟨(R (R u79 Z776 79) u95 95),(R (R Z2059 u100 100) u102 102),(R Z3225 u128 128),Z4123⟩,⟨(R u82 Z1121 82),Z2341,Z3637,(R u82 Z1121 82)⟩,⟨(R u82 Z1323 82),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3860,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R Z1656 u95 95) u128 128),Z2968,Z4047⟩,⟨Z823,(R Z2195 u59 59),(R u63 Z3271 63),Z4155⟩,⟨Z1190,(R u63 Z2394 63),Z3724,Z1190⟩,⟨(R (R Z1393 u95 95) u123 123),Z2706,Z3886,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z612 u92 92),(R u34 Z1917 34),Z3089,Z4069⟩,⟨(R (R Z964 u67 67) u81 81),Z2236,Z3488,(R (R Z964 u67 67) u81 81)⟩,⟨Z1222,Z2456,Z3786,Z1222⟩,⟨(R (R (R Z1473 u21 21) u31 31) u61 61),Z2781,Z3916,(R (R (R Z1473 u21 21) u31 31) u61 61)⟩⟩,⟨⟨Z703,Z2013,(R u127 Z3163 127),Z4103⟩,⟨(R u85 Z1064 85),(R Z2297 u61 61),Z3589,(R u85 Z1064 85)⟩,⟨Z1265,Z2499,Z3826,Z1265⟩,⟨Z1508,Z2872,Z3939,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1516,(R Z2884 u55 55),Z3949⟩,⟨(R u79 Z754 79),Z2025,(R Z3198 u61 61),Z4110⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2323 u101 101) u105 105),Z3613,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2598,Z3831,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R Z378 u16 16),Z1551,(R (R Z2935 u59 59) u61 61),Z4033⟩,⟨(R u79 Z808 79),Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4130⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),Z2358,Z3683,(R (R (R Z1155 u21 21) u31 31) u55 55)⟩,⟨Z1341,Z2664,Z3868,Z1341⟩⟩,⟨⟨Z521,Z1765,(R Z2990 u50 50),Z4054⟩,⟨(R u82 Z910 82),(R (R Z2219 u105 105) u123 123),Z3318,Z4160⟩,⟨Z1200,(R u127 Z2416 127),Z3756,Z1200⟩,⟨Z1406,(R u85 Z2730 85),Z3902,Z1406⟩⟩,⟨⟨Z624,(R Z1979 u55 55),Z3111,Z4078⟩,⟨(R u18 Z981 18),Z2256,Z3539,(R u18 Z981 18)⟩,⟨Z1228,(R Z2461 u16 16),Z3800,Z1228⟩,⟨(R u85 Z1482 85),(R u127 Z2834 127),Z3925,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1530,Z2895,Z3955⟩,⟨(R u79 Z761 79),Z2030,Z3209,Z4114⟩,⟨(R u85 (R u82 Z1103 82) 85),(R (R Z2328 u101 101) u105 105),Z3617,(R u85 (R u82 Z1103 82) 85)⟩,⟨(R u18 Z1293 18),(R (R Z2620 u55 55) u59 59),Z3837,(R u18 Z1293 18)⟩⟩,⟨⟨Z404,(R (R Z1629 u16 16) u31 31),(R (R Z2960 u113 113) u123 123),Z4038⟩,⟨(R u79 Z812 79),(R u34 Z2134 34),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4136⟩,⟨Z1162,(R (R Z2377 u102 102) u106 106),Z3703,Z1162⟩,⟨(R (R Z1366 u31 31) u59 59),Z2680,Z3879,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z548,Z1854,Z2998,Z4060⟩,⟨Z935,Z2223,Z3331,Z4164⟩,⟨Z1212,(R u127 (R u79 Z2424 79) 127),Z3761,Z1212⟩,⟨Z1412,Z2755,Z3907,Z1412⟩⟩,⟨⟨(R u79 Z647 79),Z1994,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u97 Z4086 97)⟩,⟨(R u82 Z999 82),(R Z2272 u106 106),Z3553,(R u82 Z999 82)⟩,⟨Z1235,Z2474,Z3806,Z1235⟩,⟨(R Z1496 u95 95),(R u127 Z2843 127),Z3930,(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨Z300,Z1535,(R Z2907 u128 128),Z3959⟩,⟨(R (R u79 Z773 79) u95 95),Z2047,Z3221,Z4120⟩,⟨(R u82 Z1113 82),Z2332,Z3632,(R u82 Z1113 82)⟩,⟨(R u18 Z1306 18),(R (R Z2643 u99 99) u113 113),Z3854,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1653 u92 92) u95 95),(R (R (R Z2964 u105 105) u113 113) u123 123),Z4044⟩,⟨Z819,Z2175,(R u63 Z3268 63),Z4140⟩,⟨Z1184,(R u63 Z2385 63),Z3719,Z1184⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2697 u100 100) u114 114),Z3883,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z575,Z1872,(R (R Z3017 u106 106) u114 114),(R u97 Z4066 97)⟩,⟨Z950,Z2230,Z3339,Z950⟩,⟨Z1216,Z2435,Z3765,Z1216⟩,⟨(R (R (R Z1469 u21 21) u31 31) u61 61),Z2768,Z3913,(R (R (R Z1469 u21 21) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z2009 u99 99),(R u127 Z3154 127),(R u97 Z4098 97)⟩,⟨(R u85 Z1051 85),Z2281,Z3575,(R u85 Z1051 85)⟩,⟨(R Z1256 u17 17),(R Z2484 u128 128),Z3816,(R Z1256 u17 17)⟩,⟨Z1503,(R u127 Z2850 127),Z3936,Z1503⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z1540,Z2912,Z4022⟩,⟨(R u79 Z804 79),(R (R Z2060 u100 100) u102 102),(R Z3226 u128 128),Z4124⟩,⟨Z1129,Z2342,Z3639,Z1129⟩,⟨(R u82 Z1331 82),Z2647,Z3861,(R u82 Z1331 82)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2969,Z4048⟩,⟨Z829,(R Z2196 u59 59),(R u63 Z3272 63),Z4156⟩,⟨Z1191,(R u63 Z2396 63),Z3733,Z1191⟩,⟨Z1395,(R (R Z2721 u55 55) u61 61),Z3895,Z1395⟩⟩,⟨⟨(R Z614 u92 92),Z1958,(R Z3092 u59 59),Z4070⟩,⟨(R (R Z966 u67 67) u81 81),Z2240,Z3495,(R (R Z966 u67 67) u81 81)⟩,⟨Z1223,(R Z2457 u16 16),Z3787,Z1223⟩,⟨(R u85 Z1478 85),Z2794,Z3917,(R u85 Z1478 85)⟩⟩,⟨⟨Z718,Z2016,(R u127 Z3164 127),Z4104⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R Z2299 u61 61),Z3591,(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨Z1268,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827,Z1268⟩,⟨Z1510,Z2877,Z3944,Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
