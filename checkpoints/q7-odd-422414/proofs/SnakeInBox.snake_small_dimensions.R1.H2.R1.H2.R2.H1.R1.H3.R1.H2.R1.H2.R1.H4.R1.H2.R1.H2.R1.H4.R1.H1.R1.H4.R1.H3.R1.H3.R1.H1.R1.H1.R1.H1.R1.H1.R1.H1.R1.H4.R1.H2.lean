import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446953) (lf 121510733373595) (lf 3293509)) (node (lf 113811198828687) (lf 66524816023577) (lf 66527500755017) (lf 3441023)) (node (lf 50031738740763) (lf 118211393151111) (lf 111830139851395719213236274) (lf 105563719991326)) (node (lf 56628540153895) (lf 14027448525) (lf 1007735) (lf 13825065018))) (node (node (lf 13355786375) (lf 1466419) (lf 14832853149) (lf 3244381)) (node (lf 1204243) (lf 32439015923739) (lf 59930564976683) (lf 119856431841296)) (node (lf 10537361557) (lf 58829979639883) (lf 68727597867061) (lf 1335354)) (node (lf 7046832169) (lf 118211795902611) (lf 3293443) (lf 133053792796736))) (node (node (lf 5033517067) (lf 16443154611) (lf 63229100089443) (lf 3441003)) (node (lf 954862087519248530) (lf 4362592311) (lf 139104127639757) (lf 113259898847256)) (node (lf 10671538318) (lf 14027432139) (lf 66528440393833) (lf 16643981347)) (node (lf 58827831894059) (lf 16443416787) (lf 3326245) (lf 131955220676686))) (node (node (lf 25840603766799) (lf 100617327796375) (lf 13208400238713586335814) (lf 3408249)) (node (lf 118209782210711) (lf 614467) (lf 1974385) (lf 105563585773596)) (node (lf 811043) (lf 12322848423588720623630) (lf 8255266907) (lf 138550143057966)) (node (lf 11142112669538808283150) (lf 2040021) (lf 3391803) (lf 133055537627226)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 106114751783081) (lf 120960977617050) (lf 3342667)) (node (lf 1187857) (lf 106115288719529) (lf 66528037642281) (lf 83572547584016)) (node (lf 87421711769739) (lf 1646665) (lf 133605898215603) (lf 119857371365406)) (node (lf 100617059377319) (lf 16174948557) (lf 974911) (lf 15704342586))) (node (node (lf 11208417415) (lf 63225878470707) (lf 16980353237) (lf 3309923)) (node (lf 10134659219) (lf 94905178124557991190806554) (lf 13355992207350703931434) (lf 133050571571216)) (node (lf 1302559) (lf 129207314784459) (lf 139104664576213) (lf 1753123)) (node (lf 15637749927) (lf 133605092909203) (lf 3449251) (lf 1753155))) (node (node (lf 13624270987) (lf 2007221) (lf 133606435250403) (lf 3375473)) (node (lf 30238650327047) (lf 4228341807) (lf 1135037413930401964) (lf 126454038577176)) (node (lf 4362330141) (lf 14832771277) (lf 13872528070710259515448) (lf 11677417518)) (node (lf 1417261) (lf 16443482325) (lf 3408175) (lf 14631485530))) (node (node (lf 43433863667727) (lf 828762948696850582) (lf 15638257891) (lf 3539321)) (node (lf 1253401) (lf 11953940565911115726914) (lf 13577380161132188991568) (lf 119857237147676)) (node (lf 1859747) (lf 114912858267791) (lf 114852675792889672658419804) (lf 113261912113206)) (node (lf 11745419407) (lf 2039961) (lf 3522875) (lf 16241279077)))) (node (node (node (lf 1105927) (lf 132503030849681) (lf 68725718605909) (lf 3490127)) (node (lf 114908697059465) (lf 136901614297241) (lf 136905372803241) (lf 10939924496)) (node (lf 120407194820755) (lf 1646791) (lf 1099011914909499570) (lf 133051511095326)) (node (lf 127005875364007) (lf 16174948497) (lf 8658067569) (lf 16912449594))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 16980353181) (lf 3424615)) (node (lf 12013723795) (lf 16980123821) (lf 1941613) (lf 86871619387416)) (node (lf 52228882915343) (lf 120410416439435) (lf 1135043461982617780) (lf 1335397)) (node (lf 12416524425) (lf 1089988771796639890) (lf 3383707) (lf 16107044931))) (node (node (lf 86321394720907) (lf 65424633258023) (lf 827491) (lf 3482023)) (node (lf 118208171548823) (lf 4228243487) (lf 1974447) (lf 136349643374616)) (node (lf 1946361873) (lf 14832738445) (lf 136905574121656) (lf 14362722350)) (node (lf 1417357) (lf 118211594469526) (lf 3522863) (lf 16107880560))) (node (node (lf 113809185431687) (lf 35737953558581) (lf 15504007335) (lf 3391869)) (node (lf 12416393353) (lf 14228750536) (lf 16175177937) (lf 131951865233436)) (node (lf 1482915) (lf 13893197967) (lf 16980549869) (lf 126456051843126)) (node (lf 62125695688749) (lf 51133398278219) (lf 3375425) (lf 133056342933606)))) (node (node (node (lf 4765048839) (lf 132504104607913) (lf 12839352759550854397980) (lf 3391835)) (node (lf 7674638247921714299016) (lf 136902151184553) (lf 1117020816129196200) (lf 105562780467216)) (node (lf 981871590655615114) (lf 1908937) (lf 66528306159701) (lf 11678277678)) (node (lf 8486322021408760414342) (lf 12470404363979179180050) (lf 8657969217) (lf 119859653066816))) (node (node (lf 900812294115631238) (lf 1482805) (lf 6375989279) (lf 3178857)) (node (lf 14161436819) (lf 105565197271196) (lf 68726792478765) (lf 100065759117336)) (node (lf 87421510402190) (lf 1679437) (lf 7986896999) (lf 15704809578)) (node (lf 1400875) (lf 7852433491) (lf 3522847) (lf 14362984526))) (node (node (lf 112711552868493) (lf 93696104730989123407757334) (lf 1892455) (lf 3424627)) (node (lf 118208171532435) (lf 11806492703664705568816) (lf 1892559) (lf 10940022812)) (node (lf 1297071879068254224) (lf 43435743043599) (lf 8389615675) (lf 128654538260526)) (node (lf 34637770743847) (lf 2040023) (lf 3424567) (lf 14630559834))) (node (node (lf 113810124955787) (lf 66524279136297) (lf 1908841) (lf 3539325)) (node (lf 50029859676187) (lf 12027628456416746422278) (lf 1085497268139327664) (lf 10940039198)) (node (lf 98967590600866) (lf 62127843434573) (lf 1056891) (lf 136351656640566)) (node (lf 35737416622097) (lf 104576584825608357357961242) (lf 3547567) (lf 133056611369066))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 62125695639569) (lf 120410684874907) (lf 3342661)) (node (lf 7600842263877932630150) (lf 66524279021593) (lf 66527500754985) (lf 3473791)) (node (lf 50031738707987) (lf 127008023044231) (lf 111830139851395168316571698) (lf 10603749406)) (node (lf 30239724199943) (lf 14027448521) (lf 1007711) (lf 1753146))) (node (node (lf 10134610055) (lf 32439284441139) (lf 139103053766869) (lf 3318163)) (node (lf 1812127763) (lf 11585104751532957909034) (lf 13355992207901063921738) (lf 126453501706256)) (node (lf 14832345237) (lf 99739700883462732043010058) (lf 112434676557187076642734132) (lf 12886237248)) (node (lf 7046897705) (lf 133605361361107) (lf 3326211) (lf 136352327729216))) (node (node (lf 9597722763) (lf 1515701) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 1237015) (lf 4362592303) (lf 139104396091597) (lf 14362542104)) (node (lf 87421510402190) (lf 14832738507) (lf 66528306077753) (lf 16644333688)) (node (lf 96218878664843) (lf 1810645) (lf 3309863) (lf 133054732320846))) (node (node (lf 43432789811215) (lf 828762948696850582) (lf 13208400238713586335782) (lf 3424633)) (node (lf 118209782145159) (lf 680003) (lf 62129722695761) (lf 10469531676)) (node (lf 1368227) (lf 12322848423588720590862) (lf 8255266875) (lf 12214288438)) (node (lf 97318524477583) (lf 1745049) (lf 3440955) (lf 136354072559706)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 120960977551514) (lf 3359055)) (node (lf 5435957263) (lf 106115288719513) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 120407194837147) (lf 5436416071) (lf 134156727894226) (lf 126454441230366)) (node (lf 100616656707719) (lf 14027432081) (lf 778303) (lf 16107044922))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 14832803997) (lf 3342691)) (node (lf 10403094675) (lf 12953493661) (lf 15906726115) (lf 136349106503696)) (node (lf 2080595991) (lf 120410282221707) (lf 139104664576181) (lf 1753251)) (node (lf 12416589993) (lf 133605361344659) (lf 3482023) (lf 14630469699))) (node (node (lf 11476885643) (lf 1499191) (lf 128658297348258) (lf 3408241)) (node (lf 87421443301523) (lf 4228341791) (lf 1974507) (lf 128653061865496)) (node (lf 2080579601) (lf 15906513101) (lf 13872528070710259417144) (lf 105564793733166)) (node (lf 1417387) (lf 14430134471) (lf 3440943) (lf 1753189))) (node (node (lf 87420906365067) (lf 101167352037526) (lf 15638257831) (lf 3187075)) (node (lf 3825410071) (lf 1679561) (lf 13577380161132188991536) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 14027448463) (lf 14020102025499227619436) (lf 14362787894)) (node (lf 792729753094504590) (lf 1117010369560772760) (lf 3211583) (lf 16643981413)))) (node (node (node (lf 1543626759) (lf 106114751766673) (lf 68725718605901) (lf 3293523)) (node (lf 114910844559503) (lf 106115288703129) (lf 132506789159081) (lf 95667175669776)) (node (lf 120407194820747) (lf 13490512009) (lf 133605831098546) (lf 136350046027806)) (node (lf 127005875298439) (lf 8855378520966094717072) (lf 8658067521) (lf 12885450816))) (node (node (lf 92919001391241) (lf 819754100241744018) (lf 9298154428528259072156) (lf 3457383)) (node (lf 14161207443) (lf 16980123805) (lf 68727060930667) (lf 10200834072)) (node (lf 52228882882575) (lf 129207314768011) (lf 8121147507) (lf 15435874339)) (node (lf 15637881001) (lf 1089990970819895442) (lf 3408159) (lf 16241279043))) (node (node (lf 95117487743115) (lf 65424633159703) (lf 860261) (lf 3539313)) (node (lf 100615582834823) (lf 96111964126363120197550110) (lf 1925351) (lf 138548666662936)) (node (lf 4362313753) (lf 8707854109071898132620) (lf 8389615731) (lf 119858445107246)) (node (lf 1941677) (lf 1761493) (lf 3162419) (lf 16242098290))) (node (node (lf 96217938927759) (lf 66524279136309) (lf 127008828350631) (lf 3416479)) (node (lf 828746454143238280) (lf 1630279) (lf 16175145137) (lf 133051376877596)) (node (lf 1417385) (lf 13893165199) (lf 16980549853) (lf 128655075131446)) (node (lf 35737416622121) (lf 52232909905947) (lf 3408193) (lf 136354877866086)))) (node (node (node (lf 9597689991) (lf 132504104607889) (lf 14832853205) (lf 3473755)) (node (lf 936845489248256140) (lf 136902151184537) (lf 1117024664621220008) (lf 9664225296)) (node (lf 981870491076804746) (lf 1646729) (lf 68727329415221) (lf 12214255651)) (node (lf 8486322024707295297670) (lf 12470512450370236071954) (lf 3162371) (lf 126456722931776))) (node (node (lf 900812294652502150) (lf 7852204085) (lf 1810641) (lf 3309929)) (node (lf 7748434236364146507923) (lf 138551351476396) (lf 59930564993069) (lf 10201022488)) (node (lf 87421510402190) (lf 6241755211) (lf 7986896951) (lf 16107462768)) (node (lf 32438747504683) (lf 7852499029) (lf 3326241) (lf 119860592590926))) (node (node (lf 918828891648401546) (lf 93696104730988573316399126) (lf 65427989127267) (lf 3342709)) (node (lf 118209782145171) (lf 12953526449) (lf 1892527) (lf 95667980976156)) (node (lf 319523) (lf 52232104534031) (lf 8255332459) (lf 131953073193006)) (node (lf 11142112670088899674150) (lf 1761433) (lf 3473719) (lf 126458467762266))) (node (node (lf 113811198697611) (lf 66524279136281) (lf 66528037642343) (lf 3359103)) (node (lf 32437539397651) (lf 12027736542807803314182) (lf 1990771) (lf 95668115193886)) (node (lf 1368103) (lf 62127843434569) (lf 1056887) (lf 138550679928886)) (node (lf 62126769446959) (lf 104576584825608357357895706) (lf 3178821) (lf 136355146301546))))) (node (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 120960977617098) (lf 3211591)) (node (lf 7600842271574581174410) (lf 106115288719541) (lf 57731273269289) (lf 3506559)) (node (lf 50031738707979) (lf 1035941177416278150) (lf 134706483716307) (lf 113260301500446)) (node (lf 56628540203047) (lf 16174948559) (lf 1007679) (lf 14630469690))) (node (node (lf 11208351879) (lf 63225878454323) (lf 139103053766861) (lf 3514795)) (node (lf 3422773267) (lf 11585104751532957909018) (lf 13355992207901063921706) (lf 128652524994576)) (node (lf 14832345229) (lf 120410416455883) (lf 139104933028083) (lf 1335363)) (node (lf 11879653543) (lf 133605361377491) (lf 3350935) (lf 138551351017536))) (node (node (lf 10403029131) (lf 16443187381) (lf 106994141352965631956762658) (lf 3506539)) (node (lf 30238650343447) (lf 4362592287) (lf 139104127393965) (lf 119856968712216)) (node (lf 2080612377) (lf 15906480331) (lf 13872528070710259515496) (lf 16912769148)) (node (lf 783720904639398026) (lf 2007253) (lf 3326247) (lf 136353267253326))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 13208400238713586106406) (lf 3449251)) (node (lf 7895918115861830975622) (lf 811075) (lf 70926084186193) (lf 113260167282716)) (node (lf 1400995) (lf 12322848423038629232654) (lf 8255135803) (lf 105565330604086)) (node (lf 11879702695) (lf 2040009) (lf 3473723) (lf 138553095848026)))) (node (node (node (lf 1335443) (lf 106114751783057) (lf 120410617757850) (lf 3408207)) (node (lf 114908697059469) (lf 136902151184567) (lf 108807751488355205353373736) (lf 86871082516496)) (node (lf 120407060603027) (lf 7047028807) (lf 134156727894194) (lf 128653464518686)) (node (lf 127005875314855) (lf 16174948553) (lf 14093889000144529768510) (lf 16241279034))) (node (node (lf 13356032135) (lf 100617462112403) (lf 16980353229) (lf 3359079)) (node (lf 12013707411) (lf 16980123829) (lf 15772442827) (lf 138548129792016)) (node (lf 6375596059) (lf 129206375243915) (lf 1117027414004367540) (lf 14630469667)) (node (lf 11879653513) (lf 1089990970954121427) (lf 3514795) (lf 15435874371))) (node (node (lf 13624369291) (lf 31339772796967) (lf 133056343859362) (lf 3441009)) (node (lf 87421443301511) (lf 4228309039) (lf 1974503) (lf 131951596797976)) (node (lf 4362330137) (lf 14027432077) (lf 16712114361) (lf 11677491246)) (node (lf 1450157) (lf 14430134423) (lf 3457327) (lf 15436791910))) (node (node (lf 113809185431691) (lf 100617260679318) (lf 128108608413863) (lf 3219847)) (node (lf 10268893333) (lf 1745097) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 1384611) (lf 13893198023) (lf 14020102025499227619420) (lf 119858981978166)) (node (lf 1450033) (lf 1794139) (lf 3309887) (lf 128658296356966)))) (node (node (node (lf 4764852231) (lf 132504104607917) (lf 68725718605853) (lf 3342675)) (node (lf 792713258540826760) (lf 136902151184565) (lf 1117024664621465800) (lf 100065222246416)) (node (lf 711654513434574986) (lf 1712329) (lf 2007157) (lf 138549069316126)) (node (lf 8486322024707362447522) (lf 1728595) (lf 8658034801) (lf 113262583201856))) (node (node (lf 110512261177481) (lf 1089971177462849698) (lf 6376087631) (lf 3506535)) (node (lf 12013756563) (lf 16980025501) (lf 62129722712109) (lf 10939990040)) (node (lf 86441664369572064459407374) (lf 1053955576194228362) (lf 8121147495) (lf 15436374118)) (node (lf 15637749897) (lf 1744981) (lf 3473695) (lf 16643981379))) (node (node (lf 112710479093899) (lf 93696104730989123407855654) (lf 893029) (lf 3359091)) (node (lf 118209782161559) (lf 1581121) (lf 1925327) (lf 86871887822876)) (node (lf 4362313745) (lf 1695823) (lf 8389615723) (lf 11677769774)) (node (lf 15906218125) (lf 14430150809) (lf 3359031) (lf 16644751480))) (node (node (lf 113810124972175) (lf 35737953558553) (lf 15503777959) (lf 3441021)) (node (lf 1269787) (lf 56630151028807) (lf 16174948529) (lf 136349911810076)) (node (lf 1482921) (lf 936862535504150670) (lf 16980484317) (lf 131953610063926)) (node (lf 26941189333009) (lf 52232909840411) (lf 3473729) (lf 138553901154406)))) (node (node (node (lf 10134560903) (lf 7084346957107568115856) (lf 14832853197) (lf 3490139)) (node (lf 936845489248256136) (lf 9150418326558640242840) (lf 1925227) (lf 113259361976336)) (node (lf 981871590588432522) (lf 15638012041) (lf 64329148440629) (lf 12215148598)) (node (lf 1384489) (lf 120410953392339) (lf 3187075) (lf 128655746220096))) (node (node (lf 1812062219) (lf 12416622771) (lf 1802448) (lf 3359083)) (node (lf 86321931657363) (lf 138550546104476) (lf 68727060930637) (lf 105563317338136)) (node (lf 10671571094) (lf 7315497035) (lf 7986798647) (lf 16241279011)) (node (lf 58827831877675) (lf 1745107) (lf 3178789) (lf 126457662455886))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 57731273482279) (lf 3252619)) (node (lf 100615985488007) (lf 12953518256) (lf 1695919) (lf 100066027552796)) (node (lf 352291) (lf 52232104501263) (lf 8255332443) (lf 133052584837166)) (node (lf 11142112670088899674126) (lf 16711868617) (lf 3522871) (lf 128657491050586))) (node (node (lf 96217938911367) (lf 66524816023605) (lf 62129454243913) (lf 3383707)) (node (lf 32437539397643) (lf 118211393167559) (lf 111830139851395719213367378) (lf 100066161770526)) (node (lf 30239724216359) (lf 62127843434513) (lf 1056863) (lf 12885426234)) (node (lf 62125695688721) (lf 104576584825607806998102042) (lf 3195205) (lf 138554169589866))))) (node (node (node (node (node (lf 1335431) (lf 138554706460786) (lf 1335431) (lf 1335431)) (lf 106114751783085) (lf 990912328639266970) (lf 3342663)) (node (lf 7600842271574581174406) (lf 101717107974297) (lf 66528037642313) (lf 3539327)) (node (lf 87421711769747) (lf 1035945575462789254) (lf 134706483585203) (lf 14362591262)) (node (lf 88858040197222780681601030) (lf 14027448465) (lf 974943) (lf 15435874362))) (node (node (lf 13355835527) (lf 32439284424723) (lf 139103053766813) (lf 3162467)) (node (lf 5570256915) (lf 11585104751532957843482) (lf 13355992207901063725098) (lf 131951059927056)) (node (lf 990878240020267148) (lf 113813212455051) (lf 136905641320629) (lf 13825761358)) (node (lf 12416524455) (lf 120410953375891) (lf 3416479) (lf 13825065027))) (node (node (lf 10403045515) (lf 1482901) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 30238247673863) (lf 4228341815) (lf 1080994218401956012) (lf 10201374744)) (node (lf 2080612369) (lf 13758980237) (lf 113643749955258445950943288) (lf 100067235512366)) (node (lf 1053936882281627786) (lf 1745045) (lf 3359023) (lf 138552290541646))) (node (node (lf 43433863536647) (lf 101167352135830) (lf 13208400238163494748198) (lf 3473785)) (node (lf 7896026202252887867526) (lf 696393) (lf 62129454063665) (lf 14362574876)) (node (lf 1466531) (lf 14027448523) (lf 2072701) (lf 12214362166)) (node (lf 11879702671) (lf 1646745) (lf 3506491) (lf 15435874405)))) (node (node (node (lf 89070240874630) (lf 132504104607919) (lf 1810525) (lf 3457359)) (node (lf 97316511015049) (lf 101717107875993) (lf 136905372803303) (lf 9663963152)) (node (lf 120407060603019) (lf 14027399367) (lf 134156727763122) (lf 131951999451166)) (node (lf 100617059360903) (lf 14027399313) (lf 8658067577) (lf 16643981370))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 14832738461) (lf 3408231)) (node (lf 10403111059) (lf 12953428125) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 17044242358287) (lf 129207314800843) (lf 1135041812513849524) (lf 14631067738)) (node (lf 15637815465) (lf 981902380739747986) (lf 3547567) (lf 15704342595))) (node (node (lf 7453250302387237781643) (lf 31339772796951) (lf 133056612294818) (lf 3457393)) (node (lf 100615985504407) (lf 4228309023) (lf 1974479) (lf 133051108442136)) (node (lf 4362330129) (lf 15906611405) (lf 16712016057) (lf 113261375242286)) (node (lf 15906250925) (lf 14430036119) (lf 3506479) (lf 15705227370))) (node (node (lf 87420906365063) (lf 1515577) (lf 15504007367) (lf 3375485)) (node (lf 12416393367) (lf 1745101) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 1417379) (lf 113813078204559) (lf 14020102025499227553884) (lf 12214640694)) (node (lf 35737416622125) (lf 52233044189267) (lf 3350935) (lf 131956831289446)))) (node (node (node (lf 4764917767) (lf 106114751733905) (lf 68725718491165) (lf 3359067)) (node (lf 936828446616682632) (lf 106115288604825) (lf 1080992019110232232) (lf 9664151568)) (node (lf 981871590655615122) (lf 14027399305) (lf 68727597867123) (lf 11677319203)) (node (lf 8486285992611741450374) (lf 63228026200147) (lf 8658034753) (lf 14362869824))) (node (node (lf 900803498022609030) (lf 1089970077883973778) (lf 6376087583) (lf 3539303)) (node (lf 14161240211) (lf 16979959965) (lf 68726792478797) (lf 95667712540696)) (node (lf 87421577519247) (lf 1053962173263995018) (lf 8121147447) (lf 15704342563)) (node (lf 8560118009301034123400) (lf 6241820755) (lf 3490079) (lf 16912449603))) (node (node (lf 95118293082253) (lf 93696104730989123407855638) (lf 958565) (lf 3391859)) (node (lf 100615985488019) (lf 8657575985) (lf 1925295) (lf 10469269532)) (node (lf 4362280977) (lf 44535523139655) (lf 8389615707) (lf 126455514972206)) (node (lf 1433647) (lf 1761481) (lf 3408183) (lf 16913186940))) (node (node (lf 96217938911371) (lf 66524816023607) (lf 1044962122311188646) (lf 3473789)) (node (lf 32437673631771) (lf 56630151012359) (lf 132507057660081) (lf 138548935098396)) (node (lf 1482925) (lf 1712209) (lf 139104597410012) (lf 133053121708086)) (node (lf 62125695688745) (lf 104576584825608357357961290) (lf 3522881) (lf 131957099724906)))) (node (node (node (lf 11208302727) (lf 8855234388183685070992) (lf 16980353243) (lf 3539291)) (node (lf 936845489248239752) (lf 9150449853405299277976) (lf 59930565173291) (lf 14362476560)) (node (lf 1286173) (lf 1663051) (lf 68727597867093) (lf 475171)) (node (lf 3825541159) (lf 133605092925651) (lf 3195139) (lf 131954281152576))) (node (node (lf 5033385995) (lf 1482931) (lf 1859683) (lf 3391851)) (node (lf 954862087250813074) (lf 4362592315) (lf 68727060930605) (lf 10201096216)) (node (lf 10671571086) (lf 7315628109) (lf 2039929) (lf 16241680498)) (node (lf 32438747488267) (lf 14832804051) (lf 3309861) (lf 128656685744206))) (node (node (lf 1171471) (lf 101717107859607) (lf 57731273252903) (lf 3375481)) (node (lf 118208171532423) (lf 581699) (lf 1080992568866095278) (lf 10469457948)) (node (lf 417827) (lf 12322848423588720623686) (lf 8255332411) (lf 136351119769646)) (node (lf 11142112670088899641358) (lf 14430052505) (lf 3359035) (lf 131956025983066))) (node (node (lf 113810124955783) (lf 66524816023593) (lf 62129454243881) (lf 3408255)) (node (lf 50031738724379) (lf 127008023109831) (lf 111830139851395719213367346) (lf 10603675678)) (node (lf 56628003282983) (lf 62127843385361) (lf 1056831) (lf 548922)) (node (lf 62125695672337) (lf 121510733439131) (lf 3227973) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202e0fe82050e95 0x202c34981fb0d31 0x203618a82f09017 0x13ba407c53508c1) (w 0x19f431648119016 0x205633285ca9027 0x17da40bc67d0be1 0x199433145f78b5e)) (q (w 0x198c332864c9033 0xf7e1ef82f09037 0x197c40ec67d0b8d 0xb0c1608746903f) (w 0x11ec29a85449043 0x16c433d858c9047 0x209e33e867a904b 0x1184414c8130cbd))) (q (q (w 0x20ae29a847b1046 0x502416c67d0bbd 0x16ac319482f81a2 0x209e413865e9063) (w 0x14d4419c8230b1a 0x205e40b85c6906b 0x203241bc32f0809 0x19f432448398682)) (q (w 0x16e241ec67b1077 0x6140ed45b98b5e 0x210640e8648907f 0x9b2342c6850b19) (w 0x158c3c2484382f6 0xb043b148458ac2 0x14d43e64847857e 0x14dc3b548498faa)))) (q (q (q (w 0x14dc3b8484b8faa 0x14f43f9484d8a6a 0x2042426c84d0ef2 0x7040ee481188f6) (w 0xb0c15f8748909f 0x16f433585d290a3 0x50a115c16b0456 0x9dc12a45d381c2)) (q (w 0x916122853090a7 0x76c42ac81705b1 0x216616481fb10af 0x216e2c785210ad5) (w 0x21760fb848909d5 0x217e2a5881b09d5 0x163c430c4b308f6 0x8f411948638a6a))) (q (q (w 0x219e1de883890cb 0x21a62058409087a 0xba4310865d0bfd 0xa4c0bc44198832) (w 0x1886068813c8bff 0x4f406780d10ed5 0x21ae395800e8cbb 0x21b63a380810ed1)) (q (w 0x1c74437c077001d 0x16c433748718e8e 0x1c04159871490e7 0x183e328860e90eb) (w 0x184243bc21905b9 0x21e62e786118c4a 0x17ca43dc5a90bb1 0x1bfa43ec6710ce6))))) (q (q (q (q (w 0x19f430b487f858e 0x1e142ab87909103 0x22162d685e69107 0x16cc443c6730bc1) (w 0x2216442861c9113 0x19ba397c72f001d 0x1d14007488b9102 0x223e391800e911b)) (q (w 0xaf2448c721001d 0x225616e8893839a 0xba444bc5a50c05 0xe0c17848998b82) (w 0x2276340858c9137 0x10b444fc3810879 0x22861f383e305e2 0x228e216842905e1))) (q (q (w 0x102a2ffc2970bfd 0xf7a452c425064a 0x10d43e443d587aa 0x229e45087b887bf) (w 0x1732454c41f10d1 0x17d40ef88ab8b56 0x22be40e866e915b 0x22c62d885c703bd)) (q (w 0x45a459c26f04b1 0x1d2a08bc1190012 0xbc208cc79509ba 0x22de3ca88b58702) (w 0x22e63dc84390e0d 0x44445dc113001d 0x10d439587c9117b 0x230633e85d4917f)))) (q (q (q (w 0x1012461c2210549 0x231620f843d1072 0x14b4463c34b0aed 0x16bc32948c985e2) (w 0xb2c38048cb89de 0x1c7400748cd857e 0x233e32886828e3b 0x17360ef858d0b9a)) (q (w 0x234614580cf01e5 0x77c469c5af0ba1 0x1dac13b87d491ab 0x109417848d78f2e) (w 0x23663398670884b 0x4fa46dc5ad0b6d 0x22843bd48dd80f2 0x81c0bc48df8ed2))) (q (q (w 0x238e3a2876111c3 0x16dc0ef85ad0b9d 0x16de2a9856c8b5b 0x173e47182090ec1) (w 0xba2471c72b02f1 0x1d140bc45fb8bf6 0x1e4415881788e8b 0x1c8614982970e42)) (q (w 0x23961ed83e91095 0x239e37e85370e25 0x16960b585a50b81 0x4f22e0c3310815) (w 0x82447048e98196 0x23ae03c888e91c3 0x23b603c80770e9d 0x23be0b1816704d9)))))) (q (q (q (q (q (w 0x1e52478c0770285 0x2d400748eb91d6 0x50409e8267008e 0x221c2eb48f381c2) (w 0x96c47bc2a511eb 0x23ee292850c91f3 0x21ba439c8730c15 0x21be09e813f01b2)) (q (w 0x182a47ec1110279 0x19cc30c48ff8cfa 0x1f542c787d68c33 0x240e2c787149203) (w 0x24162c9858f0f45 0x1e8a483c5970fa9 0x10f2484c5950b32 0x20542ec490b8712))) (q (q (w 0x24361a1843c902b 0x243e0b1816704c9 0x794488c23f04c9 0x1f72489c90f11c2) (w 0x211642287890aca 0xd0c20e8117009d 0x1bec1658748922b 0xb4416486fe922f)) (q (w 0x238248bc9171233 0x243e48781911222 0x2ae05581210181 0x234409e83c7048e) (w 0x10e437d48d1819e 0x10dc3e449118e9e 0xcc4202491b8e0e 0x1c0416186fa923b)))) (q (q (q (w 0xb14168874a923f 0x10dc3f1491f923e 0x10e43e249218e26 0x1c6400749238e26) (w 0x249e477800e924b 0x65a494c727001d 0x16ac327492b82c6 0x24b633e863c8c9f)) (q (w 0x206c2a5492f8cbe 0xa9a499c4e91263 0xa9a49ac5b10bbe 0x5dc14e49378382) (w 0x199432c493982e6 0x18f249dc5e30cb3 0x19f432a463d9076 0x87249ec5f10cab))) (q (q (w 0xc04017421d8356 0x24fe06c813c805f 0x19224a0c92d0cdd 0x19cc2eb49438caa) (w 0x90c15e49458cae 0x252632f854a928f 0x252e06f80d9001d 0x15f4259847b1265)) (q (w 0x2bc06f88ba9267 0x198245dc141027e 0x36447e494d91b2 0x253e460866e91fb) (w 0x42de866b0b35 0x145c389495182d6 0x195e339865692a7 0x95a4aac6550cbd))))) (q (q (q (q (w 0x162c2c184ff128a 0x2566061813c92af 0x4444adc0d70279 0x96a4afc86b12bb) (w 0x162c2c184ff128a 0x254e4a98714928b 0x166e2ce859b0001 0x95a2cec10b027d)) (q (w 0x197c11085b10baa 0x258e46c864a92c3 0x17224b2c5170a01 0x25a62f089678ce6) (w 0x25ae13a82770da1 0x25b63c781c10ebd 0x25be01180af001d 0x162c2c182290551))) (q (q (w 0x25ce0c281e092e3 0x25c42d7c5af0bd1 0x37c0a049758cf2 0x25e60c2846692ef) (w 0x19ba226c1690899 0x25f6152897b905a 0x152a4bfc07f0281 0x20ec305498188f6)) (q (w 0x20ee28a85768c17 0x952498c93109dd 0x9ec361498391ea 0x261e1148502930b) (w 0x109240fc81f0a95 0x109620284238846 0x14b24c4c58b12e5 0x23d4151498b878a)))) (q (q (q (w 0x19463288642931b 0x2646254898f8bca 0x264e2bb82490a59 0x129a4cac2290549) (w 0x263c15349978382 0x19cc31f4999894e 0x12924cec5d71337 0x131a4c7c2a7131e)) (q (w 0x32c00744f789ee 0x16bc151499f819a 0x210642081dc9343 0x4f231fc9670c7d) (w 0x145c3e3496781ea 0x1fc04089249347 0x269e18d809e934b 0x7ec3ad81f90d4d))) (q (q (w 0x15f44c049a983ae 0x12cc2b749ab8b0e 0x2dc089888e935b 0x14324d7c4050816) (w 0x9ec3d149b18a62 0x137426c819a9367 0x26de1e982f0936b 0xe9c4dcc3d105fa)) (q (w 0x1e641988325001e 0x1e624ddc701086e 0x1c0444784370662 0x4f24dec0e101b6) (w 0x1e6407089bf917a 0x270621c84350e02 0x270e3cb87230f2a 0x271602680b7001d))))))) (q (q (q (q (q (q (w 0xf5c4dc83bd05e1 0xdbc4e283d0938f 0x26f44dd8141027a 0xdbe3cb87231386) (w 0xd0c4ddc8390879 0xef41eb82f1137b 0xa43cb802d07a2 0x504380436f86de)) (q (w 0x271618a88b69387 0x941b7835506ea 0x1e5c01683d1077a 0x10e44e149c98052) (w 0x27244e6c7951397 0x10324e4c0250052 0x12cc27649cf874a 0x1e5c39189c093a3))) (q (q (w 0x199431849c19392 0x2756070813c93a7 0x69c13349d78f2e 0x20405a89d99256) (w 0x504070879511d6 0x27241e882ff13ae 0x1e5c07089c10f2a 0x2dc475814093af)) (q (w 0x3844e089c913ae 0x13640cb49db8f2e 0x20405c8267034e 0x275c4ed814311d6) (w 0x27243cb872301c2 0xbc24ebc9c10f2a 0x277620e89db87ae 0xdd24efc39d0816)))) (q (q (q (w 0x27144ef80470796 0x1e541d3839d111e 0xdd417e82f093bf 0x103448e8047083a) (w 0x278620e82f085fb 0x26e44f1c41d0879 0xf4c17e800f01b6 0x27961e989c485fb)) (q (w 0x10dc3cc89df05fa 0x27043ca89d70e02 0x1e5c391836f1392 0xdbe20d840485fb) (w 0x2706014802d07a1 0xc544e4c3c305e1 0x13740cd49d78692 0x9401683748337))) (q (q (w 0x279e01288ba93bf 0x23ae3ca807f11d5 0x66a4f4c3d30f2d 0x1e544e284d913be) (w 0x66e4f482fd0e46 0x1c044f489dd135d 0x66c21a87990872 0x1c043cc89e70f2e)) (q (w 0x1c8c0cd8439086a 0xc44182419b8f2e 0x66c23a836d13bb 0xc94178402d805a) (w 0x1c0421c879507a6 0x1e5c1d383d101b2 0x1e52016c02d0336 0x1e6421a836d936a))))) (q (q (q (q (w 0x1c8c00782fd005a 0x1e5a016c79707ae 0xcac4db49b587ae 0x26d43cb84350f32) (w 0x1c8c1b6819b005a 0x219c4e0402d85fa 0xdb6016819b0f2e 0x76c231849f09d5)) (q (w 0x171c316864d10cf 0x197c33185b10b52 0x9ec23d880b1356 0xd1c35e87a30132) (w 0x6944e383db07b2 0x1e6c0ca879f0f3a 0x46426e84cf09aa 0x15f41aa836d09b2))) (q (q (w 0x5ec391858b0b0e 0x66c17e87650f2e 0xb400f8029004a 0x1c0445d8798803f) (w 0x7c3ca8439086a 0x1c8c3cb802d004a 0x1e6421b89c2803f 0x2661e989da805b)) (q (w 0x9bc13d826b0ec9 0x65618083d08233 0x100c19289b90f2d 0x1c02016c9cd005a) (w 0xb421c819b8276 0x223c18d802e85fb 0xcc41ce83a705e2 0xc9400f89b9064a)))) (q (q (q (w 0xbc217ec2fd0f2a 0x18b61de836d87ca 0x66a17ec2fd0f2d 0xb417e8799086e) (w 0x13aa0cdc371005b 0xa7a17ec56f12c6 0x15dc3d248bb82e6 0x4f24dac5150a2e)) (q (w 0x10e438083d10806 0x1e543cb84350f32 0xd0421e44038336 0x100c01389be9387) (w 0x10e4380802d0e46 0x66c3ca84350f32 0x66e4e589c4805b 0x145c2a489550a01))) (q (q (w 0x66e0cd843c8807 0x26fe25784d30899 0x271e0dc81c10f3a 0x16c432f89b50a91) (w 0x202c4e381dd0b8e 0x1f408c877d0e96 0x162c2c3857d135e 0x17c3d0802d003e)) (q (w 0xe2c21c879f0e02 0x10f44e283890696 0xf6c35e83a50336 0xe7404c83d90f46) (w 0x2620cdc79707a2 0x26d61ba89af8702 0x11ec4d5882908c5 0x1af43d1827b030a)))))) (q (q (q (q (q (w 0xf6c1ec87650882 0x1354136879f0f3a 0x1e8426c879b099e 0x7c2c380b90752) (w 0x26d4040874b11d6 0x10d43ca802d0f2e 0x66c3cc84370e02 0xbc20cdc79707a2)) (q (w 0xd241e88315077e 0x1d440549c78336 0x46421b88630e02 0x1af43d187990f4a) (w 0xf6c1ec841d085a 0x13543cf879d0132 0x13643cd84dd099e 0x7c3ca89c706ea))) (q (q (w 0x26200fc19b005a 0x10d43cc89c7883a 0x7e3cb819b003e 0x106c20e831105e1) (w 0x12920cdc799003e 0x190c27581db08ba 0x169c2d586490b92 0x177c2f085e50b62)) (q (w 0x160c2be84b3054e 0x10f222ec1c10b16 0x106c4f0419b8336 0x19a646a86688c87) (w 0x1e5246ac0b70279 0x66c21a801f06e6 0x273605a813c9397 0x272c0a049db84da)))) (q (q (q (w 0x66e0cd84370e02 0x1c041b4c3690281 0x1e6421a84370f2a 0x66c1b4801e9397) (w 0x160c4c743698f2a 0x9c0a0498f8b16 0x7c39188bd13c3 0x279e1b484350f32)) (q (w 0x1e5c4f383cb080d 0xb41b484350f32 0xe744dc402d803e 0x1e643ca89c50702) (w 0x1c043cb84370872 0x272a016c19b005a 0xb41a482f10836 0x7e00f819b061e))) (q (q (w 0x95a016c113027d 0x12409f419b91ea 0xda6089840d061f 0xdd2187c30f139d) (w 0xf4c04c88b7064a 0x2bc447802b07ae 0x22de3ca872312de 0x101c4b7c3250131)) (q (w 0x1c0421c8795116e 0x271c00f87231296 0x101c1958098916f 0x10124e2c8b7138e) (w 0x271c45b89c5009a 0x22dc1e6801e916f 0x172c3198866916f 0x16c42d485ab0c92))))) (q (q (q (q (w 0x9642ea85d90bb6 0x161c2be827b08f6 0xdd22d5c1850b16 0x1e541e78099064e) (w 0x10d447587231296 0x1e6421b870101b2 0x10d44f2801f116e 0x16aa00fc8b70f32)) (q (w 0x7c3cb45d583fa 0x107444d8374803f 0x1c8e2068405026e 0x1c8a433c3831169) (w 0x10f420e82f10622 0x2104276472390ce 0xdbe1b787229137 0x5c4202841f0579))) (q (q (w 0x1c8e08588bd02de 0x12cc0ee88af0add 0x162c2c1857d0382 0x4f403f8722915f) (w 0xdd21b7c36f0282 0x26aa391c38700ea 0x19a62c581850cd2 0x24aa2e8c8cb0ba1)) (q (w 0x276413648b5834e 0x35c09e80b5116f 0x1ad635a800e9197 0x16ac4a5c1ed05b9) (w 0x1cd439d8739053a 0x16ae29f816d02e2 0x3c2d583d90e85 0x135449286b50e3a)))) (q (q (q (w 0x24a426c84dd099e 0x384061872f086a 0x26d22d5c0d901a2 0x1e409f804d079e) (w 0x8cc28988c8938b 0x1a824e5c5770492 0x276636286e902a2 0x272c3e349e5886a)) (q (w 0x1ef422587bf1266 0xddc2c384db09ae 0x272e3e282f10696 0x161c4b882290335) (w 0x24d432f419b8b16 0x8cc28785150a92 0x162c2c385830afa 0x279e12182dc926b))) (q (q (w 0x27a60ba8177043e 0x16a423d864d09dd 0x152426986630f7a 0x143c0e085150f7e) (w 0x1e042c3857d126a 0x16da49ac2330f8a 0x95c20a8517129e 0x1f0c46482290f8e)) (q (w 0x1d3c0fe89e9126a 0x1b943e0827b1396 0x1da4360869d0f8a 0x4244f287bb0f02) (w 0x162c2c3857d01ea 0x1f0a4a7c3770016 0x3fc0e089350336 0x15ba49ac7690f02)))))))) (q (q (q (q (q (q (q (w 0x1efa4e5c5b10cde 0x19a43de84d3126a 0x1b943e081fd04f6 0x1da4360869d0f8a) (w 0x17c00587bb11da 0x24d632484ec91db 0x2fc09389e511d9 0xd3409f886f13d2)) (q (w 0x10ec1c58389129e 0x34407080c306ee 0xbc41ec800b01b2 0xf5c2d583d3138a) (w 0x85c01d809690df 0x962476c06b0136 0x5443724815902a 0x253e4f286c10d3a))) (q (q (w 0x10f4217835111da 0xf4c1eb82f110de 0x16ae2d589c501a2 0x1e0413d81c10335) (w 0x1f143df874f0f86 0x8ca437c7690d82 0x135c22549c5847e 0x89c4a849e589b6)) (q (w 0x92429849eb8446 0x10d43f149ed8ae6 0x279428649ef8f8a 0x14324f8c9e9047e) (w 0x16aa4f9c9e5138a 0x5b400745ab879a 0x90c14e80b713eb 0x79c18282dd07a2)))) (q (q (q (w 0xe2c04183db09b6 0x11c1b583150132 0xecc0b689f293ef 0x90c14e8245016e) (w 0x79c18282dd07a2 0x24a20b6c13d09b6 0xa8a4f9c72f086a 0x8a40e085b712f6)) (q (w 0x1e143ee87e50a2e 0x15f43b687e10ea6 0x16da4fcc58b0b06 0x1e0428b81c112ea) (w 0x1f0c3a787bf0f8e 0x134c4fc84350ed2 0x27b41e8850f060a 0x5b44f980b7016a))) (q (q (w 0x3d42be89ef1146 0x10f41e1840f008e 0x4f44fb83d707b6 0x19a20b6c5ab0282) (w 0x1cd439d827b03fa 0x1c7449287430d22 0xf4405b800f0d6a 0x1374267807506e6)) (q (w 0x17c1ed816d09b2 0x16ac0a0813d008e 0x11d40f4892a82db 0x2d414483d104da) (w 0x249c47788f3016e 0x23be0a0813d008e 0x16ac47783d902d9 0xf6446482bc82db))))) (q (q (q (q (w 0x5bc0b8843d062a 0xe9408588bd07fe 0x73416e45ab873a 0x23be15e8939117b) (w 0x4f24bac38d05e1 0x16ae0b685ab079a 0x5b24fbc06b027d 0xc544db49f9938e)) (q (w 0x101421e89b78682 0x5b60b685ab13f2 0x2324477823704d9 0x10f404c838913d2) (w 0x4f408583a507fe 0xf5c1ed83d9077a 0x5e4157811a8b57 0x1da2464c26b0512))) (q (q (w 0x263a4fcc76d086a 0x1f744c7c4b30382 0x7f433487db09a6 0x1a843ef87850fca) (w 0x263c3df49fb8ea6 0x7f433487bd09a6 0x1f043a787810f8e 0x263e4fd84350d3a)) (q (w 0x27ee36084350d89 0x263c4fec43f0a19 0x3d415989c50a62 0x46c4fc89e913de) (w 0x27a446489f904f6 0x4f4001843d0712 0xecc1ec89ef00be 0x16ac4fd8099077a)))) (q (q (q (w 0x1f4012806f07a2 0x9c1ed8005000e 0x5b406f814100fe 0x2324217894e9193) (w 0xf441ed85ab0132 0x1f4012806f004e 0x1c06f814100fe 0xfaa0b6c16d000a)) (q (w 0x1ee22d5c2eb05de 0x1fc43543df87be 0xdd2464c3df00f2 0x15da4a7c3830622) (w 0x263e17883c5098e 0x1f5c45182b10702 0xdd434f81fd08ba 0x1e0c4a783070e46))) (q (q (w 0x4fc07a800f009a 0x13543e7872b1192 0x13643e684dd0ea2 0x5b41ef84cf0fa2) (w 0x17541f087d4929f 0x1c8c1ba869f10ce 0xd9c48649ef87be 0x27bc486c4d5066e)) (q (w 0x374066876b0d86 0x1f444a780030056 0x13643e787510f9a 0xf7c26a84cf09ba) (w 0x5b446481410186 0x9bc23c85509193 0x18c4297825908c6 0xf942d488a30bb2)))))) (q (q (q (q (q (w 0x11040ef87d50b96 0x1a7c3e981fd0baa 0x1d4361851313d2 0x2cc06580b100be) (w 0x161c09e813f0186 0xf0c006844b0b16 0x1f4426a87cf087a 0x1d443e68185099e)) (q (w 0x136400288cb0ed6 0x5b41ef84dd1192 0x7844b489708b53 0x144c02f81c10fa6) (w 0x2dc05a81410f06 0x6142d480f5015e 0x162c3e787510f9a 0x1dac26a800d0896))) (q (q (w 0x232426c80051196 0x16a60b683df09ba 0x175609f80af0281 0xf7c46485a906d6) (w 0xe3c17845a982da 0x1f5413d86688bb3 0x1f343e8876b0d86 0x17404f81ed0ea2)) (q (w 0xf9418d88ef02ee 0x132c04185d905e2 0x107c19a84d309ae 0xd0c1b8841b0842) (w 0x32c02f840d0812 0x4f409f80b301ae 0x5b400280090222 0xbb44dd46698b52)))) (q (q (q (w 0x4f4011886a9193 0x16a402488c90802 0x992464c16d0cd2 0x232e0ba8285032e) (w 0x147c44cc89902d5 0x15b40bf84bd0a42 0x171c33881df0ade 0x192432585b10b4e)) (q (w 0x160c2be847b09de 0xbac316417f8b16 0x192e26987cc8c5b 0x22bc0bf894f8f9e) (w 0x1ea43e581fd06fa 0x1334225417f8e52 0x14340bf87d10996 0x72429888bd04ba))) (q (q (w 0x1cac18482ed057a 0x5fe3ea87d70f06 0x8bc4f484cd1195 0xf9c073862d02fe) (w 0x1dc03587510d3e 0xec439587b910d6 0x8c2078421083e 0x16a409e8869081a)) (q (w 0xbb40b6805f0cd2 0xdf444d417f9192 0x1f4425981c103fa 0x15f426984cd0f9e) (w 0x9b43b5462d8b16 0x77c15281850442 0x19242d885c70bbe 0x7f41be847b09de))))) (q (q (q (q (w 0x171e2c585830afa 0x77425881ed09f1 0x169c33785c90ade 0xa9c2ef85e10b62) (w 0x10f40e0840f0632 0x15f4265838d0f9e 0x1f522d3c58b0b06 0x169c3e885c707ca)) (q (w 0x1d4434f862d0f9a 0x1e0c03e802500de 0x5b43dc886b0fae 0x44c07a805f0cd2) (w 0x5fe2d4817f026e 0x107c2d3c3150879 0x15da0bfc5a902fe 0x13c417885b1878a))) (q (q (w 0x17fc07944f18712 0x15dc1d885250b56 0xbbc1a588c50182 0x1bc00d89e90726) (w 0x13c4395886b00fa 0x21a408981370216 0x16a420f82b1087a 0x3060bf816d0cd2)) (q (w 0x153425788bd0389 0x6bc10f45df8a0a 0x178616e8551117a 0x1f541f481510d85) (w 0x21a407a87d10b8e 0x1a7c31687cd0dce 0x1ee43eb87830ea2 0xcd41de84048b8f)))) (q (q (q (w 0x17fe1c484cb05e2 0x1f4012806f0b8d 0x30402f866910d6 0x44c2ff810b026e) (w 0x5b40bf843d10d2 0x16a40bf86430b52 0x5a41f289b08183 0x107400782f102ce)) (q (w 0x10f41de83b1083e 0x1e403f89e906de 0x133c03a837106d6 0x16a40b680c109ba) (w 0xffc1b740c18cd2 0xef443341378802 0x4dc21e836706de 0x4de2d480c1027e))) (q (q (w 0x1b9406681510d81 0x9bc40a417f9252 0x177c0c285e103be 0x1dac47784df0f9a) (w 0x1e0c06e80cd0c5a 0x22fc032872b0fae 0x162c2c381fd02fe 0x75c4f4869f0186)) (q (w 0x238416e417f8fa2 0x16ac28685270a9a 0x37406689e5138a 0xdbe494872706d7) (w 0xdbc45f872b06d5 0x30409f81130282 0xef417886690762 0x4dc21e83150b52))))))) (q (q (q (q (q (q (w 0x22fc393436b82da 0x15da1b7c99f019a 0x1d440bf83718a4a 0x16ac20283b106d6) (w 0xbbc1c5834b0682 0xc542ff810b0cd2 0x44c09b836f087a 0x30409f81410b52)) (q (w 0x61447c417f82da 0x1f4c06e876b0452 0x160c45f87830f9a 0x30c07a858b0b0e) (w 0x1d4428587b906d7 0xcd426984d7095a 0xbc41de83c5080a 0x50421e831502fe))) (q (q (w 0x16a4060813f0226 0x21ba0bfc16d026e 0x6143de84d307ca 0xbc43b4822911f2) (w 0x1e043e180dd019a 0x162c2c385831252 0x4fc08980f50cd2 0x4dc06081410186)) (q (w 0x16a40bf841d0836 0xc6423b436f83ae 0xac26982f1089e 0x22fc1b5872b0052) (w 0x30409f814106de 0x5fc20e841b02da 0xf944f6436b8b52 0x37417889c50a1e)))) (q (q (q (w 0x19a445f872b06df 0x107420d816d0282 0x4fc2d4817f07fe 0xdba256c36b0182) (w 0xdac25689290e4e 0x4dc0a081130cd2 0x5fc1ff841d0836 0xdae060813f0b52)) (q (w 0x3744f289c50a25 0x12b6494872706df 0x12b445f872b06dd 0x15bc114897c86df) (w 0x374259876b095b 0x22fc3eb87830fa6 0x3d42c585830afa 0x12cc25687688b8f))) (q (q (w 0x1e043e387c301ba 0x1f3c1b785c71252 0x1d4426884d70fa2 0x103c20f83ff06d6) (w 0x3d4089813702fe 0x19a4060813f0282 0x160c2be816d0b52 0x3fc37340c18b16)) (q (w 0xd417841378f92 0x5b603c8140806b 0xf420bfc3c90a15 0xd0c204436b8622) (w 0x8b4133436f881a 0x12b61c5843c845b 0x16a62c688270a91 0x19fa2e3c5330a2e))))) (q (q (q (q (w 0x16341fb85df8c32 0x17fe0e985768bc3 0x1024202804d0669 0x904283852c866b) (w 0x18b61a784c88a5b 0x128a30bc9cb0c2d 0xea334c5550966 0x6c4010c0210626)) (q (w 0xf9c1f182f08627 0xdb61f0836c8e4f 0xfea395c38912e9 0x20562b0832101f2) (w 0x21be34481470d5d 0x27c04d801b0075 0x22be17f83d09137 0x24aa464c0750281))) (q (q (w 0x19fc2c648cb834a 0x62c147826a91c3 0x19c4339867e91df 0x15a4339c58d0ce3) (w 0x180e30182e88cff 0x5024b8c66f0ad5 0x233c319497581c2 0x1d6c23d880f0b1a)) (q (w 0x203c414854a8c67 0x20a63ab875b08f6 0x142a43ec87d0add 0x15ba255c3c50956) (w 0x1a1a467c58d0ce2 0x1634154897d8b5e 0x272e1638748933f 0x27e63a389ef8b1a)))) (q (q (q (w 0x1a1c2eec5f90bb9 0x15aa4ffc58d04ae 0xb72338c58d0ce2 0x6cc16e4a0184de) (w 0x28161bb843c9407 0xd3c503c34b0879 0x12ae25582f11413 0x99413380291255)) (q (w 0x28361cf87509417 0xe943a84a0f85e2 0x284e1a7843c9423 0x283a41ec83d0b19) (w 0x203a255c4ab1412 0xa241324a0988f6 0x13a44b18568941f 0x285e0a88692942b))) (q (q (w 0xaa250cc1af05b9 0x228c1b84a1b8202 0x101250ec5910ec2 0x1d4c50fc329083a) (w 0x6a60d484969443 0xba2511c3d90ea1 0x10dc2c64a258c02 0x209c2a54a278aae)) (q (w 0x209e167827b144e 0x1454514c43f0a15 0x197c3188823101e 0x19ec340867d0cca) (w 0x14c2407c47b0b2a 0x28ae28585130482 0x23cc07089c104d5 0x9bc13d89170e8e)))))) (q (q (q (q (q (w 0x1c6440788290b1a 0x1d6c3af85350b2a 0x159c515843f0eae 0x225c2e2480f8aae) (w 0x147c141818705d2 0x18c4411854b08c6 0x1a0433e86650cbe 0x245c4138a270cf6)) (q (w 0x1d5438b874d0df6 0x1d7c23d85350b2a 0x17162b38a2b087e 0x27ba413c1510db5) (w 0x152c33186650d02 0x1714070874704f6 0xbcc17a82f707a2 0x16542ab8435101e))) (q (q (w 0x1d6c3af847b0a6a 0xf6c35b8a210eae 0xbc419c84d50e9e 0xc122e2c7511446) (w 0x245c07083d113c2 0x1d22182c58d13f2 0x1a04182880f8aca 0x10d42a286630cca)) (q (w 0x15dc28a84d50e9e 0x14d42ca84ab1146 0x1d6c511875f08f6 0xc162e287610eae) (w 0x1d42414c3290849 0x1d844148753060a 0xc1626582f10b8a 0x16322e2c6250c39)))) (q (q (q (w 0x20cc3ad461d92fa 0x1d5c29a86328c4b 0x1d5c29a86248c67 0x1d441e983048c4b) (w 0x20a630e82a4860b 0x208648f80e11041 0x14a4419c4290aed 0x16342ef83f8912f)) (q (w 0x23ce1e1843c8bbf 0x15da48fc9cb0e8d 0x72c0e2497d9146 0xc1626983049383) (w 0x11c0a049e1941a 0x245c4fcc13d13df 0x94136891e9443 0x245c38c800f0282))) (q (q (w 0xc141e683a90a12 0x9ec2e18186944f 0x152c23186230506 0xba432f86310c02) (w 0x1a0428f867d0cca 0x163431282f50cf6 0xf6c35b8a270c66 0x1c5c3a6800f0022)) (q (w 0x11ec29a87550e32 0x10d417883390eae 0x1d441d484d50e9e 0x16444f087530aae) (w 0x12ac282897d0ec2 0xc1421f84cb0eb6 0x9ec1338746830f 0x19f432f854b04de))))) (q (q (q (q (w 0x1adc510858d0cf6 0x1d440c383cd07b6 0x1d3c3a984350aae 0x1d842c8850909aa) (w 0x12ac182850512fa 0x132c3ad847b0a6a 0x61e1828a110eae 0x61c141ca230ebd)) (q (w 0x9b40d38196830f 0x26f4257419784ce 0xe7c17881870956 0x4f22e1c3050ea2) (w 0x177a300c9f90236 0x180437d891701f2 0xf643af8535079a 0x103c1d48757072a))) (q (q (w 0x1d842ab842f0db6 0x1d4c1cf82f1085a 0x13543a78753086a 0x2702318c3050ea2) (w 0x18ce38c891713f2 0x17e42f482a30e91 0xf34319858d0d0e 0x1d843af85570a6a)) (q (w 0x884283897d07b2 0x6e43a984350eae 0x65c0c5826c8bd3 0x27a40e5891f02f2) (w 0x10f41bb838b1022 0x1d5c3ad875f0e32 0x208c33186650c9a 0x132c3ad83d90ebe)))) (q (q (q (w 0x18920cbc7570a2a 0xf643af8197101e 0x17a42868515079a 0xe7c17885c30c62) (w 0x12ac3a984350ea2 0x13543a784cb060a 0x61e1828a11030e 0x65e50e85950ebd)) (q (w 0x12ac265875b030e 0xc160318692830f 0x8da225c1690895 0x5a4227423782ce) (w 0x7160b281c4889f 0x6620e3c165038d 0x59c11a419982c6 0x8ce0b38232846b))) (q (q (w 0x2692255c16710c9 0x5a44f245c380f2 0x17e61e489ec8bd3 0x208a318c2d51041) (w 0x156442d46338b2a 0xbee16f82fa8cc7 0x122a191c2e10645 0x114c246448b88a6)) (q (w 0x148e22b8522891b 0xe6a1ccc2e30731 0xb7c17c439b85c6 0x11160b0844485f3) (w 0x111a221c1610885 0xa2c3b1444782c2 0x34e06988ee8ccb 0xb6233dc59510b9))))))))) (q (q (q (q (q (q (q (q (w 0x1654415467d857e 0x1c5e16088528d03 0x8aa38cc1671389 0xb6c487422b82be) (w 0x4661408118901f 0x255a410c53b1289 0x156449b48238a76 0x214e2cc88589057)) (q (w 0x23e242cc42f1229 0x161c499485b858e 0x13c621d84f090bb 0x2432c17113e1) (w 0x168c00045a18b42 0x62cf80008b47 0x5aa2cfc5bd02d5 0x17ac169416b8b7e))) (q (q (w 0xb4e2f682d28b7b 0x1632174c5fd05d1 0x1a0c2c645bf8d0e 0x17ae33586268b1b) (w 0xba2000c66d0001 0x188c30942e98cda 0x168631185a08bdb 0x16ea2fec6231449)) (q (w 0x17bc2d145bb8bde 0x58e0b1800e8b47 0x3a0b8c171001d 0x594007416982d2) (w 0x59e0b3800e82cb 0x3a0b7c16f001d 0x1cc400745ef8e4a 0x188e37c800e8c27)))) (q (q (q (w 0x3a313c735001d 0x1cec007466b8e7e 0x1a0e36c800e8cdb 0x3a343c743001d) (w 0x1a4400746d98e72 0x1e0038178801f 0x5e2005c00b02f1 0xb94222400d801a)) (q (w 0x110e172844282f3 0x5e2222c2e5088d 0x1144221417988a2 0x111622884448887) (w 0x13da223c3c10a59 0x164c33e44f78696 0x19f629b87168a5b 0x20aa348c2db1225))) (q (q (w 0x165440846f98592 0x1c961a888588e2f 0x2192278c38d09e1 0x940a047318492) (w 0xddc1c587168e6b 0x61e26981868e2f 0x12c4259897d0ec1 0x61c3ac847b09d2)) (q (w 0x1cee30c860c8e73 0xb1c3a5828d0e8d 0x1d0e07f82a48e7f 0x204616380e10e8d) (w 0x142a415c25d0955 0xf1442cc1870896 0x21961788a0d05e2 0x46a477c0b90a19))))) (q (q (q (q (w 0x137c1c4843d085e 0x5044fc813d0b86 0x23bc1d783cd122e 0x9b247cc2ef0896) (w 0x23e442c490f804a 0x59a47cc18710ca 0xeba489c00b000e 0x1d6a477c50b11de)) (q (w 0x10f41bb83890e72 0x221c3a186db085e 0x15842c688e10c9e 0x1ce629a81870eb2) (w 0x5b42e1890d1369 0x10d421b874f0df6 0x1ce43a445c38ea6 0x1d4c1e583cd0b86))) (q (q (w 0xbbc05c83af0442 0x21940c3844b0a1a 0x1d7c42c875711f2 0x130c4be45c39446) (w 0x163c2ca87610eb6 0x170e43285c30506 0x1ce61c4838109bd 0x10d43a74859887a)) (q (w 0x23e61c483810c4a 0x112c515842d10b1 0x21660c3886505de 0x245624084831131) (w 0x232a42cca2310b1 0xb74133826501ba 0x245c163874b0e8e 0x9b248fc74910a2)))) (q (q (q (w 0x2cc45b4933916a 0x17e421e4937800a 0x25142a6891e928b 0x141c43281870e72) (w 0x17c239cc5c310b2 0x20f42764859904a 0x1d7c47c8944923f 0x15842e185150e72)) (q (w 0x21943a981870eb2 0x10b448545c39446 0x163c2ca87610eb6 0x170c51188650ebe) (w 0x10744e184048b87 0x170e43285c31422 0xd2c1c481970eb5 0x219640c854a8e73))) (q (q (w 0x144a0bfc3bf02fd 0x4fa1e0c50d0782 0x251602f88f981ea 0xbc44abc3d30ea1) (w 0x19a4328858c934b 0x131a4dac7590eb6 0x20ce41989bd83a6 0x3fc2b7888b07f5)) (q (w 0x10c09349c1882a 0x22624e1c109027e 0x23824e2c489090e 0xc141b049e18c32) (w 0x279620a8814860b 0xeba4f6c3951451 0x27dc50b49f18166 0x4f401180d9124a)))))) (q (q (q (q (q (w 0x15841fd80f5027e 0x1d441ed86b70c2e 0x185e2598561082a 0x49c0548247017d) (w 0x10bc25640a9827a 0x28340a58692941b 0xf6c35b81450db6 0x185c3ad4a178ea2)) (q (w 0x285c37d87590642 0x1d2a30bc187134a 0x1cec1fe4a1d82ae 0xf4402f839506c2) (w 0x249418180df0282 0x2a407a8109020e 0x10f41a6875107b6 0x185c36d842f140a))) (q (q (w 0xbbc2e18a170df6 0x1d641908561134a 0x13643a74187830e 0x61e2e181870c2f) (w 0x61e0c384cd0b85 0x2c00680071249 0x28861ca850e942f 0x1408d4a258442)) (q (w 0x1a4c1598826944f 0x1a4c1ed86b7143a 0x61c3b087510716 0x1d84216843d134a) (w 0xc120c3c9a5030e 0x27f2182c3770716 0x12cc46748278442 0x27f60a886b6919f)))) (q (q (q (w 0x101250ec4b31381 0x28461a0841d1422 0x1d4a48fc4b3123d 0x28464d281871422) (w 0x28a61e883031249 0x26940c389e30ea5 0x69413241879422 0x28b61a084049423)) (q (w 0x185e3a984350c2d 0x37c517c30307a1 0xc944888111124a 0xe941b784050656) (w 0x61c30b841d0ea2 0x1d6a0c3c5c3134a 0x170c1a78197099a 0x10f20cbc187134a))) (q (q (w 0x65c0c389a50e72 0x15a444583f6830f 0x1d643a784b30642 0xd7a0cbc4d309b2) (w 0x12cc190856910e6 0x170e2e2863487ef 0x245a30bc1ed1401 0x17f416947399022)) (q (w 0x1ce639c874885a7 0x1cfe3a488510e7d 0x204606e80d71249 0x65a439c4b109d1) (w 0x65e2ae8517082a 0x50231dc5fd0c75 0x24bc334488b80de 0x24be28b84410c66))))) (q (q (q (q (w 0x154c28b84d30c49 0x28ce06e81409463 0x12f625f84bd1131 0x150c16e81ed09dd) (w 0x73410f44bf84de 0x12fc2a5454385ba 0x197c2a286490cbe 0x28d607a8958897f)) (q (w 0x101251bc83d09d1 0xfe251cc395063e 0x24da07cc0f9082a 0x23642db49378172) (w 0x28f631986611477 0x1d6c28b84d30eae 0x28fe3ae875f081e 0x121c140827b05a5))) (q (q (w 0x206440a85450a92 0xe5c33786751102 0x12cc0cb89c10ad2 0x28fc3ac84df0642) (w 0x1d6c3a883db0d6e 0x1d3c19c874d0eaa 0x1d7428b85330aba 0x10bc36d840f0ebe)) (q (w 0x220433785b685a7 0xfec07f8748947f 0x132c3ac8321147e 0x103c21786db05a6) (w 0x1d7428b855d0e9e 0x3b409342d38ebe 0x145c51e4a3f827a 0x152413d85bc947b)))) (q (q (q (w 0x20641748631060a 0x19d424383d111fe 0x15a450a82f30cde 0xc8425983f71382) (w 0x65c3ac8395072e 0x105451e875709a6 0x157419c874d0eaa 0x1d6c1bb85170a66)) (q (w 0x27e40e241978712 0x1c5c1578739122e 0x18cc25786670c9e 0xd2c2698757089a) (w 0x28a2182c3890eb6 0x41c08483b30e72 0xc1426f89170152 0xf6c35b81970db6))) (q (q (w 0x26ec1a683890ea2 0x1d4c3a782d3087a 0xbbc3af875d0a2e 0x264a0cbc187134a) (w 0x10b4169c43d0696 0xbbc0c381970ec2 0x6b410f4197934a 0x234414582dd039a)) (q (w 0xe5e01383d0860b 0x14cc2ae8a3b11c1 0x15aa1fbc40f0a2e 0x28c43ac85bd8966) (w 0x1d6c47088d90c63 0x14cc2ae843d0712 0x1d744d283f70a2e 0x281a1fbc75f030e))))))) (q (q (q (q (q (q (w 0xbbc4c989a5085a 0x1d844d2842d030e 0x65e3a9819707ee 0x13f21fbc3210bc1) (w 0xf0c2d843f187e2 0x12cc2b445b19326 0x1d562248a2a8bc3 0x281e294839f0a15)) (q (w 0x14ae117852b0a19 0x28ba50ac4cb0669 0xcec2514a2981c6 0x132c225433b867e) (w 0x5fc5154a31899a 0x28ee28b85e082ff 0x28f620580b70761 0xbbc20e8329143e))) (q (q (w 0x290e05a82669483 0x230a522c72b0879 0x230e204850f01ea 0x12f413f820105b1) (w 0x15bc2b685210a3e 0x9fe1e98a448403 0xf5c0cb4a478ea2 0x29261eb8186832f)) (q (w 0x292e20483950a01 0x2694523841d032d 0x1d441eb875106aa 0x1d6c28b8630832f) (w 0x154c29988e111b2 0x65c3b0875d0ebe 0x264a0cbc7511492 0x2694318c34b05de)))) (q (q (q (w 0x1d424d2c5a7087a 0x29264518a4787ae 0x20920cbc197134a 0x291c0c349a58abe) (w 0xb720cbc197149b 0x42c09e4a4f8436 0x294e02f813e94a3 0x9b4135823d046d)) (q (w 0x295e06e819314ab 0xb7252cc04b0389 0x28f42024a5b8536 0x227432c84fc947b) (w 0x297e124852e94bb 0xb720cbca23032d 0xd142024a61851a 0x193c4394a63869e))) (q (q (w 0x299603a813e90e7 0x299e41b83bd1479 0x28f241bc3bd106d 0x13044c94a69864a) (w 0xf0c41b4a6b85e2 0x16de28b85b6906f 0x285a174c2e90c09 0x118a536c2b1055a)) (q (w 0x27220c0c4830302 0x14544774a6f8686 0x29ce047803894e3 0x22ba53ac3bd0765) (w 0x264a53bc0b7015e 0x4ea261c2ef0986 0x145c312413b820e 0x221644282a694f3))))) (q (q (q (q (w 0x145c51d83f11369 0x1d4c267875b0882 0x238446c889d0cb2 0x1d5c511875f0a6a) (w 0x13543ac855509b2 0xfc63b081970e9e 0x255c1eb8a710c49 0x155426c844b099e)) (q (w 0x65c3a784d50eb2 0x61c511875f0ec2 0x28f21f8c3f10eba 0x18961b683d9083a) (w 0x255c3128a790ebd 0x11044da831f07e2 0x13643ab875d0a72 0x1d8426a87590aaa))) (q (q (w 0x29340cb874f099e 0x18964518a6a87e3 0xfc44dac8a30879 0x65c3a7895710ce) (w 0xfc61108264832f 0x10f20cbca47032d 0x163c1414a23883e 0xf944514a47832e)) (q (w 0x18443224a4d887a 0x1d84524843c94d7 0xf843954a47948e 0x163c3ad875f1493) (w 0xa9a538c1970b22 0x16541414a798b5e 0x1d840cb84f10eb6 0xdb20cbca4714e2)))) (q (q (q (w 0xe041b6428393c6 0x15441e2852e93c7 0x291e12485508a5f 0x1432538c0cf0281) (w 0x147c25e4a7b8892 0x3fc1fc4a7d8a42 0x2a06083871c94ff 0xa043bc4a83808e)) (q (w 0x216642c852c950b 0x2a1e24384890979 0x1d8a540c1091501 0x15544d64a898ab2) (w 0x10bc21582f0935b 0x269629c89a49517 0x2a36006800b0e39 0x2a32547c3a9115d))) (q (q (w 0x53c37e4a8d800e 0xf141de850a9523 0xcbe1978a669527 0x299e20580b70809) (w 0x2a4634a8a910ec9 0x2a56188802b060d 0x10f24f8c3bd13e1 0xa5c16e4a97870e)) (q (w 0x26c0d680209533 0xaac5464021812e 0xc7444d4a9b855e 0x1a520dac09f036a) (w 0x27b43344a9d82a2 0x49c0e8805a93db 0x2a7e07f86f880b7 0x2a8637c897b1359)))))) (q (q (q (q (q (w 0x2a8e180807106e9 0x13fa211c4230811 0x250c2744aa58452 0x17462e881de9287) (w 0x21064e881c11081 0x2a9e17883c30811 0x8ca554c0b102cd 0x2aae289850b0482)) (q (w 0xf42556c4b90ad5 0xe942894aaf93ba 0x142c12085129563 0x8cc2894ab3874a) (w 0x5aa55ac3a51566 0xdbc55341ff83fe 0x2ade0c8826a954f 0x2ae606f80d90e5d))) (q (q (w 0x28ca55dc3bd0329 0x260c1524a3380fe 0x7744b482a29307 0x9ac1428236957b) (w 0x18fc2534abf84da 0x1b0c06c86b48c7f 0x69c11b82669583 0x2b0e52a892b02ea)) (q (w 0x1a5a27ec44109f9 0xba417c4ac583fa 0x234c0ed42e985be 0x2b261148254958f) (w 0x254240bc81703b5 0x952565c2e508a2 0x297a566c5f11182 0x9c4ee4acf8ae6)))) (q (q (q (w 0x9452a402787a2 0x162c55e49dd9586 0x195c2814abd8b06 0x2b4e1d8840c95a3) (w 0x2b5608584270815 0x2b5e06e80d710d5 0x2b661d883bf0815 0x2b6e001800901cd)) (q (w 0xfc256ecad70285 0x16bc0ed82a302f6 0x37455443f191a6 0x15aa56fc26b04ca) (w 0x5cc15e494d929a 0x3744958ae182ea 0xa8a571c26704ca 0x246a572c2c70446))) (q (q (w 0x278c21e4ae795ae 0x160c2c384fc95d3 0xc1e188830689fb 0x143428580b90e31) (w 0x1a43464aeb8a4a 0x18434e4aed80ca 0x22e2576caed0e0a 0xdf42774aef87b2)) (q (w 0xca420e840a95e3 0x2bd6321843c95e7 0x1e0438280f70dc9 0x1c3c07b86f095ef) (w 0x16644014af98f16 0x2bf62c884e895f7 0x15644d0c9a10b7d 0x1aa410687a095ff))))) (q (q (q (q (w 0x2c003866a9603 0x82410380069607 0x8241038912960b 0xb3c1658664960f) (w 0x2c00388909613 0xb1c586c00d1617 0xa4c1458b0f951a 0xb1c4484b11852e)) (q (w 0x33403b88711627 0x2c560eb813d027e 0x33458bc07d0281 0x2c4e589871c9633) (w 0x2c6e3c282c70ed9 0x2c5458c81131625 0x21fe43f86fc962b 0x2c5458ec11111d1))) (q (q (w 0x2c561458b0910fe 0x1d1a4e5c2cd1395 0xa2c4e586650592 0x7ac26d8198963f) (w 0xfec39d83608333 0x287239dc58b0b0a 0x13443b987750642 0x1b743bd886d09ae)) (q (w 0x162c2c2857f0cca 0x6640eb82b1055e 0xa2c14b81cb1632 0xdf439d4665963e) (w 0x13443c4878b0642 0x4f420a80f509ae 0x1c8436f87810d2e 0x199458982c70196)))) (q (q (q (w 0x17c040807700e6 0x21fc58d8b190332 0x72c58f8b09162a 0x2c4414b828b055e) (w 0x1c8626e83348ccb 0x1cee16782cb0ec5 0x21fa332c2db0cc9 0xefc1d9473b8e76)) (q (w 0x2c31143bf87fe 0x182c1b043ff800e 0x21b61be832113a2 0x151a1ffc00d07fd) (w 0x16242c2857f129a 0x199446686fe8b0b 0x162c2bf886c90ff 0x12cc23d8584943b))) (q (q (w 0x14341e082448b0b 0x21fc162877c9613 0x4f243fc665119a 0x2d41364b11819e) (w 0x94040892a962b 0x1d2c164877c963f 0x1df2591c1911643 0x2c8c592c765058e)) (q (w 0x126e18c849a9647 0x2c52593c13d10fd 0x2c640a0888f03d2 0x33c164874b13f2) (w 0x19943be82c70eca 0x1d94067813d10fe 0x21fc332877d058e 0x32c438813e8ccb)))))))) (q (q (q (q (q (q (q (w 0x21fc59380cf019a 0x2c5633282c10586 0x2c9e0d581a703d5 0x29c4594c8470cc9) (w 0x9c3c14b2b90fe 0x20459480cf0322 0x9b433282bf10fe 0x2ca406780b5016e)) (q (w 0x5bc43f8b151656 0x21fc595807d00ee 0x2c56514802690ff 0x21fe43f88510cc9) (w 0x21fc143828f1619 0xa3e5948665057e 0x20a332c3a50235 0x2c7a43fc0270322))) (q (q (w 0x16404f48af915e 0x3404c82130716 0x21fc1478313050a 0x9b44ba81a7115e) (w 0x249c05b83d1016a 0x2144591405981c2 0x22bc013819100b2 0x2dc13681a712ea)) (q (w 0x1660708927016a 0x2c82189c5e90a19 0x27bc02c487f90a2 0x166070813d01c2) (w 0xa7c0c7823d04d9 0x71a457c28f10fe 0x21fc03e81eb09ae 0x5cc14481ab034e)))) (q (q (q (w 0xabc58541a78006 0x141eb81870592 0x1f458a83a50236 0x2afc4bf8141027a) (w 0x22bc14280050006 0x1cd40708059034e 0x21fa0d3c05901c2 0x1640d3828d162e)) (q (w 0x211c592405981c2 0x1f403b8b12834f 0x22be02c81410e6b 0x27be58582c71519) (w 0x70c58980df115d 0x1cd44f7820703d6 0x1640d382950532 0x136c26e8aae915f))) (q (q (w 0x140a180b7157f 0x23540134b0b81b2 0x364585808109b6 0x54436e48af915e) (w 0x1a5409e8a8311ab 0x3640cc80731507 0x502585c2c7000a 0x2c2c39a81990052)) (q (w 0x81c14786b9115e 0xa5414c82c7151a 0x2a340e58059034e 0x69c14a8299058e) (w 0x54436f4b0b80b2 0x34590c2af163f 0x69c03987350d2e 0x81c0e181989647))))) (q (q (q (q (w 0x36401489ef1626 0x2c2c35d8b230282 0xa5414c828f115e 0x1d8a0e1c059034e) (w 0x70c4e5873f0592 0x2a7436e41c380b2 0x12c5938199041a 0x36406f8a811626)) (q (w 0x1ae40d38141027e 0x1641648747051e 0x364541473f858e 0x1cfc03e887100e6) (w 0xb243a3828f0d72 0x7fa39fc2c700b2 0x18ac0bc41ff8bfa 0xc841b048718b4a))) (q (q (w 0x24fe083893e915f 0x4fc593804b038d 0x27be1d48aae838f 0x71c03e873501b2) (w 0x90c451829d1326 0x13a425884b30f22 0xf4c2a586670c9e 0x9bc2c4857f07ae)) (q (w 0x135c3c4828f1272 0x1e3c26d878708f6 0x13743c0837d0386 0x1d8c4e584d10f16) (w 0x6620e1c73f00b2 0x22440258199964e 0x50409f80d901be 0x70c34b820d00e6)))) (q (q (q (w 0x69c39f87631396 0x1dc007405980b2 0x249a0e1c07d00e6 0xa64003473f81c2) (w 0xe841784a83852a 0xd161a280988743 0x384035806f124d 0x2c2e32a8500953b)) (q (w 0x1f824d1c9a30f85 0x1244e74b138a2e 0x288628a8a209647 0x169c17582ed0865) (w 0x2c9e14c82dc964b 0xb62594c14b0d29 0xe2c2ec4acd959a 0x154418c81a88bb3))) (q (q (w 0xccc087840a8353 0x155c32187089657 0x13aa596c8a30e2a 0x5543464b2f88f6) (w 0x13408a4b318daa 0x29fe2b28a7e9667 0x2cd627c84cd0931 0x28da59bc32107f5)) (q (w 0x126a51bc5910966 0xa9a24dc54f0366 0x207441681dd007a 0x12922a7c1c10ac6) (w 0x15642c64b398382 0x1bfc2ac87149677 0x133c26c8496967b 0x2040398392967f)))))) (q (q (q (q (q (w 0x2d0e14482dc9683 0x3843cb4b458412 0x276e06b89da968f 0x90428380b9046d) (w 0xbb417783928483 0x107419584069693 0x99405882369697 0x1dc0a04b4d84d6)) (q (w 0xabc15583fe969f 0x2d4e175872696a3 0x2a0c005800d0db1 0x2a32541c299052a) (w 0x2a325aac219042a 0x21a25abc213042e 0xf6c3b54b598842 0x2d764d7843c96b7))) (q (q (w 0x27c20e7c1cf09ed 0xf2456744f7879a 0xefe05b83be93e3 0x2742567c0e115ad) (w 0x3448949d18b22 0x2b5e2ac8ae49227 0x26b22dbc58f0b6d 0x33444549ad8b22)) (q (w 0x1cd639a873a95cb 0x3e240ac4351029 0x155c3a140f9886e 0x279621a89e48e87) (w 0x2b720c0c5370301 0x5845654add8ba6 0x2b2e2b18b3882c3 0x28ea4e0c5591381)))) (q (q (q (w 0x1452b4a3b8ab6 0x2a862c88aa094af 0x1c8258ac0231629 0x165441a472189ae) (w 0x23b600188ec906b 0xfda2e3c58f0b8d 0x115425e43f78ac2 0x2a1e2298a86897b)) (q (w 0x2bfa53ec45514f9 0x114c48a4b39857e 0x12fe2ca84be922b 0x21a1f8c2c907e1) (w 0x3e2042c0850006 0x165451d40878aae 0x171e2a985c681f3 0x2ce21fbc43507ed))) (q (q (w 0x155451b4a3b8b26 0x21062c88840946f 0xcde0268401066d 0xe5a4d8c3c11361) (w 0x63c52a43978046 0xc00281149673 0xb7402c876a96bf 0x2d8e26b81c696c3)) (q (w 0x82458782ab11a9 0x69c1068695040e 0x1ae416382c90e8e 0x2d841638b5b058e) (w 0x69e163873b034e 0x289a163c44108c5 0x289e0a188d58006 0x8b25adc3211381))))) (q (q (q (q (w 0x1643cb422d81ae 0x2d96315844496c3 0x285a5b3c4d110fd 0x24aa5b4c289050a) (w 0x2d9a11bc237000a 0x1643a84b6785ba 0xb242688b6716d7 0x2db6268891696cf)) (q (w 0x8c1354b6796ce 0x2dc653081a696df 0x6a25b9c10712b5 0xafc3cb41a98322) (w 0x2dde005816296eb 0x9ac120818f157d 0x69c3cb805904ce 0xafc5b8887f119a))) (q (q (w 0x2de60d4826a957f 0x69c5b38abf16c2 0xafc5b8887f119a 0xafc5b888cd168e) (w 0x7a40a04abf834e 0x164070826b03d3 0x21fc46681a70f2e 0x2d1e16e887f857e)) (q (w 0x1dc09f804b03d5 0x2d8656781a68097 0x9b40a0807d02cd 0x69c4ed804b16c2) (w 0x21ce43986668097 0x26b4274840f1409 0x193c38a84b3140b 0x198433382b111b2)))) (q (q (q (w 0x9bc144854b07fe 0x1c3423d82dd13ce 0x12c38787130e16 0x16242bf84db09ae) (w 0x2afc5b381a70596 0xf5c44d404b90fe 0xddc1be868d03a2 0x2dc6537843c96c3)) (q (w 0x1c5425984d70e19 0x1c1c5b084e90562 0x11ec333864f0afe 0x2d9c3878abf0e26) (w 0xffc14781910e16 0x12c0c4887f050a 0x1c125b0c2cb034e 0x152c5b08b7b89ba))) (q (q (w 0x1c4c23d85890afe 0x1c2c5b3870f157e 0xb2c0d3804b0322 0x21fc500887f05ba) (w 0x2afe116800c9403 0x2d863fa847b1011 0x2d9e06b8a4312b5 0x1dc5bec109027d)) (q (w 0x2d1c12f81e896ff 0x12e50081a70096 0x7a62d589c90879 0x245c43f8b6b05b9) (w 0x1d42025c2c90096 0x694135825f8e72 0x245c1648b6a90ff 0x1a4c46889fc9403))))))) (q (q (q (q (q (q (w 0xacc10b81ad0db6 0x245c0d3804b14da 0x1b6e16482bf0e96 0x994238c4710a19) (w 0x1a4c10b8a17047e 0x2da426c874f06fa 0x10f40c383e50bf2 0x11404b49fd86ee)) (q (w 0x1a4c18d806b13ee 0x1ce4067837d07d6 0x154426c89f90e9e 0x27f452b8a5f124a) (w 0x19dc32784ed06ee 0x7b43ac84b3135a 0x2d9c2bf89570096 0x2da436d8761122e))) (q (q (w 0xb240d382bf0e96 0x8fc12f82668d27 0xafc3a58b69057a 0x1a4a12fc2c9034e) (w 0x6945a6469389a6 0x73436d82bc8e73 0x29b412f46db8096 0x1d2c36d817502ee)) (q (w 0x204212fc2c9057e 0x9ac05f840f1386 0x6bc0d288d10d26 0x2d9c0e68a17035a) (w 0x97c0d3804b0556 0x245c3ad82bf0e96 0x1a4e50082c912ae 0x85410c82ab142d)))) (q (q (q (w 0x1d2c025825f0d26 0x2b8a12fc2c9057e 0xa141558a6d047e 0x21fc025469382ea) (w 0x285a36dc2c9034e 0x97c34986db039a 0x12c48b82bf0e96 0x245c5b582c9034e)) (q (w 0x63c0b1425f8592 0x37400742c995be 0x276a349c1410baa 0x70e34981c303c6) (w 0x2040f189db1251 0x374494469380fa 0x1a4c26e81410baa 0x12c0d381c306fa))) (q (q (w 0x37444741c384be 0x834039814101ae 0x12c0d382bf0386 0xc6c01d41c384be) (w 0xdf434c820b012e 0x11406784dd0f2a 0xc1bb813f0282 0x12c0d382bf00ee)) (q (w 0x1a440d3420b84be 0x97c0e1820b0d27 0x1cc0a041c38096 0x1a341be8b7a8417) (w 0xb2c0e188cd041a 0x1c4a0e1c25f0096 0x1b6e23c847b0aa2 0x69c025880f04bd))))) (q (q (q (q (w 0x92436d474b919a 0xffc142874b0e16 0x12c12f8209040e 0x1b6e46682cb034e) (w 0xa1411781e504c9 0x8240d3820707fe 0xb2c025825f119a 0x1c44156895283cb)) (q (w 0xffc389863303ca 0x193440c8209040e 0x15fc0f686db09de 0xb2c12f804b119a) (w 0xf6438341e58386 0x79616581e50db7 0x97c0f2880f0e15 0x23340d382cb0096))) (q (q (w 0x1fc423d880483cb 0x81c10488e28597 0x2c00686268e97 0x1d3e1048207160a) (w 0x7b42c4857f1261 0x1d3a0e1c1c30096 0x1a1a3acc79b050a 0x1d86003800b001a)) (q (w 0x6ac1038285051a 0x69c15f80590f2e 0x20460f2825f0096 0x50243fc0d71485) (w 0x384466c26b03c6 0x79412f804b034e 0x2dd2492c2bf0f2e 0x1dc016493181c2)))) (q (q (q (w 0x2496408892492af 0x7940d38abf0591 0x249410482071022 0x125a4fec04b04be) (w 0x81c0058a47101e 0x2044025820913fa 0x69c12f84e1124a 0x203c18c8a46901f)) (q (w 0x82410388110016 0x27f4025825f124a 0x7940d380e10faa 0x81c11f800a901f) (w 0x27f402589250412 0x69c407826704be 0x2d3c12f480f9022 0x244c136481183ca))) (q (q (w 0x70c23d87590322 0x203c0d382bf04de 0x12c12f8209040e 0x78c43f81388eb3) (w 0x69c3ac826b0592 0x78e025825f03ca 0x78c142822d0591 0x97c0f281a71022)) (q (w 0x12c46681a683c7 0x1e6a116c1e504be 0x8f423d826d0322 0xa3c0d5829f0386) (w 0xafc0f1822d04de 0x14fc12f804b034e 0x7940d38931101e 0x70e53e856e834f)))))) (q (q (q (q (w 0x145c3eb41e38ada 0x1a4c0d341e58fa6 0x12a20d3c04b04be 0x164133422d8642) (w 0xafc349879e847b 0x97c26881a70096 0x69e06a82668097 0x5a212fc42f0131)) (q (w 0xafe003800b001a 0xb26005800d02c5 0x1a4e37a84150fc5 0x151a3acc32506d9) (w 0xe94285480f88f6 0x26b44b189d09023 0x249640c8544919b 0xc461e883111391))) (q (q (w 0x1b52498c37d13a1 0x945b7496382a6 0x249649286749393 0x1a32466c37d1199) (w 0x12c37f49fd83fa 0x154c33985b69403 0x28842b64a438b1e 0x17143378a2187f2)) (q (w 0x29b62ab8685104a 0x78a521c5331485 0x134c3864abf8cde 0x2c16114825695c7) (w 0x11ec25981fb05f9 0x30436686cb0d7a 0x1b2435b84cf09aa 0x10dc35884d909ba)))) (w 0x163c20786c513f6 0x2fd8b06 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(15,12885680192),(16,7674741834561635860620),(19,8486470663288824971407),(22,120407194714251),(23,64987400504012844940984455),(26,954875282531164297),(37,516155),(44,118209916428351),(45,66498447057536491931697290),(66,927837191354318991),(67,12765709898993713274909),(76,1761484),(84,66498742214450520209424524),(85,116560313409685),(96,12953313375),(105,100616656593031),(124,114852565094406983399596124),(139,119857371906203),(140,7084297404314104045593),(155,981902376980406299),(157,716158662482223246),(176,29922832695026112912244742),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,113810125013131),(183,95117554827398),(184,99515601338502),(188,194621209362531),(191,9298276039463033086162),(192,13208413748962376736809),(195,133604085973038),(202,968389382498336903),(203,95663820357678),(204,55919534564749182701256838),(205,284754923200821343185946230806),(211,968375087236792473),(212,75264635363083714307678375),(218,8597119583838369095820),(225,4237315833064344105112890494180186472870903842),(226,95669055742090),(227,70728986530987583386935438),(231,130307833077937),(241,517250467903362317518515721863677423714338),(242,1135040161366614133),(244,1117010369292337304),(255,153824246902122092289668271055942659096593),(256,284378990019264943986674732126636339133730541925810210),(261,96217938968721),(270,7084382987553988771984),(277,282280554095039643588122443794),(278,109412288162616967747461162),(281,100067639189650),(282,133053122248883),(283,73148498399705322359160999),(286,7932924208294122405951),(288,16443400371),(290,1135043461982617785),(303,14832820381),(319,16175038679),(321,16711901392),(327,12416393279),(351,124806650757288),(355,108203214805083494590242854),(356,810742502202335366),(357,9150675058121249792105),(361,9335169527060293648589),(372,30226244894692669781499910),(380,1468216364308684806),(381,1468229558448218118),(382,66801194998740270225023000),(386,72542670444344602361274512),(387,126458200121478),(391,8966104026349407781003),(392,995413729243398294),(393,134156727500975),(401,12175256455500821782538),(407,8929282598548832698575),(410,8634067138824709456076),(411,1053963822531436699),(413,13355992207350704087117),(418,15906562251),(436,120410617405579),(437,118211594494102),(438,2040012),(439,120410617782426),(440,1139547611231781084),(459,118211594018951),(460,1522266157712302098),(461,1522279351851835410),(464,968389932053233811),(479,133055739748507),(480,133605831123122),(490,14430077081),(495,119861130412127),(504,1072111691360899393575727783978),(507,316948317316753594907674402878),(511,810742502202261534),(513,2596457951153937301133983937396786),(524,247616118703174372530829410332),(529,1139531116342476954),(530,1139531116342493384),(545,194620672491619),(546,194621209395299),(547,136355885244595),(549,15705358563),(550,16242229475),(551,16242262243),(558,2535581007247903430780451618676762),(568,1099011915244781735),(581,13282196222757367775272),(582,13282196226605859799080),(589,16108036281),(597,101717040849042),(598,14765629585),(606,2535581007851665260734022372622370),(607,124526480408519690563682384),(609,9335169527061703000269),(632,16980517073),(635,14631461015),(638,111829918476951087208980562),(657,13724936103172250435636),(661,1139544311555612853),(662,11806479192865622130736),(663,9298280542513306992820),(673,8855306451275415355536),(679,124825538757697851844059147),(706,309521584107542001946609573944),(710,15643415502336132104254),(717,14351864145614343323654),(718,120407194837134),(719,14315123789751604543522),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,1802441),(724,316949526759199150935728701496),(725,136353804820632),(726,10588710347877613092878),(727,3547451),(728,1139547061408858332),(731,1711436585998639196),(732,3547423),(733,3350817),(734,114852675792889672658460779),(735,15938563407515484930110),(736,990912328437547147),(737,2941275),(738,3514715),(739,4612231017210527072312),(742,2596450522303779392819309930921998),(743,9298028306845622304814),(744,2596428235151315378489095767769102),(745,968374535870169230),(746,10671513742),(748,14228791441),(750,3547447),(751,2596450522303779527950940601040922),(752,940873120095352198418110701660),(756,1859759),(757,3187043),(758,3318099),(759,80273610948675),(763,3547457),(764,16645005533),(765,14315123807345938333762),(766,14942313105852063088706),(767,139104597278893),(768,981872140411388050),(769,15052993570294320398402),(773,3023183),(775,3481935),(776,3514703),(777,80273610948709),(779,12952477745),(780,3416411),(782,11622025294267449851966),(784,118208171557017),(785,711649014735487006),(786,9335169527061300281544),(787,1035908187906162790),(790,1135037413930541228),(792,9335169527060293624013),(793,1693419988130340967),(797,13318999627365622546498),(798,3023211),(799,11179276407203336634410),(801,14832853192),(805,15772336230),(807,3481969),(808,3481963),(810,3383667),(811,3416435),(812,3449203),(814,87421510426678),(817,14020088512500382261301),(818,73450176591885711155806346),(820,13356005721448725102666),(821,1089951383434608754),(822,1080944184179867760),(824,316950433490457350055968620606),(825,14056995511997110665278),(829,13577348635934796931113),(830,11437526296992653131814),(831,2596457951153826611658494940250174),(832,4464634545523806453830),(833,702641815480746012),(834,15790989454925808517182),(835,1116972981198831736),(840,106115154452655),(841,9150566931049000927325),(858,684627416971264024),(876,1053922586415644778),(877,16711401502),(892,11585118287070851620890),(907,911187042852144603715137839207),(908,12215279762),(910,819735405792378934),(912,990912328639283375),(913,932356186828955793),(914,8154384211972325490827),(915,1671321),(917,16174973137),(919,981864992377716826),(920,1094506663799857296),(922,819751349247926335),(924,8929052894624254140585),(925,12215107647),(927,7932924197847889428614),(929,94905288935628472513347613),(930,1135006073687965820),(933,963876435210412207),(935,8486371567602402451558),(938,76171477315286115515269330),(940,136903896195275),(944,1116991675178483832),(1029,864786795631353905),(1030,14228791500),(1031,930969599633477189230731780152),(1032,1099011914909573335),(1033,3383655),(1034,104576031414278396255133725),(1035,11843088944889862635558),(1036,3449209),(1037,3088753),(1038,3383599),(1039,11179303435948664881208),(1040,287236849347511855016967454742),(1041,287236849347511855567058911254),(1042,15237587132714521968702),(1043,134156726853683),(1044,316949526648410570413251641370),(1045,101716839293074),(1046,3383611),(1047,118208171548814),(1048,3481959),(1049,9335151511563212071116),(1050,36876702132791713634959422),(1051,129207314849999),(1052,14228791499),(1053,139104060407925),(1054,13614273654228081426494),(1055,91277699689437103546294314),(1056,2535581007247054731934273276076046),(1057,100617260548135),(1058,15705260155),(1059,12214345791),(1060,136354878636151),(1061,136353804632183),(1062,136354878374007),(1063,91277847263391892245962766),(1064,11677474879),(1065,34154552746586023922057254),(1066,11179303405158580813872),(1067,316932297389274581208815452198),(1068,21270183535852146790855978928931536944),(1069,302093035074274944803613655062),(1070,309521583996834513707028054072),(1071,316949224417041260440665391152),(1072,2596457950851595143243489612333104),(1073,37783396483988588098682928),(1074,15532735037344119062584),(1075,14228791503),(1076,14765744282),(1077,117657543196806),(1078,21270183513565901537832296685938810894),(1079,702645114417438744),(1080,282281160255261575416230772770),(1081,13909912455065017057360),(1082,711655061109342238),(1083,132504104665257),(1084,2744623),(1085,3449143),(1086,11843386224801500463196),(1087,828762947421692051),(1088,3383643),(1089,138553095839802),(1090,12802589860397788250138),(1091,3416379),(1092,2580767),(1093,87421241925767),(1094,1134987379708313724),(1095,864771402066083904),(1096,80273610948666),(1097,138550546145436),(1098,1135013221318951068),(1099,139104530301141),(1100,2028448957264014187371642338213922),(1101,62871522110316104501043340),(1102,15495841549746455691326),(1103,14765646029),(1104,16980238489),(1105,16980353224),(1106,1139531116141191322),(1107,139102583464014),(1108,16980336794),(1109,3481903),(1110,11843088944889862602766),(1111,100949253964441708053258254),(1112,15237289854452420100110),(1113,93698576846899878155304982),(1114,1035929630799093894),(1115,8486326530506415587462),(1116,117661569892447),(1117,9150449853405299318936),(1118,12953518253),(1119,7895922621109584519247),(1120,3383607),(1121,6369280803736156874078517545386043),(1122,139102919491794),(1123,1139544860908986573),(1124,113810125013137),(1125,1035925232752582790),(1126,37783101309053563033747473),(1127,2596457951153826598147146302324798),(1128,869295344068010120),(1129,3547439),(1130,119857237680263),(1131,1117010368218447929),(1132,3416445),(1133,3514655),(1134,113810125045899),(1135,819739253143093302),(1136,15348267597156779278398),(1137,117659825176744),(1138,12215066743),(1139,1116992773750186014),(1140,87421510426771),(1141,7084265876919165763648),(1142,515043509754858294182025461899),(1143,9003105606939157643476),(1144,788217356300238987),(1145,1745104),(1146,2580791),(1147,11474424287090700599322),(1148,10671472667),(1149,1139547611231699122),(1150,120410952949907),(1151,3383631),(1152,138555109851265),(1153,1134993976173994014),(1154,136352327803005),(1155,136353804197953),(1156,136352327802993),(1157,16175038669),(1158,119860660625546),(1159,824256598411174023),(1160,927837191353917486),(1161,98968060395688),(1162,2454431560583041301546289728946210),(1163,11678236735),(1164,10603716655),(1165,119861130018911),(1166,990912328639307915),(1167,21270183535852147492021422507839438896),(1168,1117012564959494239),(1169,1117005967889727583),(1170,14056995511447355031656),(1171,824241204979908742),(1172,927821796849270862),(1173,1035923583082487942),(1174,3383659),(1175,37783396492999086157127754),(1176,111225787599529898527817745),(1177,69520060747405050101547142),(1178,15200693639618629337136),(1179,1035943925054292115),(1180,1116994424628682904),(1181,3039547),(1182,3039553),(1183,118208171581587),(1184,3121515),(1185,13688060625574446301264),(1186,10670530575),(1187,138550881648796),(1188,15200693644017347133496),(1189,12953518129),(1190,13909421561056970309740),(1191,14362165350),(1192,2028404384168011861222355525255174),(1193,9298275992726473170974),(1194,3088755),(1195,120408268595339),(1196,10671570967),(1197,100615985512595),(1198,120408805466259),(1199,8080637775221026275462),(1200,113947862964516032384262166),(1201,711654507393826841),(1202,916113412504594915006008148018),(1203,10671538203),(1204,2580783),(1205,1116976274834137143),(1206,1116988373153439787),(1207,120410953343179),(1208,15200693646216638922860),(1209,91277699689437103479144462),(1210,118209782210702),(1211,118208171458695),(1212,108203214751035348977377327),(1213,3121467),(1214,139104597409992),(1215,113810125013127),(1216,113643749955258445749608504),(1217,2474746144235302313525709843513370),(1218,963853891261636663),(1219,916112505662629218849355423799),(1220,91277699838055891182370830),(1221,136355885498548),(1222,11474424287090700599338),(1223,76473413581743948660539564),(1224,11621998264422006079530),(1225,9335169527061367455956),(1226,94905178363250421312970778),(1227,109412288167125514036142127),(1228,302090014530698914298193068058),(1229,3416427),(1230,2974007),(1231,2596450522303779392825357446234138),(1232,316949526648410570413251641386),(1233,9298248997517256466510),(1234,124826313759663920238805051),(1235,936859235224002700),(1236,1080943079768596527),(1237,13872496541113814605880),(1238,1711436585461702748),(1239,14430118095),(1240,9298276039463032750258),(1241,9150449786876590481433),(1242,16980246728),(1243,14430118091),(1244,968389382498779286),(1245,14765686987),(1246,131957302051020),(1247,1090000867967975594),(1248,316950432973840415854866948125),(1249,990879339733221515),(1250,20106865608529699711243525526577840162),(1251,14832853207),(1252,101167351849095),(1253,11677458487),(1254,98416962224275),(1255,1094495120404332698),(1256,13577366650333239574576),(1257,3449191),(1258,118209782210714),(1259,1810641),(1260,981870490875461722),(1261,100616455315603),(1262,73148498413213370851410063),(1263,936862535503896711),(1264,12802616914984861155390),(1265,16711819471),(1266,104576695564619044209549341),(1267,12953493680),(1268,1080970025589129360),(1269,16616688732438838669006218255830958086),(1270,896342341883292443312474710090),(1271,73450730012249808406995078),(1272,16443654365),(1273,8043708237934213775455),(1274,92918531571846),(1275,87421510361227),(1276,10671538315),(1277,981897978665754648),(1278,5829819707764255350814),(1279,2596450522303779392823708514402326),(1280,10603716638),(1281,128106058088617),(1282,940945655755223049760129507432),(1283,1139544311555875029),(1284,13208413754460270772294),(1285,8486331036855090659496),(1286,13758603409),(1287,869295345343209638),(1288,828762948696940713),(1289,15906504909),(1290,8892321555856643178700),(1291,810743601982406702),(1292,128106058154153),(1293,777463220266303735857462722591),(1294,2535581007247460636867287574519822),(1295,129207314825421),(1296,517286691759710441107412464526089696010266),(1297,16980336848),(1298,134156726722611),(1299,8043496574250090872967),(1300,1040449725516931207),(1301,9298276039463033012434),(1302,990912328639324365),(1303,1040449725516660871),(1304,1974499),(1305,113811735699591),(1306,10670530583),(1307,309520677302469803284835729470),(1308,120960976576587),(1309,37783285717932660224311338),(1310,8929215044004330766538),(1311,8117283551094953418892),(1312,1090000317138518221),(1313,4612231017210527318078),(1314,16175038676),(1315,136904768422069),(1316,16712081617),(1317,7505036313162774394761121958354994),(1318,16980582608),(1319,132504104665233),(1320,120407194837142),(1321,10671570959),(1322,1089971726278901906),(1323,1089998115698892935),(1324,95669055742107),(1325,136902151110809),(1326,2596450522304591288276824347000894),(1327,138554908754132),(1328,136902151168176),(1329,130306826453197),(1330,113810125045905),(1331,120960977551507),(1332,73148129640483477639520461),(1333,2974031),(1334,40378910957826702979563899946699046938),(1335,14832722120),(1336,100615985504398),(1337,7379494858986439647366),(1338,133055538421906),(1339,1040449725315375251),(1340,15975429841075831128090),(1341,1099011915513651378),(1342,2535600817311215543840439949131810),(1343,104575551798932480008347677),(1344,6715331001493094449206),(1345,9187532497135450030186),(1346,9150404751430072582169),(1347,2535600816102142132265419658395682),(1348,100063947743286),(1349,14832697501),(1350,819754099772031030),(1351,8966158069548157419667),(1352,864791194617643062),(1353,16309305557),(1354,126458200121495),(1355,14765645969),(1356,106114684625049),(1357,869294794916208694),(1358,7932924197847889485967),(1359,94905289007702009469853725),(1360,37783101309053561691562010),(1361,7933036814230610911367),(1362,916112505662633731795905372215),(1363,120410617741466),(1364,98416425255046),(1365,1094498968359321746),(1366,114852675792889672658411565),(1367,8486470663288824971398),(1368,1094498968963571890),(1369,1094498968963571893),(1370,8966135553749580955794),(1371,1040432681274695830),(1372,8043748777478558138458),(1373,968391031765778567),(1374,28714165156854513428414478),(1375,560806610869242440841827671614943754780706),(1376,5866749245605387747352),(1377,73148498413213370851410054),(1378,648580472641036335),(1379,15975159617400802197542),(1380,767558491911644794567556259878),(1381,13355929156955920621615),(1382,2596440602764017381244807489650726),(1383,100615985488010),(1384,126035018231867061119369266),(1385,73148092724476231900414098),(1386,1139531115805270173),(1387,11585118260682304167978),(1388,73148092724475682144600210),(1389,963870386017198219),(1390,824246153319137418),(1391,828762947891486858),(1392,16912818332),(1393,127004197077022),(1394,87421443252359),(1395,8043744287073070301279),(1396,16711909583),(1397,1139547611231699126),(1398,927828394320977935),(1399,136903023378527),(1400,111225898279992691517685777),(1401,129207314784410),(1402,14698545352),(1403,927828395126538267),(1404,1080950782457413659),(1405,1135039056150757441),(1406,13577366650333306880080),(1407,316950433342775281385132671018),(1408,8929021365024385925136),(1409,8929034874177625145458),(1410,767558491911644794567556259862),(1411,7121253958802984001682),(1412,9298276039463032791218),(1413,124826092412252982841327666),(1414,98967590600762),(1415,819754099772031039),(1416,100615985512601),(1417,8929205985121787617370),(1418,7933045820878834753671),(1419,96217938968711),(1420,96217938993287),(1421,119858981978175),(1422,120407194804371),(1423,85765799485457),(1424,869289839730827281),(1425,8966104026349072146571),(1426,138553096478876),(1427,136902151110825),(1428,819734300642762777),(1429,1058466873409249419),(1430,995405479415865374),(1431,111225898316026438285582384),(1432,711654512695713822),(1433,914317596245057682),(1434,74962293209714411527602344),(1435,856691383371008017142481805338),(1436,8929048386624566739079),(1437,128150859808648393080160315),(1438,138549069307934),(1439,128106997809320),(1440,72543260834744847966658703),(1441,106115154444457),(1442,106115154436265),(1444,1080981022584717456),(1445,986403780873633931),(1446,1089972277175812262),(1448,869287097663725598),(1449,1646745),(1450,8892199938323725557814),(1451,7121262966551994310710),(1452,14698127514),(1453,2596457946922180315549132560752669),(1454,14765711567),(1455,86871888846983),(1456,9298276032309361516649),(1457,6826083531776666624142),(1458,224308023345251),(1459,101167351980179),(1462,16174530623),(1464,13960306888),(1465,100615985537171),(1467,6641602578041531416710),(1468,75264635363083714307678358),(1470,87421711663243),(1471,96217939026059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0a5a3c9c70d85 0xbf43684b4f87b2 0x228a17ecb47169e 0xbf43698b4787ae) (w 0x37c56042fd8d86 0x23642f882009583 0x8062c788e1104a 0x1ad2456c8ad05b1)) (q (w 0x2d3e003800b001a 0x3400580070db1 0x215642a81dc96d3 0x2dae006800702c9) (w 0xa3414482bf1361 0x2c003892896df 0x12c3a44b75801a 0x1ba25c0c19716f7))) (q (q (w 0x18fc4274b8381ee 0x18fe02585630382 0x78423383590951 0x179445588310ca2) (w 0x11040c281c10546 0x285c3138b6916ea 0x134426684cb099e 0x8a429d855f0096)) (q (w 0x244c47d8b03161a 0x340058007057e 0x2a321acc2ad0562 0x1c0b1835904ca) (w 0xac40058913001a 0x14942a84359855a 0x158c0e08998970b 0x158c15349998096)))) (q (q (q (w 0x12c1668762970f 0x2e0e0808b829713 0xd645c5c219164d 0x2b2c4ce825486b3) (w 0xb3429d8441030a 0xee431d499d8452 0xc340d0848d067a 0x119c254850309fe)) (q (w 0x7044ce81db08c6 0x20c4455855b0882 0x175c32b85db0ca2 0x14f40c2822904aa) (w 0x132c54141a1859a 0x23ec5818b0d0342 0x59c30985ef0c4e 0x2a34137853f09c2))) (q (q (w 0xa5414c82bf051a 0xa6414a800706b2 0xa5414c800b06b2 0xa6414a800d06b2) (w 0x285a0d0c4cd06b2 0xa6414a81a109a2 0x1f0a0d0c2b106b2 0x156c3c4433d80ca)) (q (w 0x31436143598abe 0x176e0258ac8891b 0x184e07f81010da9 0x18ee21a84370e09) (w 0x1da2246c48d0ed5 0x3a457c773115e 0x1c313499d8016 0x2c0a50bc00b001a))))) (q (q (q (q (w 0x21e41b04a83801a 0x2b1c2df487983ba 0xdbc1888408958f 0x164459d4311874a) (w 0x12c4144ac98096 0x118c28a88269053 0x21ec4e985470cfa 0xf1412248279032)) (q (w 0x28c113825a9607 0xa341324b3b8096 0xb161628a00971b 0xe25c7c53b0fa5) (w 0x1e7a048c3170122 0x1fb2405c9a91016 0x77c4278773030a 0x14b457d82d89353))) (q (q (w 0x14b42c9887c95f7 0x2e462c9885890fb 0x2e4e2cc85971001 0x1c9a5cac4b31595) (w 0xf6c3738b97885e 0x12bc26b8a589733 0x61445884be94b3 0x12c3c048b188f6)) (q (w 0x22ee0bb88ba9737 0x2e762c8837d123d 0x22162b2888507f5 0x21aa5cfc0810281) (w 0x2e8e58c8ba18212 0x16925d0cba1027d 0x27125d2c27904e6 0x198c27581bd0a3e)))) (q (q (q (w 0x193c252833b0ad6 0x17cc2fa892d11b2 0x1554296887d0be2 0x41c47445f58966) (w 0x1f4c0f28aa491d3 0x1f324e2c7d70ab2 0x2a9629e8b8f0892 0x212429984490fa5)) (q (w 0x1cc09f4ba78faa 0x2eae32884a49753 0x27da48fc555123d 0x13343e64bad8212) (w 0x3dc3734baf830a 0x12cc5d58ac89763 0x29e42df4bab8ab2 0x12944a0856a94f3))) (q (q (w 0x2ece57488b89283 0x2ed628685150b51 0x1c9a5dbc42b0bb1 0x1a7c3738bb9941a) (w 0x534361814f0292 0x2ef63cb87071777 0x1f2448d81011051 0x8145784bbf8e0e)) (q (w 0x1b0c47486e69783 0x1a7c435815702aa 0x23a6039807d00ee 0x1b0a2dec5150b79) (w 0x1b9c43581531632 0xf041d7859d0226 0x50409f80af0a26 0x1e5c26b844b11d2)))))) (q (q (q (q (q (w 0x32c09d4bc3977a 0x144c1e083ae8277 0x2f0e26d8bc2978b 0x21ec36182751609) (w 0xa9445f85e31632 0x4fc06180f51052 0x137447487b90282 0x1e5c2c985590096)) (q (w 0x1dac3e98229171e 0x23dc58248bf8f06 0x23de09f80c301ea 0x22fe5de8bc3117d) (w 0x2f0e2b784a107f5 0x5543618ba30dcd 0x50409f80af02ae 0x18645104ba391d2))) (q (q (w 0xabc4714a2191b2 0x1f442de87ce978f 0x16f626884d70626 0xb74157829711c5) (w 0x3dc5ac86e69793 0xaac5e44bcb81ea 0x279c5938bc69793 0x2f24155874a979b)) (q (w 0xbbc20e8a688e97 0x2f1e1558bc694d3 0x12c15388890269 0x51c15586e69113) (w 0x834103869f11c6 0x17a44d84bcf8412 0x296c4f38bd18ace 0x2f4e38388bf179e)))) (q (q (q (w 0x2f2e0808bcb0f91 0x5143738bcd17a1 0x2f3c4f38bd30d86 0x20a25e8c8bf0e0e) (w 0x3dc26e858f1172 0x2f2452d86e70faa 0x2f2638387830ab2 0xa942c7812d13fd)) (q (w 0x175c5e688870faa 0x12340a28b050dce 0x2e3c1148bc90d86 0xb741378bd10fa6) (w 0x1dac0258707179e 0x4b645f87830ab2 0x2b222dec6730b79 0x28d44ff46738c9e))) (q (q (w 0x13443e885911052 0x83c3984bd18182 0x82410388e3041a 0x4dc4144bd3917e) (w 0x79c47c882897ab 0x1f4c5c782290182 0x83c3e8859117a6 0x22fc3c185590ed6)) (q (w 0x14f42de4bd3825a 0x136c3e887cd0b22 0x1dac02580c109a2 0x22fc09687830ab2) (w 0x2e3c1148bd08b7b 0xb7413785bd0fa6 0x15643b5804b17a6 0x4b609688bf0f06))))) (q (q (q (q (w 0x27322dec3810e4d 0x1dc55448bf8162 0x2f4658c813d027e 0x2c640a081091551) (w 0x135c3e74bd197a2 0x1f243e88415135a 0x2aa4373811309a2 0x19bc0a08b1917a2)) (q (w 0x4fc07a82a5105a 0x2aa611085590096 0x212c5e8ca0d06d9 0x9d40a982570dce) (w 0x178c43d8aa90d86 0x1a7c07a80c3054a 0x23a45d1813f0282 0x8842ac876b0096))) (q (q (w 0x2ef43c18797025a 0x123442582569553 0x1d2e3b5874b179a 0x1b0c52d884b1791) (w 0x21ec3a586e7028a 0x9bc5e582a50bc6 0x12c3838bcf05ba 0x4b411087830ab2)) (q (w 0x22fc119474b9552 0x4b6096874b047e 0xad615a82b711c5 0x1f323a5c37d114d) (w 0x1c9a453c47b14f6 0x22fe2b187cf0982 0x148a53dc34b0e4d 0x3d452545238772)))) (q (q (q (w 0x2efc47088290cae 0x246a525c55f0096 0xfa446b4aa9883e 0x2f261f08a44977f) (w 0x4ee09d8b191741 0xe4429484d71065 0x169c21e8a0d05e2 0x1e5c5de8ba30d3e)) (q (w 0x82a5d0c12d0fae 0x4ec361827511ee 0x2e843e98b8f0452 0x1cc2ce87c90aca) (w 0x1e0c0258ba30d3e 0x4ee3cb8bbd0ed6 0x23de025855f1329 0x265621e83e30bb1))) (q (q (w 0x2ef43cb8ba30d3e 0x2e840a986c29743 0x4ee3cb813b0dce 0x2bc1f38adb0235) (w 0x228c20f820b027e 0x1cc09d812d0fae 0x10c43eb4ba1977a 0x1a7a09dc13b025a)) (q (w 0x4ec3738ba102aa 0xab4471413b8f2e 0x1f5c5d0c209040e 0x1b0a5dec13b025a) (w 0x238c3738a99028a 0x1f5c15682b10566 0x1c1c5de813b025a 0x16ac5a08b62979f))))))) (q (q (q (q (q (q (w 0xac44718a9909a2 0x279c16e85a7087a 0x4ec09687d7179e 0x157c3e94b41977a) (w 0x2f3e0a2870696c7 0x8a43e94bd38d86 0x1dac2f4882911de 0x165406087c90aca)) (q (w 0x2a645e984d10fa2 0xab4158857311c6 0x2ef442587d50276 0x107c09b86e70852) (w 0x4b43eb84310f06 0x2c9c4714b419682 0x2d045d082ad0562 0x4b609687d70276))) (q (q (w 0xa8a09dc2b111c5 0x1f425a0c1db04a2 0x2ef63e68ba1899a 0x26625a0c04b1681) (w 0x2cec41449998642 0x12c2df85dd044e 0x2f4e0fd8ba09677 0x2d0640e882d1681)) (q (w 0x167c31484450301 0x4c5ebc59b0b42 0x76c12c81bf0376 0x89c40e88c11026) (w 0x22b42f882290446 0x164c025852d159a 0x132c3e84bd9830a 0x168a5eec1fb17b7)))) (q (q (q (w 0x60c051862b037e 0x2c1447b84430546 0x1f4c4e282290bb6 0x156402587290f52) (w 0x2f643254bdf8fae 0x1ea43e5872917ba 0x1f5442588d7093a 0x4b43a887d70f2e)) (q (w 0x14b25ecc7830ed6 0x245240bc04b102e 0x147c2a5856f096e 0x16a432f866f0446) (w 0x156402588251476 0x7543164a3b8b26 0xc6418d84f9013e 0x28ec26783df0c86))) (q (q (w 0xe444798a45081e 0x7b40fc81ef0d3e 0x61442987d1102e 0x7043eb87290f52) (w 0x5e456541d58f9e 0x167c31488538972 0x8a4113859b0b42 0x24b42a782a315ae)) (q (w 0x17c40c1817d105a 0x1564025852d102e 0x1f345e98a3b8382 0x235c5ec87cf03aa) (w 0x1f2c3d487d51096 0x1e5c3a8876b0e52 0x7563c1812d0fae 0x121417cc35d05f1))))) (q (q (q (q (w 0x181c222846308ce 0x16842d1859f0c52 0x204c12c80130b36 0x8a411182271182) (w 0x22b42f881bf0376 0x2e442968817159a 0x14f42c985590096 0x554373435d830a)) (q (w 0x9d41f486c295af 0x1f2c3d4835d1723 0x2f7424e87d70e52 0x205a1aec76b0c96) (w 0x6d427c48179722 0xfa41a7835117b3 0x1a7c1c8843d06da 0x7b40fd81f90fa2))) (q (q (w 0x6145c88a3a97c3 0x1f3c0e08be1102e 0x1ea43cb81d506ba 0x1d443b587290f96) (w 0x7563c187d7025a 0xd76025898d04a9 0x2f5a40bc27912a1 0x88c15081350192)) (q (w 0x9cc40b498d8096 0x263412d82550192 0x1a1446d81851676 0x22744e985bf0bba) (w 0x3260dd81bf0096 0x205e13c817d04a9 0x292a4c6c04b15fd 0x8a40258a43081e)))) (q (q (q (w 0x292e0e087ce9477 0x2bfe03484d50f71 0x1ee25ebc53d0c95 0x22e25f1c06909b2) (w 0x221c4708be589aa 0x1f5c3ea858f0ab2 0x2f9e3c1804b1096 0x22ac4c484d90f99)) (q (w 0x12c1538be98bca 0x133c3e84beb8ab2 0x10f420789ad17db 0x2fac030869f070e) (w 0x238445c8be70f9e 0xa9c41688870cde 0x15643a8876b0096 0x1e0c3838bcb025a))) (q (q (w 0x1f5c3ea858f1096 0x7d60fa869e97cf 0x1f3412784491769 0x1f2c3d480c9026a) (w 0x7043e784fb0e52 0x884025868511b6 0x2bfc2c785591052 0x7043e78bcb0ed6)) (q (w 0x2f9c0e087cf17ca 0x1f5c3a887d51096 0x3263c1812d0e0e 0x2ed60f081851779) (w 0x2f9e03484cf0f71 0x23842c887d1176a 0x1c1c2f288871156 0x4d41f4848c97d7)))))) (q (q (q (q (q (w 0xa9a5f8c8db17df 0x15643b5804b17d6 0x7825f5c7071796 0x22242f282531156) (w 0x2f8c2ac804b054e 0x1dac5f5853d0f9a 0xdb2129c7071796 0x2fae5748be3883a)) (q (w 0x246a5f9c42115d1 0x94c5f5c8b917d6 0x18a4222846284a7 0x2fc65f8868497eb) (w 0x6fc0c1817d13d5 0x16445ed4bf78376 0x15640258bf117f3 0x1c1c0e087cf1796))) (q (q (w 0x1e0c3eb80c904a6 0x1daa5f8c12d0ea2 0x2f945f84bd797ae 0x7043e78bd715fe) (w 0x1f5c3a880c904a6 0x3263c1812d0e0e 0x15640258be90545 0x107439342538452)) (q (w 0xe1c361843d17af 0x1840cd869f04f6 0x246c12981330262 0x1f5c2c7898d1172) (w 0x1f4c1148b8f0e0e 0x17944558bb48337 0x2f22129c76b0096 0x3dc3e486e70842)))) (q (q (q (w 0x2f9c1294be98202 0x12c3e88be90552 0x8a438387d70ab2 0x2fac4c642538ed6) (w 0x66c3ea82530b22 0x1f4c1148b8f0fae 0x28ec3e9419b8ed6 0x7943eb858f171e)) (q (w 0x2f2c414425397ca 0x1f5c2ac8707131b 0x1dac3e98229171e 0x16cc44382a49477) (w 0x16443e88be917de 0x1f5c2ac804b1476 0x1f5457f87d30452 0x7043e7876b04a6))) (q (q (w 0x2f943a887070336 0x3240cd81c10f9e 0x32609687510f06 0x1f34061818504b5) (w 0x27aa0cdc4d3027a 0x21ac008806f03ea 0x4f40a080470222 0x7d639487cb0f52)) (q (w 0x2f1a129c1850c95 0x29e251dcbcd0432 0x2e8257fc04b0ab2 0x26825f4c7cd135a) (w 0x25ca4d0c04b0382 0x134c0cd87cd0542 0x177446980f50096 0x27ac31588528337))))) (q (q (q (q (w 0x6140c1817d0b46 0x1f3c0e089a103c2 0x16fc4cd88d30336 0x1ca43e587a911c2) (w 0x41427d85590096 0x163c3e480c10206 0x3d409f805f0faa 0x7840c1859a820b)) (q (w 0x12dc28f81c10bf6 0x66c2b7856d0f9e 0x23842df88d911a6 0x12c39487cb0f52) (w 0xc24060858f0ab2 0x1b9c17880fd01f6 0x103c20e84210836 0x4fc02f810510d2))) (q (q (w 0x962082c7d501ea 0x17c06181df0c2e 0x27aa0cdc13f027a 0x2f1c435819d0022) (w 0x1ca43e587a9020e 0x1b9c20a8a6c8543 0x30c0a080470542 0x88416e826f04b2)) (q (w 0x2fdc0cd81bb037e 0x20a44708887054e 0x1ea43e58729020a 0x15642df88d30bba) (w 0x212c3eb87d50b1e 0x4b43a881d50192 0xa863c1804b0ed6 0x18ac00a844508cd)))) (q (q (q (w 0x96413c8ba513d6 0x12c02f81410186 0x96406181f4802b 0xb74150826f0f92) (w 0x1f3400a81df03da 0x6ec5fb87cf09a6 0x274c15381c1037e 0x20a444388d30bba)) (q (w 0x1ea447085bf113a 0x156402587290f96 0x4143ea858f09f6 0x1f5c0ea80c91096) (w 0x1e0c3b5812d0ea2 0x4161378256802b 0x260a0fac05f03bd 0x2d940c042798096))) (q (q (w 0x60611389eb0b46 0x50416e80c31165 0x7840ed805f03da 0x75406080148543) (w 0x11fc5fa40158192 0x119225bc9eb0b42 0xbdc0ef836309ce 0x3d441484b700ce)) (q (w 0xa840cd81bf0376 0x22ac30788310bba 0x164456485bf1676 0x132c06087b90fa2) (w 0x1f2c3d4849d09aa 0x13ec2ac804b0e52 0x2f8c4344067830a 0x1f4407a8a3b026e)))))))) (q (q (q (q (q (q (q (w 0x22ac4438ac9170e 0x2e1a17bc04b0b92 0x175c09f888701ea 0x12c0f082a100be) (w 0x30417b42a18382 0x19c3e781c10542 0x2b245d04067830a 0xfc4f542f79156)) (q (w 0x7c44d08651094e 0x2ed42c88ac90966 0x3d409f805f03ba 0x12c39487cb0f52) (w 0xa840be81830ab2 0x134c3e781c105ee 0x2ef217bc0670f9a 0x70417b8aff0b22))) (q (q (w 0x19c3e684d30f9e 0xbde217836c80cf 0x19e3eb80c100cd 0x74434f801d0129) (w 0x17544a381fd01ce 0x296c16e8bbd0282 0x7840f6805f179a 0x1f3c0e0804b03b6)) (q (w 0x19c29e87cd09a6 0x3240ea876b002a 0x12de09687510f06 0x1f4434f81fd13a1) (w 0xdb41bb83890716 0x19bc5f4840f087a 0x1d442f2882d0c9e 0x2b6c1c5808289cf)))) (q (q (q (w 0x10f4472836d13c6 0x172446c8be9081e 0x4fc09e84b70046 0x2e1c15180f504a2) (w 0x1f5c2ac804b09ce 0x1f3426987cf0382 0x1dac00a80670a7a 0x1d443c180c903aa)) (q (w 0xbdc21e4015825a 0x177407a819a80cf 0x94602585bf1052 0x96a25bc0c1030a) (w 0x221c43d88f7146a 0x12dc2fdc5c90b96 0x8a45c7804b030a 0x942429c76b0fa6))) (q (q (w 0x1f4c1148b8f0ab2 0xe62128c7d70b1e 0xfcc05383b70bda 0x110c28085b70c52) (w 0x175c410865711b2 0x3d409e819b0186 0x5040f681f48337 0x216c13780c305ba)) (q (w 0x944150819b04f2 0x2e3c3eb85590096 0x66e0f287d30452 0x6ec13980a702c1) (w 0x2f7c4e28501037e 0x221c32b85dd0546 0x268447085bf1052 0x8a45c785590096))))) (q (q (q (q (w 0x7943eb858f0fa6 0xb72053c17d0306 0x178c0f6887b020a 0x41602582a3157a) (w 0x40c3738b590f91 0x208a07dc0f501f6 0x167c31482730886 0x6ec07d859b0b42)) (q (w 0x17c0618105037e 0x1ea407a813f027a 0x3ee11487290f96 0x290439389850a91) (w 0x14042db83ef0f92 0x20b440c86590cde 0x1f3c07d88f70bc6 0x1f4c1148b8f0ab2))) (q (q (w 0xf8c4c240fb8b1e 0x10f43e8872b0a92 0x16dc2b5840f0966 0x178c41688190cde) (w 0x156402581c10546 0x66a081c58f0452 0x8a45c7804b0bf6 0x3ec05341058fa6)) (q (w 0x40c082818302fa 0x2e3c3e9855910a6 0x7943eb858f0ed6 0x12c2fd40a78faa) (w 0x156425b40fb8452 0xa843e78bf90fae 0x2e3c3eb818501f6 0x543b587d30452)))) (q (q (q (w 0x75406487830ea2 0x175408d40fb825a 0x3ec4a74103827e 0x70427382a2820b) (w 0x1f5c2ac804b020a 0x3ec3b587d30452 0x7540648015014e 0x563c1812d0ea2)) (q (w 0x1f3c0e08bd303b5 0x2baa053c04b0892 0x140a064c76b154a 0x196c22184ff0a46) (w 0x3ee2cf85a50bd6 0x1c1a082c44915d5 0x3d4061812f0272 0x2a64471412f80be))) (q (q (w 0x9ec36182ad0562 0x7840f6812f04b2 0x12c153813983b6 0x11ec5ed419b830a) (w 0x5e00b846503ab 0x18ac22281d508c5 0x60400b8259174a 0x1f3c0cd81bf0376)) (q (w 0x12c39487cb0f52 0x4e45c3419b830a 0x254209cc04b0382 0x6fc0dd8273002e) (w 0xa8c40b825504b6 0x12c39487cb0f52 0x8a40cd4251830a 0x274c09c87cf04a2)))))) (q (q (q (q (q (w 0x2cec44388d30bba 0x61447085bf113a 0xab409d41398096 0x1f4425a8aca84a3) (w 0x27ac31484cd02f2 0x1ea437380fd0b42 0x13ec3e687290f96 0xa9c3e782b3044e)) (q (w 0x1f2c3d48bf709a6 0x60c3e6804b0e52 0x7b40ef40fd82fa 0xf400989ea87df) (w 0x1f3c0e08b8703c2 0x7cc0f787d10996 0xb6433e825903f6 0x221c2fb88d30bba))) (q (q (w 0x1f2c3d488e10b7e 0x6142cb804b0e52 0x60400b82588027 0x6fc0dd88c11026) (w 0x2f7416c88570be2 0x1ca43e587a90f9e 0x5e0c285970096 0x10f404e831b1145)) (q (w 0x4f4383403d80be 0x3d409581818186 0x221c43d82a704b2 0x2624095c5c90b96) (w 0x1f4434f8391007a 0x215c0f681fb03f2 0x165c02580170382 0x292a009c013030a)))) (q (q (q (w 0x12c566835d17ba 0xf41148012807b 0x10f2009c1850b2e 0x2f4c42b403d8722) (w 0x12c26987cf0382 0x235c00987cd0b2e 0x543ea884b0f2e 0x1e0c3b5812d0ea2)) (q (w 0xfd41ad832283df 0x5e456584a90976 0x16842d186290c12 0x153c41282a713d6) (w 0x21542f8882d125a 0x89c114804b05b2 0x134c3e78bd303e7 0x7bc0c1817d17ee))) (q (q (w 0x165c39487cb0f52 0x1e5c46b80130f9a 0x1d4400a87d51096 0x7be3c1876b025a) (w 0xb62191c013129d 0xa8c41685f117a6 0x12c0f783230382 0x235c00987cd0b2e)) (q (w 0x543ea884b0f2e 0x1e0c3b5812d0ea2 0x7be24687068027 0x96407a8bcb0301) (w 0x4ae025812a8303 0x1774153812f04b1 0x12c47085bf110e 0x1dac09c864a825f))))) (q (q (q (q (w 0x20b4409819a8647 0x66e114881d1182 0x1f440cd865f1355 0xc8c32587cf0996) (w 0x962191c76b0f9e 0x4c409982a711ea 0x784150812f0e0e 0x4ae0e0804b0256)) (q (w 0x2384443899b01f9 0x61411487d30096 0x4be0a5869e81fb 0x2aa445086c3152e) (w 0x3f406087071172 0x3f63b583230256 0x221c43d8181170d 0x4ae02585c90b96))) (q (q (w 0x7841508be70e0d 0x4ae0e0804b0256 0x4c65e580691111 0x132c3e78baf0255) (w 0x1dac07e85950fa2 0x22e4450848c81fb 0x1f52095c0c10e0e 0x4c207ec84b01fa)) (q (w 0x4c63dc87071172 0x76c45580c10b19 0x12c09882dd03da 0x9ec36188a104de) (w 0x1a7c3248af08263 0x1f3410b81d50336 0xb74269825103da 0x7043e784cb0fa2)))) (q (q (q (w 0x93c126826f0262 0x9ec36188a10f72 0x1f4443b82508263 0x9bc09881338b2a) (w 0x1d443b5878301fa 0x212c3ea8015025a 0x16545d040fd8026 0x1f3412b812b11c2)) (q (w 0x178c443818510f6 0x1dac02582a306ba 0x192c0c282788257 0x4e2098c7071796) (w 0x4c426987cd0182 0x1f3c26587d10b2a 0x4ae3b5812b0382 0x4c638388b91319))) (q (q (w 0x30409cc9a10f9d 0x19445887cd09a6 0x85c3e8869f0e96 0xb7412881ed0432) (w 0x1ee4137804b0262 0x4cc13d86c31142 0x1e0c3b5812b04de 0x1f5400a812d0ea2)) (q (w 0x4e07e80131096 0x107c21e8a7b0b61 0x9d45df86c281fb 0x1f3a095c7970ed6) (w 0x1f340f98105820a 0x215c0c2818302fa 0x12c39487cb0f52 0x181c17c41318ed6))))))) (q (q (q (q (q (q (w 0x168c2318467090a 0x29c06387cd13d6 0x6ec5fb88ad04b2 0x23ec21f8131037e) (w 0x1f2c3d48221044e 0x230440e876b0e52 0xb642f888251026 0x4143e640a78096)) (q (w 0x2b3415181850382 0x17c4416876b014e 0x2d02053c04b05b2 0x17c405380c91496) (w 0x29e3b5804b05b2 0x55c52683910d3d 0x29c2cc87d1018f 0x1e0c09583e90d86))) (q (q (w 0x1e5c0098be1002a 0xe62053c12d0ea2 0x13fc281851d07e6 0x3ec31486150886) (w 0x6fc0dd85a10b46 0x23dc15180a30382 0x20b432a8825160a 0x6140c1817d1182)) (q (w 0x12c16c8acd0be2 0x31c36140a38452 0x28c2cc87d107d2 0x159c39487cb0f52) (w 0x1dac3a88be10a7e 0x29c3e98b8f1722 0x4b43b587830f2e 0x1a7a051c013002a)))) (q (q (q (w 0x2c9c10b80a782a2 0x1b0c15982510dce 0x113c23b40c787d2 0x31c05140c989a6) (w 0x192a009c0150026 0x1f3c2af8581002e 0x94c3b540178ac6 0x158c3e7812d0ea2)) (q (w 0x2b32051c7830026 0x16042bc804b002e 0x28c2b187cf17ba 0x1e5c3b587d511ae) (w 0x4b43a887830026 0xdc4260836c802f 0x158c3e780170147 0x5420f855f0fa6))) (q (q (w 0x1e0c00985650f92 0x152c28a88a6802f 0x8ca063c7d30a92 0x15e406380b5055a) (w 0x5c26587d10b02 0x4c2b187cf0abe 0x2962063c0150f06 0x20e446282b10a0a)) (q (w 0x169c21e889712fa 0x158c3e788bf10d2 0x1f2420f855f0fa6 0x21cc44b40fb8aca) (w 0xfac1bb81d5018e 0x21a42d3843d0f9a 0x1dac3ea827b09a6 0x15943e4841f0af2))))) (q (q (q (q (w 0x157c3e984cb0fa2 0x3ec36185630f9e 0x1e0c00a8013002e 0x1f243e9841f0146) (w 0x158c2b2855f0f9e 0x4e3c180150026 0x282a00ac1c10545 0x11045d54017845e)) (q (w 0x31e29987d28147 0x17c0308a710e0d 0x8fc1218264820b 0x159419089968257) (w 0x4c60c48b4c825b 0xdb2099c45b09d5 0x228a0c0c43d0716 0x66e5268181071e))) (q (q (w 0xf8c0eac1570d85 0x7ce01e8a450d3e 0x7044278969170d 0x4240a986e6844f) (w 0x4fc4ca8acf0d86 0x2e8c474869f0282 0x295a126cbbb0e0e 0xebc43587cf0eaa)) (q (w 0x4145b981091082 0x1b0c373865d07c6 0x1e0c025815702aa 0x2eec38387d70496) (w 0x9343a8843d06ee 0x1a7a082c0130f2e 0x7560c083e903aa 0xbc40a983e70d85)))) (q (q (q (w 0x108420d841d0dce 0xf7c08586e6849f 0x1c9c34f838102aa 0x2eec38389950cba) (w 0x29441ef4253887a 0x1b9c4e18387159e 0x55c0a983c70d3e 0x75412986c307d6)) (q (w 0x1c1c125843d0b4e 0x2dcc56b42539776 0x11c03a886b0d3e 0x33c32e814112fe) (w 0xf7c5dd87070496 0x2122150c253049e 0x159415a8829020a 0x42c13687c90442))) (q (q (w 0x20c373802501a6 0x50407a838102aa 0x1974393869f13f2 0x92c3c18995019e) (w 0x2e4c21e8bbb0e0e 0x7cc3e881fb03aa 0x4c3cb824d0ea2 0x2b3c445886a820b)) (q (w 0x1a7c37389c316e6 0xfac0ab8153078e 0x169c0ea81050d86 0x1e5c5dd87070026) (w 0x1f440fd88ac820b 0x22d43ea84cd0b2e 0x276c137829102f6 0x47c08d800510fe)))))) (q (q (q (q (q (w 0x17c47487511732 0x33c32e89f90282 0x4c12587830096 0x1e5c1278bbb0e0e) (w 0x17d45d387ce83ab 0x1d443e881fb0402 0x28ac21f85e91462 0x1f541408a430fa6)) (q (w 0x17642c9830900ce 0x10ac3eb82f1075e 0x1b9c2188a0d16e6 0x1b0c0ab81530d3e) (w 0x93c3e4856503aa 0x1f2c3d48105081e 0x4c3c1804b0e52 0x4163cb8bbb0e0e))) (q (q (w 0x2324532810915cd 0x55c0a9869f0dce 0xa8412786c307be 0x2eec383810504a6) (w 0x2f1a082c0130f2e 0x4c08281d58512 0xb7410b8bc683e7 0x282a0f9c10503e6)) (q (w 0x806146848f041e 0x414126c28904a1 0x85c128424f8026 0x93e082824f05ba) (w 0x94e37985170ded 0xa462aa85570fb9 0x2882150c5530fc1 0x155c15042b58aae)))) (q (q (q (w 0x15542a987f88543 0x1f942ae880685f3 0x2a1435c42a18542 0x26cc35e432392d6) (w 0xb0c35b435b92d6 0x2c5b5435d8d7a 0xe6641e84ee86e3 0xebe29e81850b99)) (q (w 0x1a621f9c16304c9 0x20a21fac79500ca 0x3fc37244438442 0x15643f244458f76) (w 0x11960c68b4c88b7 0x114e22b84530a89 0x121636e85370de9 0x1236003800d1339))) (q (q (w 0x47600180050239 0x123e087810d1251 0x116a1f9c16707e5 0x25b43fd445b8aca) (w 0xa1c11781a6896f 0x12ee54384ee850f 0x139e29d82291051 0x1ff2063c0c70fa9)) (q (w 0xa4614887e50ac2 0x1a0a280c9d7024d 0x14160058007001a 0x147638985350e15) (w 0x2c003800d0cd9 0x1cb43d588988a47 0x70450d454f8fb2 0x2c342b18b688b47))))) (q (q (q (q (w 0x1e342b187f88b9b 0x1a43df45d786b2 0x156e2ad87fc8beb 0x2f121f7c3ef05b9) (w 0x1e3a2fdc913001a 0x181e3c3878b101e 0x182615882ad057d 0x18563f185370ed9)) (q (w 0x18ae3c785630ff5 0x192e38685630dfd 0x1f8a32ac9fd0e1d 0x1fec40486f5153e) (w 0x3dc37c46578f1e 0x202437a87130cb7 0x15643c4465d8f1e 0x158c2aa87908cfb))) (q (q (w 0x1e2c0e087f68e5b 0x1dec29b88088e97 0x1f2e0fe86ac8eab 0x87e0ba8177043d) (w 0x1bfc38a88410e1d 0x203e562878a8fb3 0x205e3e081fd0d39 0x139a410cb891701)) (q (w 0x116c44144e78abe 0x157c2ac880688b7 0x1e442a9878c9047 0x19434f48239046) (w 0x214e5d88782907b 0x1e3242ac33313e9 0x1f822aec55d0aca 0x15762ae87850abe)))) (q (q (q (w 0x215e3ba85371001 0x21ce3b685650ec5 0x1cba441c2850ec1 0x2226006800b000e) (w 0x148a453c561166d 0x21da456c2130436 0x171c54148778512 0x22ce0958b4c9163)) (q (w 0x19f245ac04b0f05 0xaac444467d8e5a 0x158c3c548bf855e 0x156c40348c98fee) (w 0x19f43fe42f985f2 0x158c3f6455b8e5a 0x11d41e8467d8f0e 0xe94581850e8e5b))) (q (q (w 0xbbc1e4833491d3 0x244c5b74245848a 0xaac5bb43c9850a 0xa145b7494f855e) (w 0x1d14458876092a3 0x14cc29a87f09163 0x25ae32e87fa92d3 0x28a4b9c5391009)) (q (w 0x171c3ff40a38a72 0x7043fe49839006 0x28c40049858f22 0x20143f987fb096e) (w 0x1192051c78f1012 0x132c17c446582ea 0x25a44b987f29313 0x25ce4c1880092d3))))))))) (q (q (q (q (q (q (q (q (w 0x260e4898007116d 0x1fec37a80f7170d 0x4e24c6c78f096e 0x252209cc7831092) (w 0x13dc2854949904a 0x11ec4a449978a4a 0x282c11783fe933b 0x7042998ac69367)) (q (w 0x13b24fec17b138b 0x51c37a44bb8976 0x18744b54a1b8d56 0x8fc505461d9232) (w 0x288639c82dc92d7 0xe6629a847b0731 0x22f410b80170579 0x8dc5a6401785ba))) (q (q (w 0x12cc59742379416 0x1a9251ac6a50d4e 0x244a51dc6971342 0x75c5058a51845e) (w 0x1e3c4d087fa94cb 0x9ac0c6891294e3 0x29ee06a81a7050e 0x19fa542cb630f05)) (q (w 0xfc42df467f8966 0x2af619883f2954b 0x2b7a562c06b0059 0x222a565c3f30326) (w 0x11ac2a84acd81ba 0x2b5e54e897488d7 0x1ba4377812d0dc9 0x112c581881095d7)))) (q (q (q (w 0x44c1884aff8996 0x2cee2848476966f 0x11c0418a77124d 0x1449589da94ef) (w 0x2d66023811a9683 0x2574144816f0791 0xea5b1cacd158a 0x25604a809b062e)) (q (w 0x50218bc04b0b8d 0x29de070813d14ee 0xabc586804b1161 0x2dae4ee814096cb) (w 0x1f125b7c0e11682 0x1aa25bbc6ab00ca 0x1e40a1433d867a 0xcde1a183368287))) (q (q (w 0x8f2048c01b0121 0x75c405423d81c2 0x202e0688ac08687 0xa92456c2171159) (w 0x12c15342a58096 0xaa602582a8854f 0x1d0a151c04b0545 0x12c42747438096)) (q (w 0x176e29d85da909f 0x2f02560c04b170d 0x12c4d24b878b32 0x2c1629d8b04934b) (w 0x2cba100c4910401 0x12c1134b2f8b2a 0x562b18014844f 0x21025c4c5590add))))) (q (q (q (q (w 0x156443e48418096 0x2216025888490fb 0x268257dc04b15f5 0x57c5fb49a18ac6) (w 0xebe16683ae9723 0x267a2d1c5610b45 0x12c4d4499f8096 0x27ae0af89ea9353)) (q (w 0x14ba53cc04b14f1 0x5cc0e34ba1851a 0x1f6650087d8838f 0x2f0a461c04b1185) (w 0x163c25d4ba38aaa 0x20862c588208977 0x229a582c04b1609 0x12c00a48a7886a))) (q (q (w 0x20ce2948832802b 0x247a2d1c04b0b45 0x130452c491f8b22 0x2e762aa8b9c94b3) (w 0xe5a5d2c28511c5 0x5ec1314ba794ea 0x20f641e87b884c7 0x8843c180150f9d)) (q (w 0x1f440fe884e9757 0x20f434f8baf8f9e 0x85c5a1483d8f06 0x9c5138aae9687) (w 0x2ec607f86ee944f 0x2d9a5dac9a11052 0x5045b789dd0512 0x27244934bbb81c2)))) (q (q (q (w 0x4f40a0804716ce 0xacc08d4bbd81c2 0x11c4938397074a 0x2efe070813d0282) (w 0x1f443dc81fd1261 0x134c3e784cd09b2 0x2f062af86969263 0x2f0e36585630d75)) (q (w 0x102420282311665 0x15943504b338a26 0x7642314bcb8d2e 0x2a920ecc441094a) (w 0x192c37f86550382 0xa92552c9190e1a 0x7644124bcd8442 0x2cbc3248813125a))) (q (q (w 0x2b2a0ecc5530966 0x11ec0ec492d96ce 0x16ac1c981e883b3 0x1f440ec87ce97a7) (w 0x1ce20ecc7d70f9a 0x75c16e8543043e 0x2f6e4e887888e73 0x76418bc317101d)) (q (w 0x28c39c826f018e 0xe4a5eec7d703ae 0x16ac59281e909aa 0x75c5ee8bc7060a) (w 0x1f2a5eec7390512 0x31c05181d9062e 0x5ba0ecc1d70fa2 0x2d0409f813d0046)))))) (q (q (q (q (q (w 0x74c25784010666 0x169c21089470396 0x2f740ec84d517a6 0x9bc22681d7060a) (w 0x8e3e987390512 0x2b4a0ecc4650a85 0x2f4c04182ed0092 0xbb6182813f09b2)) (q (w 0x2574176811310d5 0x2c92176c1d714ae 0xbb426c8bd316ca 0xa14144826f060a) (w 0x290a0ecc1d703b2 0x2f1c373804b082a 0x1f5c3ea87830f92 0x8e0ec802285db))) (q (q (w 0x23440a0808f05b9 0x1bda047c0cf0516 0x105436f41d981fe 0x2b144af43178f0a) (w 0x11365a182ec8803 0x2b3420047cb8046 0x10043e587d28803 0x23c01c40238046)) (q (w 0x2d4c46881410036 0x50201cc877019e 0x1f4a047c0dd1392 0x8c43b82ed85da) (w 0xf1c4e180828803 0x10f42d3838507d6 0x5c22cec59d0842 0xda647983b106d2)))) (q (q (q (w 0x1243e5c3bd080d 0x1cac089841b027e 0x124203495f9122 0xef40b88113027e) (w 0x106c39549c387d6 0xda41c689c315a7 0x73410d859d057a 0xe40eb82dd011e)) (q (w 0xc640f4408f92ba 0x171c3eb41e989f2 0x106c18f87ca86d3 0x167639583610226) (w 0xda45bb87c50d0e 0x257c025858d0c1e 0x1f2e0f4838506ee 0x270e06e8a5716d5))) (q (q (w 0xcf43e1860f0b39 0x31c3e5858d0cd6 0x12c1c283771046 0x270c1c881e912be) (w 0x238c10a81d303d2 0x2574047826f050a 0x8c43b80390802 0x171c5b0402383ae)) (q (w 0x52c389408f9292 0x1b12200c6ab0da2 0x167638486a10296 0x1bda3e5c14b0d15) (w 0x257e38a86ad028e 0x4be361812f0e0d 0x4ba4e1c28911c5 0x2d0c176412f8046))))) (q (q (q (q (w 0x404113412f825e 0x4bc145873885db 0x1ac2097c7d3089a 0x51437b444d90de) (w 0x514378486f8e2a 0x20e451e4b618e1e 0xf8c3218a3d887a 0x9bc1b44b6587ce)) (q (w 0x2f7643786d286d3 0xa144e185c7055e 0x2464200873904de 0x17bc20c44018046) (w 0x2c006811f090e 0x106615e8523000e 0x1ca43d484bb0fa1 0x15141da84190472))) (q (q (w 0x10f42d3837707d6 0x15ac2078455067e 0x197c32485171486 0x7b448c88250cde) (w 0xb7219fc7d7039a 0x4bc1f6833f06d2 0x8c48c8823018e 0x1d8219fc4011686)) (q (w 0x100615783698556 0xcfc3ea44198dea 0x2f5c4ca433f8fa6 0xcfc5b2812e88ab) (w 0x2d440a886d4825f 0x21dc01186b10d1a 0x5143e5433f825e 0x1ca6011844d889a)))) (q (q (q (w 0x86c43b833f178e 0x1ca419f4739825e 0xabc0e981e90722 0x1ce44f382dd1386) (w 0xf8c522433f825e 0x1a7c0a386e68e53 0xcfc1458a4f0e0e 0x21dc5e38023025e)) (q (w 0x6bc5d04023825e 0x344a7412f82ea 0x1e15e8b4d000e 0x924095846b1415) (w 0x7340eb8007047e 0x8c14682dd025e 0x9241008550800f 0x2882011c28d047e))) (q (q (w 0x1c1288007055a 0x2cba003c007049a 0x1f343e7812f8966 0x209432487d70faa) (w 0x198c22888708403 0x9362598b950cf6 0x209433786490fae 0x56c22c88e11336)) (q (w 0x2dda19fc1c1158e 0x22ac427833f09b2 0x1f4410087cf0b1a 0x210219fc55b0f06) (w 0x156c09c446b86fa 0x4e60d28a0f0442 0x1e443c488cd0f01 0x1cdc3d78abe8cf7))))))) (q (q (q (q (q (q (w 0x12c4d088250ffa 0xc242d3840f0cf6 0x7b409c84d917a6 0x156c51d8a71033a) (w 0x69450782211686 0x1e2c4d087f68273 0x22ac5d787828cf7 0x2464552858d00c2)) (q (w 0x28ec33d8139060a 0x2d0c0d28a0f0442 0x4e60eb82db0ab6 0x92409584711415) (w 0xb6c0e68b0d045e 0x4aa33dc1d7000e 0x11c6117824908e2 0x29941f881c116d2))) (q (q (w 0x7b433d804b0b7e 0x73416d81390ab6 0x19244984139800e 0x19ee26c883d103a) (w 0x1cde4248b430d3e 0x1f5c39b847111c5 0x1c0e681391092 0x169c20781e28273)) (q (w 0x15402741e38612 0x1c9c0428167065a 0x1f52027c30501a6 0x1ea40278bd303c6) (w 0x19bc1f8815d0372 0x20a441285bf01ea 0x212426a81d70ab2 0x8845a1819d09a6)))) (q (q (q (w 0x1f5c02580070462 0x283c0e68175057a 0xb6c09c8783034a 0x5a027c7d103da) (w 0x134c027854303e6 0x1c0eb82db0272 0x216025833e809f 0x93209cc04b0401)) (q (w 0x19243e789a102be 0x23844cd88250cde 0x2d8c32b41e38096 0x78a100c55b0c3a) (w 0x214100813908b2 0xabc3eb81c909f6 0x23844438289174a 0x1c3c1855b0096))) (q (q (w 0x2be2042c04f05ba 0x2b0442780f514a6 0xabc04287f70e96 0x23844438289174a) (w 0x1e0c025858d1156 0x21602782dd0ab6 0x198c05284510455 0x26840e08ac1172a)) (q (w 0x209433787cf0966 0x12c470899b110e 0x1aac15782008273 0x1f5a0f1c2890ec2) (w 0x7dc0f881e30272 0x279c27d824b03fa 0x156c02588e1110e 0x2143e8800705ba))))) (q (q (q (q (w 0x2122042c04f0f06 0x2a8209cc69f0cf6 0x1b9c3e48137082a 0x4e45b18bce826f) (w 0x1b0c3e786e7026e 0x4de3eb87830516 0x1f4209cc0ff1541 0x21447182af026e)) (q (w 0x13c16e828913ce 0x269c44d4085800e 0x5ac20b85fc826f 0x26043e641e39712) (w 0x15640f8c8250cbe 0x12c42482dd04de 0x13c3c187d50fae 0x13e3e8808509a6))) (q (q (w 0xfc2042c44b1525 0x12c2ad85bf1496 0x21220fbc2dd03da 0x132c0fb8201899a) (w 0x25420fbc783009e 0xa145b489a10442 0x7a4042872a8457 0x1c265822b03a6)) (q (w 0xa2c3c1804f10ee 0x13c26681f705b6 0x23ba027c04f0402 0xbc42d3841f0bf2) (w 0x137c45085ab1526 0x1f72042c1d70896 0x7a64d08845176a 0x2d244be85071189)))) (q (q (q (w 0x107c21e85a7039e 0x21426c878303d2 0x283c11082b31686 0xa2400382dd034a) (w 0x221c5d54085809e 0x212426c883d0b92 0xb740d28a0f010a 0xab409d82891686)) (q (w 0x3fc3ed4085809e 0x15943e4413b8dda 0x2f4c2d3841f17aa 0x2f520e7c7831092) (w 0x142452c40fb81f6 0x102c21e84250726 0xf9c07d841f10aa 0x88411881cf01a6))) (q (q (w 0xacc0d28783141e 0x5cc1448b4305ba 0x21426984d51092 0x12ba07dc04f000e) (w 0x14342b885f91376 0x18241b889130782 0x1c04280fb0562 0x2912042c04f055a)) (q (w 0x341e08bc5083e 0xac443b8a311226 0x1c02782ad010a 0x2cbc40d8632800f) (w 0x12cc2208940809f 0x1f4c3e887cf0f9a 0x21617c81e50fae 0xb2a07dc12f0e9d)))))) (q (q (q (q (q (w 0x94a047c949011e 0x2c4c2b7856b082a 0x1a445c041cf8ad6 0x23c4b941e9800e) (w 0x22d441180c703ef 0x7a416e826f0faa 0x7a60038b8109b6 0x7a4100c4d11701)) (q (w 0x52c38741e9800e 0x93626b855a8457 0x199c46c864f1409 0x11ec259854b0cc2) (w 0x230c1de83ea84a7 0x103c34985150b4e 0x1fec2598b890ad6 0x3ec5b443058f1e))) (q (q (w 0x7b410482070556 0x2e040ea80fb85ba 0x21244128649000e 0x8241038368865b) (w 0xda60ea833f85ba 0x148a196c32d0fad 0xb7410482070556 0xaf20eac1d506e3)) (q (w 0xb7410682070e62 0x7a40038b810783 0x135c0f8830487d7 0x238444388250cde) (w 0x2e0412688b51092 0xfac13781e9000e 0x20244ce87f483d3 0x2e04126884903d2)))) (q (q (q (w 0xfac13788b5000e 0x1cc566809483d3 0x2d840a886a703a2 0x148c36686f1040e) (w 0xfac142828903d2 0xcb20f4c0071702 0x7a41b488b5049a 0x7540038b8109ae)) (q (w 0x7560038b8103d2 0x754145869105b9 0x7560038b8109b6 0x7560ea80070401) (w 0x1c4a0f4cb610d99 0x54435541f1828a 0x118c00c82e8860b 0xba60a586aa8033))) (q (q (w 0xca404c432d8da2 0x1fbc0fe86a286d3 0x2da4097852287d7 0x81c10481ed0e9e) (w 0x2d340d28236825f 0x8dc0ba896a846f 0x19cc097441785ba 0x75c58685cf0a46)) (q (w 0x105a097c2070412 0x13743e244178d22 0x105e20b82dc88a3 0x16122b8c059122d) (w 0x1e2c3c487870a2e 0x7dc02587910f1a 0x105c13789690ab6 0xeec28d88988b0b))))) (q (q (q (q (w 0x11f45c4856b0676 0x1fac3da874108fe 0x19bc0e484410966 0xcee5648651134a) (w 0x28dc230835708a1 0x20c432884a30676 0x12c56484b30882 0x1e3c3fd80a30ec2)) (q (w 0x201440488010fe6 0x105c14282890b0a 0x245a051c55b12d2 0x204418b433b977a) (w 0xd5e2b5856f0a2a 0x75419d812f05b9 0xe5444080868777 0x1b7c1ab85110cde))) (q (q (w 0x1e1450082ab0492 0xeec1178ab3047a 0x12cc051855b0896 0x75402587910f12) (w 0x12cc4a58b2e810f 0x26421782bc847b 0x13bc1bb843d039a 0x5d453243bb83da)) (q (w 0x11ec16e81cd0776 0xeee2ad88250c92 0x1b4c070814b0e29 0x8bc14386ad04ce) (w 0x11f616e812f041a 0x1b2c070814b0e19 0x8bc1438a3504ce 0xb740f6812f041a)))) (q (q (q (w 0xeec0cb847d047a 0x75404388250c92 0xfc2043c0a30ab6 0x52c385423d8382) (w 0x1a8c13386c901c2 0x1d3c106822f050e 0x12c0f6823d032e 0x1fb402585bf05ba)) (q (w 0x156c0ea80870f0e 0x15042b540878146 0xfc628a88108777 0x2e2420a856b0fb6) (w 0x11fe11e8b8088fb 0x11f437682ab0e9e 0x1e1c1dd84eb0ca6 0xeee0f684b30a6a))) (q (q (w 0xa1c35181510d91 0x8f40cb874f041a 0x3ec23f451b83da 0x19dc327851b0dda) (w 0x112c0f683bb0cf2 0x14d43f687870b12 0x21c29a87f505ba 0x21e051855b03aa)) (q (w 0x99c36680e10455 0x83411782870d4e 0x11fc3f78535025e 0x12c2df87f703da) (w 0x156c3f785350f16 0x28c0ea808705ba 0x1f6c1108ab0810f 0x19e42d78a9f002a)))))))) (q (q (q (q (q (q (w 0xabc1ab40fb88fa 0x28c2ad844b03aa 0xa241428b0d0966 0x219433a412f810e) (w 0x11ec043826f025e 0x8ae025899c825f 0x21c137855b025e 0x4bc1158788825f)) (q (w 0x4be043826f0ab6 0x156c097822b0f21 0x285a097c08704de 0x11f4376822b855e) (w 0x12c25988250cde 0x4bc3fa87870fda 0x28c2ad844b03aa 0x4be0438289050a))) (q (q (w 0x20441d284dd0489 0x229c26e87bc86af 0xd5c3ed813b082a 0x3ec33787571102) (w 0x285c15786ed08fa 0x1fd43c387ed0966 0x112c0ea812f0a6a 0xa2414280a30ab6)) (q (w 0x2ac43ef40fb810e 0x4be4d08a9f0442 0x105407f8ba314f1 0x4bc3ad83570fbe) (w 0x16fc2d787f71006 0x238430c88250cde 0xabc378412f8096 0x1e2c2918535025e)))) (q (q (q (w 0xa1414480fb0fde 0x156c22581d5010e 0xfc434940878146 0x11fa07dcb890ad6) (w 0x16fc16e833f03da 0x1d82097c78f0096 0xeee1428289055e 0x209433780fb025e)) (q (w 0x1e3c025855b03aa 0x202440087fb0966 0x1aac0a886d0825f 0x263415e820d050e) (w 0x2ef416e8713039a 0x19e42d786f50096 0x20043fd84b301f6 0x7542ad88090f1e))) (q (q (w 0x197407a89d4850f 0xfc63c788090df2 0x1f8c07f88a708a1 0xfc43af83570d26) (w 0x19bc2d78881050e 0x75437a80fb0cf2 0x1fec259878f0ab6 0x2e5207dc8091002)) (q (w 0x8f432386530266 0xb7419f81ed1702 0x202440084b30f1e 0x1844ba87128267) (w 0xeec099428780be 0x1fcc3fd812f01f6 0x112c2ad80a3010e 0x28e0a286ba810f))))) (q (q (q (q (w 0xaf411f84d71415 0xb7445981cd034a 0x27a415e40fb810e 0x5e26b8017117a) (w 0x1b4a07dc08701f6 0x135c2b8412f828a 0x145c303865f104a 0x4ce4b4826f0f1a)) (q (w 0x7da1abc40f1485 0x21c0ea81330096 0x208c4b480fb04de 0x135c5b7886e8267) (w 0x21c0ea81330da6 0x4ce07d82890516 0x2620fbc5351339 0x11461d283f1943e))) (q (q (w 0x1e1c23ec1f708b6 0x29f40f1447f84de 0x1224243851f0a42 0x209433789490b52) (w 0x1bb450b81c90ab2 0x267439987ad0fce 0x289453f41e38ab2 0x146e4168881054a)) (q (w 0x26410983511135 0xddc1be843d0d46 0x173e1c580988b0b 0xfac2fcc1d1026e) (w 0x1ef42c284ef03da 0x19bc581851a87d7 0x4ec3ed84150ada 0xfaa2c2c6ed0ab2)))) (q (q (q (w 0x14542a0851b0c92 0x4ec3ed8585082a 0x1bb450b83d708a2 0x11fc2ac81e30a6a) (w 0xa24145828504de 0x75407d857109aa 0x21c09984d71702 0x29b411087428277)) (q (w 0x11443ef841501fe 0x14d42ac85bf0b5e 0x4ec3f7878b0de2 0x135c0ea80fb0ae2) (w 0x1fd209dc0870266 0x15c409d880308fa 0x3ec137813309ae 0x4c207dc08703aa))) (q (q (w 0x135c11b413182ea 0x21c07d82dd0556 0x4ee1578b0c8267 0x25a409d804b011d) (w 0xa1413780fb1046 0x8da047c1330512 0xb741b881338556 0x78e15785228277)) (q (w 0x23c09d82850512 0x52c34b408f81f6 0x1aec58686ff042e 0xddc12f843c8277) (w 0x11ec564864f09de 0xdc616e81ed0a6a 0x1c2c10b814b0d45 0x4ec1b886c9142e)))))) (q (q (q (q (w 0x4ee16e82ab177a 0xdc6366814b0d4d 0xf6c09d870f115a 0x2ef416e88bd0556) (w 0x8ac2ac81f68277 0xa24142826f08fe 0x78c0ea84d70ae2 0x3ec09d82850512)) (q (w 0x4ee043808f03aa 0x78e369814b0d59 0xaac3a283db042e 0x2ef416e88bd0e2a) (w 0xa2415783c883ef 0x23c09d81f70457 0x7c2047c1d501f6 0x105c14586d11776))) (q (q (w 0x21c0ea86f509ae 0x4cc16e40fb811e 0x3ec1dd8133867e 0x2d0430040fb811e) (w 0x114436881f101c2 0x1bd400b828b0512 0x21c07d84d703aa 0x85c1964017811e)) (q (w 0x1c4c155876107b6 0x8ac5de82dd117a 0x75404780fb002e 0x1a345ce8704802f) (w 0x11aa043c70d0caa 0xa24232408f83fa 0x4ee1d2840481f7 0x1a34382837d0fb1)))) (q (q (q (w 0x7c6576870d0caa 0x1b5438484150271 0xf420fbc6ff0e1a 0x91412e850b08de) (w 0x2714388422b91d2 0x1b7a122c6ff0e1a 0x17d40ef40a38146 0x1bca11ec8d3047a)) (q (w 0x16fc29986cf028a 0x136412280a3047a 0x8fc0d384d31702 0xcec45982bd02f6) (w 0xb740f681cd1046 0x28e00b81d5177a 0x1c543888533010d 0x1cb2043c44d0e1e))) (q (q (w 0x29dc56b89db016e 0x69e52b80e1027a 0x19c2043c4d9010d 0x1c44259853312a6) (w 0x208c38787150e1a 0x3dc0348226847b 0x14145b48b75161a 0x251a122c1ed0426)) (q (w 0xa14122c2450bf2 0x13645c082890516 0x5c0d38087047a 0x75405185710516) (w 0x879702 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,74961296891865898507026479),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1753270),(10,1414189110826254383),(11,623996742056120854968024432734),(12,487303957653347351843305711973005760462919),(15,12885680192),(16,7674741834561635860620),(17,9187564022332707479729),(19,8486470663288824971407),(22,120407194714251),(23,64987400504012844940984455),(26,954875282531164297),(28,1085473625350594713),(30,16175038609),(37,516155),(39,4464634545524142039088),(44,118209916428351),(45,66498447057536491931697290),(51,16711811229),(66,5111766455643418359937575683039274),(67,2810231495336859317002113534852594371434324062),(71,309519165923708230582120095758),(72,114910240563337),(74,53198934853679317580349574),(76,1761484),(83,117657408086041),(84,66498742214450520209424524),(85,116560313409685),(96,12953313375),(99,136355683942519),(100,1089998668676251814),(105,100616656593031),(124,114852565094406983399596124),(125,1089998116370178217),(126,1139547061408719001),(129,981872140411322506),(130,1753280),(139,119857371906203),(140,7084297404314104045593),(142,119857371897991),(149,12282405030),(150,109411771653779054783848495),(151,1134990677302829085),(152,1089972277175771305),(153,614091407984006871216863551608),(155,7674638260566769148044),(156,309519165923766794970267508765),(157,1094495670428688586),(161,932332544376094859),(176,29922832695026112912244742),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,113810125013131),(183,95117554827398),(184,99515601338502),(188,194621209362531),(191,9298276039463033086162),(192,16711909521),(195,133604085973038),(202,968389382498336903),(203,95663820357678),(204,55919534564749182701256838),(205,16980582545),(208,139104932995265),(211,8929264581399127900319),(212,75264635363083714307678375),(218,8597119583838369095820),(225,4237315833064344105112890494180186472870903842),(226,95669055742090),(227,8633909488645743829134),(231,63143441566232495411131400889186590828),(234,76171477184658633355427934),(236,9297861642867312123931),(241,1134990678645768223),(242,1135040161366614133),(244,1080950782457741424),(247,963870386419859479),(248,5111761502068839147028747504705566),(249,14362583185),(250,11142477469355365228582),(251,579421830672600723503960154142),(255,153824246902122092289668271055942659096593),(256,16174006318),(261,96217938968721),(270,7084382987553988771984),(271,1080963428250927248),(275,3947868970543292301326),(277,343045836853380263012429818336427954872503),(278,109412288162616967747461162),(281,100067639189650),(282,133053122248883),(283,73148498417721920294625454),(288,16443400371),(290,23021260267827016132477281683717466676725947949087),(294,16912867451),(295,16980295825),(296,139102583791784),(297,316950433453563860259215040568),(303,14832820381),(305,828762948696719399),(316,302093035074279451152825499674),(319,16175038679),(321,16711901392),(323,74961333740283409599701007),(327,12416393279),(328,138554170359931),(336,138554707230843),(337,1414197357163462698),(338,1414197357163462682),(339,1414197357163397146),(340,11585104749883086422042),(346,8458366497383761163935109322858522),(351,124806650757288),(354,10603733055),(355,108203214805083494590242854),(356,810742502202335366),(357,9150675058121249792105),(361,9335169527060293648589),(372,1116971880478400537),(374,32342123247851515010080782),(379,16711917725),(380,138554707361915),(381,1468229558448218118),(382,121506236194840),(386,1116971880478384153),(387,126458200121478),(391,8966104026349407781003),(392,1094495120403939478),(393,134156727500975),(395,981870489063104570),(401,1116992773347090489),(407,8929282598548832698575),(410,8634067138824709456076),(411,128657693171867),(414,8929151952371149299727),(417,1080969473349263407),(418,15906562251),(427,8154023897061214896190),(428,15704481907),(429,1116998270905163831),(430,864786796167815192),(436,129207314866379),(437,118211594494102),(438,2040012),(439,120410617782426),(440,1080947483117223967),(459,118211594018951),(460,2596450523211174918477958479331376),(461,1522279351851835410),(464,968389932053233811),(471,316949526095008244352936173582),(479,133055739748507),(480,76171292834311486639038620),(490,14430077081),(495,119861130412127),(503,91281020652813374028300302),(504,129207314866386),(505,828762946549137542),(506,7600923328665922953231),(507,316948317316753594907674402878),(511,810742502202261534),(512,1116998821735538808),(513,2596457951153937301133983937396786),(524,1116998821735235612),(529,1139531116342476954),(530,1139531116342493384),(545,54104153343741557247270938),(546,8043708243427744768027),(547,136355885244595),(549,15705358563),(550,711654513233231903),(551,16242262243),(552,133606435152087),(553,1693423836756623461),(554,14698094737),(557,16913219707),(558,2535581007247903430780451618676762),(568,133606166421685),(578,1116992773615968284),(581,13282196222757367775272),(582,810742502202146832),(583,8080601732130087682126),(589,16108036281),(597,101717040849042),(598,14765629585),(603,1117021362126258219),(605,61147023406922231373257586619848196130),(606,2535581007851665260734022372622370),(607,124526480408519690563682384),(609,9335169527061703000269),(627,4722884448507799199770),(632,16980517073),(635,14631461015),(638,111829918476951087208980562),(640,941338644119191692),(642,810742502202245148),(654,1117019162029252638),(657,1080962878159519856),(661,1139544311555612853),(662,11806479192865622130736),(663,9298280542513306992820),(673,8855306451275415355536),(679,539769061058762446553242501160),(685,16913350779),(686,16242131067),(710,15643415502336132104254),(717,14351864145614343323654),(718,981871590387089498),(719,14315123789751604543522),(720,14942159955973048975366),(721,94904624852840169098043423),(722,15089887040847405711394),(723,1802441),(724,316949526759199150935728701496),(725,136353804820632),(726,10588710347877613092878),(727,3547451),(728,1139547061408858332),(731,1711436585998639196),(732,3547423),(733,3350817),(734,14027448473),(735,15938563407515484930110),(736,990912328437547147),(737,2941275),(738,3514715),(739,4612231017210527072312),(742,1053941280395296891),(743,14430118033),(744,2596428235151315378489095767769102),(745,968374535870169230),(746,10671513742),(747,16242262139),(748,14228791441),(749,11437499272096421175334),(750,3547447),(751,2596450522303779527950940601040922),(752,940873120095352198418110701660),(756,1859759),(757,3187043),(758,3318099),(759,80273610948675),(763,3547457),(765,73450582451812417672675496),(767,139104597278893),(768,981872140411388050),(769,15052993570294320398402),(773,3023183),(775,3481935),(776,3514703),(777,711654509138894875),(778,1117012566570098778),(779,12952477745),(780,3416411),(782,343045836670650387022876562639156587249711),(784,118208171557017),(785,711649014735487006),(786,9335169527061300281544),(787,1035908187906162790),(789,136355146326136),(790,1135037413930541228),(792,9335169527060293624013),(793,1693419988130340967),(797,113260301639771),(798,3023211),(799,32644945066125572801159182),(801,14832853192),(805,128653464657950),(807,3481969),(808,3481963),(810,8855148803289835233310),(812,3449203),(813,94905289007684416478371869),(817,14020088512500382261301),(818,73450176591885711155806346),(820,13356005721448725102666),(821,1089951383434608754),(822,1080944184179867760),(830,128658296496230),(831,21270183535852147602728915695626321982),(832,4464634545523806453830),(833,702641815480746012),(834,15790989454925808517182),(835,1116972981198831736),(841,9150566931049000927325),(858,684627416971264024),(876,1053922586415644778),(877,16711401502),(907,911187042852144603715137839207),(908,12215279762),(910,819735405792378934),(912,990912328639283375),(913,932356186828955793),(914,8154384211972325490827),(915,1671321),(916,16175038617),(917,16174973137),(918,1040449725516800150),(919,981864992377716826),(922,819751349247926335),(925,12215107647),(927,7932924197847889428614),(929,11585118278274758623261),(930,1135006073687965820),(933,1080992560945946667),(938,1135043457754038391),(940,136903896195275),(944,1116991675178483832),(1029,968361341193633816),(1030,14228791500),(1031,1080943079298834479),(1032,1099011914909573335),(1033,3383655),(1034,104576031414278396255133725),(1035,8855364976073895190575),(1036,3449209),(1039,11179303435948664881208),(1040,12215238719),(1041,16913416315),(1042,15237587132714521968702),(1043,573075883791680385716032233651719182409766),(1044,38690127764698555757248538),(1045,101716839293074),(1046,3383611),(1047,118208171548814),(1048,3481959),(1049,9335147007963584700620),(1050,36876702132791713634959422),(1051,129207314849999),(1052,14228791499),(1053,139104060407925),(1055,91277699689437103546294314),(1057,100617260548135),(1058,15705260155),(1059,12214345791),(1061,136353804632183),(1062,136354878374007),(1063,11142315338119512449038),(1064,11677474879),(1065,117658213408795),(1067,1117024661198004336),(1068,21270183535852146790855978928931536944),(1069,302093035074274944803613655062),(1070,309521583996834513707028054072),(1071,316949224417041260440665391152),(1072,2596457950851595143243489612333104),(1073,37783396483988588098682928),(1075,14228791503),(1076,14765744282),(1077,117657543196806),(1078,21270183513565901537832296685938810894),(1079,1134993977985957913),(1081,119858982248502),(1082,711655061109342238),(1083,132504104657065),(1084,1906744597028558015456429025345550),(1085,3449143),(1086,37782916774043986778587184),(1087,828762947421692051),(1088,3383643),(1089,74960522092586008640290936),(1090,28413151371721600143802394),(1091,3416379),(1092,981883686357368922),(1093,87421241925767),(1094,1134987379708313724),(1095,864771402066083904),(1096,80273610948666),(1097,138550546145436),(1098,1135013221318951068),(1099,139104530301141),(1102,15495841549746455691326),(1103,14765646029),(1104,16980238489),(1105,16980353224),(1106,1139531116141191322),(1107,12765628834750780792858),(1108,16980336794),(1109,3481903),(1110,869293696008462448),(1111,6774904225824438227951665614864398),(1112,5111781311526360184714158991196216),(1113,133053256491174),(1115,8486326530506415587462),(1116,117661569892447),(1117,1116998273120706712),(1118,12953518253),(1119,981890832914423898),(1120,3383607),(1121,777500098112323837167787786299),(1122,139102919491794),(1123,1139544860908986573),(1124,131957099815024),(1125,1035925232752582790),(1127,2596457951153826598147146302324798),(1128,869295344068010120),(1129,3547439),(1130,119857237680263),(1131,1117010368218447929),(1132,3416445),(1133,3514655),(1134,113810125045899),(1135,819739253143093302),(1136,15348267597156779278398),(1137,117659825176744),(1138,12215066743),(1139,1116992773750186014),(1141,7084265876919165763648),(1142,515043509754858294182025461899),(1143,9003105606939157643476),(1144,788217356300238987),(1145,1745104),(1146,2580791),(1147,1414193508872806426),(1148,10671472667),(1149,1139547611231699122),(1150,120410952949907),(1151,3383631),(1152,138555109851265),(1153,1134993976173994014),(1154,136352327803005),(1155,136353804197953),(1156,136352327802993),(1157,16175038669),(1158,119860660625546),(1159,824256598411174023),(1160,927837191353917486),(1161,98968060395688),(1162,2454431560583041301546289728946210),(1163,11678236735),(1164,10603716655),(1165,119861130018911),(1166,990912328639307915),(1167,309520677302469797786337919024),(1168,1117012564959494239),(1169,1117005967889727583),(1170,14056995511447355031656),(1171,824241204979908742),(1172,927821796849270862),(1173,1035923583082487942),(1174,1040432681274564746),(1175,37783396492999086157127754),(1177,69520060747405050101547142),(1178,15200693639618629337136),(1179,1035943925054292115),(1180,1116994424628682904),(1181,3039547),(1182,3039553),(1183,118208171581587),(1185,13688060625574446301264),(1186,10670530575),(1187,138550881648796),(1188,316949526759199144338658934840),(1190,13909421561056970309740),(1194,3088755),(1195,120408268595339),(1196,10671570967),(1197,100615985512595),(1198,120408805466259),(1199,1134993977986121852),(1200,113947862964516032384262166),(1201,711654507393826841),(1202,916113412504594915006008148018),(1203,10671538203),(1204,136355684073591),(1205,8486331036855291986088),(1206,1116988373153439787),(1207,120410953343179),(1208,15200693646216638922860),(1210,118209782210702),(1211,118208171458695),(1212,108203214751035348977377327),(1213,3121467),(1214,139104597409992),(1215,113810125013127),(1216,113643749955258445749608504),(1217,69519986946915757223903382),(1218,1135035757279698987),(1219,916112505662629218849355423799),(1220,138554707419259),(1221,136355885498548),(1223,76473413581743948660539564),(1224,11621998264422006079530),(1225,9335169527061367455956),(1226,14765203601),(1227,9335174031210079535255),(1228,32644945142697762320932890),(1229,3416427),(1230,2596450523211359430959640590401592),(1231,316949526648410568763380154394),(1232,38689980141206370179760175),(1233,9298248997517256466510),(1236,747786514375139103323181146126),(1237,13872496541113814605880),(1238,1711436585461702748),(1239,14430118095),(1240,9298276039463032750258),(1241,4929195041722767182270459830059038),(1242,16980246728),(1243,14430118091),(1244,968389382498779286),(1246,131957302051020),(1247,1090000867967975594),(1248,316950432973840415854866948125),(1251,14832853207),(1252,101167351849095),(1253,11677458487),(1254,98416962224275),(1255,1094495120404332698),(1256,13577366650333239574576),(1257,3449191),(1259,1810641),(1260,981870490875461722),(1261,100616455315603),(1262,73148498413213370851410063),(1263,936862535503896711),(1264,12802616914984861155390),(1265,16711819471),(1266,104576695564619044209549341),(1267,12953493680),(1269,2028404386284037923462673126735878),(1270,896342341883292443312474710090),(1271,73450730012249808406995078),(1272,16443654365),(1273,8043708237934213775455),(1274,92918531571846),(1275,87421510361227),(1276,10671538315),(1277,981897978665754648),(1278,227329891225873040143076892950292305674287),(1279,2596450522303779392823708514402326),(1280,10603716638),(1281,128106058088617),(1283,1139544311555875029),(1284,13208413754460270772294),(1285,8486331036855090659496),(1286,13758603409),(1287,869295345343209638),(1288,828762948696940713),(1289,15906504909),(1290,8892321555856643178700),(1291,1035926881885814886),(1292,128106058154153),(1293,1116978479159509023),(1294,2535581007247460636867287574519822),(1295,129207314825421),(1297,16980336848),(1299,569518312461489744620842877078),(1300,1040449725516931207),(1301,9298276039463033012434),(1302,990912328639324365),(1303,1040449725516660871),(1304,1974499),(1305,113811735699591),(1307,309520677302469803284835729470),(1308,120960976576587),(1310,1089992070801309908),(1311,8117283551094953418892),(1312,1090000317138518221),(1313,4612231017210527318078),(1314,16175038676),(1315,136904768422069),(1316,16712081617),(1318,16980582608),(1319,132504104665233),(1320,1094475326778867880),(1322,1089971726278901906),(1323,1089998115698892935),(1325,136902151110809),(1326,2596450522304591288276824347000894),(1327,138554908754132),(1328,136902151168176),(1329,130306826453197),(1331,120960977551507),(1332,1089991520709894349),(1333,2974031),(1334,40378910957826702979563899946699046938),(1335,14832722120),(1337,7379494858986439647366),(1338,133055538421906),(1339,69823399006950929938382982),(1340,38690127764698555757183002),(1341,73450766905725863412990105),(1342,2535600817311215543840439949131810),(1344,6715331001493094449206),(1345,1089970077414260850),(1346,16242098299),(1347,2535600816102142132265419658395682),(1348,100063947743286),(1349,14832697501),(1350,819754099772031030),(1351,8966158069548157419667),(1352,864791194617643062),(1353,16309305557),(1354,126458200121495),(1355,14765645969),(1356,106114684625049),(1357,869294794916208694),(1358,7932924197847889485967),(1360,37783101309053561691562010),(1361,7933036814230610911367),(1363,120410617741466),(1364,1139532216122196063),(1365,1094498968359321746),(1366,114852675792889672658411565),(1367,8486470663288824971398),(1368,1094498968963571890),(1369,1094498968963571893),(1370,8966135553749580955794),(1371,1040432681274695830),(1372,8043748777478558138458),(1373,968391031765778567),(1374,66196326490279354777616518),(1376,1414189110826188826),(1377,73148498413213370851410054),(1378,120407194738827),(1380,15643401989337891192891),(1381,8523224525001234464906),(1382,100615985438855),(1383,100615985488010),(1384,126035018231867061119369266),(1385,132505984000209),(1386,1139531115805270173),(1387,968374535870103697),(1388,73148092724475682144600210),(1389,963870386017198219),(1390,824246153319137418),(1391,828762947891486858),(1392,16912818332),(1393,127004197077022),(1394,87421443252359),(1395,8043744287073070301279),(1396,16711909583),(1397,7342811698354348181614135569932316),(1398,927828394320977935),(1399,136903023378527),(1400,111225898279992691517685777),(1401,129207314784410),(1402,14698545352),(1403,927828395126538267),(1405,96723363809083132247212080),(1406,13577366650333306880080),(1407,623996742166850879349564563641),(1408,8929021365024385925136),(1409,138555110105273),(1410,11437499272096421175318),(1411,7121253958802984001682),(1412,9298276039463032791218),(1413,124826092412252982841327666),(1414,98967590600762),(1415,819754099772031039),(1416,100615985512601),(1418,7933045820878834753671),(1419,96217938968711),(1420,96217938993287),(1421,119858981978175),(1422,120407194804371),(1423,85765799485457),(1424,869289839730827281),(1425,8966104026349072146571),(1426,138553096478876),(1427,136902151110825),(1428,819734300642762777),(1429,1058466873409249419),(1430,995405479415865374),(1432,711654512695713822),(1433,601707171519056836360945254556),(1434,74962293209714411527602344),(1435,8966104026349407748235),(1436,8929048386624566739079),(1437,73450803871286449283686566),(1438,138549069307934),(1439,128106997809320),(1440,8486326528306989752467),(1441,106115154387089),(1442,106115154436265),(1443,16980353239),(1444,1080981022584717456),(1445,986403780873633931),(1446,1089972277175812262),(1447,810742502202212376),(1448,869287097663725598),(1449,1646745),(1450,8892199938323725557814),(1451,7121262966551994310710),(1452,981870491076804751),(1453,2596457946922180315549132560752669),(1454,14765711567),(1455,86871888846983),(1459,101167351980179),(1460,1053941280395296874),(1461,73148498413213371455422610),(1462,16174530623),(1464,13960306888),(1465,100615985537171),(1466,927840490828922958),(1467,9150512881256066572303),(1468,75264635363083714307678358),(1469,11677458478),(1470,87421711663243),(1471,96217939026059),(1472,11677712430),(1473,981870484633411611),(1474,1139547611231748280),(1475,13577312602188029632529),(1476,14020102025498287898683),(1477,136905372475561),(1478,1121502422369714342),(1479,133055269232695),(1480,247607957310063223079140941863),(1481,136355549028417),(1483,14832345241),(1484,14832312348),(1485,13825065023),(1486,2535593388461832583465130476830737),(1487,113811198828694),(1491,8929206034601488801927),(1492,96217939001489),(1494,87421711687819),(1496,8633778846318163615771),(1497,1121517267856900191),(1499,121510061908113),(1500,10537345169),(1501,73148498557339006502551711),(1502,118209849516191),(1503,76473524176625153181212818),(1504,79173092532240),(1505,128653062004760),(1507,117660697559197),(1508,16712081628),(1509,119856432111632),(1510,1414228697472786458),(1512,16711393425),(1516,72846488431829688402452620),(1517,111229809043784461340590128),(1518,1134993977986187388),(1521,16711917787),(1522,129206978855007),(1526,14362992752),(1529,136903896195229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a051c12f0ded 0x1c3a043c01709a6 0x11c415e412f83ee 0xe5a0fbc2dd039a) (w 0x8f602380050cca 0xf442398b030a21 0x249c1d489db0462 0x4f40a08047047a)) (q (w 0x1134097423d81c2 0xe94115432d92be 0x914097422b89a6 0x2e04144828b050a) (w 0x1364115832d17ba 0x2e040fb828b047a 0x754043812f89a6 0x21e00b84db002e))) (q (q (w 0x2dcc09e8109124d 0x2da20fbca5701c2 0x7b45418b0d13fa 0x91616e82ab1166) (w 0x91413782851161 0x246407d8823048b 0x2e040ea801703ee 0x5c2698087055e)) (q (w 0x126c59d826c83ef 0xe5c0c98303065b 0x4f40848141124e 0xcee0708bbd16e6) (w 0x2f6a19fc1f10e1d 0x16d4443864f054a 0xddc07a81350b66 0x10bc02a843d024e)))) (q (q (q (w 0x156c1e98099017e 0x78c1b880c30442 0x13641f98aed067e 0x29ec135823101c6) (w 0xaac0f6818d141e 0x134c16e8543055e 0x2fe5c0833b1232 0x1a5c3c0886d0f09)) (q (w 0xbb45b4418d8f12 0x634176c2af117e 0xcfc1158aed050a 0xcec05f828909b2) (w 0x2e0400b84d303aa 0x12cc0808998831b 0x7f435286a10777 0x8ac0c6880f102e))) (q (q (w 0xcec05f84d9067e 0x2e0400b84d303aa 0x136419f828b03c6 0x134c0ea833b017e) (w 0xcfc1b88b81002e 0x2e0405f828b09b2 0x75400b833b09a6 0x108407a840a817f)) (q (w 0x18fc1768227063e 0x2da45ba84b300d2 0x7b44568b0d0e8a 0x63615782dd0556) (w 0x2da45ba83bb1111 0x8ac58685230e8a 0x2d4426c818d050a 0xcec05f8b43055e))))) (q (q (q (q (w 0x7545c081f709a6 0x5a043c087002e 0x10f2043c08709b6 0x2a8420780bf8b9e) (w 0x23c355841901ee 0x136438987c500d2 0x1d7c40081a70ff6 0x636404878f01f6)) (q (w 0x6320d3ca5714ed 0x21c00b81d509a6 0x23c26c87c4831b 0xcec11e41e3850e) (w 0x4bc0c641f7977a 0x2d0c20081d5002e 0x1fec3c781e30d56 0x5c0ea875f09a6))) (q (q (w 0x136c04388011012 0xd5c13f4017802e 0x1fe2043c7110e2a 0x4be379878d0cb6) (w 0x11341c883570879 0x16bc1ed8b81025e 0x2db404389890b7e 0x5c4b484cb1776)) (q (w 0x2db404380a303aa 0x7545dd83db002e 0x21dc4c48244810f 0x2db42658017055e) (w 0x21c0ea8b811776 0x132c30e4087802e 0x220c09940a39312 0x21dc5dd80a3055e)))) (q (q (q (w 0x7544b480870ebe 0x10542db4087802e 0x5c26680868147 0x7043098a78810f) (w 0x1c2c38687090a6a 0x2cca099c55b0dfe 0x2d620bfc3a502fe 0x4f40a08b4115fe)) (q (w 0x4ca0c6c0e1177a 0x74c4a34133889a 0x86c1c882dd166a 0xf5c1ed813303c7) (w 0x21dc0c6817f1702 0x21c00b84cb0896 0x78c50d413383aa 0x634099871307ae))) (q (q (w 0x5c43b808703aa 0x4f407a8a788267 0x26c20c6c1c101c2 0x16fc2d785a30442) (w 0x244c55841e38096 0x6345a881e31112 0x1d845b48a170a6a 0x4cc15782ab161a)) (q (w 0x112c5c0855b10ee 0x5c0ea80870996 0x1ac40a8868c810f 0x21a099c44d0daa) (w 0x4c2043c017099a 0x134404341318512 0xb6c11b4017802e 0x1412043c017055a)))))) (q (q (q (q (q (w 0x2d3c1ff818d828a 0xac4145828903ab 0xab45dd82dd0566 0x2e040038017010e) (w 0x78e11b82dc810f 0x282a115c41f1665 0xe9411542379422 0x9165a08bbe8457)) (q (w 0x2d3a143c3d71369 0x4cc10b89b3031a 0xb7445e82b307b6 0x1c00b82ad177a) (w 0x7520c6c0871702 0x91415981d58562 0xab40c6828b0512 0x5c5c08007010e))) (q (q (w 0xac45a288e2810f 0x6360438017055a 0x2da4541817b058d 0x9bc4a44245969a) (w 0x22744e9847b048a 0x173429a8b0d0096 0x8845c18828848b 0x143440883ff0566)) (q (w 0x20d41378515177a 0x14d402582ad133a 0x17345868761048a 0xab41588b45142e) (w 0x21c0c684d70896 0xac4291418d802e 0x148a098c131055a 0x4c429582b1168a)))) (q (q (q (w 0x21c26b844b031a 0x13440434131802e 0xac400640878262 0x1c15681a715ae) (w 0x21c07d80171702 0xacc1ed81d48263 0x1c15680fb0262 0x3ee00b80871702)) (q (w 0x2efc1d4872d13b5 0xf6c099413181c2 0x21c5c080070262 0x7520c6c01701f6) (w 0xacc1ed818d1686 0x2e0400380fb0262 0x136c00b8087055a 0x228c13f4007810e))) (q (q (w 0x3ee02c8bbc810f 0x2952098c9f9124d 0x1cfa0c6c26d0172 0xe7c28741a78222) (w 0x1df42b2879883ab 0xb1e2138408848b 0xbb611883ab0a25 0x144a19dca75155d)) (q (w 0x2b0a1abc231126e 0x24cc43f4371926e 0xeae05780b509a2 0x144a0d3c113034d) (w 0x98a1ddc0b5016e 0x136445c426384de 0x28cc5f98b5e8793 0xfce0028b6a87d7))))) (q (q (q (q (w 0x22e4200c0c10209 0xfae1ec83eb082f 0x246c0018ae712fd 0xfae1f5841987be) (w 0xfaa08ec1410239 0x37409e43eb87b2 0x1d64205444d87d6 0x1e0c55087d088cb)) (q (w 0x2f8c232446b90a6 0xf6422683eb1172 0xf7c03f8adc889b 0x11341f580031236) (w 0x1c2421c87ba87d7 0xf641f5444d8c76 0x10f4549886687d7 0x89a237c42108cb))) (q (q (w 0x1f443e7806103fa 0x1f5a238c70701ee 0x2a5c127840f08d6 0x1b9c38384710d3e) (w 0x1364225846f0f06 0x13543e78751099e 0xec2237c4011172 0x2145548409077a)) (q (w 0x1354002857d16be 0x9bc42e40859172 0xacc0f183770fae 0x21421082ab087a) (w 0x1f343c187d10382 0x1d441f587d5099e 0x22e408284d50f9e 0x22e426c846f0802)))) (q (q (q (w 0x100445c84dd0802 0x78e259804e810b 0x20441e988c50a61 0x2141f583a51566) (w 0xc944ee837488df 0x26417782d288e3 0x11bc04283eb083e 0xe0423844738896)) (q (w 0x112c23780050132 0x137404280e30602 0x1c2c21c87bc8603 0x1f1c40b81e288e3) (w 0x10e43df87c11346 0xfac49184ad067e 0x107459c891108e2 0x1423983010132))) (q (q (w 0x112c237808501c6 0x1c5432a886083c7 0x15f4387870d0df6 0x10e43e043018b0e) (w 0x38c4bf44738e1e 0x38c0028b3888fb 0x11fc07183f288ff 0x112c23781e3010a)) (q (w 0x1ac421c86c083c7 0x26420e890a87e7 0x9aa0f1c1e3010a 0x113c23b84cd0936) (w 0x64c5148303074a 0x78e04280e303c6 0x113e15582af1305 0xd0c140881f03bd))))))) (q (q (q (q (q (q (w 0x2bb41f9844f003e 0x5ec0c583db08f6 0x11c423989231222 0x2d7c26a8a55141a) (w 0x162c2be809915e6 0x11441f580050b0e 0x135c04280e303c6 0x11fc5b5418b83c6)) (q (w 0x78c22880050316 0x78c265808501c6 0x1064042c1e309a6 0x7f45c1845c8317) (w 0x1f743c287e50d42 0x78e18084370fbe 0x10663ed84370e15 0xac40f1890d1545))) (q (q (w 0x9bc1448983089e 0xc136826b045e 0x21420c83eb1242 0x26417581870702) (w 0x1c52227c18b01c6 0x277a22ec7e5086e 0xc227846f921a 0x62c04c8381010a)) (q (w 0xc0421b859c889f 0x6c40178071136a 0x9ac117826f053e 0xfac042892104da) (w 0x26417583db0702 0x113c237818b01c6 0xe0404284190006 0xecc26e818b0132)))) (q (q (q (w 0x113455d8005032a 0xbe0c580e3010a 0x174a038c47d0315 0x1c426f807d023a) (w 0xbc0c580e3010a 0x2aec1d98194805f 0x38c0a04071800a 0x145d3411d8316)) (q (w 0xbac260897c8363 0x21408e844c889f 0x22ec22782ba88df 0x9b41ed8447045e) (w 0x11bc4e48025072e 0x135422680c107d6 0x2140c580e30132 0x504226402f805e))) (q (q (w 0xbc038c0710362 0xbe0c580e3010a 0x13e2227c4350d41 0x260c10e81b31426) (w 0xf6c45d822f159a 0x9413689c90182 0xe24267844d023a 0x2141f580e30132)) (q (w 0x47403e802f0316 0xbc04284cf089a 0x47649e8964805f 0x38c042802f00e1) (w 0xcb4565402f8316 0x38c00184d9089a 0xf4c1d983030326 0xbc5148005010a))))) (q (q (q (q (w 0xbe01784cd0316 0x3941f3864308c9 0x112c26e8357005e 0x22342f086d880e3) (w 0x2162c1857d0cda 0xdd2038c40100e1 0xe8c0238867060e 0x62e198891d0816)) (q (w 0x7045c4897b0545 0x11ac38786ff0966 0x103c20f84210fae 0x22dc11081670316) (w 0x160c2be875106ae 0x112c3e784dd005e 0x44c0a1418b80e2 0xbc0b388b68287))) (q (q (w 0x1c40c584dd0286 0x2b3a038c44b05da 0x1c445c84df12ae 0x62e03884de8287) (w 0x62c435811311e1 0xbb403888b90286 0x105c26a802f0896 0x50e1ee82f080e3)) (q (w 0x107c20e841b1456 0xbc12e8abd080a 0x62e1d2851305da 0x26e40b3841d1239) (w 0x144c176802f0316 0x10e4494418b874a 0xdbc04c41938c46 0x50c0bf421d874a)))) (q (q (q (w 0x1014115841d0836 0x64c10e804d021e 0xbb40c58aaf01c2 0x1f1a0a1c3a5005e) (w 0x112a0bfc7150872 0x1c41d2814307e2 0x50e200891a80e3 0x62e31184370e5d)) (q (w 0x112c03884f70a25 0x1f7c21b870e843b 0x2c0f681b68457 0xdc25884c5009e) (w 0x1454021806d06a6 0x1254193850b06ea 0xf5c1e7809909ee 0xde4cb8a0710ce))) (q (q (w 0x13e3a984370df5 0x265c4908b47006d 0x874295826104ba 0x106406a84d50896) (w 0xbc06d818b089a 0x1c40a180e10456 0x6de29481d4806f 0xf641e984f71455)) (q (w 0x1b1421b86b083ab 0x1c40ea8142843b 0x13542264037806e 0xdc130c44b04bb) (w 0xde038814301c2 0x10fc17986811241 0x144c1e883d90a2a 0xbb611883a90a1e)))))) (q (q (q (q (q (w 0x10bc0f1826f1129 0xc02027c04f087a 0x13c00f8281029a 0x1b445b822f136a) (w 0x248410e837509ba 0xc9c1ec83db0796 0x62c1eb839f05e2 0xdc20c822b05da)) (q (w 0x13e01780710286 0xf641e989b50a61 0x13c289850b045e 0x1c40a183d709aa) (w 0x219c1cf89b8809f 0x984027406d8702 0x1c40a1803700da 0x8c41d48512809f))) (q (q (w 0x78c0b6892683c7 0x1c40a18037005e 0x1354225404f809e 0xea4098404f809e) (w 0xbc01b8143155e 0xde038804f089a 0x1f343e8892f0fa5 0x102418f841f0fae)) (q (w 0x1f5405780b3081a 0x29a4393836d01ca 0x1f3c027c91b1172 0x1c1a038c02f006e) (w 0x107c21087d708d6 0x24dc05a8409081e 0x246c0178751116e 0x1c445c84dd0f9e)))) (q (q (q (w 0x22e426a802f10d6 0x13740278ac280e3 0x1c445c8009005e 0x1374561404f806e) (w 0x2ce56c840c80e3 0x22e426a804f0f9d 0xacc08a88a4809f 0x5c44c58577098e)) (q (w 0xbc0c9841f02de 0x3540a686b481cb 0xa7a06ac01f005e 0x39406a82691142) (w 0x58c311804f006e 0x64c4fa816702e2 0x35602783d9005e 0x299c55783251371))) (q (q (w 0x107c06a80db074e 0x26e206ac04f005e 0x227c072c3d70742 0x36c1eb88a3022b) (w 0x3540c5804f089a 0xf3420240d5805e 0x161c2be89248263 0xc7c497414388f6)) (q (w 0x21420789270262 0x19b444685170286 0x1a1a042c02f0db2 0x189c042816387b2) (w 0x13c01b802f0cd6 0xc94072408581aa 0x3544e38a6681ab 0x21406d83a7155e))))) (q (q (q (q (w 0x22da042c04f005e 0x35606d80b909ba 0x13c22680db0229 0x1f7421b870c822b) (w 0xdcc010813282df 0xf441ed8351085e 0x3941c0811501aa 0x13c06d802f089a)) (q (w 0x3960fd886281ab 0x21401780d50315 0x35626a8192810b 0x36c1d384d5155d) (w 0x214027802f01aa 0x1c2042c08504ba 0xbc19880718262 0x16c206ac41f0012))) (q (q (w 0x107c1e6809914c6 0xe744de8992822b 0x452098c41f066a 0x13c04280d515de) (w 0xb4c0984115806e 0x454557839d083e 0xdc04280d5005e 0xdc06a8aef009e)) (q (w 0x1c206ac085009e 0x240278037005e 0x13a004c0850662 0x50c07c40718132) (w 0x2420e807081f3 0x1c619584048013 0x1f0a08ac3cd0132 0x10e43df41318872)))) (q (q (q (w 0x4c438841438e1a 0x21408a804e8263 0x13f44aa86328317 0xe541ec89230a2e) (w 0x13c017818b155e 0x4c406a817f08e6 0x242388143006e 0x35628b80f88013)) (q (w 0x2602789c70011 0x101426b811506e1 0x2401b8333005e 0x13c4e3804f010a) (w 0x13c5ae844c8013 0xf5c45180858012 0x10dc38840f9809e 0x103c06a41158fc2))) (q (q (w 0x248407c808508ba 0xdc08a822b0832 0x13c1ec800902de 0x26004844d09aa) (w 0x15f4251863d09d1 0x250c27e404f8b06 0x16c2042c57d0966 0x131a06ac41f03a6)) (q (w 0x107c2d880d5065e 0x44c2e040d594d2 0x4564ae800881f3 0x62e07081a70279) (w 0x454435802d0011 0x124059402d805e 0x4544358113005a 0x62c0048037005e)))))))) (q (q (q (q (q (q (q (w 0x22016c009005e 0x256c00440b38802 0x2d45cf88b6822b 0x3840178927022a) (w 0x3840b680090166 0x256a059c0090166 0x384557833b016e 0x2401680b307be)) (q (w 0x133c004c02f006e 0x271c01bc417005b 0xb422680b3887a 0x24dc4fc89f2816f) (w 0x384557800909a2 0xb401b802f016e 0x26401b402d8166 0x26004802d0712))) (q (q (w 0x1364004402d8792 0xb6200802c806f 0x2bdc40b82270f01 0x50c23981f10872) (w 0x10e437f40b395da 0x1c419a40b78f02 0x4564e3843c80e3 0x113c34e416d805a)) (q (w 0x249c23a89da8317 0x5041df804707a2 0x1134070802f027a 0x24016803702da) (w 0x228c0fb41e3887a 0x11340f183d907ae 0x24016803702da 0x10d4374402d887a)))) (q (q (q (w 0x1334004416d8dca 0x26445c402d805a 0x78e01683850712 0xcfc0598439091d) (w 0x24441e985d9089a 0x2426d886909a6 0x113445c81e3005a 0x18c404c40b3805e)) (q (w 0xb405981e387b2 0x26dc20240b39172 0x22e401680b3074a 0x106c40640b3889a) (w 0x113405981f1883a 0x27ca01bc037005a 0x29dc023819113b6 0xf4c2ec813d0282))) (q (q (w 0xdc070802d005e 0x2b5c53b402d8012 0xbc4ae84db020a 0xbe01b80090182) (w 0x1364017802d07bd 0x10e43b440098012 0x2c2a016c0090dfa 0x152450f865f072a)) (q (w 0x160c2c3857d0132 0xe54201817e805f 0xd2c13d84050b62 0x26449183f31072) (w 0x15f41ec83db07a6 0x4c445c85830b0e 0x28b419a4037805a 0xdc11480b68167))))) (q (q (q (q (w 0xde21e802d0262 0x161c114811d0a59 0x2de10282770b06 0x13a08ec0090ed5) (w 0xda027c4b30882 0x24009413196ba 0x8761b384048323 0x21212ec4d9006d)) (q (w 0x11ec3e9804f1472 0x10f41c287d106ee 0x1f540f287d7006e 0x1f32027c1310f9e) (w 0x13e098804f04ba 0x10f4042c83710cd 0xdc574804f006e 0x97649d8502809f))) (q (q (w 0x10f4098838501a9 0xdc574804f006e 0x1bf421b876c806f 0x26448d404f8012) (w 0x356226843d0702 0x30c5174037806e 0x88405a82570326 0x20642a485150a1e)) (q (w 0x15f432386410bba 0xfcc13d85870b16 0x11ca016c02d07b6 0xc7c016866904fe) (w 0xe942048405009a 0x28ac21f844b006e 0x248c0bf833505de 0x25bc01b83a50286)))) (q (q (q (w 0xb601b83a5080a 0x10f443383a30439 0xb601688b9006e 0xdc1d280b30879) (w 0xdc1d2840512de 0xe0441988668263 0x4c445c843d070a 0x2eca016c037005a)) (q (w 0xda016c02d07b2 0xb45f2802d08a2 0x45421d802d81aa 0x15a42598bec806f) (w 0x1f3c2a4866111b2 0x1c9c17e84d504f6 0x103c2c185870afa 0x22e420f87d7023a))) (q (q (w 0x35601b802d083a 0xdc016841f03ca 0x4541b687d4822b 0x45601b802d083a) (w 0x107413d872705f9 0x4c601b811d005a 0x112c4d589610a19 0x133c3e884d90f9a)) (q (w 0x3540f784d50a2a 0x242c3858b0e4e 0xb420e88b9023a 0xdc3ea8131022a) (w 0x3560a9801e806f 0xb420e836d006d 0xdc267844c806f 0xbf413d8252822b)))))) (q (q (q (q (q (w 0xb42c3857d07b6 0x2484115804f1236 0x2d1c22e404f806e 0x45426c8419009e) (w 0x5bc48d844d005a 0xdc22684d5006e 0xb601b891b07b2 0x1a2201bc065011d)) (q (w 0x1aba027c15302aa 0x13e027868b02ae 0x62a047c0df1115 0x1144312411582ae) (w 0x304016411d87a6 0xf6c17e80d50263 0x271c04c842f02da 0x2bd41ef40d5887a))) (q (q (w 0x55c34540d581aa 0x4c400f414382a6 0x1c8c03a80208263 0xd440a18021805a) (w 0x1bda0b7c2fd0866 0x30400f417f82a6 0x29bc545816f0327 0xb4479843d07b6)) (q (w 0x1aaa0b7c9b501aa 0x1b320f2c6f502aa 0x1aaa0f7c6a702ae 0x50c17e421d82ae) (w 0x94e54581428457 0x3920b7caf502dd 0x1f343e7801f11ae 0x136426a80c10fa2)))) (q (q (q (w 0xb426e8751099e 0x5bc3ea800901aa 0x3544da87d681ab 0x2400983d702de) (w 0x3960ab800e81ab 0x1b9c1a88021014d 0xf7c17b8a6f06da 0x10f417e83e507b2)) (q (w 0x352010c0d507d2 0x27ea010c0210506 0x176408a40a787b6 0x30400f80d587a6) (w 0x29c1ef8021005a 0xe1c129401f87be 0xb40c980210706 0xf6c17e40a7803e))) (q (q (w 0x29e00f8b5d014e 0xe040ab87270d85 0x8400f83870d3e 0x29e01680a70326) (w 0x3062ea80e70281 0xc541d286430165 0x9fa073c0a70042 0x456010838d0c86)) (q (w 0xf6c1e985d903dd 0x4c40538021022a 0x1aa40ab86ce822b 0x145c4a6854882df) (w 0x12cc2c185870afa 0x17641ea822a84a7 0x841a4841b0842 0xf6c0b7422b814e))))) (q (q (q (q (w 0x1a9405b878882df 0xc8a05bc0090ee6 0x2da130c00907b6 0x29a05bc26104a6) (w 0x2dc0f2425390d2 0x17640b782530216 0x8ac0598395073a 0x39c0538021005a)) (q (w 0x44c36c40b7822a 0xb405b819281cf 0x17640ab86ac816f 0x841ed86d307a6) (w 0x2de0168193016e 0x45616e8939128d 0x107c05983a503c5 0x2ce0538021016e))) (q (q (w 0xf6405989af0041 0x2edc0c540b38322 0x840a9815702da 0x17640a140b78262) (w 0x106c17e80210263 0x64c17e80b70842 0x35401040b7805a 0xb40c989fb07be)) (q (w 0x2cc1b4813a81ab 0x2405b80d50026 0x42c1e981308287 0x354010802d10d2) (w 0xb40c98191016e 0x2cc191802e816f 0x1ae411486d10a2e 0x1aec36781930012)))) (q (q (q (w 0x50c05b86c30da6 0x4a016c0d5005a 0xb6016800907b2 0xf6c01684d50165) (w 0x78c010402d8322 0x114400f402f805a 0x2de00480130166 0x2dc016841f005d)) (q (w 0x23d447b401f803e 0x7c009402d960a 0x21405340098012 0x2601080b30012) (w 0x1b7a00fc4db1701 0x1dca010c6bb02a6 0xd6c3b2402f8a6e 0x16542c78802810b))) (q (q (w 0x1f1c45387e4814f 0x7643f240b38ffa 0x27942c889e0816f 0x1b7c3c5878f0a6e) (w 0x1e143c087890f22 0x2439d86ff0ec6 0x12cc2c88b5a81ab 0x1e643ce87950f4a)) (q (w 0x4c6004879f0dc2 0x50e2c785911001 0x5b60a781490d15 0x5be3e285350f79) (w 0x1b920c5c23d1779 0xf5c54586c102a6 0x1ba20c8c79507b6 0x184c442419382a6))))))) (q (q (q (q (q (q (w 0x1c020ecc0090642 0x79637086bd028a 0x8ae38681490ddd 0x29e211ec14d0d5d) (w 0x1da40e0858f0a6e 0x1efc3e387c5088a 0x3fc44242538012 0x9ec4a442618012)) (q (w 0x1bd435784850dba 0xc8413042698012 0x1f7c30a88ce8507 0xa7e00481430096) (w 0x242c8804b119d 0xbe01787fa85a7 0x29b2176c009000e 0xbde004804b0886))) (q (q (w 0x8ac0ecc1c103b1 0x163c17682f68457 0xbf630981d90ff6 0x17cc4168bcd0569) (w 0x1c3aa42b58be2 0xb4c377430191c2 0x8ac00f42d38de2 0x1e8c29a879a803f)) (q (w 0xc9e07f82f6864b 0xa0a15ac0090569 0xcae3fb86f10e96 0x6d2196c0b11055) (w 0x20220dac34906a2 0x12cc5d8432f814e 0xc8c57d887d056a 0x4c40fb832b03f6)))) (q (q (q (w 0x103c26d8b81099a 0x6441ec890507b6 0x7de004845b09a6 0x7dc266801f0261) (w 0x242698191081e 0x1b140c98798803f 0x97c1ed801f0263 0x8ac0ec879c803f)) (q (w 0x28ac5c083a90c02 0x132c22584d103aa 0x18020c9c00907b2 0x75451581f78752) (w 0x1bc2115c3d90896 0xad63cf86cd02a6 0x213419181fb10b1 0x289c26b80e11702))) (q (q (w 0x7da199c0090096 0xc9a0fbc33309ee 0x1e8c370879b0a6a 0x7dc1154333920a) (w 0xccc1ed82b5120a 0x8f20fbc45b07b2 0xbdc28e822b8292 0x64c19981f70c26)) (q (w 0xf6448283db08b6 0xf0c20781910262 0x7e12f801f07b6 0x1f14129858f000d) (w 0xb4a098c00908b6 0x4e41764191864e 0x50c1958191090a 0x2e0417e818b099a))))) (q (q (q (q (w 0xa7a09cc00909b6 0x1f742c78007099a 0x134c09881390fc6 0x2e041ec845b081e) (w 0x4c6004801f09b6 0x5bc372858f064d 0x2baa09cc7bb0f8a 0x24545c086ef0972)) (q (w 0x148428f84d10996 0x9ec23d85490de2 0x1b74134899b0cbe 0x1bb436b86e30d5e) (w 0xc9c47088250dea 0x240258007109a 0x1bd414187fa82df 0x163c26884cb096e))) (q (q (w 0x4e609c816f0286 0x153c26584b90fb9 0x147c24184810fbe 0x15b42a5899d0a42) (w 0x236432f827b1712 0x1c47088250eda 0x1b143ed858f0a6a 0x4c419c81390fc6)) (q (w 0xf6c00f825f0132 0x116c025840f07b2 0x824593401f8012 0x4e6266884c8263) (w 0xce59a8033013d 0x2b020b7c4b30259 0x2dc2688b81130a 0xc020c5c0090ffa)))) (q (q (q (w 0x18642d7818b014e 0x116c02580b30c3e 0x2ce00480b71012 0x1c4ce827b0ef5) (w 0x1fd405388030a6a 0x1e9405984d30996 0x97c40486d302fe 0x12c20783d907b6)) (q (w 0x7e004801f08b6 0x29e4848b930f3d 0x1f02059c06b012d 0x1fda0bfc7c50b2a) (w 0x1f7a0c5c7fb0b2a 0x1c3a0c8c7e30b2a 0x1fba0c9c7130b2a 0x7a0fbc7f30b2a))) (q (q (w 0x165c3d2401f968e 0x1df211ec9051012 0x8600f83db0042 0x79411589630d61) (w 0x266c28a89ec83cb 0xc84470867f07ee 0x94e1ed81e48457 0x4f4266844b03a9)) (q (w 0x229c40a80f50dfe 0x13444e588e10c32 0x1e043c28291081e 0x2400f86df0f12) (w 0x8ae004822a83ab 0x8ac4e580590781 0x14dc0ea878b01aa 0x1e3c2c780170ec6)))))) (q (q (q (q (q (w 0x1e143c087890f22 0xa44010801f081e 0x280c27c40d58012 0x50c19741d5966a) (w 0x267413d86ba8287 0x2426b89cb07b6 0x1e3c3c3878b0ec6 0x50c00b884d08b6)) (q (w 0x12240e1422b8012 0x7c11541c3890e 0x35426980210996 0x61434a401f87b2) (w 0x97c00f40218d46 0x35613b8826803f 0x174200fcb47003d 0x177a115c37d00ca))) (q (q (w 0x5b459842698012 0x14dc29d880482db 0x28c4bd87428523 0x4d600481348147) (w 0xfe214fc00907f5 0x241fe42b58012 0xbb6004836085a7 0xd7a17bc00906c5)) (q (w 0x241b242fd8012 0xcae00485c68603 0x2092197c00913fd 0x242d443338012) (w 0xcee00485be866b 0x238219fc0091139 0x2434243538012 0xd6e004858c86af)))) (q (q (q (w 0x27021afc009133d 0x240cb43618012 0xd8e0048a36832f 0x20d21b2c00914b9) (w 0x2445743678012 0xdc6004887886d3 0x290a1b9c0091701 0x2441443838012)) (q (w 0xe360048b9c870b 0x26821cfc0091591 0x2448f43a18012 0xebe00483ae874f) (w 0x139a1d9c00914f1 0x244ce43bf8012 0x80600482008783 0x1a1e1c0091291))) (q (q (w 0x2400b40078012 0x260048398802f 0x2e2c15782ab1505 0xf9400e803a8733) (w 0x2e2c52d8141013a 0x1a410d83910e22 0x763e1805f067a 0x96407a89590e21)) (q (w 0x221c43d82a7025e 0x7040f085c90b96 0xa343bb878d030a 0x15e41cc82dd04de) (w 0x132c3fc857f0af6 0x68440384cd0fe2 0x133c268875d003a 0x124414c852e803b))))) (q (q (q (q (w 0x15420d0c1a102ea 0x10f4541829513e2 0x7427a84f3042a 0x13c4526401d8342) (w 0xe6607f82268343 0x1e842c981a1100d 0x164c3eb401d803a 0x1a620d0c3d90f2e)) (q (w 0x18b427c43c98296 0x23ba0d5c1730356 0x1494214841f1462 0x22f42fd43cb87b2) (w 0x2e2c47785270a9a 0x741e581a11462 0x2f8c5e483d907c2 0x16443a2401d9792))) (q (q (w 0xa6414a83cb8a46 0xf565dc86f2852b 0x50406f80d90cd5 0x7041b843df96fa) (w 0xf645c743eb8642 0xf643e942918522 0xdb41c588ec87e7 0x41c54e438b964a)) (q (w 0x50409e86a90de6 0xf6c367815702a6 0x3842bd80070f42 0xfcc06382910eee) (w 0xfcc1ed80c687ef 0xfdc0a68710818f 0x1c3d080c70d9e 0xfcc14887770af6)))) (q (q (q (w 0xa4626d8196818f 0x16840b5827105b1 0x5f40c181bb037e 0x17dc46981df03ba) (w 0x1ac335416b8582 0x3443e9427180de 0x334065866a8583 0xa5c1498a828197)) (q (w 0xa5e4eb809e8527 0xfde09a85b90675 0xfe650680990fa5 0xfee21e825f0fa5) (w 0x42408581b10cd5 0xf4c1a680a9020e 0x52c38883df0132 0x1aa41fd89d70d9e))) (q (q (w 0x6aa1efc7d307f2 0xfe610c82dd0996 0xbdc22f84d30fe1 0x7f419e81df15e2) (w 0x1e321fdc7c30d52 0xf4c3e943fd8096 0x54435484018bb2 0x100e36783df0de6)) (q (w 0xf0c19a866f0385 0x1ddc1fe827b0666 0x1cf43d98805000e 0x103c41183f3018e) (w 0x1b3c2b38403087a 0x10f45a387d28387 0x1bcc0a886a90802 0x70c40386cf07be))))))))) (q (q (q (q (q (q (q (q (w 0x20140cd88068387 0x70c0cdc5950b22 0xf7c37981510d52 0x15d427c41c38d9e) (w 0xfce16e81b307f2 0x2a0c1fcc1d1026d 0xe4401e89e707e6 0x1aa40e187ff0436)) (q (w 0x1b3c1ef86f302a2 0xcf446989a88387 0x133426784cb0676 0x2e440ef43df818e) (w 0xcec1c283b311a6 0x1ecc3f4833d07e7 0xf7c3c64401818e 0x7b410d820f0eba))) (q (q (w 0x163c00383fd03aa 0x20141a782a1100e 0xfa439386431146 0xf7e0e18b53087a) (w 0x70c1ef83e30e55 0xee454383c287bf 0x73c20a82b50ada 0x9bc39e87b30fc2)) (q (w 0xd5c2e288070de6 0x20142ca83330cde 0x31c1ef87ff0536 0x10020e7c1c3051e) (w 0x2c644f5875d0406 0x73c58e866b0022 0x184411182ed0082 0x1f0c1ab83850766)))) (q (q (q (w 0xa3c06387b30fd2 0x20142ca828b0eee 0xf7c3ff81c30536 0x4f402380f500be) (w 0x16f41bb86a90282 0x1e3415781c90386 0x73a020c2b11046 0x1ddc06383850446)) (q (w 0xa6c40285950516 0x190c1ef87ff0386 0x7260e183e7087a 0x1040e7c2971329) (w 0x1e3441181c90122 0xabc0e681d10562 0x3d40a081730386 0x22f40e180ef027a))) (q (q (w 0x24616081c28083 0x91c079801b14e5 0x2ac07940ef9506 0xf8c0778175035a) (w 0x2440a0813d07ce 0x70c020829305ba 0x100408087e08083 0x1ddc1c08839080e)) (q (w 0x1e34411843d0762 0x48c09080bd000e 0xb4437985950566 0x1d740798147100a) (w 0xf6c1f4872707c6 0x85c10481ad0d52 0x1c441ef87ff0386 0x24616e81ed0082))))) (q (q (q (q (w 0x2ec0dc87250cd5 0x10741d681170766 0x1aa407789950062 0xf6c39383e707c6) (w 0x3cc07b81470b22 0x1e3437988071046 0xaac156823f048e 0xb740e680911506)) (q (w 0xf7c3ff81c3018e 0x1aa2018c0410e22 0xabc3798147039e 0x1c4407882db03a2) (w 0xc4048c2930082 0x2440e140318386 0x1a426a87c28123 0x236c2d78135025e))) (q (q (w 0xd5c19d880701ee 0xb44156878d1046 0x66c10b875d1506 0x1bcc0a386a91602) (w 0xf7c3ff82d5018e 0xc406180410e22 0x10604882dd039a 0xd3428080f50801)) (q (w 0x10bc3bb843d0702 0x1c9c076875d000e 0x12c104859107d2 0x1e344118a83100e) (w 0x1045dc82ab0566 0x24416e81ed039a 0xf7c3ff81c30062 0x1061a589be8063)))) (q (q (q (w 0x1bca048c3e71145 0xc43d08155172e 0x20bc3e940ab8d52 0x1dda05dc0ab00d6) (w 0x5ac16c81df04c6 0x7ec19d85f711a6 0x1d74428878d0aba 0x28405a811100be)) (q (w 0x19ac0a0813d0416 0x1ecc3f480bb0196 0x2b942c980c70e7a 0x1e8404888070156) (w 0x5241ea40bb8062 0xc43d080bb0e22 0x24b41d540bb8156 0x33c0a0804704e2))) (q (q (w 0x9bc13b87771622 0x1c441f4880515ca 0x1ffc5dc86f30292 0x2ac01887a10176) (w 0xb6419985f0817b 0x7b4108875d0586 0xd3c1a880bd0066 0x190c15083e90e4e)) (q (w 0x2ec3ff8b530722 0x24440385930156 0xce01887a1018e 0x2ae17c8a410541) (w 0x28fa05dc0331329 0x1bcc0a78711069a 0x1c9c05d86a902aa 0x10f401887a10066)))))) (q (q (q (q (q (w 0xfec3fc40bd8066 0x1924455860f109e 0x1ffc19e833306b6 0x20141c483810b2e) (w 0x10f41bb83e90e4e 0x42c2ae8033018e 0x1d740fc878d0096 0x41c084866b1632)) (q (w 0x1c440aa86f3017a 0x1e8405d86a9029e 0x6e41d940338062 0x3d4335802903d6) (w 0x82c5d480af0f1a 0x53438880c700e6 0xcc36781570d52 0xc43d082d703da))) (q (q (w 0x132c02b84c8815f 0xc6c18c809f09f2 0xe4401e84311516 0x2bc3ae81fb0ffe) (w 0x55c3548a0d03da 0xcc36781530de6 0x24d202bc0310f42 0x16c42cc84b10666)) (q (w 0x10f43ff837706da 0xff40638431007a 0x1bcc0ab86a9141a 0x1e8401986cf02a6) (w 0x134c16540af8062 0xdb41d384ef0ff2 0xf421e87ff06ee 0x1aa450683fd018e)))) (q (q (q (w 0x1b3c0a986f302ae 0xc43d085930066 0x201414082d88177 0x2ec21585d900ce) (w 0x164c19985f10c92 0xff406380af100e 0x55c35481530de6 0xc43d080330d9e)) (q (w 0x144059405780ae 0x10ec18d82a100ae 0x1bcc2188a8b0842 0x1c440ab86a902a6) (w 0x1e8401986cf029a 0x42409340af8062 0x42c163405180a2 0x14402b88230aba))) (q (q (w 0x10f42ec83c7077a 0x1c4435486f3015e 0x1b3c0a6815702a6 0xc601887a10066) (w 0xd7a019cb2b0ab9 0xfa400b40518382 0x2be48788b680af 0xbb2059c1470d31)) (q (w 0x135419b40bb8c16 0x36444740bd86ea 0x12c3be40cb81be 0x7340e8809e819f) (w 0x3be0d0823c81db 0x3de3cb85990fa1 0x1e5a08bca4d01dd 0x13440cb4121920e))))) (q (q (q (q (w 0x4be04c81208247 0x2120b5c3891492 0x10b426140858646 0x45a097c0ef025e) (w 0x10f208bc12f02d6 0x2d1c090412f82d6 0x45c27d801d025e 0x176421e40ef81de)) (q (w 0x486234844a822f 0x3bc05383d901ed 0x3be20788a6814f 0x1d8a07bc37705d9) (w 0x4be4d48787075e 0xd6a0b5c2c5019d 0x3c404f419b8c9e 0x68620a832681e3))) (q (q (w 0x5a0e1c5910f8d 0xb7414687d50b1e 0x4c127821b0fae 0x15c3614017820a) (w 0x16443738013028a 0xe2a0e4c7d10fae 0x21ac4fb8045158a 0x15c566828d16ce)) (q (w 0x16440e48707000e 0x4c0f9824f0fae 0x5e08280170fa2 0x4140e4c8d10025) (w 0x73e06681410036 0x1f442ca80070025 0xf8c5cc87d5148a 0x1e5c0f5c11f07d2)))) (q (q (q (w 0x1a7c0e78707029e 0x6c0e441cf802e 0x1e5c38380cd0282 0x73c3738155028e) (w 0x272200dc0170d3e 0x2b3c0a08bc70512 0x1e5c37387070026 0x1b0c0ab81510296)) (q (w 0x5c34f80030036 0x10ec5a480a88037 0x10c03c800700ce 0x21ac2c88b7d008e) (w 0x1b9c1598b730fae 0x1a7c46886c302a2 0x21dc3e8801b002e 0x6e14482dd035a))) (q (q (w 0x52c37381eb0d85 0x1a7c00d8707028e 0x50c02b401b802e 0x1c1c361803907d2) (w 0x944373814702a2 0x5c34f801b178e 0x2a2c39440138026 0x4c082401796a6)) (q (w 0x6e04685008027 0xd6a02bc243148d 0xccc4b8408d8ca2 0x3362aa84b30b22) (w 0x1c4a048c0911329 0x12c3b141059206 0x73e5a385b08393 0x16543b8884d1301))))))) (q (q (q (q (q (q (w 0xde430141eb8ef2 0x225c43341f386f6 0x82e06f801283f3 0x25da093c34d024d) (w 0x2f409f421180fa 0x50454a80bd887a 0xf3c05e422389b2 0x50a05ec1410446)) (q (w 0x88e21e83d9168e 0x1f4211ec8bd014d 0x472111c3770446 0x234254411d87ae) (w 0x91e1ed8012811b 0x18b2127c44b11dd 0x1aaa128c1d30aea 0x1a32131c68904f6))) (q (q (w 0x1eba138c689029a 0x9de17082e50946 0x172147c2cf1401 0x27604e809f0086) (w 0x27e30780f70879 0x2a1205dc0bb09d9 0x135c0cb40f78132 0x3de17780f68527)) (q (w 0xca44df84d70389 0xadc07b82f10982 0x109c2d3855d0bae 0x10c421e40f78aba) (w 0xf8c1f38624838b 0xa241428888852f 0xade03483008543 0xb0636985530d9d)))) (q (q (q (w 0x102162c9e31499 0xb0c06740418682 0xc02980948587 0x25610682dc80a7) (w 0x19a163c20714c1 0xc3427442cb90ce 0xa3c1fb42cf8616 0x13745cd428f8252)) (q (w 0xb4602582cd0e92 0x12c4e480471121 0x1c0a0828d10fe 0x11b439142d78afe) (w 0x8c02b892b043e 0x13444a81750256 0x1e0444882c50212 0x21fc16b80dd05ba))) (q (q (w 0x15fc003828d0096 0x1e0446e889085af 0xb5c02580dd01ae 0x72416182d7027a) (w 0x13741688a0116f6 0x2c1a06bc04b0f02 0x1e0206ec0b10256 0xf3c18342d189ba)) (q (w 0x4a4168891685af 0x1ee206bc04b01ae 0x63c12084dd155e 0x9ac1338b79156e) (w 0x1a0c7c007051a 0x9245ba4241858e 0x1c14681890352 0x3745c641a98482))))) (q (q (q (q (w 0xa340d482dd000e 0x37626e818f000e 0xa3426c88cb05b9 0xb220c7c029000e) (w 0x6a65a182dd039a 0x85c1098a511165 0x1c5c6828d05ba 0x15b42078ae88483)) (q (w 0x27441bb80668493 0x19dc32787d10f9e 0xf643eb83d90492 0x2e1428a855b057a) (w 0x7b40d784d50aa2 0x150c459812b039a 0xa340c7824105ba 0x734489418f800e))) (q (q (w 0x8fc16e81a50483 0x1c146826704d6 0x6942a1418f831e 0x8fc12041a585ba) (w 0x90614682dd1686 0x3740c783d90f71 0xab40d440dd800e 0xa343e085910f8e)) (q (w 0xb7426c8236831f 0xa40c7828d012a 0x3741468b8d04ce 0x148c2ca87608053) (w 0xab40d4c2b1031f 0x9260a18b43046f 0x37412482410051 0xa40c481a48053)))) (q (q (q (w 0x28645c241898512 0xa240ba8189169a 0x70e0e187c08313 0x62444a83e10596) (w 0x626144817501ba 0x136426a824f1699 0x10f45118b470ae6 0x54437a424190ce)) (q (w 0x228436882b3049f 0x9ae2ca86ab0286 0x131c12088971699 0x22845de85ab034a) (w 0x52c0c9424189aa 0x228436684dd0482 0x5fc0a1826b0d4e 0x5d40b982890312))) (q (q (w 0x50a0bac02901ba 0x6260ba80dd046e 0x1bc2120c28d0479 0x1a9c155826b82a2) (w 0x90429183e90d9a 0x6240ba802901ba 0x5d401485428483 0x2dd215ec189051a)) (q (w 0x1374163c2b1055a 0x1d1215ec175057a 0x1bda164c28d047a 0xb2415582cb82a2) (w 0xaf435683e90da6 0x5d40c482410b22 0x1d12014c0dd0052 0xa206ec7610b1e)))))) (q (q (q (q (q (w 0x21dc1634175899e 0x1f120c4c1750052 0xaf600382418b1e 0xb74011821516e9) (w 0x1f1c15e828d10ee 0x8e0ba80290312 0xf42014c20f05b9 0x36e17f83a901b6)) (q (w 0x288c1e281e31479 0x1df42b1879c82eb 0x78e0a6864a8313 0x85629483a30a1d) (w 0xa3641c813b0025 0x21142ad82150bad 0x211420f85d7051a 0x158c37742158ab6))) (q (q (w 0x854511428d8dbe 0x1c0210ac55b108a 0x2ce0b686e10166 0x20ca0b6c249014d) (w 0xa54053424985de 0xaf6166883e852b 0x8b2038c91d00e1 0x1054141422d8ac2)) (q (w 0x14e0b980528507 0xf02163ca1d01ad 0x6cc0d542c98a6a 0x6ce02583ea8357) (w 0x217a14bc3e9052d 0x165400442d18b2a 0x6862ab81a08013 0xb5a06ac59701a9)))) (q (q (q (w 0xdd40a084d90056 0x50a015c38700ea 0x16541644295852a 0x4761ec811c8593) (w 0x1dfa06ac53d01a9 0x5a216bc7af0ac6 0xc441e881110606 0x102a17cc3a5166e)) (q (w 0x73e20f81cf068a 0x13e217fc96b1129 0x94418c82ff05b6 0x1c0a18ae1099a) (w 0x108420d82f115a6 0x1c20f8143083a 0x1c20f814309a2 0x1c20f81430996))) (q (q (w 0x94413f87d484a3 0x1f5a17fc0070286 0xbfc2c7825104fe 0x1a9a17fc0070286) (w 0x2852183c6ab0b2a 0x288c5228389077a 0x69422382648617 0x23141448b450aee)) (q (w 0xe4c5a4818f0696 0xab42d3830b02da 0x8c1aa8a230562 0x69612882ff000e) (w 0x9463f1858f0fc9 0x996356858f0d55 0x5b217fc201060d 0x18c0cb82ff09a2))))) (q (q (q (q (w 0xbfe2bf802300d2 0x4fc2ea80450235 0x74406e83ff0566 0xe4410d809b13ce) (w 0xc2e0d2816d1686 0x19413282ad0919 0xbfc18580230402 0x48a186c87700be)) (q (w 0xc34158826500ca 0xbfc185857f0046 0x2d140d4430d80be 0x50c03282ad032e) (w 0xbfc185830d060e 0x1c02f80230afe 0x132c0ec8b6885ff 0x3742078431161a))) (q (q (w 0x21dc0118007087a 0xb7415089e70722 0x76610081a50436 0x4941a8806b00b9) (w 0xf400381370616 0xe4443b81d90252 0xf610d82dd0516 0x1760e881d317b1)) (q (w 0x86c16e828b007a 0x163c3c8403d8722 0x93c36841258f1e 0x163c16586d283b3) (w 0x5dc44a828b03b2 0xac4003803d04ca 0x163c37a4177855e 0x2de12880ff016e)))) (q (q (q (w 0x30c0bd85ad0269 0xa1417f812b04ce 0xe408289e703da 0x37411f857f0402) (w 0x5dc43b8125016e 0x4ca01cc1a5000e 0xe601c803d0252 0xe40828bbd1201)) (q (w 0x21dc00380dd050a 0x1864077403982ee 0x213c1bb85c9087a 0x103c04f403d8366) (w 0x70415382610bca 0x159407f8b690642 0x22242828b0d0996 0xbfc0d28039055a))) (q (q (w 0x8c0bb820110ee 0x1c15980dc8047 0x5dc43b80230556 0x1bd42ca86f08047) (w 0xc1c0c981470073 0x1c1598142813f 0x16543c740b78046 0x2ef43ea40ef8f16)) (q (w 0x51c0c941058512 0xe41838595020a 0x1c011816d016e 0x5b405b809e820b) (w 0x1f4204fc0070046 0xa24082809f177a 0x50c15681a90046 0x4a003c023000e)))))))) (q (q (q (q (q (q (w 0x1e003802387b2 0xcd204fc16b0e76 0x14c205bc53704f6 0x26441534105878a) (w 0x128c53582ec8257 0xe1c5b8802a828f 0x444447416b964a 0xcc07b416d8226)) (q (w 0x208c2eb855d084e 0x3de544877a8067 0x5de34b85590d59 0x69636f85590ded) (w 0x2620d4c01f0e0d 0x136428e41d9941a 0x271c00f420187b2 0x28a100c7070402))) (q (q (w 0x28041c140a38452 0x228c38a840f0e26 0x6a2133c6db0e22 0xa1626782670c86) (w 0x1c320d4c4d50351 0xccc337840f135a 0x1c3c2c88a01165a 0xa1410088a30e2a)) (q (w 0x99c32181a904ce 0x80604c80128353 0xc841764267885a 0xa262598afc850b) (w 0xd610b80350139 0x1e6a04ec1c10765 0xa2e122879f0592 0x1b8200cc01908c1)))) (q (q (q (w 0x9ec14086dd000e 0xbfe4e7801e8543 0x1aba185c00513dd 0x67c23142a18542) (w 0x2a2c21e419f8346 0x2c8c06583108347 0x1e5c1d2839702da 0xd0a186c2450197)) (q (w 0x29c02f83af0996 0x33c0cb84d30f36 0xc36186806f00fa 0x132c14583d90f45) (w 0x1d9456f826f019e 0x942698003061a 0x1df2065c7970196 0xcec2dc81350202))) (q (q (w 0xa2a09ac0cf014e 0x9a4075840f148a 0x1df41228101026a 0x1c0406780a700be) (w 0xe541de87990196 0x1e8c1ed86bd072e 0x134c3cb83d9064a 0xe145c883b28197)) (q (w 0x40608082d2826b 0x288a134c19b09dd 0xa0416884b103f2 0x156c42285811786) (w 0x11ec003818903f6 0x175c46480230c56 0x13740cb41f9899e 0x136433e80d303f2))))) (q (q (q (q (w 0x8bc1aa80d70b9a 0x78a069c5d7042a 0x2f0c0fc867d1596 0x62400280031176) (w 0x65c0698023000e 0x22841aa80d709ba 0x38c0ca40038ab6 0x38e2ff82b881a7)) (q (w 0x175a001c4d50005 0x135410a419589aa 0x135436c41e38462 0xc0f188910ac6) (w 0x5241464003832a 0x43c26a81890c96 0xcc400380f90816 0x3e420f855a81f3))) (q (q (w 0x2112001c4d50006 0x13e2001c00309aa 0x94a07cc349069e 0xe0c37a410f800e) (w 0x1ba42088a868293 0xcac2a28a4104fa 0x15ac377872707b6 0x13ec37186d7019a)) (q (w 0x1654199866f0cbe 0x14cc2a985170292 0x290437441898dea 0x12cc54386ef0822) (w 0x9cc2b586e30dae 0x1c9c1ed832b0a8a 0xccc337865f09f6 0x14cc2a985170b2a)))) (q (q (q (w 0x62437080070dba 0xcaa0a4c6f50292 0x52637a81490542 0x1a1a0c4c5bd0879) (w 0x2ad20cac0df01b2 0x78e18882f90222 0x78c0ca8113061d 0x14ec063884d0a6e)) (q (w 0x21320f1c24b0026 0x1a1a0fcc24b09a6 0x2aaa083c109020e 0x14ec0638013079a) (w 0x4c0a080d90496 0x4e6125813884a7 0x14dc11684db12d9 0xf2139c24b109a))) (q (q (w 0x65c3558b7703fa 0x1d5412484db022e 0x19142e288a70d26 0x13643e2801f04e6) (w 0x3d406f81070f1e 0x4e4400813f0282 0x4c2c48253087e 0x1854426853b018e)) (q (w 0x7e43fd824b03c6 0x6cc3c741078a6e 0x45c355837d03fa 0x136c3e2801f032e) (w 0x4c2c4824909b2 0x92c0f18615109a 0x17c29b81f90ff6 0x138429d80c7020e)))))) (q (q (q (q (q (w 0x654547868684a7 0xdc2139c07f00f2 0xdf40fe80bb093e 0x1ac03b86ab032e) (w 0x1de02f85890af6 0x213412984cd10ad 0x5bc3c742538496 0xbcc180860d1336)) (q (w 0x65434383a907a2 0x1cc037806b032e 0x1f14190805f0b12 0x31c426810704e6) (w 0x7e43fd80130a76 0x94c3aa81e30c2a 0x14dc09c88010496 0xe6c4b382d284fb))) (q (q (w 0x122c34382e70142 0x17b431c828900fa 0x65430c8649032e 0x80c0fe86290bd6) (w 0x5e403b860d11fe 0xdf40a382850176 0x2004259827d0d56 0xc8412987550272)) (q (w 0x41c02f82730f8a 0x78c30a81f90ff6 0x16242bd8713109a 0x4c29e85370b02) (w 0x1de29d80c70496 0x92c00983d91099 0x31e1d487188177 0x4a029c06b00a5)))) (q (q (q (w 0x33c04f884701f6 0x33e003882080d7 0x41e26b80fb80d6 0x1aa09cc0590025) (w 0x23e414f414785ba 0x192444082ab062e 0xdf416389d100be 0x81c1068b0d0d2e)) (q (w 0xfb40a381ed0412 0x3ec035809f0aae 0x12c08387890642 0xa43c5410781ae) (w 0x12c03580fb020e 0x12ea014c09f0272 0x121c0ff40fb8336 0x13e426584c8820f))) (q (q (w 0x96209cc2190926 0x7b416e826f026a 0x51e19d85dd07e6 0x2aa0bccbe31791) (w 0x175c39383db052e 0x6561e487008157 0x1aea0cdc4d50d81 0x88426e8197002a)) (q (w 0xcec28a85af0a1a 0x1b2c22580d706ce 0x133c36685950a6a 0x1b241ec86d10d82) (w 0x21144b7813a802b 0x1b041eb88a3002a 0x78e26786c0802b 0x65c0fd82dd0d79))))) (q (q (w 0x13ac13781ed09ba 0x1b3423d84b30592 0x163c199864903c6 0x35c00a86d30aaa) (w 0x1b2429a86cb0d82 0x264a00ac3d90da2 0x282445182cf0962 0x192441886d30032)) (q (w 0xccc1ad85170a32 0x1b1c2ca847b06ce 0x35c04c833907ae 0xf64368853507a6) (w 0x110426786cd0062 0x1b2400a80310bae 0x1b0426c86cb0d82 0x158336)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(1,13893034107),(3,1581239),(4,36876702119275415650943024),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,214),(10,118207701172248),(11,16174522521),(13,7711446172624418381967),(14,136905371951218),(15,1094496220117393614),(16,8486322008206566809616),(17,249),(19,8486470663288824971407),(20,8389353535),(21,113813010768017),(22,4243016880121228509206),(23,1117021362663121002),(24,1982578),(25,16241631355),(26,524949448326762068645235622033),(27,37783101309046414865981457),(28,1117024659453255708),(30,264946674384318914057694560270),(32,1090000316467355818),(37,516155),(39,85772108693569),(40,316949526648469115558536011802),(41,6494033124102673408139),(43,16712007861),(44,118209916428351),(45,66498447057536491931697290),(46,8892267489019131265169),(51,16711811229),(53,1572927),(54,1094492920978464918),(56,1053963273782313099),(59,136347428249630),(66,1116998272919207993),(67,139104395911368),(70,316949526648469137000623489066),(71,118208171483271),(72,16979796113),(74,106115221545105),(76,1761484),(78,38690127764705702582804506),(79,1294399),(81,37783396492986988307603485),(83,1572993),(84,66498742214450520209424524),(85,16241598587),(87,8486326530506415587471),(89,105563720745104),(91,38690127778221449468633113),(93,15436013623),(94,114363102126222),(95,14765711505),(96,7896026206101245640838),(99,1094492921112477875),(100,1089998668676251814),(101,73450914493193647333367872),(102,4612217506962676211774),(103,12953436223),(105,968389382498607239),(106,1042418959786412277015595376678),(107,639039),(109,8966158069548157690003),(110,9298276004824792498305),(113,9335151500565276950684),(114,5387097863744825860121),(115,70730240837517654205972586),(118,114360820310152),(119,136355549028410),(120,7674678797361529102476),(123,138550679920694),(124,1085495068377850032),(125,11693407061300033534034174736996377386904019402786),(126,1139547061408719001),(128,104576584812092059776671775),(129,981872140411322506),(130,138555110105268),(131,1349348909589096857882681025443643410027397137),(135,118209782202524),(138,76171477090076993397162136),(139,14765686929),(140,7084297404314104045593),(142,139103993290967),(144,15705383139),(145,16173744174),(146,138555109154874),(147,8117508757464802345108),(149,36876185542871413044887578),(150,109411771653779054783848495),(151,6125867125761139845212556235235342),(152,136902151102633),(153,86871888822416),(154,21270122678714374322328705482103250970),(155,7674638260566769148044),(156,623994625255227819457963720873),(157,1094495670428688586),(161,138555110064257),(163,17630790914074125609473191450741633142859612995598),(164,74959156763271189135605788),(176,29922832695026112912244742),(177,968354193495605368),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,9298140911678505844881),(182,8080538682834816122944),(183,896306371543924372040243961903),(184,99515601338502),(186,1139545412141285595),(187,138548129783824),(188,16712081627),(191,1117024662808698958),(192,16711909521),(195,133604085973038),(196,14765645977),(197,1117024664687747178),(198,1089987120582672534),(199,9150666023438097121409),(200,1117024663614005338),(201,1117024659587473438),(202,864777999537930265),(203,11677450286),(204,55919534564749182701256838),(207,13208400238163494641705),(208,73446966471086422723354653),(209,13960282269),(210,138548935090204),(211,8080642278820653785222),(212,121509457936414),(213,76171219020328988810092713),(216,1089990971020664967),(217,264946674421302480245042307086),(218,8597178146578054185105),(219,1139544310817661106),(225,1135039061318180942),(226,16980246685),(227,8633909488645743829134),(228,12214329398),(231,9335169527060226564250),(234,74962293209714411527741616),(236,14429692049),(242,105563720745112),(244,1080950782457741424),(245,113648177664763679797084214),(247,1080947483117224001),(248,14832853201),(249,123314603015258981840576578),(250,11142477469355365228582),(251,1117024664419311718),(256,204),(261,10671546503),(264,118209245339783),(266,15704932475),(270,1116971880478679065),(271,1080963428250927248),(273,131950053294161),(275,3947868970543292301326),(277,2596428235151278485000948348665873),(278,13355924648408021327914),(281,100067639189650),(282,133053122248883),(283,9335169525958969720961),(286,12349448321),(288,1117005965943611470),(290,119859653337152),(291,153),(292,1139544312495554773),(294,16912867451),(295,1116978477548118033),(296,1135043460169998426),(302,95207409831694017164361778),(303,14832820381),(304,3394610777814538207261),(305,9150269686871960772624),(306,1135043455203942416),(307,2072797),(308,316949526648496161897325248560),(309,1080949679992283153),(312,711652313672458256),(315,1630431716156735555),(316,302093035074279451152825499674),(319,16175038679),(321,37782879876059936313393181),(322,12322906976431257542670),(323,16980304080),(324,13577366650333239771216),(327,316949526648234912983139139598),(328,15502655534),(329,15771090990),(330,1135039059909247105),(331,139104463184025),(337,1414197357163462698),(338,1414197357163462682),(339,1414197357163397146),(340,11585104749883086422042),(346,12765696388745191374874),(347,12322780866295170981919),(350,11142297321521979711530),(351,124806650757288),(352,1135040157205880856),(353,12885418031),(354,16980582607),(356,4501550551669362114616),(357,1134992876326035473),(361,12765696388194831515674),(363,15704481859),(372,1116971880478400537),(374,1504246261309063182),(379,1504246261309030414),(381,1468229558448218118),(382,1504246261309063238),(383,8966113033551817031834),(384,1504245711217672206),(386,1116971880478384153),(387,1117024658647949328),(389,8966153565948462940307),(392,1094495120403939478),(393,134156727500975),(405,563016481592819768),(406,12416606359),(407,316949526648266451926372466710),(409,1860057023036440638),(410,38690127778222552604196920),(413,1945625415956480062),(415,1891582220428034110),(417,1080969473349263407),(425,1873567821918552126),(427,1927611017446998078),(428,15704481907),(429,1909596618937516094),(430,864786796167815192),(432,38690238400125353480118301),(433,37783285803524145908678718),(434,316949526648509678744729436222),(435,4501550553319300980798),(436,827014676003959742973000204302),(437,118211594494102),(438,2040012),(439,120410617782426),(441,1425454),(449,563016481593065534),(454,309520677302469789538792636433),(459,118211594018951),(460,32342123247851515010064398),(463,1909594969401598011),(464,4722897966453506850863),(467,37783285803524144297918512),(471,38690127697123120131727374),(473,4722915986899330220058),(477,133605830647955),(479,576523978181894170),(481,38690127778222551798890552),(485,9298239976027773534337),(503,91281020652813374028300302),(504,129207314866386),(506,7600923328665922953231),(508,7674638263316622016657),(511,810742502202261534),(529,1139531116342476954),(530,1139531116342493384),(549,15705358563),(552,133606435152087),(553,1693423836756623461),(554,14698094737),(557,16913219707),(578,1116992773615968284),(582,810742502202146832),(597,101717040849042),(598,14765629585),(603,1117021362126258219),(605,61147023406922231373257586619848196130),(606,2535581007851665260734022372622370),(607,124526480408519690563682384),(609,9335169527061703000269),(642,810742502202245148),(661,1139544311555612853),(673,8855306451275415355536),(685,16913350779),(686,16242131067),(717,14351864145614343323654),(718,981871590387089498),(719,14315123789751604543522),(722,15089887040847405711394),(723,1802441),(727,3547451),(733,3350817),(737,2941275),(738,3514715),(743,14430118033),(745,968374535870169230),(746,10671513742),(747,16242262139),(748,14228791441),(749,11437499272096421175334),(750,3547447),(756,1859759),(759,80273610948675),(768,981872140411388050),(769,15052993570294320398402),(775,3481935),(776,3514703),(778,1117012566570098778),(779,12952477745),(780,3416411),(784,118208171557017),(786,9335169527061300281544),(787,1035908187906162790),(801,14832853192),(807,3481969),(808,3481963),(810,8855148803289835233310),(812,3449203),(817,14020088512500382261301),(820,13356005721448725102666),(822,1080944184179867760),(833,702641815480746012),(835,1116972981198831736),(876,1053922586415644778),(907,911187042852144603715137839207),(908,12215279762),(910,819735405792378934),(912,990912328639283375),(915,1671321),(917,16174973137),(922,819751349247926335),(925,12215107647),(930,1135006073687965820),(938,1135043457754038391),(944,1116991675178483832),(1029,968361341193633816),(1031,1080943079298834479),(1032,1099011914909573335),(1033,3383655),(1040,12215238719),(1041,16913416315),(1047,118208171548814),(1048,3481959),(1052,14228791499),(1053,139104060407925),(1057,100617260548135),(1058,15705260155),(1061,136353804632183),(1062,136354878374007),(1063,11142315338119512449038),(1067,1117024661198004336),(1069,302093035074274944803613655062),(1079,1134993977985957913),(1081,119858982248502),(1082,711655061109342238),(1085,3449143),(1092,981883686357368922),(1095,864771402066083904),(1096,80273610948666),(1097,138550546145436),(1098,1135013221318951068),(1104,16980238489),(1105,16980353224),(1107,12765628834750780792858),(1108,16980336794),(1109,3481903),(1115,8486326530506415587462),(1117,1116998273120706712),(1118,12953518253),(1120,3383607),(1121,777500098112323837167787786299),(1122,139102919491794),(1123,1139544860908986573),(1129,3547439),(1130,119857237680263),(1132,3416445),(1135,819739253143093302),(1138,12215066743),(1139,1116992773750186014),(1141,7084265876919165763648),(1142,515043509754858294182025461899),(1145,1745104),(1147,1414193508872806426),(1149,1139547611231699122),(1150,120410952949907),(1151,3383631),(1161,98968060395688),(1162,2454431560583041301546289728946210),(1172,927821796849270862),(1180,1116994424628682904),(1183,118208171581587),(1186,10670530575),(1187,138550881648796),(1204,136355684073591),(1210,118209782210702),(1211,118208171458695),(1212,108203214751035348977377327),(1214,139104597409992),(1215,113810125013127),(1218,1135035757279698987),(1219,916112505662629218849355423799),(1223,76473413581743948660539564),(1229,3416427),(1238,1711436585461702748),(1239,14430118095),(1251,14832853207),(1254,98416962224275),(1255,1094495120404332698),(1256,13577366650333239574576),(1257,3449191),(1259,1810641),(1260,981870490875461722),(1265,16711819471),(1267,12953493680),(1269,2028404386284037923462673126735878),(1272,16443654365),(1274,92918531571846),(1275,87421510361227),(1284,13208413754460270772294),(1286,13758603409),(1291,1035926881885814886),(1292,128106058154153),(1295,129207314825421),(1297,16980336848),(1300,1040449725516931207),(1301,9298276039463033012434),(1314,16175038676),(1318,16980582608),(1319,132504104665233),(1323,1089998115698892935),(1325,136902151110809),(1327,138554908754132),(1338,133055538421906),(1342,2535600817311215543840439949131810),(1344,6715331001493094449206),(1349,14832697501),(1350,819754099772031030),(1352,864791194617643062),(1356,106114684625049),(1357,869294794916208694),(1360,37783101309053561691562010),(1363,120410617741466),(1366,114852675792889672658411565),(1368,1094498968963571890),(1370,8966135553749580955794),(1372,8043748777478558138458),(1378,120407194738827),(1384,126035018231867061119369266),(1386,1139531115805270173),(1389,963870386017198219),(1393,127004197077022),(1398,927828394320977935),(1400,111225898279992691517685777),(1410,11437499272096421175318),(1412,9298276039463032791218),(1414,98967590600762),(1415,819754099772031039),(1418,7933045820878834753671),(1419,96217938968711),(1421,119858981978175),(1422,120407194804371),(1423,85765799485457),(1424,869289839730827281),(1426,138553096478876),(1427,136902151110825),(1428,819734300642762777),(1438,138549069307934),(1439,128106997809320),(1443,16980353239),(1444,1080981022584717456),(1445,986403780873633931),(1448,869287097663725598),(1450,8892199938323725557814),(1451,7121262966551994310710),(1454,14765711567),(1460,1053941280395296874),(1466,927840490828922958),(1471,96217939026059),(1474,1139547611231748280),(1475,13577312602188029632529),(1494,87421711687819),(1502,118209849516191),(1504,79173092532240),(1505,128653062004760),(1509,119856432111632),(1512,16711393425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35432687170879 0x1b4423d86b9030a 0x193c38b40198d7a 0x14d42a58667087a) (w 0x1a2206ac47b0b2a 0x2ef42ec86b1029e 0x6406a826f087a 0xf4c04c84d7032e)) (q (w 0xd5400f83d90da2 0xd7200cc6bd002a 0x8aa00cc01909ae 0x1a240c282cd03fa) (w 0x135c25686b9030e 0x114400f8019000e 0x541aa809907ae 0xf64368847b0b2a))) (q (q (w 0x12c35d40198d92 0xb0428b836701ab 0x1b4401886250da6 0x1b241e983d70032) (w 0x132c366401987b2 0x1ae200cc4d30032 0x1adc1ae82cd000e 0xe94461418789b6)) (q (w 0x78e26686cc8337 0x66c01840cd819a 0x33428a85170337 0x190c35d83d90da2) (w 0x2f0c19d85af07ae 0x33600c86cb030e 0x3d421f81c10255 0xc7c5538a2b0d6e)))) (q (q (q (w 0xc409d83a509b6 0xf4c2b380cd0a66 0x1aec36583d90da2 0xf5c32180191786) (w 0xc41d288c4819b 0xf6436883d30a66 0x73c1d284228257 0xa420e7c3d707b2)) (q (w 0x61c365812b013a 0x3d400c8bc30d76 0x27606686d3039e 0x1b4404e859503c5) (w 0x7f40d9409d87b2 0x19426686cd06fa 0x1b2c00a84db0d6e 0x27436286bb0032))) (q (q (w 0x228c04c84ad0d12 0xdc14840cd87ae 0xd8435781d90d12 0x163c26686cd0966) (w 0x1b1419080cd0da6 0xf6436886bb013a 0x61c00a80190d96 0x204400f84ac813b)) (q (w 0xd9c1be85150d12 0xd5404c855506c6 0x6422580150d96 0xf64368847b0a6a) (w 0x1432066c09d0d92 0x31e003850b018e 0x31c28a8bc306cd 0x112c36483d90da2))))) (q (q (q (q (w 0x31e3668019013a 0x38a095c0191785 0x2e1c2958689141a 0xd9c32480850a2a) (w 0x1af409583330786 0x33436988a3018e 0x112c00a809907ae 0x11ec2ca85350032)) (q (w 0x1b241ec86d10d9a 0x1292063c0d5013a 0x180c2d284b5037a 0x14643288a0905ea) (w 0xd6c4e9823b033e 0x12c19f83c306ce 0xc42eb84410d76 0x1b342ca847b018e))) (q (q (w 0xce436386bf0d66 0x5400c86cb0132 0x1b4404e86c90a6a 0x228c26140c787b2) (w 0x24541db856c819b 0x151455684ff044a 0xd9432f866f0cb2 0x163c28b8333067e)) (q (w 0xc422080cd0da6 0x14d419c86bf0d66 0x33602586d10d92 0x15b206ac40f04fd) (w 0x31c06a86d10b1e 0x12c2c783330cde 0x14d400c8bc30d76 0xf64368809d0d92)))) (q (q (q (w 0x38e00f827e81ab 0x1b4c06a85151022 0x2f0c066844b06aa 0x5404e80c70d76) (w 0xf5c04c80190d96 0x31c1eb808707b2 0x66405813c802b 0xc2043c1f1003d)) (q (w 0x18c3b4409d9562 0x2e420440638d2a 0x107c11f8233016a 0x9fa063c845042a) (w 0x35600980cd968e 0x8c25b858f130a 0x62a095c7f703ae 0x4ae09584e10046))) (q (q (w 0x4ac0e080d501dd 0x163c127412b8046 0x75410d82650596 0x1cac13f842f069e) (w 0xf5c1e981430132 0x29c1ec83db002a 0x544366412b8256 0x4ae0958012830f)) (q (w 0x1a9a0cfc2410f8d 0x1c3a0dec6ad0b22 0x520e7c7150b22 0x16543bc41d5818a) (w 0x78e05380070eea 0x7c63bd858f0ef1 0x50a0eac1d50025 0x273425541f987b2)))))) (q (q (q (q (q (w 0x4a0ffc007065a 0x49c17841f983f2 0x49e03383151516 0x4de2ec83e9026d) (w 0x176421e842d0069 0x2a640998203814e 0x2d4124813d1226 0xac438c82350162)) (q (w 0x29c00381f90566 0x3cc0994219847e 0x4f44898217035a 0x1c6405880b5015a) (w 0xb6c11f80070566 0x3ce10c81cd014e 0x2b409382ef06d9 0x1c38c8895016a))) (q (q (w 0x3cc0a1823f014e 0x2b6053821905b6 0x1c00e84fb0469 0x3ce056823f014e) (w 0x112c28583c51455 0x1c6411a80b9099a 0x2b411f80a7000e 0x1c0f840f381e6)) (q (w 0xf8c0994127814e 0x10f20e6c3910e56 0x1334225850b0ae6 0x2d4058813d039a) (w 0x8d438c80b90566 0x29c07980ad000e 0x185c2ed40ad847e 0x178c455887b057a)))) (q (q (q (w 0x15e411482a30bca 0xc205cc185014e 0x73605c80f39612 0xb7452d8127024a) (w 0x112c056812b014e 0x73409341f188b2 0x116422580ad0256 0x2c8458641cd8046)) (q (w 0x49434b86bb0532 0x7c40538243039a 0x1fca092c0a705ba 0x13340e6c7f50b1e) (w 0x8664f380a683e3 0xabc27c8491142d 0xa1437684b106ee 0x1ef40328283025a))) (q (q (w 0x183c3288219099e 0x8a43ed82a30bca 0x1e1c3b887ed02f2 0x7426687f50d46) (w 0x4ac05380070af2 0x7609281f1024a 0x6ac092c27f0025 0x5e601180dc825b)) (q (w 0xc742668a5b0931 0x74c02e80ed09f2 0x8641c880a702f2 0x4b416e405d803a) (w 0x17400e8391014e 0x1ff42c787fa803b 0xc4071801280bb 0x38e1f6822d0882))))) (q (q (q (q (w 0x802076c5130061 0x944092812d883a 0x266c267819f01c6 0x7b40e682bd0b92) (w 0x17400e81270256 0x7606a84cd0046 0x1394111405d83f2 0x3562bc82ed094e)) (q (w 0x3d407f840b0321 0xf8c21d8839044e 0x63c01c8a9903da 0x741f4818b01de) (w 0x17415682b10566 0x7b41cc40e3814e 0xe45118a990322 0x29c0c580ef031e))) (q (q (w 0x4845c24127803a 0xfa4093412191f6 0xab415882b301c6 0x642071c0a700ba) (w 0x49e07a80ff1152 0x38c18381fd030d 0xe4093818b044e 0x29c02e80ef0566)) (q (w 0x80a071c01d0046 0x64420f8405077a 0x5fc06a831f0642 0x61407181f709b2) (w 0x22ac307865103c2 0xe409382a70bca 0x78c0c580ef031e 0xacc15882ad0046)))) (q (q (q (w 0x29c2bf857900ba 0x5fa02ec01d0256 0x12b41c0830700ca 0x169c158843d131e) (w 0x740a1805d014e 0xe5405c80ec81ab 0x136415a844b03ee 0xc842f3817f0b8a)) (q (w 0x64407f8261054e 0x3bc06a840f083e 0x78c056812b0af2 0x50c15980390316) (w 0x73a05cc01d014e 0xb140de40d5858a 0x35657680d500c2 0x4842b981750235))) (q (q (w 0x2f2071c0a70566 0x1940e180bd93c6 0x50456d80e3037a 0xf6406a85d5027e) (w 0x6bc10b855107d2 0x17c00e80ad000e 0x2e4053829900ba 0x6f403081ce81ab)) (q (w 0xa6406a82dc80c3 0x2dd206ac0b9014e 0xab41ff8069058a 0x35405c805d014e) (w 0x70c1f28b3e81c7 0x73c1e5806900ae 0x2e402e801d01c6 0x190c46a405781aa))))))) (q (q (q (q (q (q (w 0xfa41ec83e50182 0xf2c2a182ab0302 0x29c09f8007052a 0x150c2ec8a4c8183) (w 0x21ec582826f07c2 0xc411482a90bc6 0x2c3454682bf11f6 0x3d406180c1055a)) (q (w 0x35402b813f0282 0x75c05380070af2 0x17c00e80ad0256 0x29a02bc0b900ba) (w 0x106c09b40ad8562 0x84c02981d10236 0x1940de818117a2 0xa6c05680bd0386))) (q (q (w 0x29c2ea813f117a 0x2e402e805f003a 0xfe2029c05702e6 0x84c0e18a5b070e) (w 0x29c0e7806100d2 0x15c02980ad02e6 0x7605c805d003a 0x50a029c237014d)) (q (w 0x15e00e80230996 0x29a02ec5950d99 0x132c00e4061855a 0x186030805680d3) (w 0x1a4056c02300a5 0x1a411e80dc80d3 0x29c0038061053a 0x17436840618046)))) (q (q (q (w 0x49c137802c80bb 0xb60f180a705ba 0x174034c151060d 0x133401182b30072) (w 0x80205cc0a700ae 0x2e410180bd85de 0x1840b980a70566 0xacc05340b980ae)) (q (w 0x80c0db80128183 0x1a402b806102e6 0x216c11082290062 0x7dc0c2857b0af2) (w 0x3bc09381e30172 0x15c01180c10072 0xc2c1d2860080c3 0xfba06ac4d5004e))) (q (q (w 0x9e42f2826f1156 0x354018822911ee 0x64c009814100be 0x49c03080c3018a) (w 0x15fc2bd857901de 0x7dc0c2801d014e 0x30401c81e30172 0x132c02e802300ae)) (q (w 0x76123801d0046 0x2b202bc57f0526 0x740cb820f0412 0xdb2030c0a70afe) (w 0x2b621e854d118e 0xa9401882210625 0x229c30f85af11ee 0x15cc20f888901fe))))) (q (q (q (q (w 0xacc2828579081e 0x13745ba805716d2 0xab42bf801d032e 0xb7205cc0a70562) (w 0x29c03080b9015a 0x2b40308b26815b 0x134402940ad814e 0x14e2bf801d032e)) (q (w 0x92402e820300d1 0xacc15884d10072 0x2b40298a9900ae 0x15fc00e819700c2) (w 0x9c0e3405d814e 0x30c0ea81930026 0xe426d84dd005a 0x15c15982dd09a2))) (q (q (w 0x65c05680531532 0x184053857f003a 0x972013c05d0062 0x49c0fb88f70882) (w 0x134401c818b09b6 0x740cb857b0af2 0x15c05382b30afe 0x1740188229015a)) (q (w 0x48a013c027072a 0x78a016c57f003a 0x2a34104802d164e 0x740cb8007004e) (w 0x29c15682b10afe 0xac40988b0c804f 0x15fc00e8197055a 0x3ba016c0a7004e)))) (q (q (q (w 0x65c013802d09a2 0x50a013c57f003a 0x15fc00e819709a2 0x1b4200ec023004e) (w 0x53c0a587a31532 0x1e42013c6ab0e26 0xa60258b1b0052 0x1ac2016c01d04d1)) (q (w 0xe61388157029e 0x1d5455084150c29 0x215c36e8763158a 0x76438e82ad005e) (w 0x3d406f84d30436 0x4fc2ea81410d2a 0x212c426807711ce 0xe94018402f800e))) (q (q (w 0x15e117803080a7 0xc202ec50f0061 0x142401840618892 0x29e00e82d880d3) (w 0x151a056c01d0a95 0x141c01840b9803a 0x35600e84ec8183 0x13aa06ec01d0add)) (q (w 0x742b640e3803a 0x486118803081df 0xc2091c9cf0061 0x7419741279456) (w 0x4c600e83328257 0xcea09bc01d0669 0x7419f4143803a 0x5d600e835282e7)))))) (q (q (q (q (q (w 0xd6a0bcc01d06ad 0x13ec52b417f803a 0x61e27d86248303 0x297a0c5cab50061) (w 0x13ec4f8418f89f6 0x64e00e83648323 0xc20cfc01d15e1 0x13ec07e41ab8622)) (q (w 0x6be00e83a081fb 0xeba0dbc01d08a5 0x741d941bd803a 0x71e00e83be8387) (w 0x208a0e6c4fb12d1 0x741e141cf89f6 0x6c627d81b083a3 0xc20c6c4fb0319))) (q (q (w 0xeec018406d80da 0x7e00f803083a7 0x68209dc13b0061 0x3220d0c031003a) (w 0x7409740c989f6 0x23600e808c825f 0x1020eac01d051d 0x13ec53a404189f6)) (q (w 0x78e27d855c83c3 0xc20f8c4fb052d 0xbfc01840db81b6 0x14600e805083ef) (w 0xca05bc01d016d 0x7409a403389f6 0x32e0658030826b 0x2aa07dc01d01f5)))) (q (q (q (w 0x740a340ab89f6 0xc60438030803b 0x27a043c8d901b9 0x8a4095405980b2) (w 0x1461148050813f 0x1de40a3c3830ef5 0x1de45a3814683f3 0x1a520a3c40f07b2)) (q (w 0x54101c151095a 0x51c36e809907b6 0xf640c341478392 0x4a0c3c2ef05d6) (w 0x2d5c5944147828e 0x1ae404282ab05ba 0x14fc195826f048e 0x86639d86fd028e))) (q (q (w 0x86610c80230ef1 0x1ae400981d91651 0x1db2111c6fd028e 0x18c1bb8611050a) (w 0x5e446f80fd0ee6 0x2ac4728189038a 0xfa40e481f10122 0x8643bd84310446)) (q (w 0x2a2031c1470dfa 0x16a055c2f1069a 0xf4c1e38adb0036 0x4fc09e80ab05de) (w 0x42c21085a7087a 0x5040d880128037 0x91c00d8a810416 0x2f40558063028e))))) (q (q (q (q (w 0x51c03185a7087a 0x19c0fc405b848e 0x16c20789d70862 0x80202dc1470392) (w 0x19e1338063895a 0x2f603382b31521 0x134c3a3806506d1 0x11ec308877109b6)) (q (w 0x1db4439802d02f2 0x1dd43bc8ad5040a 0xf8c1bb883911ca 0x228446f801707d2) (w 0x1d940ab86b9087a 0x159c0e480bd0566 0x5e033869504ce 0x544016c2470d71))) (q (q (w 0x1a5400b86dd017b 0x136c3b8401780ce 0xd8c0fe847b032e 0x5c3bd81c9074e) (w 0x11ec3b884d30ee6 0x1de407b8131097e 0xddc3ba88e507d2 0x10f452286950d72)) (q (w 0x5c0e481170406 0x1ae2033c6dd05de 0x18c34a81510e4e 0xb72031c0670dba) (w 0x7cc07d406781e2 0x1dd411c80ef0a3e 0x19c0f6821b16ae 0xfa409887790cde)))) (q (q (q (w 0x1c9c1a4835111ca 0x5ac2dd85570ed2 0x3a422a81590eda 0x7243b3871b0ede) (w 0x103c16a80170ef6 0x19e044812900c6 0x5ac02d801f0025 0x3a600b8063083a)) (q (w 0xc43b540f186da 0x72421988f30706 0x18c20780170ef6 0x3de078877901d2) (w 0x190c20d838f0069 0xd40b580f6806b 0x279c0788939053a 0x19c031801705ba))) (q (q (w 0xbc07d403581d2 0xed447983770126 0x1c6c3b684330aae 0x5c3bd81c90ece) (w 0x3a4044812900c6 0x8e410d877503da 0xd4106874716ae 0xdb4031812d0ef2)) (q (w 0x2f434a402f81d2 0xb2017c6dd005e 0xbc37e86dd028a 0x1b740d08762805b) (w 0x1db402d88e50ef6 0x1ae40aa869508aa 0x1b74016876502a6 0x134c3b9402d802e)))))))) (q (q (q (q (q (q (q (w 0xd6110805c805f 0x18e01681d90025 0x4dc53e866f01b9 0x4e442587750262) (w 0x10bc4eb825f0612 0x1d9c38d840f1516 0xb400b877b0392 0x7aa033c779033a)) (q (w 0x5c3bd89ad005e 0x172017c66f0cbe 0xbc3ba8a45077a 0x5c3bd80ef0a2a) (w 0x492017c66f00b6 0xb741378b2700ce 0x1db42ab8a9b055e 0x5c3bd802d0036))) (q (q (w 0x52c37e81570eca 0x16e12386b90d2a 0xa244e88663020d 0x7ac26987730966) (w 0x19bc01784130822 0x1c6c3b786490cbe 0x6c3b685570ece 0x67400b877b005a)) (q (w 0x1bf421e83770ef2 0xbe12386b90296 0xda4540805f12ed 0x212c1e984d90156) (w 0x1dc447f813109a6 0x16c3ba82c9005e 0x19c2d3843d06ee 0x2c9c3b181ff0ef2)))) (q (q (q (w 0xb7454d82af04de 0x155c0ab87650392 0x52c37e801b0eda 0xb412386b90d2a) (w 0x1dc2017c0170ef6 0x1de40e4800909b2 0x103c04385c880b7 0xddc045843d109e)) (q (w 0x12cc01b876900b6 0x38a02dc0170ef6 0x4c41bf864914fa 0x21341b3800908f6) (w 0x16c3b984d30ee2 0x67410487630e8e 0x1d9c38d87791536 0x6c3b685570392))) (q (q (w 0x1dec016814b0dfa 0x2d543ba81ed002e 0x1a540ab8765005e 0x8c12386b900c6) (w 0x1a540ec876a8013 0x1ae4016876502ae 0x2401682ab048e 0x5e0b782908013)) (q (w 0x7a016c25f16b9 0x2c40d5402f8842 0x16e0c5809d03a6 0x5ca01ac5150069) (w 0x44c448405d8cb2 0x23640ba40638222 0x183c0bf4067935a 0x22626c80ba810f))))) (q (q (q (q (w 0x2912019c033013d 0x22e17782eb1516 0xb841b981c10119 0x12c24e82d705ca) (w 0x157c4c3408d8efe 0xada04ec2e305ca 0xb840804087810e 0xb7c043409f85c6)) (q (w 0x159404f408785c2 0x2c65278792813f 0x2c205ec82f0f51 0x1a6c05e86bf04ea) (w 0xadc02f80650e06 0x184413782e10602 0x1d340c284670c6a 0x1eb429e82df05ca))) (q (q (w 0x133c3d340b1899a 0x85411082550162 0x18dc41885dd02fe 0x1d34166818508ce) (w 0x1eb429e84cb09a2 0x2c617282df099a 0x2f617282df12f1 0x53434d80910d7d)) (q (w 0x145c0c940dd829e 0x38e17182e50aa6 0x1ea2074c3771445 0x3c63da80ef87b2) (w 0x1c0c180894505a5 0x5e4043860f0b8a 0xf643da40f782fe 0x3da07ec53701f7)))) (q (q (q (w 0xb8416f87ab0aca 0x3a43db40f785c6 0x20c4308839f05fa 0x1843d680bd0c6a) (w 0xb8416f80f700b6 0x1ec43a682cd0496 0x2343d7877f0162 0x157c02e406181fa)) (q (w 0x3f4030805d813a 0x1ea43bf874d059a 0x18426a87a680c3 0x1eba04ec08d0f5e) (w 0x22404e40bd89aa 0x1374030c0610f4e 0x27626b83588113 0x9da02ec04b00b9))) (q (q (w 0x118417e84e309ae 0x5fc4e9860f0ca2 0xb9417082df02e6 0x12c04487a700c2) (w 0x22605887b10f5a 0x1ea4058c05307e1 0xb5c2b287ab01d3 0x136c3bf805d0112)) (q (w 0x136c3d6405d80c2 0x18402e853d0113 0x17bc086810e80bb 0x287c1b78071034e) (w 0x1d9c0298099138e 0x1d9c0298a2900ba 0x1afa030c7a900ba 0x1a6c05680910502)))))) (q (q (q (q (q (w 0x13743d382fd06fa 0x266c32f86690f6e 0x18d431788130c22 0xb7c504847b0a6a) (w 0x1c3c982e505c2 0x1743b384d10f62 0x1843d687af01e2 0x14d407d407189ae)) (q (w 0x1ebc03887ad011a 0x1863d4806101d2 0x1eba038c4db0e99 0x246268808d0996) (w 0x242074c0cd0f51 0x1eb407787b50a6a 0x25d43d44091899a 0x22207bc05d0ece))) (q (q (w 0x27c30d88311412 0xb7c03d80f70e06 0x1ec403087ab05ca 0x1ed43d3877f0122) (w 0x13643d6407b8046 0x1e9c04685350113 0x1e9c05e80230f6a 0xf6c35f407b80f6)) (q (w 0x1d9c0038793029a 0x22da046c7a900ba 0x1fc2f7812101b6 0x23438180e10102) (w 0x1ea43d3805d0ece 0x170c504407b80f6 0x136407a87ad05a6 0xb9417082df0ba6)))) (q (q (q (w 0x1ec402e876705c6 0x1eac3bf85650122 0x1ed43d487a700c2 0x22203dc07b0046) (w 0x27c30d88311412 0x8c3da807b0e06 0x1eac17282df0f4e 0x1dfc04887b100c2)) (q (w 0x183c15b80708047 0x1843d5809f0c36 0xb8416f80230efe 0x1eb450480f080e3) (w 0x27c30d883100e2 0x1843d582e505be 0x1c604887b10efe 0x1c603880f70e05))) (q (q (w 0x3d409e80e10f51 0x1c0c171856505a6 0xc043068619013e 0xb7c011807100be) (w 0x1dfc03087ab05c2 0x5d2011c05d0ece 0x8c17182e515a2 0x5040bd81f480c3)) (q (w 0x1ec407081fb04da 0x1e4c06e80cd0e06 0x1743b380070586 0x1edc07180fa80e3) (w 0x50c11088d300e2 0x1c161802300c2 0xd62038c05d0ece 0x1ed4299807109a6))))) (q (q (q (q (w 0x1d343d4802307b2 0x1ec450480fa80e3 0xc0b989d3099e 0x1c16182e505be) (w 0x1c43d680230a72 0xe02e87670e9a 0x1c0c23380e11085 0x5cc043822113a6)) (q (w 0xb0c17282df00c2 0x1eb40118539000e 0x1743b3874d00e2 0x1eda001c0030f4e) (w 0x78c1ac8553023a 0xe3d480230006 0x1edc50480e90f61 0xb7c0b980e313a6))) (q (q (w 0x176011853305ca 0x1eb402e804b0efd 0x3bc00184db0f6a 0xe0118003013a) (w 0x8e01c81950d79 0x21bc0a581d90d59 0x10942ad40398e2a 0x2d41818167009a)) (q (w 0x14c0d5836b07a2 0xb72026c845042a 0x176107801300b2 0x2082030c0590025) (w 0x2c3a02ec00700ba 0x1c16e82ad0412 0x16406780718562 0xbbc1ce872080f7)))) (q (q (q (w 0x286424b407f831e 0x16402e83dd0aa2 0x2c7439a408189b6 0x21e003873b105e) (w 0x7b4106819f0d2d 0x174025878b01ae 0x2e4333864f05ba 0x1e3c28b847b04f6)) (q (w 0x1d8c02e878b0b12 0x12c3c386bb000e 0x2040c8807e80bb 0x1e4402c84db00ba) (w 0x33c043804b00f6 0x16403880288097 0x4c02580071042 0x1c26d88208097))) (q (q (w 0x112c02d801280b3 0x1c01480590096 0xa6003882109ae 0xa4410806100e1) (w 0x77c014c06b000e 0x16601481dc8097 0x29a02ec02903b5 0xa412b40618052)) (q (w 0x1c6014825880d7 0xcaa03dc02904b5 0xa4095407f8052 0x21e01481308103) (w 0x50a044c029026d 0xa40b9408d8052 0x27601481788123 0x166a04fc02902fd))))))) (q (q (q (q (q (q (w 0xc00040a78006 0x2d600184bc8003 0xe3205cc0290705 0xa41d340bd8052) (w 0x33e00189ea819b 0x12ea06bc0290591 0xa40e840db8006 0x2de01480b681bb)) (q (w 0x522071c0030269 0xa400e40e98052 0xa400b40038006 0x760148032802f) (w 0x202014c02900cd 0xf34019c089006a 0x34c58a40358186 0x226003871880cf))) (q (q (w 0x452028c53b00a1 0x112c09340d3800e 0x2b629a80ac81df 0x3c615782ab0919) (w 0x3de37485650dbd 0x14ec2ed80eb00f5 0x1ee2ee81850452 0x167a075cb47017d)) (q (w 0x6fc27f80a708ae 0x29e0ae82290376 0x1e3c3c8827b00fd 0x6fc0b080a681f7) (w 0x60c0be80fb0376 0x234c32c80590096 0x2340488239003e 0x84c049800d087a)))) (q (q (q (w 0x34c22d81ed042e 0x2841ec807701d6 0x40c08d805f00ea 0x1ec046400d8252) (w 0x14436c84d30c4e 0x5a402d853b0abe 0x3d400488fd00c6 0x1440ec800c80a3)) (q (w 0x23c00a80070012 0x1461e680ec801b 0x71c07f81d90d05 0x22440b48ab900a2) (w 0x14606c8089011e 0x8a4040827b02c5 0x14402d853b0abe 0x30c06c81691122))) (q (q (w 0x1c004800d027a 0x23b2006c08f002a 0x3ac0228b250b9e 0x345d68ac513ee) (w 0x11658f8696801b 0x7040fe88d300b9 0x1bbc378808d030a 0x135426780bb0dda)) (q (w 0xf6403b405189b2 0x14437280650006 0x30c09486eb0d16 0x98c01940038282) (w 0xf341ec80770d56 0xce06181c70252 0x1142b2800302a2 0x11c08989d90282))))) (q (q (q (q (w 0x1c00480f50212 0xca001c00d002a 0x48c4ec8bcb01fe 0x12409e80070012) (w 0x1140a88003027e 0xce00a800d023e 0x204023c3d904c5 0xcc29d8bc10452)) (q (w 0x2408f8151008a 0x30c0068015000e 0xd2019c003027a 0x114374827b0aca) (w 0xf6405580770dea 0x7dc2d3843d07a6 0x4f409480150246 0x4fc03c80490066))) (q (q (w 0x1c004800d0006 0x9ec1ec86f48093 0x1142af82290102 0x14600380090a76) (w 0x16e1e9825f0151 0x54019804900a2 0x10c09e80c3001a 0x1a9a001c003027e)) (q (w 0x35c351403384d6 0xf6426c86ab04c6 0x10e4d7828702ee 0x1bd4376827b01ad) (w 0xa1c0d283d909b2 0xcc0218151135e 0x540038009099e 0xf640744043801a)))) (q (q (q (w 0x10f437b841d003e 0x1bba024c2870132 0x6f401b86ed09a6 0x1940fe81a50dee) (w 0x3dc28a80b6806f 0x14637a813b12fa 0x8a40c381af0ddd 0x1dc1a5803700a2)) (q (w 0xf6404c843b1072 0x2d24372868b07ae 0x1c00484e10092 0x5400680450252) (w 0x87c44940378086 0x2f2c05b404981a6 0x1464be813b0a2a 0x8a40c381af0d49))) (q (q (w 0xa1c41c834b00a2 0x1dc3558049168e 0xf4c1eb83d90132 0x24270803702a2) (w 0x1140eb8129000e 0x20a01bc015001a 0x271c081801f0362 0x10c01b803304fe)) (q (w 0xc00681d7002a 0x148428f80da806f 0x38c3c880438f16 0x25dc02f804b02b6) (w 0xb742a181ed13ea 0x234c043864903ae 0x33a024c45b011a 0xa940e181bb037e)))))) (q (q (q (q (q (w 0x10a028c08d0b5e 0x1443c8871f101e 0xa740ce89f50022 0x1c0db80b70092) (w 0x116c043865f0c92 0x142021c12900ee 0x1fac3b08011033a 0x116c02186870f1e)) (q (w 0x3d415982ab055e 0x1dc04583770156 0x26400d825f0346 0x1c1e983d707b2) (w 0xc01b893f0252 0x3400a80070012 0x3616586ac8007 0x2f2008c3050de9))) (q (q (w 0x1d145b482dd03da 0x3c25782b3053a 0x594494817113ea 0xd04108866d02d2) (w 0x68c03b808b0696 0x1c1eb83d90132 0x2dfc016893f0252 0x28c074400f855e)) (q (w 0x271c019801f13b2 0xa1c21e84d1001a 0x3c1ec8011008a 0x137400a80070012) (w 0x35201bc00306e6 0x121c0af851f016a 0x20405b86490912 0x2c11c808701ba)))) (q (q (q (w 0x9ec09480770206 0xcc00380090022 0x2c26b80e68017 0x7b41048207019a) (w 0x1dc00680d3049a 0xcc00380090252 0x504061813f0baa 0x31c0e380348017)) (q (w 0x3d406f800b09ae 0x1dc022813f0282 0xf64008827b0252 0x1c0048015001e) (w 0xe241bb800306e6 0x2da005c099006e 0x1c26b80c71076 0x340f380d2801b))) (q (q (w 0xdc4eb834b0016 0x3c1ec80990022 0xdcc00a80070012 0x72c0cc400b8006) (w 0x1cc0ec80eb128e 0x2c0478095041a 0xe003800306e6 0x76410683d901a5)) (q (w 0x884079400b81d6 0x14dc2f4801d0102 0x1a5c0bb82dd0d56 0x3c41598209164e) (w 0x240a580c5008e 0x2c0998015000e 0x5c571400d8006 0x35c0cd870b0e12))))) (q (q (q (q (w 0xbc13f81050e1e 0x27c03f85af0ca2 0x9c03b826f011a 0x2cf41048b2705ba) (w 0x2d4415982ab0dfe 0xb4006870510ea 0x2416a800b0266 0x2b2005c003000e)) (q (w 0x11ec03888c10cbe 0x1bd426986ed030a 0x240a280c5090a 0xdcc0ec8015000e) (w 0x6a4256400d8016 0x34007c3d70132 0x2114014400d8006 0x121445186430072))) (q (q (w 0x3c0a286ef000e 0x76400680150006 0xf6437a827b081e 0x51405f80070012) (w 0x540ec83d7001e 0x6d407c400d8006 0x340f4821b0132 0x3600181d9017e)) (q (w 0xc006825f0265 0x461748712801f 0xbec01f80010c09 0xbb406b84870306) (w 0x1ac03880a505ee 0x754347869d0d4e 0x9ec06e814b018a 0x2342ee809d0c22)))) (q (q (q (w 0x128457140018a6e 0x16406a82ed0e16 0x1c3c32a870501ae 0x192430888d30002) (w 0x2bb4043809d011a 0x1672000c27b0a6e 0xe40e785570276 0xd0400880010566)) (q (w 0x9fc1ec809906ee 0x4cc016800f087a 0xc0058373001a 0xf6c0038009002a) (w 0xe0f083d08003 0x1e8a003c4d30099 0x11e404280dd043a 0x94064801507b2))) (q (q (w 0x2429d814100de 0x37c18183db0002 0xdf40d9400b8302 0x1a643cf87990f3a) (w 0xd0c02f88eb0efa 0x1a8401e86a4801b 0x340ab86970d3a 0x5413f83730686)) (q (w 0x50400f805f00fa 0x14000808f12fe 0x3d4006c3db01be 0xc0c1e8805309a6) (w 0x37c09e800b01be 0x73c08e83588017 0xc0c00580070006 0x78a001c0df000a))))))))) (q (q (q (q (q (w 0x6c2002c1cf023a 0x10f2003c099083a 0xd0c02c81b90082 0x234469800704fe) (w 0x404c805f000a 0x4bc0c68066800b 0xdcc012805f01be 0x9fc1a1835900fa)) (q (w 0x23446983d70c86 0x1f41b9800506b2 0x403783d9039a 0x1b82002c1b10006) (w 0x1e027869902a2 0x1606f80050281 0x2e5e581570489 0x3e1fa827500c1))) (q (q (w 0x6f401081570f35 0x17c4004800f0096 0x3e04688d3010e 0x1a400681b9095d) (w 0x17c1cb80f500b2 0x3c0a080af027a 0xd2c001808d11a6 0xe4c1a0813b0016)) (q (w 0xdcc1a18015062a 0x37c036803104fe 0x23c00083db000a 0x15dc45d82ba8017) (w 0xe5c02b80c107b2 0x245de8141015e 0xd2c001800b0176 0xc418a827f0726)))) (q (q (q (w 0xf6c04780df00da 0x35a005c0050002 0x7bc35186ab0232 0xf6400680cb02ae) (w 0x7c01280f504fe 0xc4bf8141027a 0xa1c002845b002a 0x23c06f8b170016)) (q (w 0x3ba006c00107b6 0x14c05883d907a6 0x2c5c0058287001a 0xe06f8003000a) (w 0x794002c1d90045 0xc000800b87b6 0x41ed80048007 0x79422a80b2800b))) (q (q (w 0x223a002c0050002 0x271c08b8b4b009e 0x23f400183d30132 0x4f406880e10036) (w 0xf6c00a400d8002 0x42c0b6868302a6 0xc000800d0226 0x71c004400d91fa)) (q (w 0xc07a81a700c6 0x62004c00d00a6 0x23f4001868302a6 0x1884562804e801f) (w 0x2b1434c400f801e 0x223c310801502a2 0xc000800f0dc2 0x2ac0d1400f91fa))))) (q (q (q (w 0x3c31084210b4e 0x14006839d0012 0x26c0d6803a800b 0x1c00a4009812e) (w 0x42402a805a800f 0x394447400d87b6 0x24fc1ed8015001a 0x1a006c0030002)) (q (w 0x262003c00107b6 0x10f2003c007001a 0x2e43d2400d803e 0x2e437b400f8f46) (w 0x97c00781530dea 0x4143843d081e 0xf6c00a800d07b2 0x2641a38008801b))) (q (w 0x1d4015800307ae 0x142e783db001a 0x4c000800b000e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h43 h93 h94 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1200,Z2311,Z3639⟩,⟨Z346,Z1413,Z2655,Z3883⟩,⟨Z634,Z1790,Z2935,Z3966⟩,⟨Z926,(R u112 Z2039 112),(R u63 Z3237 63),(R Z4053 u93 93)⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R u112 Z2359 112),Z3745⟩,⟨Z406,Z1464,Z2710,Z3908⟩,⟨(R u94 Z703 94),Z1866,Z2978,(R Z3986 u93 93)⟩,⟨(R u18 Z983 18),Z2094,Z3325,Z4076⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2499,Z3805⟩,⟨(R Z510 u66 66),(R u63 Z1560 63),Z2787,Z3928⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1932 98),Z3073,Z4013⟩,⟨Z1038,(R u98 Z2151 98),Z3496,Z4110⟩⟩,⟨⟨Z308,Z1381,(R Z2615 u55 55),Z3859⟩,⟨Z557,(R u34 (R u1 Z1666 1) 34),Z2859,Z3946⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),(R u63 Z3138 63),Z4033⟩,⟨(R Z1155 u55 55),(R u112 (R u108 Z2261 108) 112),Z3591,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1213,(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨Z353,Z1425,Z2665,Z3895⟩,⟨Z646,Z1799,Z2958,Z3971⟩,⟨Z948,(R u112 Z2051 112),(R u63 Z3243 63),(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R u112 Z2367 112),Z3773⟩,⟨(R u65 Z434 65),Z1473,(R Z2726 u55 55),Z3915⟩,⟨Z724,Z1886,Z2997,(R Z3995 u43 43)⟩,⟨(R u82 Z1000 82),Z2106,Z3333,(R Z4081 u43 43)⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u82 Z1332 82) 94),Z2525,Z3826⟩,⟨Z529,(R u63 Z1568 63),(R Z2804 u114 114),Z3934⟩,⟨(R u16 Z780 16),(R u98 Z1942 98),(R Z3094 u44 44),(R Z4018 u93 93)⟩,⟨Z1076,(R u98 Z2160 98),Z3538,(R Z4114 u43 43)⟩⟩,⟨⟨Z320,(R Z1391 u123 123),(R u119 Z2621 119),Z3864⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R Z2880 u55 55),Z3951⟩,⟨(R u82 (R u65 Z866 65) 82),Z1991,Z3198,Z4038⟩,⟨(R u119 Z1174 119),(R u112 (R u108 Z2268 108) 112),Z3596,Z4147⟩⟩⟩,⟨⟨⟨Z88,Z1218,Z2335,Z3686⟩,⟨Z386,Z1430,Z2691,Z3899⟩,⟨Z657,(R u108 (R u98 Z1827 98) 108),(R Z2962 u123 123),Z3978⟩,⟨Z961,(R u112 Z2057 112),(R u63 Z3266 63),(R Z4064 u93 93)⟩⟩,⟨⟨Z172,Z1277,(R u112 Z2371 112),Z3787⟩,⟨(R u65 Z446 65),(R u94 Z1541 94),Z2753,Z3919⟩,⟨Z739,Z1893,(R Z3017 u114 114),Z4003⟩,⟨(R u82 Z1010 82),(R Z2114 u97 97),Z3341,Z4095⟩⟩,⟨⟨Z275,Z1356,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z545,(R u63 Z1573 63),(R u127 (R u119 Z2841 119) 127),Z3938⟩,⟨(R u16 Z788 16),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),(R Z4023 u43 43)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2222 u111 111) u123 123),Z3543,(R Z4120 u43 43)⟩⟩,⟨⟨Z333,Z1395,(R u119 Z2633 119),Z3874⟩,⟨(R u108 Z611 108),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2888 119),Z3957⟩,⟨(R u82 Z903 82),(R u119 Z2000 119),(R u94 Z3221 94),Z4044⟩,⟨Z1186,Z2281,Z3614,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1226,(R Z2351 u48 48),Z3735⟩,⟨Z402,Z1438,(R Z2697 u114 114),Z3903⟩,⟨(R Z668 u93 93),(R u108 (R u98 Z1839 98) 108),Z2968,Z3982⟩,⟨Z967,(R Z2086 u43 43),(R u63 Z3273 63),Z4069⟩⟩,⟨⟨(R Z190 u66 66),Z1288,(R u63 Z2402 63),Z3793⟩,⟨(R u65 Z452 65),(R u94 (R Z1547 u93 93) 94),Z2762,Z3923⟩,⟨(R (R Z771 u80 80) u95 95),Z1905,(R u63 Z3029 63),Z4008⟩,⟨Z1023,(R u34 Z2125 34),Z3467,(R Z4103 u43 43)⟩⟩,⟨⟨Z289,Z1366,Z2594,Z3837⟩,⟨Z551,(R Z1628 u30 30),(R u127 (R u119 Z2849 119) 127),Z3942⟩,⟨(R (R u16 Z802 16) u48 48),Z1971,(R u63 Z3128 63),Z4029⟩,⟨Z1140,(R u112 (R u108 Z2255 108) 112),Z3575,Z4125⟩⟩,⟨⟨Z341,Z1403,Z2647,Z3879⟩,⟨Z622,(R Z1768 u43 43),(R Z2911 u128 128),Z3962⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2014,(R u63 Z3232 63),Z4048⟩,⟨Z1190,Z2299,Z3620,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1201,Z2320,Z3641⟩,⟨Z349,Z1414,Z2656,Z3884⟩,⟨Z637,Z1792,Z2938,Z3967⟩,⟨Z934,(R u112 Z2042 112),(R u63 Z3239 63),(R (R Z4054 u43 43) u93 93)⟩⟩,⟨⟨(R u65 Z125 65),Z1236,Z2361,Z3756⟩,⟨(R u1 Z417 1),(R Z1469 u30 30),(R Z2721 u55 55),Z3912⟩,⟨(R u94 Z716 94),Z1874,Z2991,Z3988⟩,⟨(R u18 Z985 18),Z2096,Z3327,Z4077⟩⟩,⟨⟨(R u65 Z221 65),(R u94 (R u82 Z1325 82) 94),Z2511,Z3806⟩,⟨Z512,(R u63 Z1562 63),Z2793,(R Z3929 u43 43)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1936 98),Z3086,Z4014⟩,⟨Z1052,(R u108 (R u98 Z2154 98) 108),Z3505,Z4111⟩⟩,⟨⟨Z309,(R Z1388 u95 95),(R Z2616 u55 55),Z3860⟩,⟨Z558,(R u34 (R u1 Z1668 1) 34),Z2871,Z3947⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),(R u63 Z3139 63),(R Z4034 u93 93)⟩,⟨Z1161,(R u112 (R u108 Z2262 108) 112),Z3593,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨(R u16 Z362 16),Z1426,Z2671,Z3896⟩,⟨Z648,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z3975⟩,⟨Z951,(R u112 Z2052 112),(R u63 Z3246 63),(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1259,(R u112 Z2368 112),Z3774⟩,⟨(R u65 Z437 65),(R u94 Z1538 94),(R u119 Z2727 119),Z3916⟩,⟨(R u16 Z725 16),Z1887,Z2998,(R Z3996 u43 43)⟩,⟨(R u82 Z1007 82),Z2109,Z3335,Z4083⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R (R Z2537 u97 97) u114 114),Z3827⟩,⟨Z539,(R u63 Z1569 63),(R u127 (R u119 Z2834 119) 127),Z3935⟩,⟨(R u16 Z782 16),(R u98 Z1943 98),(R Z3096 u44 44),Z4019⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u108 Z2198 108),Z3539,(R Z4116 u43 43)⟩⟩,⟨⟨Z328,(R (R Z1392 u95 95) u123 123),(R u119 Z2627 119),Z3866⟩,⟨(R u16 Z571 16),(R u98 Z1735 98),(R Z2881 u55 55),Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),(R u119 Z1994 119),(R Z3199 u30 30),(R Z4039 u43 43)⟩,⟨(R Z1176 u95 95),(R u108 Z2273 108),Z3608,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1222,Z2337,Z3704⟩,⟨Z389,Z1432,Z2692,Z3900⟩,⟨Z659,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),Z3979⟩,⟨Z963,Z2060,(R u63 Z3268 63),Z4065⟩⟩,⟨⟨Z184,(R Z1282 u93 93),Z2380,Z3789⟩,⟨(R u65 Z447 65),(R u94 Z1542 94),Z2755,Z3920⟩,⟨Z742,Z1898,(R u63 Z3019 63),Z4005⟩,⟨(R u82 Z1011 82),(R Z2115 u97 97),Z3462,Z4097⟩⟩,⟨⟨Z276,Z1361,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z546,Z1574,(R u127 (R u119 Z2843 119) 127),Z3939⟩,⟨(R u16 Z789 16),Z1955,(R u63 Z3125 63),Z4024⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u112 (R u108 Z2250 108) 112),Z3553,(R Z4121 u43 43)⟩⟩,⟨⟨Z334,Z1398,Z2636,Z3875⟩,⟨(R Z612 u80 80),Z1746,(R u119 Z2892 119),Z3958⟩,⟨(R u82 Z906 82),(R u119 Z2003 119),(R u94 Z3222 94),Z4045⟩,⟨Z1187,Z2289,Z3615,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1228,(R u112 Z2356 112),Z3738⟩,⟨(R Z403 u80 80),Z1439,(R Z2699 u114 114),Z3904⟩,⟨(R Z669 u93 93),(R u108 (R u98 Z1840 98) 108),Z2972,Z3983⟩,⟨Z969,(R Z2088 u43 43),Z3317,Z4073⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1303 18),(R u112 (R u108 Z2472 108) 112),Z3799⟩,⟨Z455,(R u94 (R Z1548 u93 93) 94),Z2763,(R Z3924 u93 93)⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 Z1910 34),(R u63 Z3031 63),Z4010⟩,⟨Z1025,(R u34 Z2134 34),Z3475,Z4104⟩⟩,⟨⟨(R Z296 u66 66),Z1367,Z2596,Z3849⟩,⟨Z554,(R u94 Z1643 94),(R u127 (R u119 Z2850 119) 127),Z3943⟩,⟨(R u18 (R u1 Z833 1) 18),Z1973,(R u63 Z3135 63),Z4030⟩,⟨(R Z1151 u55 55),(R u112 (R u108 Z2256 108) 112),Z3577,Z4127⟩⟩,⟨⟨Z342,Z1404,Z2652,Z3880⟩,⟨Z624,(R Z1770 u43 43),Z2912,Z3963⟩,⟨Z917,Z2017,(R u63 Z3233 63),Z4049⟩,⟨Z1191,Z2300,Z3632,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z350,Z1421,Z2657,Z3885⟩,⟨Z638,(R Z1795 u97 97),Z2946,Z3969⟩,⟨Z935,(R u112 Z2045 112),(R u63 Z3240 63),(R Z4055 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1242,Z2363,Z3763⟩,⟨(R u1 Z423 1),(R Z1470 u30 30),(R Z2722 u55 55),Z3913⟩,⟨(R u94 Z717 94),Z1880,Z2992,Z3991⟩,⟨(R u82 Z997 82),Z2102,Z3328,Z4078⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1329 82),Z2512,Z3808⟩,⟨Z518,(R u63 Z1563 63),Z2799,Z3930⟩,⟨(R u16 Z778 16),(R u98 Z1937 98),(R Z3092 u44 44),Z4016⟩,⟨(R Z1070 u93 93),(R u108 (R u98 Z2157 98) 108),Z3506,Z4112⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),(R Z2619 u55 55),Z3861⟩,⟨Z560,(R u34 (R u1 Z1669 1) 34),Z2873,Z3949⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),(R u63 Z3140 63),Z4035⟩,⟨(R u119 Z1162 119),(R u112 (R u108 Z2266 108) 112),Z3594,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨Z383,Z1427,Z2673,Z3897⟩,⟨Z651,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z3976⟩,⟨Z952,(R u112 Z2054 112),(R u63 (R Z3247 u55 55) 63),(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,(R u112 Z2369 112),Z3784⟩,⟨(R u65 Z440 65),(R u94 Z1539 94),(R u119 Z2738 119),Z3917⟩,⟨(R u16 Z728 16),Z1888,(R Z3015 u114 114),Z3997⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z3337,Z4091⟩⟩,⟨⟨(R u65 Z238 65),Z1343,(R (R Z2538 u97 97) u114 114),Z3828⟩,⟨Z543,(R u63 Z1571 63),(R u127 (R u119 Z2837 119) 127),Z3936⟩,⟨(R u16 Z783 16),(R u98 Z1944 98),(R u108 Z3113 108),Z4020⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u108 Z2200 108),Z3540,(R Z4118 u43 43)⟩⟩,⟨⟨Z330,(R (R Z1393 u95 95) u123 123),Z2630,Z3868⟩,⟨(R u108 Z595 108),(R u98 Z1736 98),(R Z2883 u55 55),Z3955⟩,⟨(R u82 Z901 82),(R u119 Z1996 119),(R Z3200 u30 30),Z4040⟩,⟨Z1182,Z2276,Z3611,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1223,Z2339,Z3706⟩,⟨(R Z400 u80 80),Z1433,(R Z2694 u114 114),Z3901⟩,⟨(R Z665 u93 93),(R u108 (R u98 Z1836 98) 108),Z2965,Z3980⟩,⟨Z965,Z2064,(R u63 Z3269 63),Z4067⟩⟩,⟨⟨Z186,(R Z1283 u93 93),(R u63 Z2396 63),Z3791⟩,⟨(R u65 Z449 65),(R u94 Z1545 94),Z2757,Z3921⟩,⟨Z750,(R Z1901 u97 97),(R u63 Z3023 63),Z4006⟩,⟨(R u82 Z1012 82),Z2117,Z3464,Z4099⟩⟩,⟨⟨Z282,Z1363,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z548,Z1606,(R u127 (R u119 Z2846 119) 127),Z3940⟩,⟨(R u16 Z791 16),Z1958,(R u63 Z3126 63),Z4026⟩,⟨(R u82 Z1121 82),(R u108 Z2253 108),Z3572,(R Z4122 u43 43)⟩⟩,⟨⟨Z335,Z1400,(R u119 Z2639 119),Z3876⟩,⟨Z618,Z1752,(R u119 Z2895 119),Z3959⟩,⟨(R u82 Z907 82),(R Z2006 u111 111),(R u94 Z3223 94),Z4046⟩,⟨Z1188,Z2291,Z3617,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1229,(R u112 Z2357 112),Z3739⟩,⟨(R Z404 u80 80),Z1444,Z2700,Z3906⟩,⟨(R Z670 u93 93),(R u98 Z1841 98),Z2975,Z3984⟩,⟨Z970,Z2091,Z3318,Z4074⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3801⟩,⟨Z486,(R u94 (R Z1551 u93 93) 94),Z2767,Z3925⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1911 34),(R u63 Z3036 63),Z4011⟩,⟨Z1032,(R u108 (R u98 Z2145 98) 108),Z3488,Z4108⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2598,Z3854⟩,⟨Z555,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 (R u119 Z2852 119) 127),Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),Z1976,(R u63 Z3136 63),Z4031⟩,⟨(R Z1153 u55 55),(R u108 Z2257 108),Z3579,Z4128⟩⟩,⟨⟨Z343,Z1407,Z2653,Z3881⟩,⟨Z626,Z1777,Z2933,Z3964⟩,⟨Z922,Z2021,(R u63 Z3235 63),(R Z4050 u93 93)⟩,⟨Z1192,Z2302,Z3633,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1210,(R Z2324 u111 111),Z3651⟩,⟨Z351,Z1423,Z2664,Z3886⟩,⟨Z645,(R Z1796 u97 97),Z2948,(R Z3970 u43 43)⟩,⟨Z938,(R u112 Z2046 112),(R u63 Z3242 63),(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1247,Z2365,Z3765⟩,⟨(R u1 Z424 1),(R Z1471 u30 30),(R Z2724 u55 55),Z3914⟩,⟨(R Z719 u80 80),Z1882,Z2995,Z3994⟩,⟨(R u82 Z998 82),Z2103,Z3331,Z4079⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R u82 Z1331 82) 94),Z2513,Z3809⟩,⟨Z520,(R u63 Z1566 63),(R Z2802 u114 114),Z3932⟩,⟨(R u16 Z779 16),(R u98 Z1938 98),Z3093,Z4017⟩,⟨(R Z1074 u93 93),(R u108 (R u98 Z2158 98) 108),Z3536,Z4113⟩⟩,⟨⟨Z319,(R (R Z1390 u95 95) u123 123),(R Z2620 u55 55),Z3862⟩,⟨Z562,(R u34 Z1720 34),Z2878,(R Z3950 u43 43)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u119 Z1987 119),Z3177,Z4036⟩,⟨(R u119 Z1165 119),(R u112 (R u108 Z2267 108) 112),Z3595,Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1217,Z2329,Z3684⟩,⟨Z385,Z1428,Z2678,Z3898⟩,⟨Z653,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z3977⟩,⟨Z960,(R u112 Z2055 112),(R u63 Z3265 63),(R Z4063 u93 93)⟩⟩,⟨⟨Z139,Z1265,(R u112 Z2370 112),Z3786⟩,⟨(R u65 Z443 65),(R u94 Z1540 94),(R Z2751 u125 125),Z3918⟩,⟨Z735,Z1892,(R Z3016 u114 114),Z3998⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3339,Z4093⟩⟩,⟨⟨Z244,Z1344,(R (R Z2539 u97 97) u114 114),Z3829⟩,⟨Z544,(R u63 Z1572 63),(R u127 (R u119 Z2840 119) 127),Z3937⟩,⟨(R u16 Z785 16),(R u98 Z1948 98),(R u108 Z3117 108),Z4022⟩,⟨(R u82 Z1115 82),(R u108 Z2205 108),Z3542,(R Z4119 u43 43)⟩⟩,⟨⟨Z331,Z1394,(R u119 Z2632 119),Z3873⟩,⟨(R u108 Z601 108),(R u98 Z1739 98),(R Z2884 u55 55),Z3956⟩,⟨(R u82 Z902 82),Z1997,(R Z3201 u30 30),Z4042⟩,⟨Z1184,Z2277,Z3613,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1225,Z2349,Z3733⟩,⟨(R Z401 u80 80),Z1437,(R Z2696 u114 114),(R Z3902 u93 93)⟩,⟨(R Z667 u93 93),(R u98 Z1838 98),Z2966,Z3981⟩,⟨Z966,Z2070,(R u63 Z3271 63),(R Z4068 u43 43)⟩⟩,⟨⟨(R Z189 u66 66),(R Z1286 u93 93),(R u63 Z2398 63),Z3792⟩,⟨(R u65 Z450 65),(R u94 Z1546 94),Z2761,Z3922⟩,⟨Z761,(R Z1903 u97 97),(R u63 Z3025 63),Z4007⟩,⟨Z1021,(R u34 Z2122 34),Z3465,Z4101⟩⟩,⟨⟨Z287,Z1364,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨Z550,(R u16 Z1626 16),(R u127 (R u119 Z2847 119) 127),Z3941⟩,⟨(R u16 Z794 16),Z1959,(R u63 Z3127 63),Z4028⟩,⟨Z1129,(R u112 (R u108 Z2254 108) 112),Z3574,(R Z4123 u43 43)⟩⟩,⟨⟨Z340,Z1401,(R Z2644 u123 123),Z3877⟩,⟨Z621,Z1765,Z2901,Z3960⟩,⟨(R u82 Z910 82),Z2011,(R (R Z3224 u125 125) u128 128),Z4047⟩,⟨Z1189,Z2297,Z3619,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1231,(R u112 Z2358 112),Z3741⟩,⟨(R Z405 u80 80),Z1446,Z2707,(R Z3907 u43 43)⟩,⟨Z671,Z1852,Z2977,(R Z3985 u93 93)⟩,⟨(R u18 Z972 18),Z2093,Z3319,Z4075⟩⟩,⟨⟨(R u1 Z212 1),(R u94 (R u82 Z1319 82) 94),Z2488,Z3803⟩,⟨(R Z509 u66 66),(R u63 Z1557 63),Z2768,Z3926⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1922 34),Z3071,Z4012⟩,⟨Z1037,(R u98 Z2148 98),Z3495,Z4109⟩⟩,⟨⟨Z300,Z1375,Z2604,Z3858⟩,⟨Z556,(R u34 (R u1 Z1663 1) 34),(R u119 Z2855 119),(R Z3945 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),(R u63 Z3137 63),Z4032⟩,⟨(R Z1154 u55 55),(R u108 Z2258 108),Z3589,Z4129⟩⟩,⟨⟨Z344,Z1412,Z2654,Z3882⟩,⟨Z628,Z1789,Z2934,(R Z3965 u93 93)⟩,⟨Z924,Z2030,(R u63 Z3236 63),(R Z4051 u93 93)⟩,⟨Z1198,Z2309,Z3635,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
