import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 91276186993368266130636814) (lf 6375989279) (lf 3359083)) (node (lf 113810124955783) (lf 65424633258007) (lf 68727060930605) (lf 126454038577176)) (node (lf 50029859676187) (lf 1135012671898681516) (lf 8121147447) (lf 16241680498)) (node (lf 1482925) (lf 1695943) (lf 3547567) (lf 13825253454))) (node (node (lf 11208351879) (lf 62125695688721) (lf 57731273482279) (lf 3342709)) (node (lf 5570453523) (lf 66524279136309) (lf 1080992568866095278) (lf 119857237147676)) (node (lf 981871590655615122) (lf 106115490054320) (lf 16712007864) (lf 136351119769646)) (node (lf 8486322024707362447522) (lf 120410953392339) (lf 3440943) (lf 126458467762266))) (node (node (lf 5033517067) (lf 1466419) (lf 1908841) (lf 3408255)) (node (lf 954862087519248530) (lf 106115288703129) (lf 111830139851395719213236274) (lf 14362591262)) (node (lf 86441664369572064459407374) (lf 118211393167559) (lf 114852675792889672658419772) (lf 13825065018)) (node (lf 11879653513) (lf 16443416787) (lf 3522875) (lf 138553901154406))) (node (node (lf 43432789811215) (lf 12416622771) (lf 1925227) (lf 126453501706256)) (node (lf 118208171532423) (lf 1548349) (lf 68727597867061) (lf 12886237248)) (node (lf 4362280977) (lf 58829174317131) (lf 14093889000144529768510) (lf 128655746220096)) (node (lf 7315267629) (lf 12765696389844703002650) (lf 3539279) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 11142112669538808283150) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 7600842271574581174406) (lf 93696104730989123407757334) (lf 131957302050988) (lf 136349643374616)) (node (lf 32437673615379) (lf 4362592303) (lf 2039929) (lf 100067235512366)) (node (lf 56628003282983) (lf 13893197967) (lf 3473695) (lf 133054732320846))) (node (node (lf 13356032135) (lf 62126769446929) (lf 13208400238713586335814) (lf 3449251)) (node (lf 10403111059) (lf 31339772715033) (lf 70926084186161) (lf 131951865233436)) (node (lf 1286173) (lf 12953518256) (lf 8389615707) (lf 12214362166)) (node (lf 1384489) (lf 133605361377491) (lf 3162419) (lf 136354072559706))) (node (node (lf 13624270987) (lf 63225878470707) (lf 66527500754985) (lf 3539327)) (node (lf 30238650327047) (lf 136902151184537) (lf 134706483585203) (lf 128653464518686)) (node (lf 10671571086) (lf 118211393151111) (lf 16980484285) (lf 15435874362)) (node (lf 8560118009301034123400) (lf 118211661586583) (lf 3473729) (lf 138554169589866))) (node (node (lf 25840603750407) (lf 12685090997) (lf 13355992207901063921706) (lf 136349106503696)) (node (lf 7896026202252887867526) (lf 68723570860085) (lf 136905641320629) (lf 1753123)) (node (lf 417827) (lf 99739700883462732043010058) (lf 8658034801) (lf 138551351017536)) (node (lf 11611234445) (lf 14698504347) (lf 3473755) (lf 11611234445)))) (node (node (node (lf 1105927) (lf 11745419407) (lf 133056343859362) (lf 3408241)) (node (lf 11879456911) (lf 100617327796375) (lf 1974479) (lf 10940022812)) (node (lf 50031738707979) (lf 4228341791) (lf 113643749955258445950943288) (lf 113261375242286)) (node (lf 56628540137479) (lf 1974473) (lf 3178789) (lf 1753189))) (node (node (lf 110511187435657) (lf 106114751783057) (lf 15638257891) (lf 3375485)) (node (lf 14161240211) (lf 66524816023577) (lf 1657395039200673840) (lf 10603487262)) (node (lf 12684861589) (lf 811075) (lf 8255332411) (lf 126456051843126)) (node (lf 3825606697) (lf 981902380739747986) (lf 3473719) (lf 16107044965))) (node (node (lf 95117487743115) (lf 819754100241744018) (lf 108807751488355205353373736) (lf 10939924496)) (node (lf 100615985504407) (lf 33539064487979) (lf 134156727763122) (lf 138549069316126)) (node (lf 2080612369) (lf 7047028807) (lf 1056863) (lf 16643981370)) (node (lf 32438747488267) (lf 118211594469526) (lf 3293509) (lf 136355683172466))) (node (node (lf 96216999387275) (lf 16443220149) (lf 1941613) (lf 10939990040)) (node (lf 101715094462613) (lf 68723839311917) (lf 139104933028021) (lf 1335397)) (node (lf 1466531) (lf 7315497035) (lf 3187075) (lf 15435874371)) (node (lf 12684992653) (lf 1794205) (lf 3514795) (lf 12684992653)))) (node (node (node (lf 4764917767) (lf 26941189333009) (lf 893029) (lf 3539313)) (node (lf 1812127763) (lf 101167352037526) (lf 1925295) (lf 105563585773596)) (node (lf 120407060603019) (lf 1581121) (lf 16712106216) (lf 126455514972206)) (node (lf 100617059360903) (lf 1728595) (lf 3326247) (lf 16242098290))) (node (node (lf 1138699) (lf 106114751733905) (lf 15504007367) (lf 3473789)) (node (lf 99516339626131) (lf 106115288719513) (lf 1990771) (lf 10603675678)) (node (lf 6375596059) (lf 1630279) (lf 2072701) (lf 136351656640566)) (node (lf 12416524455) (lf 5973385299) (lf 3391803) (lf 128658296356966))) (node (node (lf 25839664226315) (lf 4094074931) (lf 136905372803273) (lf 105562780467216)) (node (lf 100615985488019) (lf 94905178124558541550665770) (lf 68727597867123) (lf 12215148598)) (node (lf 4362330129) (lf 1908937) (lf 1007679) (lf 14362869824)) (node (lf 96218878664843) (lf 66526426767385) (lf 3359055) (lf 96218878664843))) (node (node (lf 96217938911371) (lf 65424767508531) (lf 68726792478797) (lf 105563317338136)) (node (lf 101165338640520) (lf 139101174472885) (lf 1135041812513849524) (lf 15704809578)) (node (lf 1417379) (lf 52232104501263) (lf 3416479) (lf 16643981379)) (node (lf 1433647) (lf 2072733) (lf 3359079) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 11142112670088899674150) (lf 1859683) (lf 3391851)) (node (lf 113811198828687) (lf 65424633159703) (lf 110016382146554406048989228) (lf 128653061865496)) (node (lf 32437539397651) (lf 1135011022027194524) (lf 7986896999) (lf 16643981347)) (node (lf 98967590600866) (lf 13893165199) (lf 3383707) (lf 126457662455886))) (node (node (lf 13355835527) (lf 62126769446957) (lf 65427989127239) (lf 3375481)) (node (lf 10134659219) (lf 35737953558569) (lf 1974385) (lf 10469810204)) (node (lf 981871590655615114) (lf 106115490054320) (lf 136905574121656) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 3457327) (lf 128657491050586))) (node (node (lf 11476770955) (lf 32439284441139) (lf 66528037642343) (lf 3441023)) (node (lf 1237015) (lf 136902151184565) (lf 111830139851395168316571698) (lf 119857371365406)) (node (lf 87421577519247) (lf 127008023060679) (lf 14020102025499227619388) (lf 1753146)) (node (lf 15637815465) (lf 14295916693) (lf 3350935) (lf 131957099724906))) (node (node (lf 43433863553039) (lf 12685058227) (lf 59930565173291) (lf 128652524994576)) (node (lf 118209782210711) (lf 35738222026805) (lf 112434676543674628493180980) (lf 1335363)) (node (lf 1297071879068254224) (lf 58829979639883) (lf 8658067577) (lf 131954281152576)) (node (lf 7315365933) (lf 12765696389844702937114) (lf 3293523) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 97318524477583) (lf 106994141370980030466244642) (lf 3309933)) (node (lf 1187857) (lf 93696104730988573316399126) (lf 138554573168812) (lf 138548666662936)) (node (lf 32437673615371) (lf 4362592287) (lf 66528440393833) (lf 11677417518)) (node (lf 56628540153895) (lf 1695945) (lf 3490079) (lf 136353267253326))) (node (node (lf 7305658333200028598407) (lf 106114751783085) (lf 13208400238713586335782) (lf 3473785)) (node (lf 12013723795) (lf 66524279136297) (lf 1657395039200706664) (lf 133051376877596)) (node (lf 10537361557) (lf 581699) (lf 8389615675) (lf 113261912113206)) (node (lf 3288670247) (lf 120410953375891) (lf 3359031) (lf 138553095848026))) (node (node (lf 11476885643) (lf 92487031301390908245950482) (lf 57731273269289) (lf 83572547584016)) (node (lf 87421443301523) (lf 7084382990303170461848) (lf 133605898215603) (lf 131951999451166)) (node (lf 10671538318) (lf 127008023044231) (lf 139104597409980) (lf 15704342586)) (node (lf 1400875) (lf 14430126278) (lf 3522881) (lf 133057014022256))) (node (node (lf 43433863536647) (lf 12416622741) (lf 13355992207901063725098) (lf 138548129792016)) (node (lf 1253401) (lf 68723570860077) (lf 139104664576213) (lf 1753251)) (node (lf 811043) (lf 129207314768011) (lf 8658034753) (lf 13825065027)) (node (lf 12685025453) (lf 120410617757850) (lf 3490139) (lf 12685025453)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 133056612294818) (lf 3441009)) (node (lf 11879456905) (lf 828762948696850582) (lf 1974447) (lf 95667980976156)) (node (lf 87421711769747) (lf 4228309039) (lf 113643749955258445950812216) (lf 14362722350)) (node (lf 88859811120682653817520134) (lf 1646737) (lf 3309861) (lf 15436791910))) (node (node (lf 110512261243017) (lf 132504104607919) (lf 128108608643271) (lf 3391869)) (node (lf 14161436819) (lf 106115288719541) (lf 16175177905) (lf 10940039198)) (node (lf 846763051944411276) (lf 11953940565911115726914) (lf 8255266907) (lf 128655075131446)) (node (lf 7046832169) (lf 1089988771796639890) (lf 3506487) (lf 16241279077))) (node (node (lf 95118293049483) (lf 1089971177462849698) (lf 136905372803303) (lf 95667175669776)) (node (lf 118208171548823) (lf 33539064487963) (lf 1099011914909499570) (lf 11677319203)) (node (lf 4362330141) (lf 1646791) (lf 1056831) (lf 16912449594)) (node (lf 58827831894059) (lf 14430027926) (lf 3342661) (lf 138554706460786))) (node (node (lf 87420906365063) (lf 1499191) (lf 68727060930667) (lf 95667712540696)) (node (lf 101715094462601) (lf 68723839311901) (lf 136905641074869) (lf 15435874339)) (node (lf 1859747) (lf 1695823) (lf 3293443) (lf 15704342595)) (node (lf 15906349229) (lf 16980336797) (lf 3162467) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 62125695688745) (lf 958565) (lf 3359091)) (node (lf 5570224147) (lf 100617260679318) (lf 1892559) (lf 10469531676)) (node (lf 120407194820755) (lf 35738222010417) (lf 136905574121656) (lf 128654538260526)) (node (lf 127005875364007) (lf 63228026200147) (lf 3162411) (lf 16644751480))) (node (node (lf 1812062219) (lf 132504104607913) (lf 15504007335) (lf 3539325)) (node (lf 99516339658901) (lf 136902151184567) (lf 64329148555347) (lf 105563719991326)) (node (lf 17044242358287) (lf 56630151028807) (lf 70926889558125) (lf 138550679928886)) (node (lf 11342766217) (lf 7852433491) (lf 3440955) (lf 131956831289446))) (node (node (lf 25839664226311) (lf 4094107701) (lf 136905372803241) (lf 113259361976336)) (node (lf 118208171532435) (lf 94905178124558541550665754) (lf 66528306159701) (lf 475171)) (node (lf 1946361873) (lf 1646729) (lf 974943) (lf 119859653066816)) (node (lf 783720904639398026) (lf 1794139) (lf 3408207) (lf 783720904639398026))) (node (node (lf 113810124955787) (lf 65424767508519) (lf 68726792478765) (lf 113259898847256)) (node (lf 101165338624136) (lf 106115557073053) (lf 1135043461982617780) (lf 16107044899)) (node (lf 1482915) (lf 1504253957890457670) (lf 3449251) (lf 16912449603)) (node (lf 26941189349415) (lf 138553096568988) (lf 3424615) (lf 26941189349415))))) (node (node (node (node (lf 1204359) (lf 11142112670088899674126) (lf 63229100089443) (lf 3457387)) (node (lf 7600842263877932630150) (lf 93696104730989123407855654) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 32437539397643) (lf 4362592315) (lf 7986896951) (lf 16644333688)) (node (lf 1368103) (lf 1695887) (lf 3408159) (lf 128656685744206))) (node (node (lf 11208417415) (lf 62126769446953) (lf 57731273252903) (lf 3408249)) (node (lf 10403094675) (lf 35737953558553) (lf 70926084186217) (lf 126454307012636)) (node (lf 981870491076804746) (lf 12953551032) (lf 8389615731) (lf 12214288438)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 3506479) (lf 131956025983066))) (node (node (lf 10403045515) (lf 63225878454323) (lf 62129454243881) (lf 3473791)) (node (lf 30238650343447) (lf 106115288604825) (lf 134706483716307) (lf 10604027934)) (node (lf 87421510402190) (lf 118210990497927) (lf 14020102025499227553852) (lf 14630469690)) (node (lf 12416524425) (lf 2007253) (lf 3375425) (lf 133056611369066))) (node (node (lf 25840603750411) (lf 12148170901) (lf 59930564976683) (lf 131951059927056)) (node (lf 118209782145159) (lf 35738222026781) (lf 139104933028083) (lf 13825064995)) (node (lf 319523) (lf 50033081278475) (lf 8658067569) (lf 133053792796736)) (node (lf 11879686315) (lf 14698569931) (lf 3359067) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 133606435250403) (lf 3342701)) (node (lf 97316511015049) (lf 101717107957911) (lf 1974507) (lf 86871887822876)) (node (lf 50031738740763) (lf 4228341815) (lf 66528306077753) (lf 105564793733166)) (node (lf 30239724199943) (lf 1974479) (lf 3522847) (lf 138552290541646))) (node (node (lf 84122371432583) (lf 97318524526737) (lf 13208400238713586106406) (lf 3539321)) (node (lf 14161207443) (lf 66524279136281) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 12684861595) (lf 614467) (lf 8255332459) (lf 14362787894)) (node (lf 3825541159) (lf 133605092909203) (lf 3408183) (lf 15435874405))) (node (node (lf 13624369291) (lf 133602945179827) (lf 66528037642313) (lf 85771570872336)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 134156727894226) (lf 133051511095326)) (node (lf 87421510402190) (lf 1035941177416278150) (lf 1056891) (lf 16107044922)) (node (lf 32438747504683) (lf 118211594469526) (lf 3547567) (lf 136355548954736))) (node (node (lf 43433863667727) (lf 16443187381) (lf 13355992207350703931434) (lf 85772107743256)) (node (lf 3825410071) (lf 68723570860061) (lf 139104664576181) (lf 14630469667)) (node (lf 1368227) (lf 119860593516682) (lf 8657969217) (lf 1753155)) (node (lf 11879686285) (lf 1794261) (lf 3539291) (lf 11879686285)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 827491) (lf 3457393)) (node (lf 792713258540826760) (lf 101167352135846) (lf 1925351) (lf 100066027552796)) (node (lf 87421711769739) (lf 4228309023) (lf 113643749955258445145505848) (lf 119858445107246)) (node (lf 100617059377319) (lf 1974417) (lf 3326245) (lf 15705227370))) (node (node (lf 900812294115631238) (lf 106114751766673) (lf 15638257863) (lf 3416479)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 1974505) (lf 95668115193886)) (node (lf 1302559) (lf 1745097) (lf 8255266875) (lf 131953610063926)) (node (lf 7046897705) (lf 1089990970819895442) (lf 3522871) (lf 16643981413))) (node (node (lf 94567664820362) (lf 1089970077883973778) (lf 136904835915977) (lf 100065222246416)) (node (lf 118207768879239) (lf 33539064422427) (lf 133605831098546) (lf 11678277678)) (node (lf 2080579601) (lf 15638012103) (lf 1007735) (lf 12885450816)) (node (lf 90067113590792198824411146) (lf 118211594469526) (lf 3342663) (lf 138555109113976))) (node (node (lf 96217938927759) (lf 31339772796967) (lf 62129722712141) (lf 100065759117336)) (node (lf 84122707067016) (lf 68723570810909) (lf 1135043461982863572) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 43435743043599) (lf 3326211) (lf 16107044931)) (node (lf 15906218125) (lf 2072789) (lf 3309923) (lf 15906218125)))) (node (node (node (lf 10134560903) (lf 35737416622097) (lf 1892455) (lf 3391859)) (node (lf 3422773267) (lf 1515577) (lf 1892527) (lf 113260167282716)) (node (lf 120407194820747) (lf 96718788228421268288241712) (lf 16712106168) (lf 131953073193006)) (node (lf 127005875298439) (lf 63228026183699) (lf 3359023) (lf 16913186940))) (node (node (lf 5033287691) (lf 132504104607889) (lf 15503777959) (lf 3359103)) (node (lf 117108525703317) (lf 101717107875993) (lf 111830139851395719213367378) (lf 10603749406)) (node (lf 52228882915343) (lf 56630151012359) (lf 68727329366077) (lf 12885426234)) (node (lf 15637749927) (lf 7852466261) (lf 3473723) (lf 133056342933606))) (node (node (lf 43431850270727) (lf 7852204085) (lf 136904835670185) (lf 14362476560)) (node (lf 118209782145171) (lf 94905178124558541550600218) (lf 66528306159669) (lf 1335354)) (node (lf 4362313753) (lf 1663051) (lf 974911) (lf 12885729344)) (node (lf 1417261) (lf 52232909840411) (lf 3457359) (lf 1417261))) (node (node (lf 113811198697611) (lf 30239992635415) (lf 59930564993069) (lf 14362542104)) (node (lf 1269787) (lf 139101174472877) (lf 8121147507) (lf 16107462768)) (node (lf 1417385) (lf 1504253957890457614) (lf 3482023) (lf 14362984526)) (node (lf 34637770743847) (lf 6376087631) (lf 3457383) (lf 34637770743847))))) (node (node (node (node (lf 1335431) (lf 11142112670088899641358) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 7600842271574581174410) (lf 93696104730989123407855638) (lf 139104127639725) (lf 133051108442136)) (node (lf 50031738724379) (lf 4362592311) (lf 7986798647) (lf 16912769148)) (node (lf 30239724216359) (lf 13893198023) (lf 3440927) (lf 131955220676686))) (node (node (lf 13355901063) (lf 62125695639569) (lf 65427854647335) (lf 3424633)) (node (lf 12013707411) (lf 66524816023607) (lf 62129722695729) (lf 128653330300956)) (node (lf 981871590588432522) (lf 12953551024) (lf 8389615723) (lf 105565330604086)) (node (lf 8486322024707295297670) (lf 133605361361107) (lf 3522863) (lf 133055537627226))) (node (node (lf 11476787339) (lf 32439284424723) (lf 66527500755017) (lf 3506559)) (node (lf 30238650327059) (lf 136902151184553) (lf 134706483716275) (lf 126454441230366)) (node (lf 10671571094) (lf 127008023109831) (lf 16980549821) (lf 827450)) (node (lf 15637881001) (lf 1745045) (lf 3408193) (lf 136355146301546))) (node (node (lf 43433863536651) (lf 16443154611) (lf 13355992207901063921738) (lf 133050571571216)) (node (lf 6715326495144419672198) (lf 68723839311931) (lf 136905641320661) (lf 13825761358)) (node (lf 352291) (lf 58829174300683) (lf 8658067521) (lf 136352327729216)) (node (lf 12684992683) (lf 14698569883) (lf 3391835) (lf 12684992683)))) (node (node (node (lf 89070240874630) (lf 11879702671) (lf 128658297348258) (lf 3375473)) (node (lf 9731956873) (lf 101717107859607) (lf 1974503) (lf 10469269532)) (node (lf 50031738707987) (lf 4228341807) (lf 113643749955258445950943320) (lf 11677491246)) (node (lf 56628540203047) (lf 1695889) (lf 3178785) (lf 14631485530))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 13208400238163494748198) (lf 3187075)) (node (lf 12013756563) (lf 66524816023593) (lf 1657395039200706608) (lf 138548935098396)) (node (lf 10537312397) (lf 680003) (lf 8255332443) (lf 119858981978166)) (node (lf 7046766631) (lf 133605361344659) (lf 3424567) (lf 15704342629))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 66528037642281) (lf 86871082516496)) (node (lf 87421443301511) (lf 9150449853405299277976) (lf 134156727894194) (lf 136350046027806)) (node (lf 2080612377) (lf 1646665) (lf 1056887) (lf 16241279034)) (node (lf 58827831877675) (lf 14430126230) (lf 3178821) (lf 138554572243056))) (node (node (lf 87420906365067) (lf 12685058197) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 5972893719) (lf 68723839311925) (lf 139104933028053) (lf 14631067738)) (node (lf 1400995) (lf 128656686538890) (lf 3162371) (lf 14630469699)) (node (lf 15906250925) (lf 2072795) (lf 3318163) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 62125695688749) (lf 860261) (lf 3482023)) (node (lf 1204243) (lf 101167352135830) (lf 1925327) (lf 10469457948)) (node (lf 120407194837147) (lf 4228243487) (lf 136905641238713) (lf 11677769774)) (node (lf 127005875314855) (lf 131955221397648) (lf 3162407) (lf 16107880560))) (node (node (lf 900812294652502150) (lf 132504104607917) (lf 15638257831) (lf 3441021)) (node (lf 86321931657363) (lf 106115288719529) (lf 1974449) (lf 100066161770526)) (node (lf 2080595991) (lf 1736904) (lf 8255135803) (lf 133053121708086)) (node (lf 11879653543) (lf 1744981) (lf 3359035) (lf 16912449637))) (node (node (lf 1171471) (lf 1482805) (lf 136904835915945) (lf 9664151568)) (node (lf 118209782161559) (lf 32439015923739) (lf 2007157) (lf 12214255651)) (node (lf 4362330137) (lf 13490512009) (lf 1007711) (lf 113262583201856)) (node (lf 90068884532266470469812234) (lf 66526426865689) (lf 3342667) (lf 90068884532266470469812234))) (node (node (lf 113810124972175) (lf 31339772796951) (lf 62129722712109) (lf 10201022488)) (node (lf 101165338640532) (lf 106115557138589) (lf 1117027414004367540) (lf 15704342563)) (node (lf 1384611) (lf 52232104534031) (lf 3350935) (lf 16241279043)) (node (lf 8707709976289488486540) (lf 1745053) (lf 3342691) (lf 8707709976289488486540)))) (node (node (node (lf 10134610055) (lf 62126769446959) (lf 65427989127267) (lf 3424627)) (node (lf 5570256915) (lf 35737953558581) (lf 1695919) (lf 14362574876)) (node (lf 711654513434574986) (lf 106115557171377) (lf 136905574121656) (lf 133052584837166)) (node (lf 6715398561535624495238) (lf 12470404363979179180050) (lf 3408175) (lf 14630559834))) (node (node (lf 5033385995) (lf 8855234388183685070992) (lf 1044962122311188646) (lf 3383707)) (node (lf 954862087250813074) (lf 136901614297241) (lf 111830139851395719213367346) (lf 113260301500446)) (node (lf 52228882882575) (lf 12027628456416746422278) (lf 14020102025499227619436) (lf 548922)) (node (lf 12416589993) (lf 1745107) (lf 3506491) (lf 136354877866086))) (node (node (lf 25840603766799) (lf 7852236853) (lf 1080992019110232232) (lf 119856431841296)) (node (lf 100615985488007) (lf 94905178124557991190806554) (lf 68727597867093) (lf 12885426211)) (node (lf 4362313745) (lf 50033081294923) (lf 778303) (lf 126456722931776)) (node (lf 4094042157) (lf 12765696389844703002698) (lf 3490127) (lf 4094042157))) (node (node (lf 96217938911367) (lf 65424633258023) (lf 68727060930637) (lf 119856968712216)) (node (lf 32437673631771) (lf 139101174472861) (lf 8121147495) (lf 16241279011)) (node (lf 1482921) (lf 1504253957890424846) (lf 3514795) (lf 119860592590926)) (node (lf 25841409253391) (lf 6376087583) (lf 3309929) (lf 25841409253391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c323ebc3a90795 0x19623ecc2210452 0x1f663ec8653043e 0x1f6e19583310851) (w 0x1f760b2816b0855 0x10a23efc3390795 0x1f64258442989fe 0x1f8e31f85f88fc3)) (q (w 0x17ec3f2c6290b41 0x1fa631f85c48fcf 0x189a2e5c5810b95 0x18fc2ce46278c52) (w 0x110c27f850e8fd7 0x160c31e85608fdb 0x1fc631f863c8fdf 0x52a3f9c63f0b6d))) (q (q (w 0x15f42fe47f581a6 0x1fc63f886228fef 0x1fb627f87ed0ac2 0x183a3f4c7e90b39) (w 0x18f631e87f98c7e 0x80a3fdc5810b19 0x1fac30747fd831e 0x191e32385608fff)) (q (w 0x16342b085810c91 0x2006187870c8b1b 0x1d12401c0d507a5 0x1c92402c5330a6a) (w 0x1e4a403c305060e 0x1cb2404c79b09fe 0x1cc2405c79b0a02 0x1efa406c4ff0a02)))) (q (q (q (w 0x203640687390a0e 0x8123f0c4430fc1 0xc14385480f83a6 0x18bc2d448118612) (w 0x5d412585910b53 0x2056071814c9027 0xc7240bc2a70509 0x9b427d481985ce)) (q (w 0x80c3f488189037 0x150240ec30f043e 0x207e2b184e105d2 0x208610d844f0959) (w 0x17e2411c35307a5 0x98412845f98ff2 0x1d6c1f78768904b 0x20a61608182904f))) (q (q (w 0x20ae3a982ff0e79 0x1c4c416c0d3028d 0x34c396482f8d6a 0x3a418c14701a2) (w 0x34c07a48338dd6 0x1c24041872a906b 0x20e603c800e906f 0x18c241dc7090db2)) (q (w 0xbfc368483d8b06 0x185c2ee483f8d76 0x210611d83288bbb 0x16942efc5f10bbd) (w 0x21162bd85ae9087 0x211e31986350b8d 0x1792424c30d0d71 0x14a43a9484b8c7e))))) (q (q (q (q (w 0x15fc2df484d8e8a 0x214631a85b8909f 0x213c2f548538b0a 0x1bbe377800e909f) (w 0x3a42ac84b0c61 0x1b8400748578e0e 0x216e36e800e90b3 0xc9419481eb0605)) (q (w 0xccc2bb85d290bb 0xe2c19b485f8b2a 0x1582431c3f510c3 0xfd419b46438c86) (w 0x219e0f7832690cb 0x1e3a414c2c51051 0x218c3be486987fa 0x21b62be85a290d7))) (q (q (w 0x18c22e4c5c9040e 0x1674103486f8fd6 0xa7414448718b06 0x48c004812090e7) (w 0x1d5c24f870c8243 0x1df420086c08247 0x21de08e800e90eb 0x1bac3c788798236)) (q (w 0x18fc2d5487b87fa 0x12c42c0861890fb 0x1e2c280872a90ff 0xc1418886ba9103) (w 0x1b6636c800e9107 0x15842d186170c89 0x16042d345a3840e 0xc9a443c207110b)))) (q (q (q (w 0x222e17e88898456 0x1d6439682a70f35 0x223e31a8632911b 0x522448c57f0b15) (w 0x8ac0c1489380f6 0x225e3838723112b 0x20a4189822b0e15 0x1692414c6dd0e4a)) (q (w 0x15fe2c582070afe 0x1c8a2c5c5250a85 0x60a44bc897045e 0x173c19948998dd6) (w 0x1c1e38381829137 0x1b3a44ec2fd064d 0x165244fc6b70a02 0x5222bbc1750aee))) (q (q (w 0x32c0a3459580f2 0x228e272851c9143 0xf3a44ac22f1129 0x1ec42c48a58756) (w 0x5b40b8829a914f 0x22ae03c814c9153 0x1d9a453c8a70ead 0x16b2456c7270a02)) (q (w 0xa2c16d88af90a2 0x22ce27284ce9163 0x20e245ac83d0bb1 0x20e60a3814901b6) (w 0x176245bc11b028d 0x18d42f348b98c7e 0x1e6c2b1879c9177 0x22fe2b186d0917b)))))) (q (q (q (q (q (w 0x23062b385630ecd 0x1d9a461c2c901f5 0x16ba462c5690ada 0x231e10387e58fca) (w 0x70c0c148c98512 0x7ac28e852104e2 0x233611b83269197 0x5c414a48cf85fa)) (q (w 0xca446588d182da 0x302469c2b9064a 0x235613783c70262 0x83446bc2630529) (w 0x1e8a46cc8d1112a 0x2016402874b0a6e 0x3ec07c80a311a9 0x1ad4188870a91b7))) (q (q (w 0xc5c18786b891bb 0x225246ec8dd11bf 0x66e468819b11ae 0xae444ac8db0649) (w 0x1c4420086b491a3 0x1b041ff878e91b7 0xb9c17286ae91c3 0x1a4c179872291c7)) (q (w 0x1b3c1ff87a891cb 0x23a6221842c91cf 0x1e2a475c6c70d96 0x12c2476c6cf0802) (w 0x110c47585f98bf2 0x3a475c6c70d96 0x22a400746d58daa 0xf1c09580c09153)))) (q (q (q (w 0x1b9c00740a5814a 0x99613280c091df 0x23ae36784ff11d5 0x68a478c3a5079d) (w 0x140c3cc48f382da 0x18562be861491eb 0xb72300c63f0c01 0xb3247bc2ed03a6)) (q (w 0x187a47cc17d0302 0x18fc30d461f8c52 0x23ee02381488c7f 0x1e8247ec0db028d) (w 0x16b247fc72f031e 0x186a480c61d0c6a 0x12fc30dc543107a 0x155c2a8824905da))) (q (q (w 0x240e1348302907b 0x3a482c6230a29 0x21da483c0e101b6 0x52c0a480a901c2) (w 0x1896447862490ef 0xa1245bc0db116d 0x18bc2b749098fca 0x5d400085911217)) (q (w 0x243e26c86ce921b 0x188a488c6350c39 0xa1a489c4bf0c7e 0x157c2ab84bf1202) (w 0x245606181469203 0x46c48bc0d9028d 0x1b4248dc8331233 0x15bc000490f921e))))) (q (q (q (q (w 0x45c0a4456f8ae2 0x247644786108ae3 0x167a48fc4d90981 0x248e2dc89218c6a) (w 0x249615282a70d11 0x1c820d0c16d0341 0xa22493c75103a6 0x92416f4929831e)) (q (w 0x822495c55f0aae 0x16042e0492d831e 0x10460b984108b03 0x18c22e0c2e70ead) (w 0x24c616d892f8fe6 0x81a499c0810295 0x110c28a49358ffe 0x17663fc85d8926f))) (q (q (w 0x23ea3fcc8af0509 0x157c49648fb8096 0x1876490861c9273 0x181249dc8af05b1) (w 0x24fe2de893d8c2e 0x11aa4a0c24905b5 0x24fc16e494383a6 0x18d4301493f88d6)) (q (w 0x152a4a3c5ad128b 0xb624a4c47109ae 0x1ffc102494b8b02 0x180e49086028fff) (w 0x1992490c3ed10c1 0x87c4a6c71d043a 0x1f644a6494f83f2 0x156c2a88936929b)))) (q (q (q (w 0x25462398544926f 0x12c43b384410a31 0x13ec26749538fc2 0x255e156876692ab) (w 0x256624f849b034d 0x1d6c0718879028d 0x256e20083fd0d76 0xf4a4aec34107a5)) (q (w 0x943ac895f8052 0x258e1d483ea92c3 0x256a4b2c473095d 0x256e4b087590dc2) (w 0x51a2fdc6290bf5 0x259e3ac862981c6 0x25a647981b9052d 0x1d5c4538083015e))) (q (q (w 0xd1c4b3814b01c6 0x256c3ab896107aa 0x52a4b3c75901c6 0x25844b380b1114e) (w 0x25ae3ac80e312b6 0xa5c0dc849b0345 0x53445380830166 0x1b84071896712d6)) (q (w 0x256c3ab89610eb2 0x25864308756914f 0x1aec1ff875b07da 0x1a62453c95b114e) (w 0xe041e5495b85da 0xf524b5c75912cf 0xfaa4b6c0250052 0x1d6c35d896d10f2))))))) (q (q (q (q (q (q (w 0x21de010887692db 0x1d5c20083fd12d9 0x25ae3ac86e112d6 0x1d5c4ac802512bd) (w 0x1b841d0875b07fa 0x25b64b588a70eb2 0x21e441c496f92c2 0x1f6403188c89073)) (q (w 0x1d9c3b18659055a 0x147c1c883930cf2 0x13e406088350186 0x6e40de81bb07a6) (w 0x69c0cf834302fe 0xfbc19b88390e1a 0x1b842af855b07e2 0x25b44538727030a))) (q (q (w 0xea41d584010d76 0x25ac4b783fd0eb6 0x1aec3ad88770eb2 0x1b844b7840107fa) (w 0x14643b341a78eb2 0xd320ddc4d709b2 0x69c21e838706a6 0x25643ab41bd8052)) (q (w 0x1d6c1f283ca870f 0x1d640d381bd07fa 0x69e45386e1070e 0x6f41c3c3d30eb1) (w 0x12b20d3c1a7004a 0x6f6101842b08c6 0x80a231c353066d 0x1254208451f8fca)))) (q (q (q (w 0xefc19b47e588de 0x148413684f89073 0x108423448778a32 0x167c30284ad0406) (w 0x160c2bc857d0c1e 0xb742db85b90b7a 0x155c2a882ed08e6 0xcda2dcc1d30abe)) (q (w 0x2c40a3487987da 0x23260578146914f 0xe0c0a549598536 0xffc3ab86bb0707) (w 0x254a4b5c75b07fa 0x52a4a9c7d90aa2 0xfb44b5496d8046 0xe1e1c38353066e))) (q (q (w 0x1cf24b5c11d0291 0x254a41ec55b107a 0x10fc3af818f126a 0x13d43ec883d0806) (w 0xe4443b81bb0ec6 0x1d940d3855f06b2 0x15c03780790e1a 0xbb430d84c0834f)) (q (w 0x156c2ab85510492 0x13d645782868377 0x69c20081490d75 0xf6c41383c90752) (w 0xcdc1f8869907de 0x474071872707da 0x100435d86e1120e 0x69e1c389210eae))))) (q (q (q (q (w 0xfac30dc0490291 0x186c4b14827823a 0x241c0d388268c37 0x24843ab84010d76) (w 0x6f20d3c3870dc2 0x15f430785a10bfa 0x16bc2d885830af6 0xab422182890b56)) (q (w 0x63c2af855b0aa2 0x14740e3845e837b 0x6f43b3857d8a32 0x13602681488bfb) (w 0x8843af85fd0ec1 0xf04091849b092e 0x38c39380c30796 0xffc35d80d30cf2))) (q (q (w 0x19644b0838b070e 0x1d5c1c68763071e 0x48e0d3875b07fa 0x6f21c3c1c30a41) (w 0xf1428c41bd8442 0x1d5c1c081228bfb 0x1d640d3875b07fa 0x69e3ff84ae8247)) (q (w 0x11cc102886f0a89 0x157c2ab855103a6 0x122c0f988668dc3 0x169e43f85a6904f) (w 0xa6a41ec1b911e5 0x19c4007486792d2 0x21be10a83288ce3 0x218443fc3bf0795)))) (q (q (q (w 0xff447783818702 0x197a483c0db0dde 0x24d633f86a102b6 0x156c495824909e9) (w 0x9a419344f58abe 0x60411f892b8652 0x18c42a2495382fe 0x242c2e749618b06)) (q (w 0x1a722e7c3330002 0x74c27a490b82b6 0x1e243a08969855a 0x19ec3c587850e22) (w 0x25a43a2496f8e56 0x1ea43d187150f4e 0x25bc1fe872f0cfe 0x1464037814901fa))) (q (q (w 0x10d41e28397099a 0x125424e848f0872 0xf2c1a9834d066e 0xe0406980e30186) (w 0x98c1924969920e 0x103a4b8c82504a2 0x24324b9c49d0932 0x6344bac243048e)) (q (w 0xa2414381af08ee 0x183c2d784b1095e 0x16742d085830af6 0x156c2a881d3040a) (w 0x17e421541af8abe 0x1e842bdc443031e 0x8840d787a3092a 0x100c4b9871500c6)))))) (q (q (q (q (q (w 0x15443a28971099e 0x1bb43cf876f0ab6 0x13ea2d7c3fd0e5e 0x60a2fcc54704e2) (w 0xc9447c826d037e 0x16bc4bbc5f9064e 0x19fc3978509055a 0xbec09945af87fa)) (q (w 0x2fc0c1811500a6 0x139427482c707f6 0x14e00585190a42 0x25e63c583fd0f51) (w 0x254c1318973099d 0x25cc4b884ce92f7 0x156c2a8857a92fb 0x52408a890a8af7))) (q (q (w 0x12543c281af00ae 0x8843a0857b0f06 0x196c3c382ad0e22 0x1dac3c0872b0cf6) (w 0x1e92485c0390dca 0x242c1fe865f0b5e 0x25f44b884cf0806 0xe44029897912ee)) (q (w 0xed419b839306b2 0xe41c08969077e 0x34c06d89070016 0xf3a029c0c301c6) (w 0x241e19b85af877e 0x241a0bbc177001d 0xff447749079046 0x14c483490b8dde)))) (q (q (q (w 0x13640dd86dc80a7 0x215c38086910e0a 0xb320ddc00f0db2 0x1b761938325037e) (w 0xc0c47c81eb0651 0xe4419b49698dba 0x25a44bec95312f3 0x5240dd807900de)) (q (w 0x21dc1ac83368377 0xfc41f781bb12d3 0xf9c0a380e301a6 0xe641d483a10756) (w 0x1bc0a441bb80a6 0xfb423183ca8757 0x19fa029c0530376 0x133a0ddc67b07fa))) (q (q (w 0x8c1e944638806 0x3844c0c14b12ff 0x1df2029c0531307 0x204419498590d2) (w 0x1e724c3c98500f6 0x197411085b910ca 0x1d0c34f838b071e 0x52407e800f022a)) (q (w 0x125c3ca86eb130e 0x126c3c9849f0e26 0x14c4c284910f2e 0x71c1c5845e8b73) (w 0xf143cd85190a3a 0xe3c32e8861037a 0x37c067872d0cfa 0x1c4c3c987970b72))))) (q (q (q (q (w 0x124424f849b0f2a 0x52c0618985092e 0x52a0dec053130e 0xe142dcc1490152) (w 0x6f60298985037a 0x2141c2c393066d 0xe241f6836f0932 0x51c0a480ad07d6)) (q (w 0x6f400280090236 0x51c00f883286df 0xdbc0de804907d2 0xadc192438980a6) (w 0x26260c18303130f 0x5fc15981a30529 0x262e24a87828347 0x100c24a857b0f25))) (q (q (w 0x25c40d784cf0f2a 0x13ec110829d0e86 0x230c3cb80fb0f36 0x25f41ad83910182) (w 0xcd41b780d11062 0xfbc1f881470186 0x1db43758791037a 0x14c32e87130dd2)) (q (w 0x15ee42f8174835f 0x62423f84e109be 0x18cc10385450a86 0x18442c185790b3a) (w 0x154422184b10c1e 0xc922bcc55f0aae 0x184615d83291196 0x217e19481eb0649)))) (q (q (q (w 0x1e54465c4950f25 0x884370857912fb 0x15e6374876d0f22 0x1e5c246848f081d) (w 0x217c14684cf0af2 0xcd44c481dd09f6 0x1d0c17686eb069e 0x15e63cd879d0d3e)) (q (w 0x9344a9848f0345 0x6bc07486110af2 0x1e403787130cba 0xecc37588330072) (w 0xfac00f83f107de 0x15c1b781bd028e 0x68e1c4833500a6 0x11cc0e98221034d))) (q (q (w 0x125424787950f2e 0x1cb20d3c55f0aa2 0xb6c0c782410536 0x160c2ce85b7040e) (w 0x88422184b10c1e 0x6be2af85570aa2 0x1cb4318818f10e1 0x148426b82bb0a86)) (q (w 0x6bc3cd83590a32 0x1e4c1c887970442 0xbb4389865d034e 0x1d0c03f802100e6) (w 0x1544419869f0f3a 0xdbc029855f0aae 0x50c08e80fd00ae 0xfbc0de81a3022e)))))))) (q (q (q (q (q (q (q (w 0x68e0de8879037a 0x22c20d7c9210379 0xbb43968249031e 0x1d0c3c9879901be) (w 0x155c43d869f0f3a 0x30c07e855f0ab6 0x25bc22a88768713 0x22c40c78783092a)) (q (w 0xcdc176872b0492 0x1e343c480df019e 0x155c47787410d3a 0x3f41b7855f0ab6) (w 0x30c0a48117023a 0xfb40d781a30296 0x15e60fc81bd07de 0xcdc2098359087d))) (q (q (w 0x1bac0128027092a 0x52c2bc887b0712 0x14c0d18149022e 0xe260de83ef07da) (w 0x69c103818f0f25 0x19743cb822100c6 0x160c1c983910b3a 0x134426b85430c62)) (q (w 0xcdc176872d12e2 0x1a7c3ce874301be 0x155c2a8887b0dd6 0x45c0a5836f0abe) (w 0xf9c1f783ed00a6 0xe240d18149037a 0x1e140c7898a834f 0xb7414e81d30512)))) (q (q (q (w 0xd642d585b70a42 0x25dc2a186310b06 0x1cac4b884d109ae 0x37c067833705da) (w 0x1b9c3a0869d0f1a 0x15441c481a711de 0xdbc2af855b0aae 0x30c08b811d01fa)) (q (w 0xfbc1f681af0296 0x68c0a481bd07ce 0x25cc4b884d4834f 0x23bc373838981be) (w 0x21ec37583888af3 0x92449843898af2 0x11cc39685798a8a 0x1d0c3cc80df05da))) (q (q (w 0x154443d869f0f3a 0x160e07e855f0aae 0xbb423985790e55 0x1a743c6878901be) (w 0xe242c188ef0e82 0x124c24c87970f2a 0xfbc1f381a70e26 0x3f408e8117035e)) (q (w 0xdbc0d181490296 0x155c2a88053037a 0x41c34f40538abe 0x1ec0a541a38f1e) (w 0x6be1d483ce834f 0xe9c0dec3c50999 0xe2622e851886df 0x71e28c81c70a39))))) (q (q (q (q (w 0x144a1d3c6350b09 0x13642bcc5610fe2 0x22ec320458389fa 0x16ae2b083df0b3b) (w 0xd7e1af83650b9d 0xd961ef89610bc9 0x16de293847308cd 0xf8a1d3c3a70bcd)) (q (w 0x173e29983630202 0x179630286170bd1 0x179e1b1846d07be 0x181632581510cd9) (w 0x12b2308c34707a9 0x1c5230bc44f044a 0x1494294871f0752 0x1b9e03781448dc3))) (q (q (w 0xc92375c1b711e5 0x19042b047f185fe 0x18cc31a864090e3 0x14fc31ac5610c67) (w 0x174e2e983328c83 0x19ca498c0e30295 0x18cc2a2496181ae 0x1604324496f8ac2)) (q (w 0x26262b082df12ef 0x125c1a683cb0e25 0x16d62e685b49317 0x17362b082870c92) (w 0xf3a4b7c2ed12dd 0x1c4c013c3cb004e 0x18cc2a0498b9316 0xbb416d46338ac2)))) (q (q (q (w 0x263e14e8328931b 0xa2a4c5c4951315 0xd341e549918b6a 0x944794993804e) (w 0x1c4a4cac295052e 0x266619b89978746 0x262a31ec63d0ac1 0x110c214498b9332)) (q (w 0x266e15b82949333 0x2676255891d0a7d 0xf824cfc4530a31 0x43416f49a18142) (w 0x269626b85429347 0xf8a4d3c0610d69 0x174419949a9821a 0x174620184cc8667))) (q (q (w 0x133426a826709f5 0x25b64b6834c9357 0x15822f5c5f10bd5 0x264c38945f192ee) (w 0x26b6186870a92ef 0x12c24d7c5f105b5 0x16741f049b1842a 0xd1c1e5459d8ac2)) (q (w 0x26ce022814a868f 0xe8c19b49b5828e 0x26e615d851c936f 0x103a053c0a704c9) (w 0x5c412a426582e6 0x67e0b6819e84ab 0x76a207c1730825 0x5b40d241db82de)))))) (q (q (q (q (q (w 0x94e0b88252834b 0x2092128c17104a1 0xc644a6441382e2 0x25360b98972904b) (w 0x138a2fcc3c50bf1 0x14ac40f44e38836 0xda61968368903f 0x11420ebc16703ad)) (q (w 0x5a41254451882e 0x121620c84848497 0xe7a241c4190905 0x59c0ea432f865e) (w 0x64e0b2819283ab 0x1022195c32b067d 0x5ac203433f82d6 0x101e0b5840a873f))) (q (q (w 0x2082204c2b90e49 0xc1440c440b8ad2 0x205e18388169033 0x25c2410c2b91051) (w 0x5a4409482982e2 0x66e18f819a9027 0x23da480c5051201 0x15b440e48f78a56)) (q (w 0x22c618688b0903b 0xd921afc32d06bd 0x23ac36343658a52 0x25c60bd897a91d7) (w 0x22b9c5730001 0x16440ba40018aea 0x5d62c981748aeb 0x15822c8c6490ac1)))) (q (q (q (w 0x18bc2f945618c8a 0x165e31785968b27 0x178a2cdc62f0b35 0x17bc2b945e38bde) (w 0xcce2f783328ae7 0x22ccc5c30b31 0x5b400740018b86 0x5ee0bd800e82db)) (q (w 0x3a0b9c173001d 0x5c4007416f82de 0x5e60bc800e82e3 0x3a2e1c6e3001d) (w 0x1acc00745ef8de2 0x18be37a800e8be7 0x3a322c701001d 0x1a4400746498dfa))) (q (q (w 0x1ace382800e8d23 0x3a371c6f9001d 0x1c0c1400f8ca2 0x2e0058182800f) (w 0xcfa006c00d0305 0xcc41cf41838662 0xe7e1988406867f 0xcfa0c1c4150305)) (q (w 0x10541cf433f882a 0x101e2b38818873f 0x2362328c501102d 0xc3c47b46f1863e) (w 0x1be62b487e08deb 0x176a37ec27112e1 0xaec38447019176 0x1f86186870d0e0b))))) (q (q (q (q (w 0x104a40bc1071319 0x9942664819851a 0x265c19b83c51316 0x2cc26748d9866e) (w 0x2c003817091ef 0x133447b83b092e3 0x111c224857a91ef 0x25ce3f785c4888f)) (q (w 0xa1a4bdc63d095d 0xefc0de498b8b6a 0x133c1e084d4837b 0x265e07e8148931b) (w 0x265c35a49bb80ae 0xdf42e783e300ae 0x158432385dd0bd6 0xf2a2e7c3630a66))) (q (q (w 0x1c424dec7130872 0x26f40de49bf868e 0x236646c8337077e 0x41c2a2885507c5) (w 0x139c4cf49bd85da 0x270e17d83269383 0x17424e2c8bb10e1 0x100c26a45d18732)) (q (w 0x60c00085f6938f 0x272e0ab86b49393 0x2c00680070da9 0x27361cc84d08dab) (w 0x271a4e7c0050249 0x118a4e3c2410732 0x55435a44638482 0x274623989bc8d6b)))) (q (q (q (w 0xa524bdc47312f5 0x259c4c949d3836e 0x275619b83bf0e26 0x8544ebc2e1064d) (w 0xcf619e837e93b3 0xe741af405d80ba 0x14fc45a837a873b 0x1c6a45ac47306c6)) (q (w 0xce445a89db892a 0x1c4c1a383cb0e22 0x136438e87230a5e 0xfd41df87210e46) (w 0xcdc1f6871513aa 0x150a4eec8d90e3e 0xff44df4847908e 0xc924dfc7150e26))) (q (q (w 0x123c4ee49df853a 0xfb41df89d5137e 0xf142be49bf866e 0x27764df833713ab) (w 0x2786239836306c9 0x146438984350795 0xcdc1e283bf13ba 0xe344bb4435937e)) (q (w 0xcdc1e2899f077e 0x263a21ac9bf086a 0x20443f04977842a 0xccc2ff47e18e16) (w 0x120c199860a8bff 0x182e039814a8907 0x15ea4c7c0df0295 0xca24dfc48108fe))))))) (q (q (q (q (q (q (w 0xa7428689b19362 0xc940f5823e93bb 0x277428a49e38652 0x188c287860f0c46) (w 0x279607e891493bb 0x15044f3c2e10649 0x27ae31e84aa93d3 0xc9a4f6c10107c1)) (q (w 0x70411f49ef842a 0xae4192832903d6 0xe641e549f191a2 0xf7c4fac33913e7) (w 0xd8c1ef437b86f6 0x16ae1b185aa93ef 0x14424fcc0d3079d 0x6c622784b10362))) (q (q (w 0xc9a4fdc4730a7d 0x2b41da49fd85fe 0xd0c056c3d30796 0x280619f84be93ff) (w 0x1442501c34307a5 0x11cc4ed4a058542 0x281e06983d293b7 0xec00b809f1391)) (q (w 0xdf41f183df08ce 0x282e27684ce9413 0x12341324a0d849a 0xd0c1e54a0f891e) (w 0x284e0de89aa9423 0xf4a4fdc4d913f5 0xd141e9434b8696 0x285e1a28336942b)))) (q (q (q (w 0x101a50cc0af052d 0x144250dc225055e 0x276c2574a1d894e 0xe4c37c87d90e32) (w 0x89418e49db91b2 0x138426f89bf055e 0x12aa157c5450a86 0x18d42c54a1f88fe)) (q (w 0x13f438683f111ca 0x1c8c38f84d90a4a 0xd4c05648e58e42 0xcd44ff4a21866a) (w 0x288e510843493ff 0x1c22472c71311ca 0x1fbc280816112c2 0xe4c411860f0ca6))) (q (q (w 0x258646c870d13b6 0xd4c4b086e10795 0x1c841c8871d11b2 0x1c8c38988e511b2) (w 0x25861c8843491cb 0xee42fb833f0979 0x160c4df85770886 0x85414e81b10962)) (q (w 0x187c26c8327064a 0x158430a86430c4e 0xbd4240852509fa 0x1c3c38b83f10d26) (w 0x10d41a788e50da6 0x162c17089fb0a7e 0x258438e8871111e 0x1c8426c852509fa))))) (q (q (q (q (w 0x10d451087230e3e 0xf5c33942f58e26 0x43c417835f13ba 0x3f43698717021a) (w 0xf841ef805d0e16 0x191c3f788bb0bbe 0x1c5427f844310e2 0x38c4d3837c8e2f)) (q (w 0x14042f487090bba 0x1c6c1b185ab07be 0x1c5438b8719092a 0xf2c1cc83a90dc2) (w 0xe4c1a988230ca6 0x1c8c39083910e3a 0xbd446c834f11ca 0x288438942f58e26))) (q (q (w 0xbd443283ef0dc3 0x239629887ee905f 0x1be438989f30e2d 0x194c38d84950e32) (w 0x1c841c983530b9e 0x1c541fc8693069e 0xbd441788d907de 0x258438e85610c2a)) (q (w 0x173c29b870a8b9f 0xbd617a83ef0e2a 0x38c32986b50ce5 0xd0c1e9839301ae) (w 0x140438987190e12 0x236439082f509fe 0x28c06042f5905e 0xd2a051c0f901f6)))) (q (q (q (w 0x15c0a445cf81c2 0xa6413082548ca7 0x37c0ce86938536 0x1be616483288d6b) (w 0x267c38bc3c510ed 0x116443b482f88a6 0xb241924961866a 0x269e1648520933f)) (q (w 0x940dc828f033d 0x14844edc3d3087e 0x27ce1ac887693bb 0xbd421a8a25866a) (w 0x15d42cd81d4944f 0x1c541f78a2683ab 0x190c30f84bc944f 0x28ae13884f89453))) (q (q (w 0x10d2017c02f01f1 0x5fc27c4435866a 0xf6c51144f988be 0xe72511c713144e) (w 0xaec194439b8736 0x289e1cc8992873b 0x28b6511835911b1 0x19cc1e980e31395)) (q (w 0x1c2415d870d057e 0xd4c24a87190a0e 0x1c4c17a8a2311b2 0x28224e5c2f50a42) (w 0x18c445c884b0c02 0x22d44ce853f0846 0x272c38d847306c6 0x1c8c25c86d30e1e)))))) (q (q (q (q (q (w 0x288c516851909ae 0x1c12211c71505ea 0xb9c169870d0b9a 0x30c1cc83e10e16) (w 0xa7417a83d30796 0x150c32385eb0e2a 0xd4c26b87ef0c62 0x28b428c84230a42)) (q (w 0x1c8c17a8a2311b2 0xd4c3eb44238e26 0x288c38988d90da7 0x1c52211c4230e0b) (w 0x1c8c21185290e0a 0x108c1c8871c8847 0x1462211ca2311b2 0x1c3e272870586b2))) (q (q (w 0xbd4511871b91b2 0x13cc28e42f58846 0xcd4277857c8847 0x121e243854a89e7) (w 0xd0619a83410159 0x15da2c5c4d90b15 0x10aa111c223044a 0xf3a112c4490316)) (q (w 0x134a224c3ad01ba 0xeb41e748b5851a 0x2676131825091b3 0x5024e5c2710649) (w 0x90426743a7874e 0x2c405486109413 0x67e0db819e8c23 0xb72511c18308d9)))) (q (q (q (w 0x90414a4a2d909e 0x1c4421a8860945f 0xf1419b42f585ea 0x181e2ef86069463) (w 0x1c844bc84b50bf9 0xbd42b285630e3a 0x17f62c082dc896b 0x28ce2f685b50511)) (q (w 0x1c8c38d86e110c9 0xfd44bc46e1896a 0x1c842b4871d0e37 0xbd425a87230dc2) (w 0x1b861f68978896b 0xbd439185650e3a 0xbd625a83ef096a 0x152a25ac26d0649))) (q (q (w 0xf14515471d83de 0x146a391c51d064a 0x3440a54a3584e2 0x138426f89be946f) (w 0x28ee08383e09473 0x11451ec1130db1 0xac61588738947f 0x15124b9c973080d)) (q (w 0x113c4df4a4185da 0x45451e4a43889a 0x25462938950947b 0xcda4d4c5371351) (w 0x140c4724a4587ee 0x3400586d891cb 0x84105819e948f 0x82e0038a46833f))))) (q (q (q (q (w 0x56435b4a47858a 0x292e17b83269493 0x292632a8a490e4d 0xc92526c2c50651) (w 0x294617b8a4f8582 0xc92529c2351385 0xbdc1054a5585ee 0x56c32a4a5785f6)) (q (w 0x17462e885b694b3 0x1bd252dc2210409 0xb045234a5d820e 0x1bd44978950948f) (w 0x1c5c28c4a5f85da 0x298612484be8e2f 0x13e643b84f90af9 0x81a43bc4d70a39))) (q (q (w 0x74c3ff45a78b4e 0x2ac0b847ff92ca 0x1334133825094c7 0xea426a4a6589aa) (w 0x133413384d494cf 0x94426a4a698752 0x1bba535c3a914d2 0xb72536c0e101b6)) (q (w 0x2044c74a6f9246 0x1fe63fc82da8103 0x8144c7c92305b1 0x29ce0df832494e3) (w 0x180c2354a75847e 0x19f406d867094ef 0x29ee1a1833694f3 0x5fc0dc8255052d)))) (q (q (q (w 0x12f253ec69311e6 0x88432b44bd880a 0x166e2cd857494ff 0x80a540c9110981) (w 0x9241424a83910a 0x2a1e3f48202950b 0xcc619884151219 0xa12544c35507a5)) (q (w 0x81a545c5c510fa 0x151c5154a8d80c6 0x29f401086929457 0x2a464c78208951f) (w 0x29c62ab855f14e1 0x20ca549c3b307d5 0xeca54ac0df01b2 0x2407443b3877e))) (q (q (w 0x2a540a64a978006 0xb640c28a2e9533 0x28be44285810406 0xa6414a80df14c5) (w 0x1896312854094c7 0xc3412182e905b1 0x2a761fb88609537 0x12f254fca9511c1)) (q (w 0x150225ec5570ab6 0x101425f454188e6 0x2cc209851c8aaf 0x2a8627284cf099a) (w 0x2a8e031806d0c9d 0x2a8c35f805f0cb5 0x1b2c07f86a89547 0x15b43e74aa58e9a))))))))) (q (q (q (q (q (q (q (q (w 0x252e4a58590954f 0x1aea554c52b05ce 0x1d92555c75700da 0x1912556c6670462) (w 0x1a557c00b000e 0x25c2558c22f0456 0x1022559c22f0456 0x216a55ac3150622)) (q (w 0x3455bc00b000e 0x2aee105830d1573 0x2af616282c10572 0x20ec55fc30d10b5) (w 0x51c0a480cf00f2 0x1fc0a54ac183f2 0x2afc36c4ac3819e 0x1d14186872e957f))) (q (q (w 0x2b0c08e8abe958b 0x212435b4ac19582 0x2b1e08d88a09093 0xae455a88491582) (w 0x26b618989ac9583 0x26b4204830f0e11 0x12740d24ac98572 0x1c041be41a58426)) (q (w 0x2b2e2af855907c6 0x1ccc39a836313a1 0x1cec41b84990926 0x15642a984090d2a) (w 0x7e417e82fb0abe 0xb140f38ac3034a 0x20de1938ac90572 0x12643a583631595)))) (q (q (q (w 0x32c3a0814701fa 0x1e441b8abf061a 0x2b0c0d280570106 0x2ad45608849158a) (w 0xb1415c81e71592 0x1c9241bcabd064e 0x1c224e8c3150622 0xc341878a470456)) (q (w 0x208641b88210572 0xed241bc9d11091 0x17ca424c3e7077e 0xdf24e8c0070016) (w 0x2ad61b189650bb2 0x13da4e8c00d13a1 0x2af62a584f7878a 0x1442560c593073d))) (q (q (w 0x189428849139226 0x18962ae85590aa6 0x2b2641088830d71 0x2b2e2af85531569) (w 0x189623984430c49 0x2b36267898d1035 0x220c564830b0e79 0x1fc42c4ac99042)) (q (w 0x1e403f817a959f 0x2b4e057829a95a3 0x52c0588079159d 0x200439e4acf828e) (w 0x2b560a38ac89003 0x2b4a56bc3bf0761 0x2b0c0a588590422 0x344187870d136a))))) (q (q (q (q (w 0x208439e830d0e4e 0x1c9c06881471592 0x2b24410873d061a 0x32c41d81488423) (w 0x2b2456a80d1019e 0x1c3610883070612 0x6e60df81b90425 0x28dc410c8070421)) (q (w 0xf3c3a14a379592 0xc14564882101a2 0x5e438680b10422 0x2b2451b807f00f2) (w 0x1c3440882108e1b 0xad415e8ab88e1b 0x208410883050e1a 0x1c361d481248423))) (q (q (w 0x22a4410c0b1079d 0x25342674a3781c6 0x200640888009593 0x51c07189b3146d) (w 0x2606071898101c6 0x201c39e830d0e4d 0x1fc03c8abe9367 0x2b4e4c0814b146f)) (q (w 0x2ade55b830d0415 0x76455f80e115a5 0x28dc55b822b0426 0x26044d982c3058e) (w 0x36c410814c95a7 0x2b560f38326829b 0x2b4c06d88a7079d 0x28fc0ad8694914f)))) (q (q (q (w 0x1d451fc655028e 0xc3400280db034a 0x694012814a95a7 0x229c5698a3715b3) (w 0x82c11582110cea 0x26cc16182c7061a 0x82c1158ad51302 0x26cc16182c7061a)) (q (w 0x56c34b4ad39302 0x3456dc2fb15ab 0x1d451b83270cae 0x6920cfc9b3033e) (w 0x2adc55f822b03b2 0x67c0a580db004a 0x8444538ad30cee 0x26044d982c3058e))) (q (q (w 0x1f841878724833f 0x67e4c0819f135a 0x6941188a590d29 0x28f455f804b0372) (w 0x52c0a480db01c2 0x1c2410886751366 0x1f861868981061e 0x20ec03a80db147d)) (q (w 0x84433a87e100fe 0xc344c0830f0e12 0x20ee2fb81828fc3 0x44c47e48a78aee) (w 0x2b2413682cc91fb 0x52402588490372 0x3842098a3710b6 0xd4c41183cb01b6)))))) (q (q (q (q (q (w 0x22c0cf8211072e 0x1c944d6849f0926 0x6920cfc9810fc2 0x216c02581a58372) (w 0x52c0a480db01c2 0x67c32b823100ea 0x26cc3f08725135a 0x38c454419f9302)) (q (w 0xb0c16380068373 0xe961d283368fc3 0x38c03780731151 0x28fe26c87c4947b) (w 0x296633584d90ccd 0x1cc255bc4e50a95 0x1540994abf880a 0x273626b89cc80ab))) (q (q (w 0xca2569c33507f5 0x18943644add858e 0x2b86244854a95bf 0x1b0a545ca8b0639) (w 0x2194368852910f2 0x2b9622184ac95c7 0x2b9e346815f0c9d 0xf8a51dc5371475)) (q (w 0x141a64ae986c6 0x27aa575c3b5015a 0xb724f5c56508e6 0x1fac3f982050076) (w 0x11a201dc1d30a6a 0x14ac2b04aed83a6 0x138e31084e295df 0x522310c455066d)))) (q (q (q (w 0xf2c06d83e7146e 0x20dc1a9882315a6 0x2bc424f839695e3 0x8c452b820b05f2) (w 0xca4117823303d6 0x20dc396819f064a 0xc3c18287270e12 0x124c1cb430d861a)) (q (w 0x84a578c08300ea 0xe5a579c329051e 0x12c57982330462 0x52c0a48a95093e) (w 0x2bc6186898115e2 0x23ac4e8818511ad 0x85411981eb0336 0x2bca0cdc3250652))) (q (q (w 0x3742f981d983b2 0x1f41cb48d78456 0x5e446b80710926 0xacc4e883cf01ba) (w 0xf2c01383390336 0xf141df89b90d82 0xc442a98af1066e 0x136456f4071861a)) (q (w 0xf9420886cd08de 0x1b4456983cb0fae 0xbf40f381f30d82 0xb8436789d105f6) (w 0xc9c14e82bb0566 0xc9203ec6c70652 0xf96159819b8de2 0x1b2c03e822b13a2))))) (q (q (q (q (w 0xaec290407d893a 0x7ac1f288988de3 0xaa1f2c3250652 0x66603f80df0332) (w 0x46c115889d15a5 0x227648b800d0226 0x2c0a5822b03b1 0x66444e883300f2)) (q (w 0x1f44c083e50566 0x1c41c8835306b6 0xca2038c30d0622 0x666117807d856e) (w 0x2562038c30d00e2 0xd6451841d981b2 0x38c56783ce8623 0xc1403888830eb2))) (q (q (w 0x2cc12a4071861a 0x1f22133c2670992 0xd544c943e586c6 0xbf419148838796) (w 0x2ac12a489d8456 0x208a46bc299052a 0x10d419b871301c6 0x154c186807111ba)) (q (w 0xd6c01a4071861e 0x8d417d8320861b 0xbec17b89d0886b 0xb1c16189d091d7) (w 0x13fc24a86c692b3 0x2c00686e29303 0x28c616382c30fc2 0x2b3e1e583550a41)))) (q (q (q (w 0x2b7e11d82370415 0x2bc611a82390415 0x2bce4bc8385047d 0x1b6257ac0bb01f5) (w 0x28aa57bc0cb019e 0x2c44244a2b878a 0x2a560718a949093 0x2bda523c2b9148d)) (q (w 0xffc4d44af781a2 0x25962b289649353 0x2a6a4b8c00d12e1 0x158c2c54a9b8a56) (w 0x25462b289508b17 0x20da57cc0cf0c15 0xffc4f64a37946e 0x205e294881693db))) (q (q (w 0x2a62112c5010449 0x5ac1984a99902a 0x2bb629a8aec8663 0x27ea4dec52b1379) (w 0x1435a49fb8a5a 0x297e2b28a5e8d6b 0x1fb257dc01f079d 0x158c2c147ed8ad2)) (q (w 0x179e1fe85e68b07 0x6c22d5c5330b55 0x10644df41b18ad2 0x290e20b8a42937f) (w 0x2aa251cc4191471 0x105c2234305860a 0xc3e1878a2e882f 0x21e04380030111))))))) (q (q (q (q (q (q (w 0x287a044c52913d9 0x15a44fd44478aca 0x160e292858293db 0xc122d5c3fd0b55) (w 0x149c4f543058ace 0x1ffe2b287fe93d7 0x47a4aac98d12a9 0x84a08fc003000a)) (q (w 0x44c02a421395b2 0x15600482f70172 0x273a05cc4050855 0xd8c4de49cf8006) (w 0x287e2fb839e93f7 0x95612a800511e5 0xa62517c34d07a5 0x44c48b4aa9803e))) (q (q (w 0x2bf6005816c95b3 0x1f5257fc39909a9 0x245a580c7c10886 0x522581c0d91432) (w 0x1140b64b05822a 0x133a583c1470296 0x6dc46b4b098876 0x2c3630a84b09617)) (q (w 0x162a587c0750295 0xbe41924b1185da 0x1ef422187d09627 0x8ac1178898962b) (w 0x2c006862e962f 0x2ac6117822b1562 0x1aca58cc75f0566 0x2c6e003800b001a)))) (q (q (q (w 0x6fc11582b30576 0x286606c8a18963b 0x146a58fc07912d5 0x28e42a249cb9396) (w 0x13643ce4b218a86 0xd8c2364b238f32 0x2c9e0cf8296964b 0x150a594c2b30649)) (q (w 0x124c46e4b2b90aa 0x2cbe06b8296965b 0x12c22f2c5e508d9 0x13645574b318886) (w 0x2c00686b310ae 0x340b94b33800e 0x5b259ac0070016 0x2ce60058b37801a))) (q (q (w 0x2cee3e784d90f95 0x133259ec4430a21 0xea40134b3f8752 0x247648e89649683) (w 0xaec1924b4392a2 0x2d1e02285f2968b 0x15742ac85531225 0x244e0ae868c8ab3)) (q (w 0x14825a4c4891579 0x845544b4b86b2 0x2d360e18adc9553 0x2af25a3c01f168d) (w 0x193a55ecb4903de 0x1c435c4b498442 0x149431a858a969f 0x27342a14b518ac6))))) (q (q (q (q (w 0x17ac31889cd87c2 0x2d4e29486470fde 0x2c825a8c4fd16a1 0x12543644b558c62) (w 0xb1c22b852096af 0xca40e0889488af 0x2d6e124828696b3 0x19f25aec2c31669)) (q (w 0x259e43083bf12ce 0x19bc029815f0cf1 0x192c1f8866d0802 0x19ec0dd83ed070a) (w 0x38453c496792ce 0x17262e4831c94f3 0x1c005800d0ce1 0x2c00386e296bf))) (q (q (w 0x1fa418e4b61801a 0x1c0b747e9840a 0x2cd44aa4b63801a 0x23ba5b2c2bb056e) (w 0x2d9e006800b000e 0x1c2a5b4c7e70855 0x2db617a8b6b80e2 0x203a5b7c0ff0d41)) (q (w 0x1c429a81d314ee 0x12fc30e820294ef 0x2dc6442880e8c3b 0x824217837508d9) (w 0x16f443687f7127a 0x10140c781d305b2 0x1b543178b6116ce 0x124c247848d0922)))) (q (q (q (w 0x924282853100e2 0x22cc5578ab905c2 0x2c0038b3512e2 0xc9417c82fd001a) (w 0xdd414a820a86eb 0x25c4006800702da 0xc9417c82fd0016 0x2dce272851a86eb)) (q (w 0x1c429a81d3127d 0x2dd629a82dc927f 0x2dde03883130e49 0x2b725b7c10d16dd) (w 0xdd61ba8b798476 0x63c57689470509 0x9241898505080a 0xdc41dd85fe928f))) (q (q (w 0x12fc1a881b308a2 0x10ac217846d0986 0x10140e989470406 0x24f43fb886d0a5a) (w 0xa142d689110b62 0xc4c283818f0492 0xd442468a3086a3 0x18bc4598aaf1572)) (q (w 0x128c0b885ef0b86 0xaec105829d0a12 0xdd416182c7166a 0xdd416382c3000e) (w 0xdd416182c70016 0xdd416382c3001a 0x124c36a4351891e 0xdd416382c306a2)))))) (q (q (q (q (q (w 0xdd641c802686a3 0x1e221a8c8cf06a1 0x141c3de43bb80c6 0x1426062867c88a3) (w 0x1a322e1c0711509 0x1afa2f7c107021a 0x1cb22ffc3fd07fe 0x2c00745098a12)) (q (w 0x34003862e8dab 0x3455748398016 0x814421837c928f 0x2a0e54185909087) (w 0x2a1639c818f0f7d 0x1f5a557cb710b21 0x1594577435586aa 0x1c44d74aef80e2))) (q (q (w 0x147e28f8284935f 0x118a5b8ca870639 0x1444328842b09ae 0x118e31388450bf6) (w 0xa2a28fc18f0a3d 0x19460388099048e 0x6b412ec25d02e9 0xaec14a41ad8836)) (q (w 0xc2e1858b4e96f7 0x16d428884210b85 0x1c43f785910c46 0x2dfe282879896fb) (w 0xc4628e83110a41 0x23e1ad808f0069 0x1f664a787d90ec5 0x203c399818f0f71)))) (q (q (q (w 0x2a9c18e494f840e 0x159c4b94b81880e 0x15b42b587cc92e7 0x2e162398aec9707) (w 0x2e1e34081570d8d 0x1d025c4c231064d 0x8d41934b8b80e2 0x14dc51683e2971b)) (q (w 0x20e041814a945b 0x80a504c4d71411 0x1384453498f931e 0x540c94b8f89b2) (w 0x15da0c9c203040a 0x26a25c8c2ab0542 0x44c4504b9386ba 0x15d42cb81929143))) (q (q (w 0x1e645918a608b2f 0x12aa530c79d0a56 0x24f42344b959472 0x2e66293897a972f) (w 0x1e4a5cdc1150755 0x15ba5cec18f091e 0xe343cb4b9f8216 0x11cc5cb8aee9743)) (q (w 0x17f42c84b978a56 0x2e8e4c683848bfb 0x1a7c5d2c3f70709 0x5640a98ba78cba) (w 0x2eae3ac86c11753 0x1e3c470810d135d 0x8a42584bad8d82 0x19f4450869e975f))))) (q (q (q (q (w 0x1974419816102be 0x228603a807f00f2 0x19f25d8c4d70a81 0x1a7c419815d1586) (w 0x26341d88571023a 0x52c0a480a909aa 0x1d6424c82651142 0x26341d84bb39756)) (q (w 0x12745d943b189aa 0x19f41528b5a931b 0x21ec2dd8ac3108a 0x30c07e89af05b6) (w 0x22843be814b0292 0x159c2958071093e 0x9245bf875905ce 0x21ee3a1872d0f32))) (q (q (w 0x2b0e06181850515 0x21ee5d5898d10f5 0x11962a2846507c5 0xe6426b8b2b07c1) (w 0x223c45d89cc931b 0x2ece17d8898939b 0x2b243cb8bb10f29 0x22625d8c4930932)) (q (w 0xc9c19482fb058a 0x2ede1f8869e976b 0x29445da4bb981fe 0x24ac56e8bb2976b) (w 0x294458b4bbb864e 0xbdc5d94b17976a 0x214e42981409767 0x1a7a5dec07105ba)))) (q (q (q (w 0x5540a8867d14a2 0x8c4115865d1132 0x25344aa4bbf845e 0x1be44958bc18a72) (w 0x2f0e360887b177e 0x2f160868bb90f1d 0x53c34f8bbb1781 0x2efc4958bc30cfa)) (q (w 0x26ba5e0c87b0d82 0x3fc24f856310ea 0x2ed437c869f0f36 0xb8436087430a56) (w 0x4e42e64bb5864e 0x21443cd82db0ac6 0x2d6c34f85ad1776 0x2ed433e8509029e))) (q (q (w 0x2f043cc8b7f0492 0xc9c19482e1053a 0x1cb403886c1177e 0x4e643d87430a56) (w 0x2bba5d8c6351761 0xb0c28e4bc18c2a 0x21844c24bc389d2 0x15c406183f70b9a)) (q (w 0x15414e8ad10296 0x15644c872d14aa 0x15944d789e50b99 0x2b4602984930f2e) (w 0x8cc56486fd0969 0x8bc11588990462 0x68c4d74bc790f6 0x56c02a869e9793)))))))) (q (q (q (q (q (q (q (w 0x26ba02ac65d0cfa 0x14c10782ed132e 0x92402a8a510d3e 0x15945e3879916fe) (w 0x8c411587971132 0x1cb40388233045e 0x4e443d87430a56 0x15942838bb080ab)) (q (w 0x124c24e87970f26 0x14ac396807100a6 0xc9c17081390e86 0x2b42107c87b00aa) (w 0x83c3cc8b7f0492 0xc9c19482e1053a 0x14ac396807100aa 0x15609c887b0e86))) (q (q (w 0x232209cc0c90add 0x12643ca420f8156 0x18c4249879712a2 0x52407e82db0fe6) (w 0x2284120852b00e2 0x1d0c3ac82e700aa 0x98444c487b9756 0xc9c192822f0456)) (q (w 0x142440582869193 0x2b463968b171776 0x19f437c880b1769 0x2114568869f029e) (w 0xa745e282db0b76 0x2efc464832905c2 0x1d0c29580710d82 0x2b4643d80550482)))) (q (q (q (w 0x2324131820f04a1 0x15602a887b15a2 0x12b2107c1ed0265 0x238243dc5111292) (w 0x4444c448c987de 0x1c429889409293 0x2b461c988649283 0x1e7258bc0550f3a)) (q (w 0x19725d5c05507f2 0x2eac34f8b1702be 0x12642444b178eb2 0xbe4192826d0a96) (w 0x8cc117822b1132 0x122658b80550f3a 0x19f45d5c14f0d81 0x23dc12487989763))) (q (q (w 0x14dc396894d135e 0x15a402982e10f1e 0x29345d884930f2e 0xbe417e85471132) (w 0x1224405879b162e 0xfbc0d1869f07ea 0x1543ce83f90e86 0x122658b8489064e)) (q (w 0xbe45d8c2c30649 0x2ed6117822b1132 0xbe417e8add1131 0x2c5c2448bb5064e) (w 0x226202ac0550f3a 0x1174291448985fa 0xbf42a38899058e 0x226222ec86505f2))))) (q (q (q (q (w 0x9fc16c45239762 0x123c3cb4b178406 0x2c5a5dfc793176b 0xd8c49f4b1780e2) (w 0x91c32889ae978f 0x194603885910b6a 0x7440e6806b1219 0x80c10382a3053e)) (q (w 0x1c42c8888512e6 0xb9c283818f0ca2 0x80a5e5c52b0ace 0x1644442897304ea) (w 0xc1403885670a56 0x2f3610f8bb4860b 0x2c5e3f587f3162d 0x101c13c827b131d))) (q (q (w 0x14ac0388b170b8a 0xe7c112427985ce 0x15bc2b985750bea 0x7440e6801304f7) (w 0x21f43f182030512 0x92412182470fd6 0x101c54585c90b8a 0x63c173856700e2)) (q (w 0x2c5e2468796931f 0x7440004bcf843e 0xb640c680990bee 0x170c5ad8941067e) (w 0x1db43cc8a610492 0x1e7429580710dd2 0x2f3c4c788ca97a3 0x11843b687910dd2)))) (q (q (q (w 0x1d643cd880b111a 0x1cb402a87130f3a 0x2a1c203498f8e86 0x11e420b4a8780e2) (w 0x2f561ca865c97a7 0x20743cb8a87043a 0x1e540e9879d031e 0x11ec0c18aec903b)) (q (w 0x15cc2ba85f517af 0x2a6c12482470ade 0x1fcc300803b05b2 0x2a1c2e2818d030e) (w 0xb9c2958071080e 0x1e4c5e68bd983a6 0x22344c78795103a 0x1cb437487910eda))) (q (q (w 0x1543ce87590e26 0xde4195481d8e86 0xe7c215842f0896 0x42ba85f50baa) (w 0xa24009856f0ae6 0x90c123887d0fc6 0x17140e881cd0492 0x101c5438a8b0b92)) (q (w 0x159c295807112e6 0x4e0c7850705ce 0xe3c2b9805b0cb9 0x7343be820702ea) (w 0xc145e5888503a2 0x1e443b685910ca2 0x159c29580710dd2 0x16e0c7850705ce)))))) (q (q (q (q (q (w 0x167c44788770a85 0xc1629580710406 0x2a7432e815f0d3d 0x2d2c19b432b871e) (w 0xcac4c283ed06f3 0xa74151829f00b6 0x1ba43c8876d0026 0x4e5e784610f3a)) (q (w 0x232a02dc29d0621 0xc12009c72d0026 0xb9c2b38a87053a 0x8745ea87968547) (w 0x16c5ec421d843e 0x74c10e82a3031e 0x1d6440e80130f2a 0x1cb437487910eda))) (q (q (w 0x1d0c3ce80550e26 0x1c449d82848027 0x80648482008547 0x9ea182c2ab1219) (w 0x90c16b81410192 0xa84182427b80e2 0x9ec14582850192 0x191c448818f0ca2)) (q (w 0x190c2fd85910b6a 0x9ee0e681d100e2 0xa12182c9ef0405 0xc12188c2ab030e) (w 0xc1617081d300e2 0x1c408482471311 0xc160c383048897 0x1756104813b0515)))) (q (q (q (w 0x17540c681870661 0x262416c810b05d6 0x16d44428a9b0896 0x1c429585910b02) (w 0x20760388b508217 0xaac06380c90661 0x16d40c78b7d0516 0x21de12480710b22)) (q (w 0x2e442bb81870b85 0xba443b833f0bee 0x1ba43c88461103a 0x1c429585910b6a) (w 0x92408581cd03a2 0x74c3ca410b8d82 0x1b424b877c903b 0xe7c0d9842a90ef))) (q (q (w 0x42b785f70aea 0x80c104806500d2 0x9f40a041b3831e 0x141c46549098412) (w 0x1b424d877c9277 0x4260848b9e92e7 0x15d4084885305bd 0x634141827f030e)) (q (w 0xa040a0485380e2 0x15d2140c07105a6 0xbac0c681870212 0x262416c8a9b0baa) (w 0x16442c085b5110a 0x2802084c0710a56 0x125c43a41ad835a 0x24e424d87928bab))))) (q (q (q (q (w 0x1c416e85bd10da 0xe3c32e49398a56 0x21d449c805f131f 0x1c416e885110e2) (w 0x15429587130e5a 0x202c3a186c1178a 0x24e63ce879b0ac6 0x1e4c2068acd0649)) (q (w 0x1e443b684610366 0xb8425c87130dd2 0x112c49c82e905d6 0x17ec2c888850e5a) (w 0x158c4c482410c86 0x202c3ce852b0f36 0x1b045e2807100aa 0x25d20d9c7430026))) (q (q (w 0x24240328069060a 0x224444281b30f2a 0x1db432385911312 0x1cb403886e90f22) (w 0x2f1402a852b0e26 0x1e6c2b1880b0d82 0x1d0c3ce893905d6 0xfc447041b38026)) (q (w 0x24e4176869f0366 0x19720d9c79d0e86 0x25d410382198432 0x32413e840d1746) (w 0x1db413d81410f26 0x74425c86e90f22 0x22440e98795039a 0x1c42c888850c8e)))) (q (q (q (w 0x158c29589af0482 0x1e545e2872d10ee 0x31c09c427b83a6 0x5040ff828a8273) (w 0xb4418885750272 0x22442da827b05d2 0x1e443b686470b22 0x14ac39680710dd2)) (q (w 0x7340e88563178a 0x6cc0e987950baa 0x1e74389879b1016 0x6ce3a180550d82) (w 0x82413dc18f177d 0x1b4248877c860b 0x15943cb8305081b 0x16f4428886d10e2))) (q (q (w 0x2214484444b8d82 0x242632385911122 0x70c49cc2371131 0x14744d3832109d2) (w 0x22440a085090592 0x15943cb83050b4a 0x1df2484c72d1212 0x2424036805f131e)) (q (w 0x112c16f82dd05c2 0x2f14295872d00e2 0x21b4104444b8d82 0xb745de85bd0506) (w 0xa0416f428380e2 0x167c2d288511122 0xbac17488530412 0x25cc29580710506))))))) (q (q (q (q (q (q (w 0x1db422585070f26 0x2f1439686e90f22 0x88418242818d82 0xbb45374283840a) (w 0xfc402f869f0506 0x21d4470838f0cba 0x14ac39680710502 0x10aa140c6c1178a)) (q (w 0x1104141c5f5073e 0x9f43c989a70ae6 0x50424a85090192 0x191c32188910bf6) (w 0x12e439686e90eda 0x61c4ba427d8f2a 0x112e0e681d1031a 0x9f4429c565162d))) (q (q (w 0x14ac3968071048e 0x74c3ca81d1178a 0x14ac42989ae84fb 0x74c3ca827d178a) (w 0x24264cf850884fb 0x191c145856504f5 0x5042c38891108a 0x9f417082d11212)) (q (w 0x2f14295872d00e2 0x4c0d982810d82 0x15438987430f3a 0x9f649d872c84f7) (w 0x9f443b85d504f5 0x6cc14081d30f2a 0x4c360879d0e26 0xc120d9c74300aa)))) (q (q (q (w 0x1cb403885bd10da 0x9f65db878e84f7 0x2f1416f840d04f5 0x1e7429580710f2e) (w 0x9ee39682490d82 0xbb402f822114e1 0xfc41c7869f0cba 0x1594084887511c2)) (q (w 0x1ba43c8876d04f6 0x9245bf86c10f3a 0x2982084c72d0f32 0x1c4321810b0c3e) (w 0x158c5bf87990a56 0x42e2ea8b230f3a 0x9ee3608bc5135d 0xb8416a89090281))) (q (q (w 0x1c4323889104f6 0x2dfc360879d0a56 0x9ee39687990492 0xb2407b83c712f1) (w 0xa060a080c30a12 0x242449dc9df16b5 0xb6c170872d00e2 0x16142c38851108a)) (q (w 0x15943cb8bc50502 0x1e74295807104f6 0x21dc3cc824916fe 0x1e54396810b0f36) (w 0x1c4c360810903a6 0x4240e987950baa 0x15438987430366 0x63c14541098026))))) (q (q (q (q (w 0x12540a387930186 0x1cc10c89748217 0x11408d88330022 0x1e443b681470296) (w 0x63c46540118dd2 0x8dc5d985228367 0x197210ccbbb0476 0x61c11a897500b2)) (q (w 0x80c1028899031a 0xc9410a82c3058e 0xbb4175869f1776 0x1db44c482dd05c2) (w 0x21c442886e90f22 0x1c42958591110a 0x1e4c4a88bb480b3 0x74c24a879484f7))) (q (q (w 0x1c40e9894a8503 0x1e4c16b892c8a47 0x3f403884950216 0x2f5a085c5b5110a) (w 0x61c00089750bee 0x148c104818f031a 0x2214085879503a6 0x1db44388591128a)) (q (w 0x14ac03886e90f22 0x14c08781110972 0x15c3cd85630f1e 0x15ba2c3c0fd0292) (w 0x74c44d8209031a 0x150c3ca847909be 0x223c442810b0a8a 0x1e443b688710b22)))) (q (q (q (w 0x158c29580710dd2 0x414081834f00a6 0xfc41f6869f066e 0x3f40a480570b0e) (w 0x25dc144410b8f36 0x51c02b80c3040e 0x9045a945878292 0x14ac08585d5935e)) (q (w 0x202c3ce879b0ac6 0x15438980130212 0x24263a180710e5a 0x17dc00b839f085d) (w 0xa241558b9112ea 0x1c402b814b0186 0xa240618010802f 0xca4484829d0f1e))) (q (q (w 0x1e4c00b8207042a 0x7342258795092a 0x17ec16e81d303a2 0x26bc42888850b6a) (w 0x1db443885910c86 0x14ac03886e90f22 0x42c3cd85630972 0x1e7400981091016)) (q (w 0x1d0c39680550e26 0x5e14e82868023 0x28e2085c057040d 0x1c43fc442f8436) (w 0x450f82248ff3 0x21ca484c24712ea 0x8540a583290186 0x21ce104820300ae)))))) (q (q (q (q (w 0x42400980530021 0x52402b82008023 0x1c407e82d505a6 0x261449988328403) (w 0x52c02281170226 0xa24061892d828e 0x168443688450ac2 0x25ce02985909297)) (q (w 0xb444d3c2850b6a 0x1e4c0c7894b0406 0x202c3898071092a 0xc9c10a872d13be) (w 0xf42364a0185c2 0x164c143818312ea 0x61c0a585750186 0x80c02b818f031a))) (q (q (w 0x251444285b5101e 0x74c03888710b22 0x28043ca8053143f 0x277c193869f042a) (w 0xb8417682eb05d2 0x1e6c40585630022 0x1cb437487910eda 0x12e43a1879d0a56)) (q (w 0x15438981090026 0x15cc22282828023 0x1ac19e428392ea 0x73407e89af0506) (w 0x16d4439858703a2 0x194443685dd0fee 0x1e5c2b28aef0b22 0x125c24680530efa)))) (q (q (q (w 0x1ba43c8876d08c2 0x63c25c852b00e2 0x68c1b789788507 0x2bbc5ba87970432) (w 0x1c42cf886d10a2 0x214407e8b74867b 0x21cc02b85ad0292 0xdbe0e980710412)) (q (w 0x74c1b780530679 0x63c141879504ca 0x2bbc5da4283883a 0xfc4ba433d90da) (w 0x85c291893d08d6 0xc142b28aef08e6 0x3f40a48057040a 0x1c437487910eda))) (w 0xdbc0c3818d0a56 0x12543ca81d3067a 0x182c2830f26 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1135043461848416438),(9,138552827969718),(11,93698576846899878155403286),(19,14430126215),(23,828755250437603473),(29,1022570813503065311953541259275),(38,111611101692043),(41,12953313375),(42,14362788015),(44,2776734090993368760706961022504621939081166874),(45,2039865),(46,12322888963681947885575),(56,516155),(62,106115154444457),(64,113811735699591),(65,113811198828694),(67,927837191354318991),(68,12765709898993713274909),(71,92368574423174),(81,7822248248550802792584),(82,12080865429),(83,116560246309013),(86,1089990971021230278),(92,108203214805083494590242854),(132,138552827887774),(133,11142477469355365228582),(143,86871888846983),(144,119857371906203),(145,12885680192),(156,117570471175457090184601610),(166,118208171499662),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(193,194621209362531),(201,6126015639875800311292665824362536),(204,106115154436265),(205,869295895434633391),(207,118209916428351),(208,1035927981531660455),(209,981902376980406299),(210,55919534564749182701256838),(211,113810125013131),(214,36907042462327131530517901845397173174625798250530),(215,133605361377430),(216,113652604392413826535792681),(217,1058463563867611175),(220,7932924197847889428614),(221,981897978665754648),(222,16309305557),(227,16712106153),(234,2028384577127457100133599765872650),(235,10994736881380184383498),(236,100616455315603),(237,95669055742090),(256,26420799891604952386011961043152322587),(261,819754099772031030),(263,6936773003967129141396),(264,12416393279),(265,55012618834602977765089422),(268,1121528812729278621),(270,117652106649647),(273,123616834470152191827386402),(274,13208413748962376736809),(293,11289920813158069854226),(296,100067639189650),(297,133053122248883),(298,73148498399705322359160999),(302,122105824769582096451960866),(306,15705358563),(307,16443400371),(316,309520977762821076142776508458),(317,14020489335066174734396),(318,14362034204),(320,1040449165626564651),(321,2776773567238473519310403476141195094206636079),(337,2474746143630839403718395256193062),(343,284378990019264943986674732126635601236945445822365730),(344,9150404751430072582169),(378,95663820357678),(386,22747329062817575070190825276216628818413990830107),(389,10603733055),(390,92368641532038),(391,8782738975628487836682009014820906),(392,767559398716689967782268624937),(405,14362992705),(407,1522266157712302098),(408,29922832695026112912244742),(409,14942313105852063088706),(415,194620672491619),(416,1089990971021189321),(419,127008023134415),(421,127008022642823),(424,139104932995265),(426,1094502817254269129),(431,2028466290842674116885172300431366),(434,316950432973840415855403941948),(436,12175256455500821782538),(439,50182271739634678726813577514427211814),(442,14430044295),(444,16711844024),(445,856755460424070414299082383434),(448,1761487),(449,113812809441430),(450,1736849),(451,136901547139241),(452,136905573867689),(461,2332724719933924086383570313297926),(462,136902151168176),(463,194621209395299),(466,118211661594771),(467,104877783118695159373676558),(469,87421510361227),(472,8966135553199758000274),(473,133055269986450),(477,8929151935873978343439),(498,9298212923638247186507),(515,11806479192865622130736),(516,869296443176206390),(517,13577348635934796931113),(518,1085485161094832143),(519,16242262243),(520,16242229475),(521,101717040849042),(523,2454431560583041301546289728946210),(529,136903493353653),(532,13208413749512468447302),(535,20771641895413477735140884063891873826),(538,869295894763380881),(547,1657393389933232205),(548,133605092679827),(549,2028404386284037923464322595741730),(552,1089997561647743031),(555,136904701386921),(558,1139547609285271741),(561,573075883791680385716032233651719182409766),(562,517286689427102113229253177151978203340826),(577,2271899778577775247328590166507564),(578,13429788193594314162220),(579,1139544861915447469),(580,9335016377732847534248),(602,134703127953589),(606,111829918476951087208980562),(625,15053101674829869383732),(633,1139547611030405333),(634,284754923200821343185946230806),(635,136355885498548),(636,76171514204273412018962632),(644,963870386016215063),(655,2393579367619406385450883066748970),(657,2596450522304259152287012330291247),(672,940873120095352198418110701628),(683,916112505662633731796509712434),(684,299616552599050415966396022834),(688,15643415502336132104254),(695,14351864145614343323654),(696,120407194837134),(697,14942159955973048975366),(698,14315123789751604543522),(699,15089887040847405711394),(700,2596450523211359444465491267534904),(701,2028448957264014187371642338213922),(702,1121530463741853896),(703,10588710347877613092878),(704,3547451),(705,37783396492988639521259576),(707,51513710602258708527105656823631700006),(709,1711436585998639164),(710,10589007626139714961470),(712,15938563407515484930110),(713,3187043),(714,96217939001483),(715,3367551376800435427685103380448792050972033058),(716,3350823),(717,11031603344631304355874),(718,316949526648410586357713846298),(721,2596450522303779392819309930921998),(723,316946806048663480548278452238),(724,3186995),(725,38689980141204722456059966),(727,14430150806),(730,3547447),(731,13356005721448725102666),(732,10671513742),(736,7600923318221502128187),(737,93696104969681552993083430),(740,2596309380213084979244552971141134),(741,3547457),(742,2596450522303779392823708514402326),(743,127008022716551),(744,896342341883292443312474710090),(745,15052993570294320398402),(746,330775730830688038633191091496198011838490),(748,3023183),(750,3481935),(751,3514703),(753,3318099),(754,12802589885139417382954),(755,36876185542880760437530666),(757,3514715),(759,711654509138894875),(760,11622025294267449851966),(761,711649014735487006),(764,16645005501),(765,3449191),(766,2596450522303779392825907806027802),(767,113260301639771),(768,3383659),(769,2973999),(770,702645114417438744),(771,2974031),(773,87421241925767),(776,1040449725315375251),(778,3481969),(779,111225898316026438285271081),(781,8966104026349407781003),(782,166077403523400067532851748251877536776230),(783,3449203),(784,136904835915988),(786,2535600817008984079946625629782072),(787,3449209),(788,118209782210714),(791,1035908187906162790),(793,2596457951153826611658494940004412),(794,14056995511997110665278),(798,13614273654228081426494),(799,3383667),(800,316950433490457350055968620606),(801,15495841549746455691326),(802,1089951383434608754),(803,15790989454925808517182),(804,1080944184179867760),(808,2596450522303779383818158527004691),(809,10671570959),(824,684627416971264024),(840,702641815480746012),(841,1089971726278901906),(857,1116972981198831736),(858,1089998115698892935),(873,133605361377481),(874,54408008319304680359378960),(876,819735405792378934),(878,9150454358654328406168),(880,1974491),(881,1053922586415644778),(883,716157013214765195),(885,1035925232752582790),(887,981864992377716826),(888,136904768495799),(890,94905289007684416478355482),(892,136902151110809),(894,8966198589848968142992),(896,2842959),(898,16712106185),(899,1135006073687965820),(902,73450176591885711155806346),(903,139104933011657),(907,138555177189608),(909,2072817),(910,1139544858761240749),(913,1135044011536949432),(1003,133605361377478),(1004,8855301942176215605295),(1005,1612353544764842051),(1006,1612353544764842019),(1007,14430126151),(1008,1121502422503882887),(1009,3383655),(1010,1090000867967975594),(1011,2941231),(1012,2596309380213084979244552971173902),(1013,3383599),(1014,302093943871829718097587798078),(1015,15237587132714521968702),(1016,139101174431901),(1017,3383611),(1018,118208171548814),(1019,3481959),(1020,2474746143630839403718395256160282),(1021,3547423),(1022,91277699689437103546294314),(1023,309519165923631669388522151950),(1024,12886327359),(1025,118210788794503),(1026,15705260155),(1027,12214345791),(1028,136354878636151),(1029,136353804632183),(1030,136354878374007),(1031,91277847263391892245962766),(1032,11677474879),(1033,282280554095039643588122443794),(1034,968374535870169230),(1035,94905288935628472513347613),(1036,101716839293074),(1037,1135043461982617785),(1038,1053959964508676139),(1039,14020088512500382261301),(1040,118207903088787),(1041,14430052502),(1042,1080959577744744497),(1043,138554573168833),(1044,106115087360146),(1045,851266649557827642),(1046,118208171557017),(1047,1135044011537342695),(1048,87421510426678),(1049,117657543196806),(1050,968361341327933576),(1051,12215107647),(1052,1035926881885814886),(1053,224308023312483),(1054,1035929630799093894),(1055,6973580914923319853086),(1056,132504104665257),(1057,232756606400986253084579938318),(1058,3449143),(1059,11843386224801500528700),(1060,16242073755),(1061,3383643),(1062,138553095839802),(1063,2842939),(1064,3416379),(1065,129206978617469),(1066,3121499),(1067,1134987379708313724),(1068,864771402066083904),(1069,80273610948666),(1070,1135013221318951068),(1071,12953518253),(1072,1736911),(1073,2072783),(1074,2072776),(1075,8486326530506415587462),(1076,119861129502799),(1077,16980295758),(1078,3481903),(1079,12953518129),(1080,15348267597156779278398),(1081,51513710602258707198687878088583626790),(1082,117661569892447),(1083,1058463563330609167),(1084,1794248),(1085,511845829468812689047803776165025650507824),(1086,3383607),(1087,14430150854),(1088,1117005969500332110),(1089,1049465171444646094),(1090,3547439),(1091,15975159617400802164750),(1092,106115489980589),(1093,139101174358189),(1094,1117010368218447929),(1095,3416445),(1096,3514655),(1097,113810125045899),(1098,106115221364872),(1099,9298028306845622304814),(1100,117659825176744),(1101,14315123807345938333762),(1102,1139516820946280621),(1103,1116992773750186014),(1104,963866538196197441),(1105,139104933011640),(1106,120410952876179),(1107,282281160255261575416230772770),(1108,824241204979908742),(1109,788217356300238987),(1110,1116998272918937664),(1111,2580791),(1112,2474746143630839399212046044315670),(1113,1139547611231699122),(1114,73753441132041179422449815),(1115,120410952949907),(1116,3383631),(1117,3416411),(1118,138555109851265),(1119,1134993976173994014),(1120,136352327803005),(1121,1121502420356202632),(1122,136352327802993),(1123,11474154063415671570446),(1124,139102583504991),(1125,15772336230),(1126,132504104698029),(1127,139104395731117),(1128,106115154256008),(1129,136902151168153),(1130,12684796050),(1131,1089972277175812262),(1132,133605092409491),(1133,927837191353917486),(1134,11678236735),(1135,10603716655),(1136,119861130018911),(1137,1134992872366907451),(1138,124826313759663920238805051),(1139,1117012564959494239),(1140,108203325499062034197168166),(1141,7121294485151041167390),(1142,1117005967889727583),(1143,927821796849270862),(1144,118211795402899),(1145,1035923583082487942),(1146,133055269232743),(1147,9003105606939157643476),(1148,1116994424628682904),(1149,11476918411),(1150,118208171581587),(1151,8486484158686758821927),(1152,287236849347511855567058911254),(1153,1135011022362738844),(1154,124524082331790107717861432),(1155,1761430),(1156,267898457993624269404040377557231543195676208783245318),(1157,8043708237934213775455),(1158,2028404384168011861222355525255174),(1159,9298275992726473170974),(1160,3416435),(1161,711654507393826841),(1162,10671570967),(1163,100615985512595),(1164,120408805466259),(1165,8080637775221026275462),(1166,1715940185089073200),(1167,916113412504594915006008148018),(1168,1794255),(1169,2580783),(1170,1116976274834137143),(1171,1116988373153439787),(1172,767558491468922935149192405014),(1173,12953493680),(1174,963857741969014879),(1175,3121467),(1176,118209782210702),(1177,113810125013127),(1178,981870490875461722),(1179,113643491664804369251631160),(1180,8892294519963214291112),(1181,6288024878811049459646771593928726),(1182,3481963),(1183,32644945066126123295170586),(1184,11585073225236054728730),(1185,109412288167125514036142127),(1186,3416427),(1187,1089970077414260850),(1188,21270122678712561855950000221925490699),(1189,412457788782356543060289172541060220903462),(1190,1859759),(1191,6125867125761139547940346212507662),(1192,1711436585461702716),(1193,1080970025589129360),(1194,9298276039463032750258),(1195,9150449786876590481433),(1196,9187347845151808798750),(1197,7084252354570109820987),(1198,118211393167510),(1199,118208708395143),(1200,1135044011537342665),(1201,1094495120404332698),(1202,1657393389933256752),(1203,10201325592),(1204,138555177189588),(1205,120407194714251),(1206,8486430125394150809750),(1207,2596457951153826575621999192137757),(1208,98968060395688),(1209,130571109677735120439525438),(1210,16616688732438838669006218255830958086),(1211,12952477745),(1212,1974484),(1213,2596457951153826598147146302079024),(1214,14362165350),(1215,118207567487111),(1216,1058432781971808286),(1217,14429708423),(1218,119861130412127),(1219,106115490046121),(1220,2596450522303779392825357446234138),(1221,130870573684138970530070550),(1222,4969712802281476147520482667102234),(1223,14362992656),(1224,130870573684138420438614038),(1225,1035946125889749192),(1226,8486331036855090659496),(1227,10671472667),(1228,13208413754460270772294),(1229,869295345343209638),(1230,103916064104594),(1231,136902151209113),(1232,104576584825607804917334035),(1233,777463220266303735857462722591),(1234,14020628948305098784828),(1235,32070850618387602697668204868590256166),(1236,1558295503815794719),(1237,9298276039463033012434),(1238,11677458487),(1239,316949526648410569313740013594),(1240,13577672934141973110888),(1241,12886392895),(1242,10671538315),(1243,133605092909256),(1244,136905573802167),(1245,10670530575),(1246,316950432973840415854866948125),(1247,2535581007851665260734022372622370),(1248,1121529914053157077),(1249,106114684657821),(1250,12802616914984861155390),(1251,133597307232307),(1252,282281160218219458583758716934),(1253,1121523863517593781),(1254,69290938346567771455082517461935292442),(1255,119857237680263),(1256,810742502202261534),(1257,828762948696940713),(1258,1121528264047370440),(1259,12953452605),(1260,12952510513),(1261,70126220951342272520593582),(1262,75264192600716640523960494),(1263,12953550905),(1264,2596457948433337590067419230625852),(1265,8855306451275415355536),(1266,10670530583),(1267,12953518141),(1268,940892767316663763386097369196),(1269,37783285803524145908793406),(1270,14020088512500852465771),(1271,12953550897),(1272,8855306450725659418768),(1273,1135044011537105097),(1274,14429085767),(1275,104576584884156252025405519),(1276,118211594150041),(1277,2596457946922180315549132560752669),(1278,139101174366365),(1279,1089998118048161993),(1281,127008023060630),(1282,930969599633477189230127407157),(1283,118210788843673),(1284,133605830336563),(1285,1139544311555596466),(1286,1139544311555612853),(1287,1974499),(1288,127008023134409),(1289,1135043461848514770),(1290,118210990096519),(1291,118211728695431),(1292,828762947421692051),(1293,96718677800186443045756969),(1294,7626502960197445134178155145658417),(1295,65415234653641108576629331543974806945990541556109582685465575458),(1296,133055538454729),(1297,896375582879170236882296061994),(1298,138555177189577),(1299,1035946125621264467),(1300,2596450522304591288276824347000894),(1301,16443654333),(1302,232760233178445103569979129882),(1303,8486470661089399062662),(1304,9187532497135450030186),(1305,104878668562424443273789462),(1306,1121523863249158325),(1307,819751349247926335),(1308,2535600817311215543840439949131810),(1309,12765570287405265018909),(1310,7932924197847889485967),(1311,8929278042715825545322),(1312,114852675792889672121147421),(1313,2535600816102142132265419658395682),(1314,1638557),(1315,869296444452053046),(1316,864791194617643062),(1317,106115020226717),(1318,106114684625049),(1319,106115490029721),(1320,106115020071065),(1321,106114483200145),(1322,106115221594269),(1323,7121294492848293650486),(1324,9298248963432396005392),(1325,91278068624314179287916558),(1326,94905289007702009469853725),(1327,37783101309035418944249882),(1328,7505115548278825726668077567270967),(1329,828762947891486858),(1330,1094498968359321746),(1331,1094498968963571890),(1332,1094498968963571893),(1333,8966135553749580955794),(1334,8043748777478558138458),(1336,235226743528457478738983337998),(1337,106115489996969),(1338,72542670466864250772357264),(1339,32644945066125572801159182),(1340,7932816107608877383704),(1341,127008023150791),(1342,73148498413213370851410054),(1343,648580472641036335),(1344,126035018231867612016033842),(1345,2596450522303779392819309930954790),(1346,9150620988537844391975),(1348,128107534688406),(1349,21270041417842830534735921893435899942),(1350,91276814245717717129936913),(1351,73148498413213370851410063),(1352,2474607494346439414101610206642190),(1353,73148092724476231900414098),(1354,100615985488010),(1355,963870386017198219),(1356,824246153319137418),(1357,11585118260682304167978),(1358,1695901),(1359,8043744287073070301279),(1360,1139547611231699126),(1361,927828394320977935),(1362,1080950782457413659),(1363,1135039056150757441),(1364,101167351849095),(1365,7600923336362504347663),(1366,8929021365024385925136),(1367,21270122678716490975544212208866418702),(1368,8486371567602402451558),(1369,7121253958802984001682),(1370,2596457948433337590067419029045262),(1371,1139547611231781052),(1372,98967590600762),(1373,819754099772031039),(1374,626472622208523650349258932401),(1375,8486321992267675230262),(1376,213862662881379),(1377,93697912912762799110152242),(1378,119858981978175),(1379,120407194804371),(1380,134156727500975),(1381,309519165923762284773838815246),(1382,9298276039463032791218),(1383,1121514518809747640),(1384,2072721),(1385,138553096478876),(1386,85765799485457),(1387,119861130453138),(1388,100615985537171),(1389,7121294487893108269073),(1390,136902151110825),(1391,8892199938323725557814),(1392,9335151511563211866284),(1393,109961766985758),(1394,111225898316026438285582384),(1395,711654512695713822),(1396,104576584884156252025380890),(1397,599232500292500700848365093064),(1398,13355929156955920621615),(1399,15643401989337891192891),(1400,7121262966551994310710),(1401,954860439459954856),(1402,828761847775830152),(1403,716156463526002742),(1404,87421443252359),(1405,118211594018951),(1406,6641602578041531416710),(1407,133605830836307),(1408,9298276032309361516649),(1409,101167351980179),(1410,87421711663243),(1411,752188559012806790),(1412,1099011915244781735),(1413,8929052894624254140585),(1414,1914100217960792112),(1415,96217938968721),(1416,14020088512500852023325),(1417,139101174431925),(1418,9150675058121249792105),(1419,15772336240),(1420,69520060747404500412448832),(1421,1116991675178483832),(1422,7121276479000144109688),(1423,120408268595339),(1424,517250467903362317518515631788385938767906),(1425,1135040161366614133),(1426,109412288162616967747461162),(1427,7932924208294122405951),(1428,106115490046133),(1429,12802616916634397212732),(1430,16174530623),(1431,968375087236792473),(1432,13577380165530571038768),(1433,76171477310752275358351477),(1434,124806650757288),(1435,6641602578041531351174),(1436,810742502202335366),(1437,9298249016208954138736),(1438,930969599633477189230731780152),(1439,1099011914909573335),(1440,133605361377415),(1441,563012083009421360),(1442,136902151209143),(1443,5829869268257387700254),(1444,5829819707764255350814),(1445,16711753912),(1446,136904835604649),(1447,10603716638),(1448,4612231017210527072316),(1450,560806610869242440841827581539652269834274),(1451,127004197077022),(1452,106115221495961),(1453,767558491911644794567556259862),(1454,9187500971938058436776),(1455,810742502202212376),(1456,1053941280395296874),(1457,810742502403670154),(1458,623995229164649726271867469996),(1459,927840490828922958),(1460,11179258390605535658022),(1461,11677458478),(1462,11677712430),(1463,981870484633411611),(1464,2596309380213084979244552971173926),(1465,1139547611231748280),(1466,94904624722236330264051738),(1467,12214329391),(1468,136905372475561),(1469,1121502422369714342),(1471,133055269232695),(1472,6490995067486281900185168499900464),(1473,136355549028417),(1474,109412398870107956040917039),(1475,1035914785915191361),(1476,106115489980561),(1477,13825065023),(1478,106115489964177),(1479,2535600817310809674953263623241762),(1480,123617129618052973334986786),(1481,1558357077607800863),(1482,500916914291154794183269404374969105055778),(1483,309520677302469799986300674090),(1484,316950433342860874519413243952),(1485,87421711687819),(1486,1085485161631834151),(1488,14362992752),(1490,1286289),(1491,14361526288),(1492,14361829407),(1493,117658347610137),(1494,4422095179690171085942909403881522),(1495,13577380161131920236561),(1496,136902151209141),(1497,963876435814318237),(1498,15503900784),(1500,986405970097987611),(1501,1121513967912878237),(1502,2474686722508953642401609564733454),(1503,14362214502),(1504,13614260141229840515131),(1505,136905506693301),(1506,117651703848987),(1507,267427390608980069483643527194),(1508,36225803707070121378902811428765786162),(1510,1040449166029234223),(1511,1058463564538716207),(1512,2268328391496150371580856751717297921092468847612845809711),(1513,170161290244953076288807293888605725229090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1402c8565177d 0x1e4c24a879503a6 0x1663ce80530506 0x1e4c3be818f1519) (w 0x21b43ca8495092e 0x1e443b68aef143e 0x12e429580710dd2 0x8d432e80530aca)) (q (w 0xb1c10c88990f2e 0x1a7c10a829d0586 0xbac1748327064a 0x1e7402c82e105da) (w 0x197400e809480b3 0x240c11080e903e2 0xca45df814b0b72 0x15c5dd83270df2))) (q (q (w 0x1c41018209042a 0x1e4c24a879503a6 0x1cb400880590a0e 0x1c4c3a181090026) (w 0x18c413d40e980aa 0x223c13d42838fe6 0xb6413f80e90b3e 0x1e7429580710506)) (q (w 0x1e4c24a879503a6 0x1cb400880590a0e 0x1c4c3a181090026 0x9fc16f427b80aa) (w 0x16040a480e901fa 0x1ffc30c8057110a 0x85410c879712ca 0xb8417683270d3e)))) (q (q (q (w 0x12543ca81d304f6 0x4402c85070f26 0x154389872d00e2 0x4c3a1879d0a56) (w 0x3f42c340118212 0x1c42c889af0b6a 0xa2a02cc053031e 0x2144422894113ca)) (q (w 0x164074c59f0b42 0x9245bf8071031e 0x162a13dc72d0f32 0x3f42c385ad111e) (w 0x52c10a810a84ff 0x22c414e80c30652 0x14ac038827f0ff2 0x1e641248b7f0f3a))) (q (q (w 0xa8404f83308217 0x298426081d1039a 0x24442da82d917a2 0x21c42c889af10a2) (w 0x2dfc29580710a46 0x1e742b187990492 0x27e0c3818d1646 0x85442280170651)) (q (w 0x1c416c8a710b76 0x40c087827c802f 0xa8419f89008207 0x15bc2b985750bea) (w 0x5c0e881cd0206 0x5240a380570186 0x1ba43c8876d01fa 0x18c42c540178492))))) (q (q (q (q (w 0x5c4a0827d8fe6 0x5e3cc8b7f0a56 0x1c40e9827d05b1 0x42a13ec2490a56) (w 0x9245bf807101d2 0x5c04f410b8f32 0x9f4085818d030e 0x1cb43cc852b04f6)) (q (w 0x1e6c591879d0ac6 0x26142218ba0802f 0x188c2c885710a22 0x81c43e85b500ae) (w 0x1c40c7894b0b86 0x113c4bc8796813f 0xcfc2fb857707ee 0xb7c530851103a6))) (q (q (w 0x21f442889110c46 0x1e442e182010b5a 0xbac12480710dd2 0xc9c10a809f05d2) (w 0xb844ef82ed0d3e 0x1e645bf85631646 0x21c2085c79d0a56 0x27944c442019222)) (q (w 0x298419f81d30b9a 0x2dfc29580710402 0x1e742b187990492 0x203c4dd84f48403) (w 0x16c419f886d03a6 0x24b406182871202 0x61c2bb85f70402 0x1a7c10a809f0216)))) (q (q (q (w 0xbac17489df064e 0x2c8c00b82e105da 0x1ba43c8879b0ac6 0x2dfc3ce852b00e2) (w 0x5e39687990492 0x27e124807101d1 0x214c3ce852b00b1 0x63c04f836f0f2a)) (q (w 0x1e641248b7f0f3a 0x1d0c38980110e5a 0x16602a80130212 0x17d40e681ad0b99) (w 0x51c2b982d90186 0x40c08885810c3e 0x26bc2c8864301fa 0x92403886e90eda))) (q (q (w 0x16e409240e9831a 0x1644be41038292 0x74c14182d88217 0x1e7429580710216) (w 0x16439687990492 0x1d0c02a87130022 0x18c54e877c80b3 0x42e038894b040e)) (q (w 0x63c4be805312f5 0x8d42b2865d0216 0xb1c10c88990f2e 0x1a7c10a829d0586) (w 0xb841768327064a 0x445bf801700b2 0x1e7429580130212 0x1c4c396874300e2)))))) (q (q (q (q (q (w 0x7444a4401180aa 0x136c04d832f0ae6 0x21c448884bf0986 0x1e3a009c5e300e2) (w 0x1b0200bc11107e6 0x3f4061813b028a 0x293444c405980ae 0xc84084c2f905fa)) (q (w 0xa2414e82ad0cfa 0x80c104821500b2 0x63c03882dd0217 0x5162218b168277) (w 0x10aa00cc019085a 0x2e442fb839f028a 0x73448480190512 0x1db43ca813b03a2))) (q (q (w 0x63c03886e90f22 0x74c0858b748277 0x64486410b80e2 0xa2c0e881cd0542) (w 0x1db416c8311050a 0x63c03886e90f22 0x6b4124813a835b 0x16d42fd810b0f2a)) (q (w 0x190c3288851110a 0x1c40c788710b22 0x6b617c84888217 0x60c3cb847715d9) (w 0x15cc4ba85f5091e 0x1db434f81050403 0x12e43c986e90f22 0x5c1004219848e)))) (q (q (q (w 0x125416e87950432 0x1e443b682470896 0x1e4c25c80710dd2 0x12fa100c187031a) (w 0x17d40ba833f09ba 0x42608483268433 0x15ca13dc215040d 0x80a032c06900ca)) (q (w 0x1a603881df039a 0x11ac576803d1391 0x1c40ef81e3101e 0x203c26b8a1c83bf) (w 0xdc401e854b090a 0x60c576846d08e2 0x15d42bb85930c1a 0x12543ca81df12ea))) (q (q (w 0x90c12382d104ea 0x1c437487910eda 0x6343c982e10a72 0x12120f1c4b9030e) (w 0x135c3068511094e 0xdc401f854b0002 0x14e4576846d08e2 0x41400b869e84fb)) (q (w 0x441d827c802f 0x16404c880f03be 0x1c4374876d050e 0x279a00bc2e1002e) (w 0x1e5400b8099853a 0x25143c98989092a 0x16442da888510e2 0x12e403886430c4e))))) (q (q (q (q (w 0x25143c981e30502 0x189c2c8888510e2 0x5e0c680710c86 0x13042fb84dd0aed) (w 0x864009809b067e 0x4e03888711222 0xa2204dc7f10d3d 0x21f43f189090032)) (q (w 0x2dc42e281d1039a 0x1db43ca8bcf063a 0x15ac03886e90f22 0x51c3604019831e) (w 0x3f409b81058186 0x214442282dd0512 0x2dc209bc59f0b42 0x1c400c81d3043a))) (q (q (w 0x207200cc18f0ad6 0x1c454582a3179e 0x77c124801883bf 0x1a7a00cc18f0ad6) (w 0x640efc2e507f2 0x74c5e68b708033 0x15ac03884950f2a 0x1d6444680190f26)) (q (w 0x1c4c008879b1016 0x78e3a1872d00aa 0x11f41ee837706d1 0x175c0c18aed08da) (w 0x25d42b980010bea 0x180401d87ef05ba 0xc743f485c50fe6 0x2f34123824900e2)))) (q (q (q (w 0x61c22584950f2a 0x1e443b681e3031a 0x643c9856b0dd2 0x1e6c4058759111a) (w 0x1cb402a87130022 0x644be40018e86 0x17145e6831c8077 0xec0e982d90fe6)) (q (w 0x1e4c2b580710002 0x202c3ac888d0032 0x15438980110f36 0x1d640ef87430e5a) (w 0x412000c0110e86 0x6614480fd178a 0xa2201dc071026d 0x21442da82dd00b2))) (q (q (w 0x16603888710b22 0x1df4035806712e9 0x88410d865d071e 0x80c2468797042e) (w 0x1e443b6803b0412 0x232a033c0710dd2 0x4ea082c72d0216 0x1fac43e87f30fc6)) (q (w 0x183c25841378492 0x1e5c09dc145026e 0x138a0f1c795091a 0x24dc2888577077a) (w 0x4dc0f186230436 0x12343cb88cb028a 0x6cc03381cd020a 0x14e437487910f2a))))))) (q (q (q (q (q (q (w 0x19e39682490486 0x4fc16e88af0511 0xdbc02c86c1027a 0x74c038803b0412) (w 0x21444a282008077 0x9243cc807110e2 0x55432e4059831e 0x4de02988c8820b)) (q (w 0x1cb4033803b00b2 0x211400c8b748077 0x1c42cf85a110a2 0xdbc20686c08033) (w 0x74c03880190412 0x2f140368bbc8033 0x1e545ce801880b3 0xec2b48797091a))) (q (q (w 0x1940ba40198e5a 0x80c439821b0d82 0x22142da80690412 0x1c437487910eda) (w 0x19609b85908077 0x1e5c2b481b30076 0xee3968071091a 0x21cc360806d10d5)) (q (w 0x1cb444285b50412 0x1a611b879680cf 0x5a032c06700c9 0x19400bc18f026e) (w 0x64168879900e2 0x24e2032c72d0492 0xc945278327058a 0x6fc50582cc80cf)))) (q (q (q (w 0xc94247832704ca 0x15a43cb82e100ce 0x64168803b00ca 0x90c120880b0f36) (w 0x1cb41248799048e 0x1b0443a80588033 0x14c2b0403b8efa 0xca410a820310da)) (q (w 0x218c14e80710076 0x1662c681408077 0x1e4a032c6c110ea 0xca424a82150276) (w 0x74c3ca848d0f2e 0x9dc13a829d0076 0x19c42081ac8077 0xa7401d85690f2e))) (q (q (w 0x6404c82ad0cfa 0x154389872d0e86 0x4405879b0022 0x21c42b48bb48033) (w 0x21440c78793026e 0x1cb403882d90546 0x232c0c787f88077 0x42a033c6c1178a)) (q (w 0x19c24a879300a6 0x1e5424687970ad2 0xee396803b03a6 0x6b2033c5230f29) (w 0x19f414e89df16b2 0xee396803b055a 0x42e2da88c90b21 0x1cb403880170509))))) (q (q (q (q (w 0x25cc08540178076 0x5e03880170b6a 0x123c10a851f0f25 0x12343ca81d3064e) (w 0x1c400b85690f2e 0x277c01d82e10e5a 0x1c4c3a1803b05c2 0x202c3cd801100aa)) (q (w 0x26ba00bc0190002 0x1b045d68bb91192 0x15cc0c782188077 0x7440e68311050a) (w 0x16d406480c703a6 0x16442e689891222 0x15d2063c07110e2 0x73412b80c98272))) (q (q (w 0x8dc102889903a2 0x1b408482150476 0xa1c28488630efa 0x74c24687948213) (w 0x42e038885105be 0x167c2d683110211 0x31c2b487970216 0x1db43608bc51192)) (q (w 0x1cb403886e90f22 0x31e3cc880b0f36 0xbfc084c3ef0345 0x15c1038215064e) (w 0x4de03880fd0292 0x202c3968071134d 0x63c29180e88273 0x4c2b9821881d3)))) (q (q (q (w 0x262440781d1039a 0xc9c02b80fd042a 0x30c170814b028e 0x17340748911110a) (w 0x1e3c43488710b22 0x1db4431877d07de 0x1e6c03886e90f22 0x61c0c6818f0f32)) (q (w 0x31c405872d0272 0x27c09b40138e26 0x2e7404fc72d0ff2 0x31c3cc880b0e5a) (w 0x4c2b487970e26 0x18c3be40c78f36 0x1e54248859f101e 0xfe4084848d0216))) (q (q (w 0xc9c10a823d0cba 0x15a43cb80c705c2 0x1e6c38980710026 0x7440e680c88027) (w 0x1e443b6898900ca 0x1b443a80710dd2 0x1e5a032c77d0d82 0x26144d7823b0ad2)) (q (w 0xfbc0d182e1035a 0x218c3f889df0652 0x6400b8013053a 0x1d0c3cd880b0002) (w 0x2192000c01100aa 0x4e272851906b2 0x2f2200bc0010022 0xfe41f7856d130a)))))) (q (q (q (q (q (w 0x77c431871b0f2e 0x5c3cc8b7f0492 0x4439687430eb2 0x31e164851c8033) (w 0x267c28488c90b99 0x924038803b05c2 0xea064c6c10e5a 0x263a01dc72d0492)) (q (w 0x19f4154806502aa 0xec170825b133e 0x2f1439682490192 0x115c0d6403b8d82) (w 0x63c2848793133e 0x92403887f916b6 0x2f144a085bb108a 0x11744cf40658e5a))) (q (q (w 0x19f40a7809a8193 0x1b04032829d0192 0xb7c43b881c80cb 0x16b444888510282) (w 0x142449d80710b66 0x154403282e1133e 0x1c43608bc50076 0x197201dc72d0492)) (q (w 0x10fa032c23902b6 0xd4c04dc495081e 0x63c3c9886506b2 0xec124809f030a) (w 0xee3cc872d16fe 0x27e03888c70b85 0x6140c7809b0f25 0x19743be8063013e)))) (q (q (q (w 0x8d41c5835906a6 0xb0c163889910ca 0xb841938325042a 0x1e643968b7f0076) (w 0x1a7c03281ac8077 0xa7419487f1064a 0x5c064867d0076 0x1c4c3a180010032)) (q (w 0x1e3a000c01100aa 0x44000853707de 0xd8c4d440018e86 0x5e0e982d88023) (w 0x2e5a00cc24d1329 0x13f43cc403b880a 0x203c02b814a80ab 0xa52032c88500e2))) (q (q (w 0x250a04fc26304d2 0x235a064c53706c6 0x107c25640e9832a 0x42e1fb89788213) (w 0x74c407892316e9 0x4e615a8af4826f 0x1a7c0af83850cb9 0x3d209dc3f107da)) (q (w 0xfdc095833706b6 0x87c2e4413d8d3e 0x1e6c247856b0f2e 0xa7415f8185107a) (w 0x4940028a1903b2 0x1c4c09e812905ca 0x26d40a580571142 0x1d0c03880d11062))))) (q (q (q (q (w 0x2ea4360800104e6 0x2e9a09dc7590276 0x4ec33e816102ba 0x2e3444c413b8eb2) (w 0xacc15b8bb3027b 0x2eca09fc0010276 0x4fc19283290472 0x8cc4ca413f8276)) (q (w 0x2e320a2c2bb08a6 0xacc15b8899035a 0x6b20d9c0010276 0x6cc19283290472) (w 0x136435741b38276 0x14a43d141df8d56 0x14943d341e38a4e 0x87629489cc8403))) (q (q (w 0x1f12100c5290401 0x1f4a121c5270a4a 0x9de10087ab0a5e 0x9f649282b10ce9) (w 0x9fe49289570cf1 0x1f12140c00b16c5 0x12c2141c52f0a66 0x63c2d142858c7a)) (q (w 0x5b414a42878a0e 0xa8e10f8b428543 0x1a72154c34d07a1 0x1eaa158c77f020e) (w 0x65c46b42d18a56 0x1a5428086ac860b 0xcbe22985208623 0xa0c3d1852d0f4d)))) (q (q (q (w 0x1c00686d48507 0xc0028126867b 0xda6277851c824f 0xb42150c1710541) (w 0x249c3e342d18a6e 0xbe15e802e86df 0xad615a824d165d 0x26ba15eca430961)) (q (w 0x1e6a1bbc5050492 0xe6c1f0405580aa 0x149c3e1439b87c6 0x14cc3e443d18f9e) (w 0x3d20f1c1e30f56 0x11cc3c343dd878e 0x34348440d8f0a 0x1e4a222c00b000e))) (q (q (w 0x13fc363445d91ea 0x45437344778d9e 0x1c006864888fb 0x1dbc2bd44858016) (w 0x15ca253c79f0dda 0x268a25fc10f0222 0x17944d444c183a6 0xd5c07c44c383a6)) (q (w 0x138e298873c89b7 0xa0227ac8550a7d 0x1414322450983ca 0x82c003800b001a) (w 0x1b3428286b68a3f 0x141428187308adf 0x15c422887368ae3 0x15c60c780b888a3)))))))) (q (q (q (q (q (q (q (w 0x161e55c853516c1 0x1f222c5c06d0f09 0x9ec194452d8a5a 0x25c400683b084f7) (w 0x1d3459e87508b1b 0xbe459a45a38e92 0x140439745ad85fa 0xbe457045b18f52)) (q (w 0x2d2436545b38302 0x1ab452e87a88b93 0x175e3a887c70faa 0x1b3c2f1c0ff0de9) (w 0x17963a887d50d5a 0x1d4a306c52b0e95 0x1f0a31ec5350a4e 0x1f52328c74d03a6))) (q (q (w 0x293a36ac73b0a02 0x60411f46e785f2 0x1b435c46ed82fe 0x1ffc36547138e82) (w 0x2a423b7c6b90da2 0x29fc3a6479183a6 0x1e1c110865a8f3f 0x1fc65bb8b6c8fd3)) (q (w 0x21321bbc53106ed 0x14ac3e942d185a2 0x14943a7481d8a62 0x197240ec81d0ea6) (w 0x14dc3a7483b80c6 0x14c43d3483d8a5e 0x19da41ec83d0e8a 0x1f32426c67f0a6e)))) (q (q (q (w 0x1a02429c7350a02 0x2c6a42ac6750a0e 0x1c37748698566 0x2ba2435c00d0016) (w 0xbf45c648738a66 0x8d411e848490ef 0x22360e186f090fb 0x197a420c2b71081)) (q (w 0x81a450c77f00c6 0x1e9432f88a10442 0x231e04f88d6915f 0x1512464c0710e85) (w 0x150a465c78d081a 0x23d63ce879b1646 0x240609983c7017d 0x21aa306c63d0c19))) (q (q (w 0x22ca484c2fb05ee 0x14b43e9490d92e2 0x18343e442438486 0x10f41ea452d8c7a) (w 0x183619a8992887b 0x134431ec3c51035 0x2b3421c87d69247 0x1836306881a924b)) (q (w 0x7a40fa836d08dd 0x7d617d820e83d3 0x83e159897116c9 0x10d419282f715f9) (w 0x1d2427f8750886b 0x24b652f869c924f 0x24de27e84ff0f79 0x1f4249dc5e50f8d))))) (q (q (q (q (w 0x140c01d49438a06 0x1f3c2c187ca8077 0x1d4c0e987c89293 0xdbc01d87cc9297) (w 0x1f543e887bf0f8e 0x5fc182403b8ea2 0x255e2468242860b 0x24de49b89430f7d)) (q (w 0x2dd24a1c9490f99 0xdbc3e386ad01fe 0x202403349498ea2 0x1c59b40678e86) (w 0x1fbc48249738016 0x1c7638e8ae0920b 0x2412243c2fd090d 0x13dc243497b8886))) (q (q (w 0x265412689d089ef 0x340b68b7a92fb 0x263e0058971000e 0x2d124d1c1ef047d) (w 0x13f454149a784e2 0x26ee0c289a983a6 0x1ab215ec2bd095d 0x24ea4e6c66902a2)) (q (w 0x29a2f8c8df0be2 0x2cbc1e780f70786 0x109c1bf40a781ae 0x221445c87ef040e) (w 0x88425886190c1e 0x109e13189948787 0xa1245ccb0b0651 0x24ee27f82858886)))) (q (q (q (w 0x217c11c80190605 0x235a00cc3250652 0x25c212ac99504aa 0x7e44ca89df849a) (w 0x1d4429187c693cb 0x1f0c59d85569403 0x11cc51f45578f96 0x1ee426c85409417)) (q (w 0x15063dd87c10f7a 0x1902466c2fb1199 0xc0924a1d88e6 0x28fe4a887a4943f) (w 0x25aa0edc8fb03b5 0x67453148fb80de 0x1bc026419d8542 0x293e06f860a809b))) (q (q (w 0x24c221bc4370a35 0x12443064a61947a 0x12341328b3f0752 0xa6c21d8acc8c1b) (w 0x21430888a88877 0x23cc0ec4611808a 0x1140924a63800a 0xadc0bc820e94df)) (q (w 0x29c652788fb1232 0x29fe04a835b006d 0x38c0a386110295 0x298c547814a8c23) (w 0x18c3c54a8781c6 0xeec3334a8b8cd2 0x23e00d808e8777 0x1f62546c0e3164d)))))) (q (q (q (q (q (w 0x50c5a347d983f2 0x29e60698a788287 0xb6a43ec23910f9 0x1c416e42db80e2) (w 0xb7e03882de85bb 0x205a16cc07105b1 0x1c4407481780e2 0x170e28285c2901f)) (q (w 0x2eba548c07116e9 0x60427b4ae98ada 0x179e29985e689ef 0x2d6a472c07111c9) (w 0xb145ac4af58a0a 0x51622d814495fb 0x4da22dc56915c9 0x14d400b413780e2))) (q (q (w 0x29062958a40802f 0x1ffa0eac16703a9 0x106424147ff80e2 0x5ae0b58b8e8907) (w 0x2e02516c0711459 0x14d42914ae580e2 0x112e0b4844a8a47 0x1302143c313050d)) (q (w 0x14dc26144c18a66 0x262603889888987 0x25d24a7c071129d 0x1c42fe497582d2) (w 0x1dbe5a7876e8bfb 0x15022abc4ff0aad 0x149c23242438486 0xe6e297839a88cb)))) (q (q (q (w 0x86215ec5630579 0x15b4157421989fa 0x2a60548142855f 0x2bd20a1c55f0fe1) (w 0xff4439452780e2 0x5e03880168a5f 0x13020b5c41b02d5 0x15945cc44c180e2)) (q (w 0x14d629a87908a83 0xe6a1e8c3d10aad 0xacc44c439b87fa 0x1f341e887ba8aaf) (w 0xa4e0c2829287a3 0x10fa3c8c83b0ef9 0xc8c57081c3098e 0x5c3ca44c782fa))) (q (q (w 0xdfc19c84c705c2 0x9043a1877d0f22 0x1e5c110880e898f 0x1d0c3c8865d0f2a) (w 0x1f611c807c8fe3 0xc9a41dc2b31625 0x210444c44b38966 0x8544fe4873919e)) (q (w 0x26bc08386a693fb 0xadc5814af58a46 0x38c0a58a87151e 0x2c0c55488a8951f) (w 0x38c0a3814b008a 0x152c4d183269627 0xa6c09284c905fe 0x22a457d80210752))))) (q (q (q (q (w 0x51c0a58045147a 0x8658982b701c6 0x123c3cb822112c9 0x195a264c4950f2a) (w 0x14c433b4a3d8a62 0x7f42154b178d0e 0x12c20fec40508d2 0x90416d4b238b92)) (q (w 0x18040fe87ee964f 0x11cc22d860f0fc6 0x2c0c0ce41fd8a4a 0x7f622181fc833b) (w 0x2c0e5698497072d 0x1e5259bc49b072d 0x1e743c9879703fa 0x278c3768b0a83fb))) (q (q (w 0x27b2585c1f90652 0xb845a8491d923a 0x8543cf832700e2 0x7e401d805503fa) (w 0x125c1b641fd8f3a 0x240408a8b478fca 0x8fc4d181ed03ca 0x2c0c56c8bb3064e)) (q (w 0xadc0fc89f103fa 0x5e24f8cb0b0566 0x51c48b8b03803e 0x1f941f4836b0292) (w 0x79611f89a303ca 0x51a3f2c8c916a1 0xdac53181491606 0x79c0f9846f07d2)))) (q (q (q (w 0xfc40f283271206 0x10440fc89f103fa 0x7963cc8b0b056e 0x2a4a0f9c30513c5) (w 0xe5c04283350092 0x20ca0fec1490936 0x1ad448c81fd023a 0xa3c58341fd83f2)) (q (w 0x2b641a98359087e 0x7f424d839715a6 0x7e40f986b5081e 0x1e743f2879a83e7) (w 0x12540f941fd85c2 0x23419441e583ca 0x34415c88d10296 0x7ce08386ae811b))) (q (q (w 0x7e4479809f04a9 0x794192807d149e 0xc0c5cd819c851f 0x2bbc30a82bc833b) (w 0x1f443a787d30f96 0xedc0fe87770dfe 0x95c52a8ad3066e 0x79402a828f033a)) (q (w 0xc9419481eb042a 0x67447d891a833b 0x4f20cec1e5149e 0x1f40ce82b303fa) (w 0xd209ec79903ca 0x23440a5801b011a 0x6e42080d10722 0xc9419382b31271))))))) (q (q (q (q (q (q (w 0x4f609e8841011b 0x1e620cec0450109 0x4f609e81e583fa 0xa3e48285831601) (w 0x19321f4c1550d9d 0x544357441182aa 0x1b023f2c6d10cd6 0x226411a867d020a)) (q (w 0xc9419382b70566 0x4da082c1e5027a 0x7f4192413d821a 0x4163cc81050572) (w 0x1aba0f2c6050cdd 0x1aa20fec6d1029e 0x2c6a302c6cb029e 0xc9419382b3046a))) (q (q (w 0x2bf44a3491b80fa 0x268e0fe868a9273 0x294c4f8c2f71635 0xe12580c6ad1527) (w 0x53c2084b0387da 0x3421a41e583ca 0x1e18188d7000e 0x9c404f84371329)) (q (w 0x7e44f1800704c6 0xca44468b4503d6 0x146a003c1050576 0xaec1318271028a) (w 0x1bc42298254828b 0xca44468007028a 0x7e408282bb168a 0x41641d88b8800f)))) (q (q (q (w 0x6760a5819d028d 0xc940d68105000d 0x13dc55e4105800e 0x20ec15b83271132) (w 0xadc0d68105000e 0x20ec4398007020a 0x6dc4b94105800e 0x2d1419482fd11ae)) (q (w 0x1c41d81050576 0x416239845a800f 0x1e743cd87930f2a 0x229a208c7ef0c1e) (w 0x2e14205881f082a 0x183c3ce843588e6 0x21c44a287ef0c62 0x74c5418165083a))) (q (q (w 0x10dc24d8a8a886f 0x1e542b0886d101e 0x14b43a187970822 0x183c5988792886f) (w 0x1e72229c79b0fde 0x1e5c229c4530a56 0x232421b84950e86 0x12e42ab81dd046a)) (q (w 0x261c1938325042a 0x126c4044873800e 0x22343c887fe911b 0x12543ce87430f2a) (w 0x226411a87971012 0x854159898710e6 0x261c0468325064e 0x9042968066811b))))) (q (q (q (q (w 0x23417081b71336 0x1d4c5a1874a80cf 0x1bdc3b98b5490e7 0x1c429187ef0f92) (w 0x126c1cb834f10e6 0x28040d4821500ce 0x266c120807d0a5a 0x19e04682e1036e)) (q (w 0x19c3a685230f85 0xb840db899b0482 0x2c244ca4067811a 0x2ae41268271013e) (w 0x1c046831f03d6 0x2c2404f477383f2 0x2d84439c24d04e2 0x16444f2830f03a6))) (q (q (w 0x854170877300e2 0x7ac18f80670a5a 0x1322033c007011a 0x126c3f887eb0c1e) (w 0x202403e865d0993 0x1dcc43988988ee7 0x7ac03388090f3a 0x2c82033c007011a)) (q (w 0x1db41cb879b069e 0x1644318830f02ce 0x202424b852b0fde 0x1c403e81a9092a) (w 0x19c3a182e10f3a 0x1e5c10a808d063e 0x278c09f801882cf 0xc7c033849502ce)))) (q (q (q (w 0x19e046800703f2 0x10420b3c071086d 0x5a421a441180e2 0x18c430787950a46) (w 0x1c443889450fde 0x17c453885d682d3 0x10740b444378a5a 0x12e40b384370822)) (q (w 0x155c17d879d03ba 0x1c44388851056e 0xca400387430a5a 0x59e04682e100ce) (w 0x203c07e86531549 0x59c3e186511522 0xadc170855705f6 0x1584436887110a2))) (q (q (w 0xca4296874300e2 0x204a0b3c08d00ce 0x2e1440f809d082a 0x11cc29181d31522) (w 0x21443f786310f2a 0x2760388871128a 0x2c6c33482fb086d 0x2743ce4169856e)) (q (w 0x88410d821702d2 0x24ac17084b904e6 0x14b4038887110a2 0x1e5c003808d0652) (w 0x276033874302ce 0x59e32e84c91011 0x5a634f81a314bd 0x5a40b38a711755)))))) (q (q (q (q (q (w 0xae433e87950d3e 0x297a0b3c79d0e86 0x59c3cb4169820e 0x24ac04e889905f6) (w 0x2340338329056e 0x1c4229408d800e 0x23424a88090e86 0x14441ec8b94813b)) (q (w 0x1db43c984430a2a 0x1854311867d0dd2 0xa742958aef0fde 0x1c440483290572) (w 0x86c3a1879b0f3a 0x23424a8067013a 0x9940de40678f2e 0x19c003848d12f2))) (q (q (w 0x1e52033c067091e 0x1282046c37d06c6 0x1e8a04ec1f910c6 0xfbc291880515ea) (w 0x266c12082ff0e86 0xc941708329036e 0x131a0b3c067056e 0x167c2d288510bbe)) (q (w 0x59c404849b0fe2 0x1f419481b71336 0x59e0038067056e 0x1df204ec09d00cd) (w 0x2a8c0a480fd0a5e 0x22ec40780571142 0x1c42b0886d10e2 0x8d41f788050f2a)))) (q (q (q (w 0x1d0c04e849b1132 0xc9c10a81671076 0x177c046409d80ce 0x1fc41f785a50f1e) (w 0x126c11a877d0f22 0xc9c04e88091132 0x122403381671076 0x236033883b02ce)) (q (w 0x27635281070f41 0x2f240b3c5370f1d 0x1d0c170880907de 0xbfc0db899b0482) (w 0x125415b83250652 0x1e4a0d1c067011a 0x188c3cd8797167a 0x135c0b388090fde))) (q (q (w 0x7e411f848707de 0xfd447b416780e2 0x13ac579421787de 0x59c11a8b35042e) (w 0xc94193829d0e86 0x1c04684951076 0x2360d181f900ce 0x16b44b885f9099d)) (q (w 0x1c0d1808d05fa 0xec2046c0671076 0x283c4b8800d07de 0x20ec04688cf1082) (w 0x2ac2003c00700ce 0xa3c58a4067820a 0xbb4121408d920a 0x2c4434541678f82))))) (q (q (q (q (w 0x155a0d1c66d0d0e 0x2db40cd822b045e 0x207447a4217800e 0xc3407d421b8c6a) (w 0x23604689428487 0x232440e80550435 0x85e10b832705c2 0x1b2a10dc49316d9)) (q (w 0x1264296428f82aa 0x1e544f5879c861b 0x270c44c43b18886 0x290220acb190823) (w 0x1d443e386ad08e6 0xbdc0338b60886f 0xc9410a822f0456 0xc6420a40678652))) (q (q (w 0x1e5220ac2b70566 0x19c20a844313d6 0x1fbc307800716da 0x8ac4f844159012) (w 0x114e1948325045e 0xacc15b8b1d0821 0x10543ce441188a6 0x8ac17b8484882b)) (q (w 0x12261948325045e 0x2264263c2fb1111 0x122624482b3056e 0x8c411586fd0605) (w 0x1c5b68329064a 0xec43c94217842e 0x1fbc3188499086e 0x2db418688c91012)))) (q (q (q (w 0xec43e04437800e 0x202424c84370faa 0xec6464800716da 0x7c403a8a4f14fd) (w 0x18140ad83270cca 0x121434286a90456 0x85c15982b70762 0x105210bc00716da)) (q (w 0x85c20888c9061a 0x12240038b6d0932 0x85e0038b6d042e 0x85c15c819b0651) (w 0x85e0038b6d093a 0x85e10b80070435 0xc3659886050d09 0x19a21d8c14f0d9d))) (q (q (w 0x288419b441182b6 0x2c8a20ac3f707e2 0x1b2c36786c70886 0x1a240aa8668886f) (w 0x2d8408284848913 0x8ac11782151562 0x14442218838820b 0x132649b84851666)) (q (w 0x95646b81b704a9 0xc9412a817f084d 0x2f0408244278652 0x7e455c8897090a) (w 0x1a92082c22b045e 0x109a0b3c74902ce 0x127c3c5419b8336 0x66e0cd8328884f))))))))) (q (q (q (q (q (q (q (q (w 0x18c420a830d02cd 0x2a1c46e87ef0c1e 0x24dc2968217020a 0x85415b82b90566) (w 0x2c7401d430d8336 0x237201dc19b061a 0x282c255430d833e 0x11d40c4857a8a2b)) (q (w 0x10141ec84690856 0x1f24345894b09ba 0x106c1de85150fa6 0x110c3ed87dd0a22) (w 0x2f4c576441b8a5a 0x144420283d7048a 0x1f0c34283d10e9a 0x1bec3ba87cf1676))) (q (q (w 0x10540b3841b0f96 0x24442fd84c903ba 0x183c3118631128a 0x1fbc4388643011a) (w 0x14b410b8b6d061a 0xae4159829d126e 0x75220dc19b056e 0x11a422d81ab0082)) (q (w 0x180430a842b08ce 0x188c31582590fc6 0x18940ee85a30ab2 0x13642218473080a) (w 0x1d1c3a587491572 0x1c43a9874f0e9a 0x1452020c9370a5a 0x1fbc31185110c1e)))) (q (q (q (w 0x243a0d5c52d126e 0x77c1e980e3029e 0x10144cc84150672 0x6ac3e987c90d16) (w 0xae410b84430a22 0x190c2fd87ef0c46 0xadc20d81f90082 0x66c14e852d0566)) (q (w 0x10540b341ab926e 0x14b449b87ef0c62 0x105c23c864082cf 0x1d3428883d7048a) (w 0x2cec3e1868507a2 0x1f2c37d87750f9e 0x13240ee81670356 0x21c404686231222))) (q (q (w 0x106c0fc80410fde 0xa7449b852d042e 0x66c15b82b90566 0x29044e186ac8083) (w 0x2c6c472863108e6 0x1f343df87510f8e 0xec02087d10faa 0xee0cd82b3056e)) (q (w 0xca2020cb1311b9 0x59e10b8041020a 0x18c41cc884b0111 0x9c434b854509a6) (w 0x83419182e105ee 0xa545468745169e 0x9940b3824d14d2 0x1d2c239803b0a5a))))) (q (q (q (q (w 0x85c02080710ea6 0x183c22189b08113 0x1b420b3c52d0fde 0x2240b341ab82aa) (w 0x10d4175830e8113 0x554363416783a6 0xa5c34080e303ab 0x8c412682b50cc2)) (q (w 0x8540b382f51562 0xca403886f30972 0x1fbc30a893d0c62 0x1ee40388aef0b22) (w 0x85c04487c10e92 0x27a2044c03b0a5a 0x74c18741678a16 0x2ac4106cb6d03bf))) (q (q (w 0x1a9419282e105ee 0x59c25686191482 0x85423984ff0e92 0x19840ad868082cf) (w 0xbd45588231056a 0x91610a82ed03be 0xc9403382e10419 0x18e430a82450d4a)) (q (w 0x157410a81670c76 0xca427f87b90e92 0x85c04484ff0f82 0xa3a033c03b0a5a) (w 0x199414b868501c6 0x414118824d056a 0x77a044c7bb09fe 0x8540448b6d13ce)))) (q (q (q (w 0x1d3403885910f86 0xca429687bb09fe 0x19e01d821700ce 0xa143e089650f71) (w 0x41418687ef0c1e 0x854159852d042e 0x904533408980ce 0x160452e80170f42)) (q (w 0x4161768a410c76 0x1e8425f89a105bd 0x1dc437984d7167e 0xf42fa85730a7e) (w 0x1804576846b0306 0x165c205860f1096 0x16044078203002a 0x1dc437984b9110a))) (q (q (w 0x11cc40f81d30f5a 0x186421a401585d6 0x12e417580150c12 0x13fc2ae89510de6) (w 0x64c2cc85f6802b 0x1854576840b0306 0x18c431c88850c02 0x2db40e980150c76)) (q (w 0x1d243dc8ab108e6 0x2242ae84ff0f82 0x99410b8273042a 0xacc01d84b90a5a) (w 0x22d41e7401580ce 0xc9c1708544807b 0x22623980150a5a 0x18e40b3c6150955)))))) (q (q (q (q (q (w 0x22623984430112 0xe8c40b824109a5 0xc9c17d83fb0d4e 0x144426b8b3f0f46) (w 0x16443f785810c46 0x2243a58b6100e2 0xec2968265042e 0x19c15b82b3053a)) (q (w 0xf2044c443002a 0xc9c17d83fb0746 0x188c28884d7167e 0x1d4c38380710fde) (w 0x99410b84430112 0xacc14e803b0a5a 0xf600a8067056e 0x1a9419382fb1071))) (q (q (w 0x11cc3f786311482 0x1f043a487b900e2 0xadc159852d007a 0x2cfa01ec01500ce) (w 0x127c3c140898c7a 0x2243d0809d0a5e 0x41431887191096 0x20e417d86a51482)) (q (w 0x1d243dc8473064e 0x5401e84ff0f82 0xacc01d8265042e 0x17f200ac067056e) (w 0x2243d2810708ca 0x18c43e187cf05da 0x1c443888bb0fde 0x17c49886ca807b)))) (q (q (q (w 0x8ac5b6880f00ae 0x294c3328327042a 0x221401e86a905f6 0x121427f80710b22) (w 0x543e187bb0e9a 0x85c03382b3056e 0x5601d852d04ca 0x83201eca410d59)) (q (w 0xca422982e1042a 0x1d440388591064a 0x2e142108a8280cf 0x8ac2568b6d06de) (w 0x2c6c17d8327042a 0xf403382b3056e 0x1fbc30a893d0c62 0x1d44038852d15de))) (q (q (w 0x1f543e687c708e6 0x19a40ad868880cf 0x25241818231056a 0xc9419486cf03d6) (w 0x1ab417680711626 0x11cc01e863b0b02 0x1f543a887cd0f8e 0x107c5c24105842e)) (q (w 0x85458e84ad16da 0x3f4314418388e6 0x1d443ea86f50bca 0x14bc21341938d5a) (w 0x1c8404487a9020e 0x160442581050326 0x1ab401e863b0c62 0x1f1c2398751042e))))) (q (q (q (q (w 0x2e1201ec7d50f9a 0x77c30486190212 0x114c170821516da 0x11cc3a883250652) (w 0x1b3a044c7d50f9a 0x41602b805f1262 0x1fac4a2860f0305 0x2db4082880f0b3e)) (q (w 0x19a41938215163a 0xadc58d82fb14a6 0x19c01e80890566 0x1f343df87510f8e) (w 0x14b401d80150faa 0x19da00ac21704ca 0x12644ca403b829e 0x7ac0db830304c6))) (q (q (w 0x541928329118e 0x217c4a98302807b 0x6624c83250032 0x1a2a01ec015007a) (w 0x12641864067829e 0x13642d186230fde 0x22649b829d0e9e 0x1444258842f0955)) (q (w 0x42622187db0fba 0x1a940c1c2ed16a1 0x68c1ec81090f7a 0x188c14e808d0572) (w 0x185403887ef0c62 0x20740448aef0fee 0x24dc10b8015007a 0x68e24c8b6c8327)))) (q (q (q (w 0x1aa20c9c0150326 0x1c40c987cb0306 0xf400a82170112 0x2a1c0fe4089903a) (w 0x85c044868b0932 0xf415b82b9002a 0x188c2fd8108807b 0x1fbc32183d90c1e)) (q (w 0xf3a044c4ff12f6 0xb441d48923051a 0xa743a486770112 0xd3c4db89928113) (w 0x4263f786230212 0x2b4a0c9c3a31325 0xea44c9420d8da6 0x9361208816848b))) (q (q (w 0x834122819307f5 0x5410b803d092e 0x3a60bf80e8807b 0xa1610b84150079) (w 0x195a14ac2f704a9 0x2ae435c823902aa 0x2c3457742b58cee 0xca410a84ff0886)) (q (w 0x8e40aa8660861f 0xc3c34088390d8e 0xc9417b8b13056a 0x257c47942b58652) (w 0xc3e06b8299036e 0xc8e34281550cc9 0xc3c15a86cb10fa 0xc94194885f05ee))))))) (q (q (q (q (q (q (w 0x1fdc08442b59626 0x14ac27f8aef0c2a 0x52c4bf819c8213 0x19840ea819d81c6) (w 0x424340883914a6 0xa745b684970112 0xc3415b82b90566 0x10da044c2170932)) (q (w 0x1994307819d02aa 0x13fc2958a530fde 0x1eec3a684850d0a 0xae415b830d0112) (w 0x125c01e82b50566 0xa1424c8b6d042e 0x5543354089802a 0xc3c11c81098d16))) (q (q (w 0x217c36882f70e0e 0x75658983250652 0x294c335819d0355 0xae415b820f0d16) (w 0x126424b808903aa 0x5410b803d050a 0x1a2454783b0807b 0x1ab424c819b0572)) (q (w 0x22601e8015042e 0x114c19282950651 0x19a454783e88337 0x2c6c3448a53098e) (w 0x66c15982b9056e 0x22601e82170112 0x6ae0a389b50249 0x1a241d880e314c6)))) (q (q (q (w 0x83415c82b7048a 0x85c24b86ad0032 0xf400a80890932 0xc3c11c84888033) (w 0x217c36782f71636 0x75658983250652 0x294c334819d07d1 0xae415b820f0d12)) (q (w 0x126424b801903aa 0x85c00a803d0112 0x1b242e48540802b 0xf611087fe8033) (w 0x1dba044c2b70609 0x67655186c90b92 0x1b2434681690d85 0x10e41ea41698d72))) (q (q (w 0x249431e828d099a 0x1b244d486cc83ab 0xec34b420f8d72 0x77c2c582068077) (w 0x53c35541df910a 0x13f4142c687048b 0x83c01d81df0b22 0x2cbc24a8b6d0936)) (q (w 0x231c181818504c6 0x8540f5881d0082 0x2c4c192832905c2 0x62020c015042e) (w 0x1b2c36886cd09fa 0x2c421e401983ca 0x51c3088a6103b2 0x18ca0efc6b501c6))))) (q (q (q (q (w 0x11cc27e890f05da 0x1ae436486cd0d1a 0x83e40e86cb0da2 0xbb407f806d026d) (w 0x11145b08b671572 0xe1209bc215046a 0x2d4414242958b5e 0xacc09b832705c2)) (q (w 0xc345b682b70572 0x275c2fe42b58936 0x3fc27e8235060b 0x1abc3e9894b0e0e) (w 0x6410782b50ea6 0xae4159801503be 0x104186881d056e 0x5424a8b6d042e))) (q (q (w 0x1060b486ca8033 0xca40f588730605 0x1c3457d4169864a 0x22a2107c045000a) (w 0x52c022820f0892 0x102107c0e3028e 0x75215ac7e503ca 0xdfc46541d58752)) (q (w 0x16142c4888f0bba 0xec45b781408763 0xe8c1e583390076 0x39453f8057070a) (w 0x240c0f882950186 0x10409b832705c2 0xadc15c82b30a5a 0xad44d18b6d061a)))) (q (q (q (w 0xae4107849b03aa 0xee24a8b6d02d2 0x127400a82170032 0x8845574019802a) (w 0x23ac59489d08083 0x2ae44dd8b60826f 0xbdc4638215128e 0x85a0b4c3250652)) (q (w 0x22a215ac019082a 0x2b640a381150696 0xfdc4d5430d81c6 0xf2a1a5c43f0792) (w 0xa641a584390996 0x278c0cb899b0386 0x2ad43a241978652 0xcda1a5c74b0e82))) (q (q (w 0x2b3414683b19406 0x22ec1f087a28793 0x3f40a085850ffe 0x37426889010732) (w 0x10ea1e8c0c3051a 0x10e41e883d50996 0x7b41fb881b0792 0x237c24a831f047e)) (q (w 0xc3455182b90566 0xf2615b849b03aa 0xbec484813d16c1 0x284419b413d85c2) (w 0x4f41e4832687a3 0x2a8c159852d0696 0xadc24d819d03aa 0x125410b830d032e)))))) (q (q (q (q (q (w 0x2f1a1a5cb6d002a 0x197c1708473021a 0x1fa411083270cc6 0x7541a582150f3e) (w 0xc340cb849b033a 0x2db400a8495042e 0x126c0ce82b90212 0x125410b830d032e)) (q (w 0x6741918b6d002a 0x2db40cb82b90936 0x85c00a830d092a 0x1b41f8813c8213) (w 0xbdc10a8ab916ce 0x4f652983250652 0xd8c49f89d914ed 0x21ac239806d021a))) (q (q (w 0x12143838b6116ce 0x4f415981d51572 0x1f452981370936 0xad424a830d0212) (w 0x6400a821716da 0x6424e80148033 0x2c0407f8a5e8033 0x1b401e86691236)) (q (w 0x1f1c24d86cf0f16 0x22439087cd03be 0x1842084c7d50ea2 0xae4053413d8d6a) (w 0x85c24a8108814f 0xf2084c019002a 0xc341074105820a 0x5401d8108832f)))) (q (q (q (w 0x246c03e8a93042e 0x1f1c3a881050cd2 0x5410b8721092a 0x127400c87cd0faa) (w 0xe445134015802a 0x20e42028a29071a 0xacc5b089471666 0xee1598a548033)) (q (w 0x1a3436681830da1 0x178c3e241058d72 0x792084c6ab0e9e 0x2cb408280a7072a) (w 0x41610b8015151e 0x85c4ab801902d1 0x544668841126e 0x2db45478b2d091a))) (q (q (w 0x6600a8105042e 0x4164ab848d0be1 0x41446688690335 0x643908841151e) (w 0x123c00a8217126e 0x17bc2fe4019802a 0x1b0c27f82ed03a6 0x1b1c34686d10d92)) (q (w 0x284a082c52d0d72 0x183453741698752 0x2c4c0a3814b14c6 0x794082418381c6) (w 0x5a45b680a7072a 0x123413288410306 0x41610b8019002a 0x41436783951399))))) (q (q (q (q (w 0x210400c82170306 0x8541824105802a 0x38c0a3806501fa 0x196038859103a6) (w 0x1604260824112a9 0x299a0b4c0710b22 0x4dc0b4886b12e2 0x2d8441c84ff00ca)) (q (w 0x233401d8ab91636 0x2db42968841020a 0x85c00c848d04ca 0x56c3274019802a) (w 0x4160f2868d0cde 0x6600a848f0031 0x62074c2b701d1 0x2af200ac0150926))) (q (q (w 0x5441d8255063e 0x4de0a784448033 0xadc0b4cb5f13a2 0xbfc17e82b90307) (w 0xc9c41d8a8f0652 0x2db400380150032 0x183c311887a8033 0x2c6c4a388e50886)) (q (w 0xadc55c84851072 0x20ec1928215053a 0x6427b8937064e 0x954194419b802a) (w 0xbe454780a70306 0x6427b819b05fe 0x665b68007002a 0x13020c1c9d31329)))) (q (q (q (w 0x298c010419b8482 0x25f409b8b5e833b 0xbfc18781050472 0x2c4c192832910be) (w 0x2db400380151076 0x8d40b441378032 0x20ec19383f9020a 0x4dc15b819d0572)) (q (w 0x545b680070032 0xbfc17e816883ab 0xae415b819d03aa 0x1c00c883b026e) (w 0x226200cc01516da 0x5441d888b0332 0x7244b841378032 0x22741aa83571566))) (q (q (w 0xf3c1468291069a 0xea45338b410fae 0x1b0a0cec449141a 0xed20e4c5ef16de) (w 0xf2c06e83ef07ea 0x10144cc833907a6 0x190c2fd8b61128e 0x161c27f8ab900e2)) (q (w 0x1114083852e83ab 0x2d9c0ce83f910d6 0x191c2f581d5093e 0x2ae458d807109fe) (w 0x66441c8b610b0e 0x1264132883b1116 0x4de00a8019026e 0x3a441d888b0909)))))))) (q (q (q (q (q (q (w 0x222c0cc8484833b 0x99409b819d141a 0x6600a80190932 0xbfc16e83ef16dd) (w 0x203c10a832705c2 0x27442488b6700da 0x164403288850b02 0x2c6c0e9807109fe)) (q (w 0x161c41c8b611572 0x1234420883b119e 0x6400a8b6d000e 0x195a00cc0190926) (w 0x19635c869702a2 0x4f453088770019 0x545b680071076 0x412006c0190112))) (q (q (w 0xfe4053816910ee 0x1c41d8089001a 0x3600a801916da 0x841d6843d03b1) (w 0x29c082408981c6 0x2db40038089026f 0x4f600a800d0032 0x4f403e887702d1)) (q (w 0x3404483f9014e 0x6441d8b6d000e 0x123c00c849d002a 0x67c58940078032) (w 0x6606e88a4801b 0x1bba044c9b51151 0x6e209ec85b0a6e 0xe8c26841698236)))) (q (q (q (w 0x93c1d784d4833b 0xed419a8a2e8373 0x4740b441d5879e 0x76614e829282d3) (w 0x20604083f1023d 0x21d408fc0530275 0x21d2040c08103bf 0xf9c1e741e59242)) (q (w 0x24ca040c08101ca 0x26144708003153e 0x49a10bc081041f 0x3941e980230296) (w 0x51a040c081042e 0x85e0f2808101be 0xf3c1e983a1142d 0x83c10bc21701ca))) (q (q (w 0x1b0c200877e841f 0x8c54c824f8bfe 0x83c07283d30692 0x2060018081042e) (w 0x83e36384010f05 0x85e36584010f0d 0x9563d083ff0d8d 0xa463d583ff0da1)) (q (w 0xa4e3d283fd0f0d 0x2a5215ac3fd0cbd 0x248443a84a1163e 0xc3649084a0860b) (w 0xc34419811d1155 0x6e44908875060a 0x77c24b808104ca 0x26ac56783368373))))) (q (q (q (q (w 0x135414683ef07da 0xc161d483cf0752 0xc362f9840111dd 0xc3e36884010f19) (w 0xcdc4b181190419 0x5cc1b583ef07da 0xc1413280810892 0x47c47041198372)) (q (w 0x17cc1ff86ee8373 0x1e941ff86ca841b 0x676275819c860b 0xc8e1328497049d) (w 0x38c12781bd10c1 0x38c19181190372 0x15f2191c1190372 0xe8c1e7434989ce))) (q (q (w 0x6e4191834b90c2 0xeb404443558232 0x20419181b9079e 0x22608c8355049e) (w 0xfaa08cc1e511c1 0xe941e741b98766 0x27d425e432392ba 0x18c43f1863f1332)) (q (w 0x24841864355880a 0x6608c80190102 0xc363d183ff0d91 0x20410680dd0645) (w 0x6608c8019049e 0x1e2206ec35513d9 0x10043c2420d8802 0x83436643238d92)))) (q (q (q (w 0xd561d08992841b 0x25a206ec4d901b9 0x374476835787da 0xc3c1918089041a) (w 0x464107821707de 0xe14082436b9242 0x35c1f883ed0743 0x6424c800914fa)) (q (w 0x464040836b0112 0x93c1a088648033 0xdae04481190032 0xe963d383ff0d99) (w 0x239c1b580dd0521 0xe9418282550232 0xdae00c830d0112 0x13e21d7c4f310c1))) (q (q (w 0xdac2be83af078a 0x6408c824f0682 0x6412784970112 0xa6c06882ce8033) (w 0x5dc0b681710542 0x246400c40d182f6 0x38c0b481468233 0x20cc4b5801882db)) (q (w 0x6e20b8c0810232 0x20cc08e81710092 0x6404480810232 0x46600c808102da) (w 0x620b6ca25072d 0x245c00c411f823e 0x2bc041886682e3 0x38c04088a902e2)))))) (q (q (q (q (w 0x38c0d38019023e 0x245a041c019023e 0x38c1e781d50162 0x6408c8083130a) (w 0x124400cc0810112 0x1e32044c1df0107 0x1d0208cc7ab07fa 0x25e208fc69d1482)) (q (w 0x224041824f06aa 0xf4a0b8c0190722 0xe441a6817101c6 0x20400c80830112) (w 0x1c52041c49b0033 0x196a044c71107fa 0x103408f4171856a 0x2c4022890a823f))) (q (q (w 0x1a820d3c1470296 0x193a0dcc69d07fa 0x93a0eac65b0802 0xc8a0efc38d0dc2) (w 0x236c110891d092a 0x289424e820d11da 0xe1419b81d50da6 0x85c1f783ed061e)) (q (w 0x77c00c8875049e 0x2040d340838106 0x69e07183cf0106 0x127409d8a610c21) (w 0x6402980811232 0x69c4c240818106 0x6424d80830102 0x1adc200872a8033)))) (q (q (q (w 0x61421f40818032 0x6400040838882 0x1adc1ff872e834f 0x20c28840198032) (w 0x18dc2da86270512 0xf4c4f680c30c76 0x15442478343042e 0xc8c040855b0abe)) (q (w 0x48a041c30f09b2 0xab41538967112a 0xfb419b835b053a 0x834207808283ab) (w 0x24a446d4083892a 0x144431684990b6a 0x83c06e84430646 0x23b426c81d50106))) (w 0x15444118a250186 0x204106855b0abe 0x25e410b83ef061e 0x20649083ed066e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753270),(3,1116998822741934174),(5,98967590600843),(6,118209782210623),(7,657604719695413264),(8,12765628834200219508767),(9,16980582643),(10,9298276011972355948638),(11,11585037196439035723823),(12,119857371406390),(13,1085473625350594713),(16,5132051341126447458197046213992594),(19,14430126215),(23,824251650810232977),(29,106115154485405),(30,37783101309035418944151566),(32,174244844984060353282319129863440916684814),(38,111611101716619),(41,12953313375),(42,136355683942519),(44,2596450522303779392809962672668686),(45,2039865),(46,12322888963681947885575),(50,86871888756794),(51,1134990677302829085),(52,963876435009052784),(56,516155),(62,106115154387089),(64,1089991520776601695),(67,927837191354318991),(68,981897980142149678),(70,23021416409799551443590725019724396808876212076600),(71,11275460745),(76,12952510521),(77,1089998668676251814),(78,8486484144393913065499),(79,103916131229862),(81,7822248248550802792584),(82,12080865429),(83,968380035038937241),(84,85222285762590),(86,1089990971021230278),(92,108203214805083494590242854),(99,136905573802137),(100,109411771653779054783848495),(104,74960485190077466081837190),(110,532352000289206517292780544095),(116,1089977224978096297),(129,981872140411322506),(130,86871888822416),(132,777499493317084354466787221535),(133,1974429),(140,1135026966690234463),(143,940906974040069940463623184462),(144,119857371906203),(145,12885680192),(147,119857371897991),(155,7932969247039108120720),(156,824258248148459656),(157,1753280),(158,981864992377716859),(159,14362583185),(161,12215238719),(162,75264524470952838343073969),(166,118208171499662),(179,1914100217960824936),(180,8080642278820653785222),(181,37783396502000237560561704),(182,9298280542513844043920),(183,94018043199622),(184,981897978128883728),(185,124804368777350),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(193,8486331036855090684078),(201,8966153565948933161160),(203,1094501717473943711),(204,106115154436265),(205,94907281256061970101428255),(206,1139544310817661106),(207,118209916428351),(208,1035927981531660455),(209,15771353134),(210,55919534564749182701256838),(211,1753183),(213,981872140411388050),(214,1139528366422466728),(215,133605361377430),(216,113652604392413826535792681),(217,16980295825),(220,981897978934190108),(221,981897978665754648),(222,16309305557),(227,16712106153),(228,981871590654828571),(235,10994736881380184383498),(236,824256598410469415),(237,95669055742111),(239,16174530655),(241,138554170359931),(242,120410885832799),(244,71032730812578760806736010),(249,9297861642867312123931),(250,7121240444704224657556),(254,1134993977985957913),(256,133055537717371),(261,819754099772031030),(264,12416393279),(265,55012618834602977765089422),(268,4505254168279410255556399132841752717999538210),(269,16174006318),(270,8458366497383761163935109255495706),(273,123616834470152191827386402),(274,13208413748962376736809),(289,6789158507985086054534),(290,1089956879381291033),(293,11289920813158069854226),(294,11585361491348481859613),(295,119860593147999),(296,100067639189650),(297,133053122248883),(298,1035947771666677855),(302,122105824769582096451960866),(306,15705358563),(307,16443400371),(315,138554707230843),(316,309520977762821076142776508458),(317,91281020652813374028300302),(318,1116992773347090489),(319,1116998270905163831),(320,98967590625448),(321,133056612221051),(322,1089956881932107807),(323,316949526095008244352936173582),(327,1080950779503910929),(328,1135026963469008991),(329,1080983771161690207),(330,14429634705),(337,4612194984013515423791),(340,69521167673662057521266822),(343,34714232176002165848896478907217168253624582111266),(344,8043708243427744768027),(350,7464236255727811446923160220729378),(360,16913219707),(364,11585104750433446281258),(365,11585104750433446281242),(366,11585104750433446215706),(367,11585104749883086422042),(378,95663820357678),(386,1080983767940464735),(389,10603733055),(390,1053962170176192607),(392,1116992773615968284),(405,14362992705),(407,136905372786872),(408,29922832695026112912244742),(409,14942313105852063088706),(414,810742502202146832),(415,194620672491619),(416,1089990971021189321),(419,127008023134415),(420,9187573055373639852232),(421,133605092876438),(424,139104932995265),(427,138555177189595),(431,2028466290842674116885172300431366),(434,316950432973840415855403941948),(436,139104932765880),(439,1117021362126258219),(442,14430044295),(443,38689869402176441069002778),(444,16711844024),(445,856755460424070414299082383434),(448,1761487),(449,113812809441430),(450,1736849),(451,136901547139241),(452,136905573867689),(461,7017998479299016757760075512365062),(462,136902151168176),(463,194621209395299),(464,116558837022872),(466,1089990967195222111),(467,104877783118695159373676558),(469,87421510361227),(472,127008023150742),(477,8929151952371149299727),(481,174244844882626021134427897846970234052622),(488,127008023150802),(494,117108257243272),(498,9298212923638247186507),(515,11806479192865622130736),(516,869296443176206390),(518,8855491110951476633678),(520,1116971880478384153),(521,101717040849042),(529,136903493353653),(532,13208413749512468447302),(546,810742502202245148),(547,1657393389933232205),(548,133605092679827),(549,247607957310063223079140941863),(552,133056343490679),(555,136904701386921),(557,13577348635934797389872),(558,133056343752823),(561,573075883791680385716032233651719182409766),(571,1117019162029252638),(574,716158662482206859),(577,277331515939597768003812868140),(578,1080962878159519856),(579,1139544861915488429),(595,539769061058762446553242501160),(601,132507057529020),(602,134703127953589),(607,122407096840672632358789126),(609,32342381646398029476257823),(611,106114617548957),(621,905332938857717910),(625,105561371598912),(634,12802616916634397212780),(635,9335169527061300125869),(644,98967926169768),(655,8929043885775195013239),(657,316948317316762585062955171887),(659,11437499272096421175318),(663,1558304301049831450),(666,264937908971150434294726705166),(672,37783285803524145237442608),(688,15643415502336132104254),(695,1089971175985963038),(696,886400735683243987683269599279),(697,14942159955973048975366),(698,14315123789751604543522),(699,15089887040847405711394),(700,2596450523211359444465491267534904),(702,1121530463741853896),(703,10588710347877613092878),(704,3547451),(705,37783396492988639521259576),(710,73450582451812417672675496),(712,15938563407515484930110),(713,3187043),(714,96217939001483),(717,11031603344631304355874),(718,316949526648410586357713846298),(721,7626800101776548883697804599836728),(723,316946806048663480548278452238),(724,3186995),(725,38689980141204722456059966),(726,1139535513248047272),(728,1117012566570098778),(729,9335151511563211907253),(730,3547447),(731,13356005721448725102666),(732,10671513742),(736,7600923318221502128187),(737,11437499272096421175334),(741,3547457),(742,2596450522303779392823708514402326),(743,127008022716551),(744,896342341883292443312474710090),(745,15052993570294320398402),(746,330775730830688038633191091496198011838490),(748,3023183),(750,3481935),(751,3514703),(755,3948044634570608992298),(757,3514715),(759,711654509138894875),(764,16645005501),(765,3449191),(766,316949526648410569313739948058),(768,3383659),(769,2973999),(771,2974031),(773,87421241925767),(778,3481969),(779,111225898316026438285271081),(781,8966104026349407781003),(782,166077403523400067532851748251877536776230),(783,3449203),(784,136904835915988),(787,3449209),(788,118209782210714),(791,1035908187906162790),(800,316950433490457350055968620606),(801,15495841549746455691326),(802,1089951383434608754),(803,15790989454925808517182),(804,1080944184179867760),(808,1080992560945946667),(824,684627416971264024),(840,702641815480746012),(841,1089971726278901906),(857,1116972981198831736),(873,133605361377481),(874,1135043457754038391),(876,819735405792378934),(878,9150454358654328406168),(880,1974491),(881,1053922586415644778),(883,139101174407321),(885,1035925232752582790),(886,1080963428250927248),(888,136904768495799),(892,136902151110809),(896,2842959),(898,16712106185),(899,1135006073687965820),(903,139104933011657),(905,927828388549615631),(907,138555177189608),(909,2072817),(910,9335151511563211866289),(913,1135044011536949432),(975,1080943079298834479),(1003,133605361377478),(1004,1080969473349263407),(1005,1612353544764842051),(1006,1612353544764842019),(1007,14430126151),(1008,1121502422503882887),(1011,2941231),(1014,302093943871829718097587798078),(1015,15237587132714521968702),(1017,3383611),(1018,118208171548814),(1020,2474746143630839403718395256160282),(1021,3547423),(1022,91277699689437103546294314),(1023,37783101309035419011506190),(1024,12886327359),(1025,118210788794503),(1026,15705260155),(1027,12214345791),(1029,136353804632183),(1030,136354878374007),(1031,11142315338119512449038),(1032,11677474879),(1033,282280554095039643588122443794),(1034,968374535870169230),(1035,11585118278274758623261),(1036,101716839293074),(1038,16913416315),(1040,118207903088787),(1041,14430052502),(1042,1080959577744744497),(1043,138554573168833),(1044,106115087360146),(1045,851266649557827642),(1046,118208171557017),(1047,1135044011537342695),(1048,87421510426678),(1050,968361341327933576),(1051,12215107647),(1052,1035926881885814886),(1053,139101174423733),(1054,16242131067),(1055,6973580914923319853086),(1056,132504104657065),(1057,232756606400986253084579938318),(1058,3449143),(1059,11843386224801500528700),(1060,16242073755),(1061,3383643),(1062,119856968982552),(1063,2842939),(1064,3416379),(1065,1117024661198004336),(1066,1035927980054863896),(1067,1134987379708313724),(1068,864771402066083904),(1069,80273610948666),(1070,1135013221318951068),(1071,12953518253),(1072,1736911),(1073,2072783),(1074,2072776),(1075,8486326530506415587462),(1077,981883686357368922),(1078,3481903),(1079,12953518129),(1080,15348267597156779278398),(1083,139101174341777),(1084,1794248),(1087,14430150854),(1088,1117005969500332110),(1089,1049465171444646094),(1090,3547439),(1091,15975159617400802164750),(1093,139101174358189),(1095,3416445),(1096,3514655),(1097,113810125045899),(1098,106115221364872),(1100,117659825176744),(1101,14315123807345938333762),(1102,1139516820946280621),(1103,1116992773750186014),(1104,8043708236831480209423),(1105,139104933011640),(1110,1116998272918937664),(1111,6125881977415719326687508350492710),(1112,2474746143630839399212046044315670),(1113,1139547611231699122),(1115,120410952949907),(1117,3416411),(1118,138555109851265),(1119,1134993976173994014),(1120,136352327803005),(1121,1121502420356202632),(1122,136352327802993),(1123,1089975026022015142),(1125,7707939643711617773674651370242108),(1126,132504104575133),(1127,139104395731117),(1128,106115154256008),(1129,136902151168153),(1130,12684796050),(1132,133605092409491),(1134,11678236735),(1136,119861130018911),(1137,1134992872366907451),(1139,1117012564959494239),(1140,108203325499062034197168166),(1141,7121294485151041167390),(1144,118211795402899),(1147,9003105606939157643476),(1148,1116994424628682904),(1149,120407194738827),(1150,118208171581587),(1151,8486484158686758821927),(1152,56826155056903920744022156),(1153,1135011022362738844),(1155,1761430),(1158,76473745663672969002844328),(1159,9298275992726473170974),(1161,711654507393826841),(1162,10671570967),(1167,916113412504594915006008148018),(1168,1794255),(1171,136354877857850),(1173,12953493680),(1174,4178562653427602455024767401844762),(1175,3121467),(1176,118209782210702),(1178,981870490875461722),(1179,136355684073591),(1180,8929093425371095965810),(1181,316949526759176625790766268464),(1182,3481963),(1184,11585073225236054728730),(1186,3416427),(1187,1089970077414260850),(1189,1135035757279698987),(1190,1859759),(1191,747786514375139103323181146126),(1192,1711436585461702716),(1193,1080970025589129360),(1194,9298276039463032750258),(1196,9187347845151808798750),(1197,7084252354570109820987),(1200,1135044011537342665),(1201,1094495120404332698),(1202,1657393389933256752),(1203,10201325592),(1206,8486430125394150809750),(1207,2596457951153826575621999192137757),(1208,98968060395688),(1210,2028404386284037923462673126735878),(1211,12952477745),(1212,1974484),(1213,21270122686147456458421375718314721336),(1216,1058432781971808286),(1217,14429708423),(1218,119861130412127),(1220,316949526648410568763380154394),(1221,130870573684138970530070550),(1222,4969712802281476147520482667102234),(1223,9187347844052834156712),(1224,130870573684138420438614038),(1225,1035946125889749192),(1227,10671472667),(1228,13208413754460270772294),(1230,103916064104594),(1231,136902151209113),(1234,14020628948305098784828),(1235,1121531010343166133),(1237,9298276039463033012434),(1238,11677458487),(1239,316949526648410569313740013594),(1241,12886392895),(1244,136905573802167),(1246,316950432973840415854866948125),(1247,2535581007851665260734022372622370),(1248,1121529914053157077),(1249,106114684657821),(1250,12802616914984861155390),(1251,133597307232307),(1252,282281160218219458583758716934),(1253,1121523863517593781),(1255,119857237680263),(1256,810742502202261534),(1258,1121528264047370440),(1259,12953452605),(1260,12952510513),(1261,70126220951342272520593582),(1262,75264192600716640523960494),(1263,1094475326778867880),(1264,2596457948433337590067419230625852),(1265,8855306451275415355536),(1269,37783285803524145908793406),(1271,12953550897),(1273,1135044011537105097),(1275,104576584884156252025405519),(1276,118211594150041),(1277,2596457946922180315549132560752669),(1278,139101174210609),(1279,1089998118048161993),(1282,930969599633477189230127407157),(1283,118210788843673),(1284,133605830336563),(1287,1974499),(1289,1135043461848514770),(1290,118210990096519),(1292,828762947421692051),(1293,96718677800186443045756969),(1294,2596457951153826611661244591751230),(1295,981870491076804743),(1296,133055538454729),(1297,896375582879170236882296061994),(1298,138555177189577),(1300,2596450522304591288276824347000894),(1301,16443654333),(1302,28413114401664562478006298),(1304,9187532497135450030186),(1305,104878668562424443273789462),(1306,1121523863249158325),(1307,819751349247926335),(1308,2535600817311215543840439949131810),(1309,12765570287405265018909),(1310,79173092532240),(1311,114856808282398597606752316),(1313,2535600816102142132265419658395682),(1314,1638557),(1315,869296444452053046),(1316,864791194617643062),(1317,106115020226717),(1318,106114684625049),(1320,106115020071065),(1322,106115221594269),(1323,7121294492848293650486),(1324,9298248963432396005392),(1325,91278068624314179287916558),(1327,37783101309035418944249882),(1328,968374535870103697),(1330,1094498968359321746),(1331,1094498968963571890),(1333,8966135553749580955794),(1334,8043748777478558138458),(1337,106115489996969),(1338,72542670466864250772357264),(1340,968361341193633816),(1341,127008023150791),(1343,53198934853679317580349574),(1344,126035018231867612016033842),(1345,2596450522303779392819309930954790),(1346,9150620988537844391975),(1348,128107534688406),(1349,9150512881256066572303),(1355,963870386017198219),(1357,11585118260682304167978),(1358,1695901),(1360,1139547611231699126),(1361,927828394320977935),(1363,1135039056150757441),(1364,101167351849095),(1365,7600923336362504347663),(1366,8929021365024385925136),(1369,7121253958802984001682),(1371,1139547611231781052),(1372,98967590600762),(1373,819754099772031039),(1374,626472622208523650349258932401),(1375,8486321992267675230262),(1376,213862662881379),(1377,93697912912762799110152242),(1378,119858981978175),(1379,120407194804371),(1380,134156727500975),(1381,309519165923762284773838815246),(1382,9298276039463032791218),(1383,1121514518809747640),(1384,2072721),(1385,138553096478876),(1386,85765799485457),(1387,119861130453138),(1389,7121294487893108269073),(1390,136902151110825),(1391,8892199938323725557814),(1392,9335151511563211866284),(1393,109961766985758),(1394,792357796324009019919118565424),(1395,711654512695713822),(1396,1657386792259166225),(1397,599232500292500700848365093064),(1399,15643401989337891192891),(1400,7121262966551994310710),(1401,954860439459954856),(1403,716156463526002742),(1404,87421443252359),(1406,12953395353),(1407,133605830836307),(1409,1794193),(1410,87421711663243),(1415,96217938968721),(1416,14020088512500852023325),(1417,118209849516191),(1418,9150675058121249792105),(1419,133051108515864),(1421,1116991675178483832),(1424,517250467903362317518515631788385938767906),(1426,109412288162616967747461162),(1427,11585361489697134043162),(1429,12802616916634397212732),(1434,124806650757288),(1435,131956899119248),(1436,810742502202335366),(1438,930969599633477189230731780152),(1441,563012083009421360),(1442,136902151209143),(1443,8929287110394729808010),(1445,16711753912),(1446,136904835604649),(1447,10603716638),(1448,4612231017210527072316),(1451,127004197077022),(1454,9187500971938058436776),(1456,1053941280395296874),(1459,927840490828922958),(1460,11179258390605535658022),(1461,11677458478),(1462,11677712430),(1463,981870484633411611),(1465,1139547611231748280),(1467,12214329391),(1468,136905372475561),(1469,1121502422369714342),(1471,133055269232695),(1473,136355549028417),(1475,1035914785915191361),(1476,106115489980561),(1477,13825065023),(1480,123617129618052973334986786),(1481,1558357077607800863),(1485,87421711687819),(1490,1286289),(1496,136902151209141),(1497,963876435814318237),(1505,136905506693301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb404086d3066d 0x37412a408183ca 0xc340ef83050936 0x219414883a511ce) (w 0x204470824f0682 0x48c57e82428107 0xa7415682a712ce 0x20a06ec0810032)) (q (w 0x20e040824f092e 0x90430c80dd1315 0x99422184d30956 0xa441a3847304aa) (w 0xe8c1e383c50186 0xd2c1ba8863060a 0xe341c7838b10c2 0x156c2af8551061a))) (q (q (w 0x20c4738019049e 0x93c24b808111c2 0xd1c2be40198102 0x2184041c3bf078a) (w 0x7561c680dd8716 0x204470824f0032 0xf6031803c8033 0x2060ae815f0c95)) (q (w 0x77e32681610cd9 0x38430540818102 0x8361fe87a283cb 0x62107c0e1028d) (w 0x8343c2421780a6 0x93e4248146841b 0x9560ae81610c99 0x48a10bc2170245)))) (q (q (q (w 0x36c46c429180a6 0x19940b086848537 0xad612a89668543 0x6ea167ca4504a9) (w 0x8a45a141bb82c2 0xc361a283cc860b 0xc3e32b8ae90e99 0x127414982a30111)) (q (w 0xefc1798993091e 0x291419b81190372 0x14c091898510ca 0x281c0dd40898032) (w 0x2241c9835302e2 0x261400c80530246 0x7140474053841a 0x34c3fa883501ee))) (q (q (w 0x27040c940898032 0xe2c1c782ce8233 0x48e02980190522 0x259c069838307a5) (w 0x48e02980190246 0x48c148832b00a5 0x1b4c43c40538032 0x64e1a983ca8247)) (q (w 0xe141a98a070569 0x641f683f110f2 0x6ee00c829100a6 0xca419388f91205) (w 0xa441798304841b 0x25e43cb83850cba 0x1e541f7879d07da 0x14c1f881bb0d3e))))) (q (q (q (q (w 0x2e940b840538032 0x85c0ae81610372 0x259c1c2825482e3 0x259c0b883f107da) (w 0x264a0b8c0190522 0x125c02941b9877e 0x25b20b8c1710377 0x14c1e98823092a)) (q (w 0x5c400c898501a6 0x294011817a80a7 0x1141f38089079a 0x34c563814b028e) (w 0x14c0d381710032 0x12745b640198376 0x19dc0ae869680a7 0x5c628087328113))) (q (q (w 0x1f3a0d3c27f0e4d 0x1eaa0ddc5690ac6 0x85e3e4878d0a5e 0x1e8a0f9c1f30f55) (w 0x85c1f08255947e 0x9fe00c888f1176 0x8e011801f07a5 0xa46239856513f5)) (q (w 0x1d6c3b087570ed2 0xa4e00c87630d32 0x1b2434682910d95 0xa4600c86c30d7e) (w 0xa8e2b185650f99 0xad60ac81530c99 0x47e08f85650f0d 0x1e2c31885010fdd)))) (q (q (q (w 0x64151811f0e56 0x1afc2d586c8823f 0x4341f042cf8d86 0x14042d543058032) (w 0x1e2c27f87828647 0x1c9c283875e8657 0xf4c011834c8683 0x19521a3c0e3102a)) (q (w 0x203c0318a8b0a02 0x16ac1ef85ed110a 0xd5600c807106c6 0x25421b5c2f71761) (w 0x57434e437593b2 0x291414943838cf6 0xd8c2f78a2c874b 0x54c35043af8032))) (q (q (w 0x19e40a786ba8767 0x54c35343c98d32 0x55c33643d58d92 0x41c1768a2c87cf) (w 0x25ba1f4c3630032 0x1e9435085b108e6 0xfae00c82a300e2 0x11ac29782d512a1)) (q (w 0x1fbc49e85eb0c62 0x15940388aef0c8e 0x95216ac01908e6 0x1f1a1fec75b05ce) (w 0x64003817182e2 0x1e9400886ca87ff 0xdd61ba89648023 0xfea200c1d30bf9)))))) (q (q (q (q (q (w 0x6e41fd440b8232 0x1056569848f081f 0x105e00c80710ba9 0xfea20ac10b0829) (w 0x1254207441b837a 0xf540e983ae883f 0x2c9c10e43af85ce 0x11b44e383de843b)) (q (w 0x1fcc1b181d3002e 0x5e00c86011096 0x52c08a80230109 0x8721eac0d3028e) (w 0x8762e285c70fe6 0x434182884f05b9 0x109e40688708843 0x104c00280ab0551))) (q (q (w 0xf1426889b90a3a 0xb9c46542a9877e 0xb9c3b0442b8eae 0x21c445d84170a5e) (w 0xb52217c01900e2 0x1d8c3b082d586c6 0x1aa416a86a6886b 0xb541148662886f)) (q (w 0x172c13e82a1080e 0x6403882a30b22 0x3f40cb8385105a 0x41c21b83f7086a) (w 0x21c4447842b085e 0xb4420a82a300e2 0xb54364427d8032 0x223c215827d0d96)))) (q (q (q (w 0xa8c168807110e2 0x1caa13ec019082a 0x1afc3c58501032e 0xb5600c89e08543) (w 0x10ee1e583f714f5 0xb544de83990622 0xb9c0b8836308e6 0x6415188ad10a6)) (q (w 0x105413e82a1032e 0xb541cc83d0887b 0x1aec36483f705ce 0xa8421e82910d96) (w 0x9f620a82a304fa 0xa8620b842f0b81 0x204c1e2825709f5 0x904050839909a2))) (q (q (w 0xb7416d8305039e 0x172c2c0884b1436 0xb9c280863b0c62 0x1e143ab878b0856) (w 0xa8c25c87810f0e 0xebc02941cf821a 0x1b402943af8032 0xd0c1e980c30282)) (q (w 0xe6413f8585148a 0xb9c1d783f707a2 0x4d420a82d100e2 0x14a13fc019021a) (w 0x14bc2f4893d0192 0x9fc3b1876108e6 0x9f408682a1039e 0x6420a82a305a2))))) (q (q (q (q (w 0x29141a782ae8193 0x1f0c3e382e7039f 0xd8c21a86f70f5e 0xf7c2158437065a) (w 0x172c45d888f020e 0x1c42c888710542 0xd3213ec0190546 0xf4c5698347143e)) (q (w 0x454068427f81c6 0x9fc0a581470046 0x28242a140d181c6 0x13fc3af42a185b6) (w 0x18c415082e70ece 0xc142f6884b0b02 0x20340688477021a 0x26ac1cc83ad04fa))) (q (q (w 0xb440648265037a 0x19fa064c4150546 0xd0c1e980d702ae 0x65c36183b3148a) (w 0x1fbc2d884ff0f42 0x1d6c1fe87a90c62 0xa8c16880710192 0xf82064c019082a)) (q (w 0x14342e6839905a6 0xd4c4f580c30796 0x1cac52286411046 0x1e143c588cb023e) (w 0x22ec003840d0f0e 0xb441518871111e 0x105a08fc01900e2 0x296a13ec2ed020e)))) (q (q (q (w 0x17345b6805705ae 0x3f41568595160a 0x198c39986830dc6 0x16ac1f087c30f8e) (w 0x34c07083cb0732 0xe5c41183530186 0x2214003829b070a 0xa8c43888bb0b22)) (q (w 0xb3a16bc01900e2 0xd4c1e58399060a 0xfdc16b8385072e 0x22ec08f827d086e) (w 0xa8c168807110e2 0x47e00c80c9082a 0xb8430a89ef12c9 0xe641ef83650bd2))) (q (q (w 0x26f418883f707a2 0x214c239888106c6 0x1c08f83ff101a 0x32420a82a305a2) (w 0xd842db411f8032 0x89c22184a702d6 0x197c17589eb0a82 0x137c1a7839304aa)) (q (w 0x29144a2888f09c2 0x16c41f58871143a 0x1e941518071000e 0x1dfc00c87a30f52) (w 0x105416880c9023e 0x223c0e7869c8193 0x1644438827d0b96 0x1b943b5878100e2))))))) (q (q (q (q (q (q (w 0xcaa08fc01905ce 0x1d5c3c5811f092a 0x47e15182d10f0e 0x784241837106f5) (w 0x34439a82a7080e 0x137c36584950536 0x15142a1834f021a 0x1aa41738a45082e)) (q (w 0x47c23087750ec6 0x16442e5827d0192 0x177c438888f1176 0xb4420a82a30c8e) (w 0xcc20e7c01900e2 0x10a421686950322 0x1204270833b01a2 0x110c088810f0bde))) (q (q (w 0x15142a182af075a 0x286c4c986a5082e 0x1a8c347869b05ce 0x47c5698699092a) (w 0x16442e5827d0192 0x190c2fd8871111e 0x1c416884150546 0x26fa0c8c019039e)) (q (w 0x1dc43798a45069e 0x17dc1cf899883c3 0x1f6c15785770676 0x286c0f084430fba) (w 0xb5e240841900e2 0x226c112cac10449 0x1d7c522834f1472 0xb5c36f87550e4e)))) (q (q (q (w 0x11fc27084df092a 0x12e42a285430832 0x223c2c885cb08c2 0x1c432185fb10e2) (w 0x136c50343118032 0x69e14e81a701a6 0x174c44d82250aed 0x69c4bd8511077a)) (q (w 0x12543af8443088e 0x1d543938a45069e 0xba4175875d0dbe 0x118425c831105ce) (w 0x188c30780c9023e 0xa8c32185fb0fde 0x73c03882d1082a 0x3420d3c0190322))) (q (q (w 0x65e14d81a7032e 0x137c35d849505ad 0x15142a1810d09c2 0x172c23084b9082e) (w 0x17ec438888f0b22 0x69e00c80710c86 0x26ac19c84031331 0xc143af83990796)) (q (w 0x69c17386bb092a 0x73c0c883f7032e 0x21c445d80c9023e 0x105415186430bf6) (w 0x64600c807105a2 0x2b940da84bf04b9 0x19a41148ae900ba 0x125424087bf0726))))) (q (q (q (q (w 0xb9c20b85450a86 0x1f343b386ad148a 0x64438187790f6a 0x172c44785df0c1e) (w 0x21c432387ef04fa 0xa8c16880710b22 0x6420a80c9023e 0x3440a98980823f)) (q (w 0x2034352875f075a 0x13fc56984951326 0x1eea0c8c0c9023e 0x6410e4197892a) (w 0xf3c06b8b86834f 0x18c442583e10732 0x1dc43d68071055e 0x1d7c00c810d0de6))) (q (q (w 0xd3c4c0810d034e 0x20342248a4501a2 0x65c15182d1092a 0x32408f84ff0322) (w 0x12543af4191882a 0x47c27f819105ce 0x54c36741918192 0x264c40683ad01a2)) (q (w 0x47c56984950d5a 0x65e0c887670192 0xf3c06b81570d11 0x4bc11681f6839f) (w 0xd1458d886711aa 0xf4c01780f50272 0x19a434480d70062 0xb6c120815902ae)))) (q (q (q (w 0x10842f681cb0b02 0x29140e78399060a 0x11c4173810d0892 0xf841cc81ce805f) (w 0xbc2a286311096 0x112406886cf021a 0xb9c0cb8495101a 0xb4408f81910ece)) (q (w 0x6406484150546 0x324569841e805f 0xab41eb85788063 0x34c1af868509be) (w 0xf841ef86cb021e 0xf2c02e8399060a 0xd3c41183530cca 0x1eec39a8337070a))) (q (q (w 0x22ec3c386fb0f62 0x1c432385df10e2 0x110c3ee411f8032 0x6a419981e102ea) (w 0x106424084e109be 0x150c59a832d06e2 0xb8417d83df0a8a 0xf2c4aa86dd0732)) (q (w 0xd3c1a9895307aa 0x20a424c8a45070a 0xfdc15180070536 0xeb412841398032) (w 0x137c50281748323 0x15cc1af8481044e 0x110c02e84ab0962 0x1adc3278111021e)))))) (q (q (q (q (q (w 0x1b1c35f86bd0d62 0xc141f083df0d8a 0xe4c1a983cb0732 0x47c09c8a45069e) (w 0x177c30786230bf6 0x1fbc32188bb111e 0xfdc24a88710c8e 0x32416880710062)) (q (w 0x1054151802f000e 0x884143405d8032 0x52402b849916da 0xc141f086cf01fa) (w 0xd4c33483cb0732 0x1f343df87390726 0xc402e88bb148a 0x1c24a880d10e2))) (q (q (w 0x105415182d100e2 0xbe00c802f0192 0xc6155818b0511 0x22bc1c981b90709) (w 0x1c424c8b6d031e 0x103a02ec0190f42 0x8840d1410f95a6 0x29141c9865f0962)) (q (w 0x12543d08443021e 0x1e943f7860f0f52 0x641688071082a 0xbc20a82a30192) (w 0x1ea424a87a109fe 0x1462017c0c9005e 0x135c064c3f70c42 0x10d421b82e70a86)))) (q (q (q (w 0x21c413e888f0856 0xbc20a82d100e2 0x15f2088c4950032 0xb9c4d2411f8e0a) (w 0xb4456986990afa 0xf8416985cc8273 0x38c17383990e4e 0x150c14e83cb0186)) (q (w 0x135c5a583531046 0x21c444788bb023e 0x1c120c5c01900e2 0x21c4447854309ae) (w 0x64a0cbc01900e2 0x1aec0d4c3050732 0x29140c5819705ce 0x223c45d827d0272))) (q (q (w 0x6403882d110e2 0x13a441689008273 0x105408881388317 0x24b43c24111805e) (w 0x19441f441398f0e 0x2b920cbc7c30d52 0x4e40cb821f00b6 0x18c202dc2e7034e)) (q (w 0x1a9c3548951002e 0xb9c02d81070562 0xb445698495074a 0xd0c26289dc802f) (w 0x32452283d108aa 0x5c09cc3f700b7 0xbc20a849d16da 0xd4c52240178032))))) (q (q (q (q (w 0x69e071827f07a6 0x72e3c185070e55 0x73e3dc85070e65 0x18c442583df06c6) (w 0xe6408f84d70a86 0x1054168826514ca 0xbc14d81a70396 0x78600c8111002e)) (q (w 0x1054569834907f5 0x876017801703ef 0xd740c5804308dd 0xf7c180848b022a) (w 0xb2c425817d02ee 0x3843188399098a 0x208c2a183cb140e 0x135c2748b4b06a6))) (q (q (w 0x78410e8a45023e 0xa6c0d3841505a2 0x78600c8017005e 0x69c0f082e70681) (w 0x44600b81110536 0xe6426b8b2b0609 0x2b4c14889930afa 0x90457f41e185a2)) (q (w 0x160442582db060a 0x1afc31d8631021a 0x18c4150421d8856 0x8962f6884b0b02) (w 0x463658011021a 0x1354116c0ab1031 0x4212ec3cf159e 0x894182401185aa)))) (q (q (q (w 0xe6400886c9021a 0x784522821d04ba 0x5c20a82d104ca 0x6a2008c111005e) (w 0x135c2a186311096 0x264c4c6857c8353 0x641688ad30bde 0x2b9414e8b4a83c3)) (q (w 0x1b2c24c8b6d043e 0x212c0c98399060a 0x150c31d86310b96 0x64522870509ae) (w 0xd640d48518843b 0x784522821d0d76 0x5c20a82d10022 0x14ba008c111005e))) (q (q (w 0x208a00bc47309ea 0x2aac0d4c1410186 0x17b43fd849916da 0x1aec086807107c2) (w 0x1d840c983990032 0xd6428c84d7002e 0x1aec34c810d148a 0xb9c17687570ec6)) (q (w 0x105416881110022 0x79c0ed4011805e 0x1d8a088c4990316 0x440c5c5650ace) (w 0x10c428c4011882a 0xfea0edc3c5037a 0x16e24e81db00b6 0x87656982a907f5)))))))) (q (q (q (q (q (q (q (w 0x11bc04280430221 0xd8c0a481cf0932 0xf7c0e580fd06ba 0x1c442587ef07c2) (w 0x10e00c84c50732 0x131c51884730909 0x7d2088c2c70942 0x2bcc0bc81cb822a)) (q (w 0xb8419381110932 0x10c31885430a7e 0xb241e580e1017e 0xd4c41184d7058e) (w 0x291408f83851696 0x69c10e83f706d6 0x1054168882700b6 0x10e01780110536))) (q (q (w 0x4e401781db07f5 0x133202dc02f093a 0x133a088c5190866 0x17b420185810336) (w 0x4341b1852f0986 0x133c16181908337 0x73e4dc851d099a 0x1a7435480170d4d)) (q (w 0xb442f781e105da 0x76e0368b6c802f 0x49c3f081f51385 0xb241d680e7017e) (w 0x2d2c12e88230576 0x135c2748017148a 0x4413281bd039e 0x105402d8043005e)))) (q (q (q (w 0x4402d821c802f 0xbec48041e1805e 0xc09387e103d2 0xf2c1d684c501ce) (w 0xd4c41182bb0592 0x13a40f08a451696 0x4420a8017023e 0x5e02d8043005e)) (q (w 0x10e163838715b9 0x65a093c49d0271 0x12745b68127092a 0x5c2b28787005e) (w 0x192209cc019082a 0xbec07083270396 0x1a141d680bf051e 0xb2433283cb090a))) (q (q (w 0xe141a98823058e 0x13a410e8a451696 0x159409c811f078a 0xbc20a8011002e) (w 0xf1408883ca8023 0x16c0fb4017877e 0x211c57240bf805e 0x146414e822909ae)) (q (w 0xe141ac8b4b0cbe 0xb4405f83f7148a 0x10543d28565005e 0x2fe008875b05ce) (w 0x1e8c144818f0345 0x141c2c88a1d0b6a 0x1bc4061829d0e5e 0x29141ac88231696))))) (q (q (q (q (w 0x1e8408f84d7043a 0x1594168807100b6 0x2fc20a80110f4a 0x14a008c019005e) (w 0x1f241b18a2d1296 0x1eac24a81f311c6 0xbe00c80110f1a 0x14e2d584950f91)) (q (w 0x38c34581570da1 0x1b54029405b81ae 0x148424e89da80a7 0x14c0648455098a) (w 0xd0c1cc83d300b6 0xbc1fb8a4507a2 0x15b43d5878d00e2 0x1da420a80110f9e))) (q (q (w 0x1a2a017c10f0022 0xd4c3358a0702c2 0xbc52283f7070a 0x19aa02dc0110ed2) (w 0x16c368838502b2 0x443b4802f07ee 0x11b4201841a805f 0x252c1b185e9127a)) (q (w 0x12540f987c9042e 0x2db43d5878d05a2 0x14a02dc019093a 0xe642b48019000e) (w 0xfdc09383d10faa 0x1f3c3d5807100b6 0xbc008878d082a 0x16e0dd87d480a7)))) (q (q (q (w 0x8842628287023e 0x128402b804908de 0x1654582804716da 0x209c39d8857022a) (w 0x1f3c16881a701c2 0xe1433588230f82 0xd4c1e583ad07ee 0xc12023c019148a)) (q (w 0x1b440868061074e 0xf2c0618399008e 0xe141a988230cd6 0x1c408783f7148a) (w 0x1eac3c6841505a2 0x64029802f0022 0xbe0a983e68023 0x2b72023c9f70d91))) (q (q (w 0x18c1434053845e 0x3261b185b6817f 0x1a9a087c3830ead 0x6403885ab1476) (w 0x6403888711176 0x4e638d80108223 0x65e2d8835502e1 0x1e9432f844315d1)) (q (w 0x183c3d4875b0f42 0x201403887ef0222 0x57c32f41a38032 0x4443ad86a10377) (w 0x20143ec8197100a 0x127440681a2832f 0x43c0cbc19716da 0x208c1e580e30732)))))) (q (q (q (q (q (w 0x43e00c838506a6 0x43c0d1c353140d 0xfe443283f50272 0xe4c082410f8022) (w 0x1afc0ac865a8397 0x35c1cc81970eae 0xe4c1a988230796 0x219408781390396)) (q (w 0x43e00c801107f2 0x65e4628b830ec5 0x44432810f0722 0x299405584d4821f) (w 0xc1402341cb879e 0x1f7c47440478032 0x1c9c51d818f0732 0x1d7c3b386990ec6))) (q (q (w 0x39450a41e18032 0x7a629b830481cb 0x17ec51d81df03c1 0x203432386430bd6) (w 0x68c24c80e316da 0xcd41c2853700e2 0xd4c1e583991046 0x22ec21341df8032)) (q (w 0x17bc08283e101ae 0x208c1e5839903be 0x219419a838506a6 0x44038848d092a) (w 0xfe400c8537021e 0x12340cb41df8022 0x1a841c281ba832f 0x77c3ad83f507f2)))) (q (q (q (w 0x4c008810f032e 0x66c365410f8022 0x65e3d287870f86 0x9420ddc8650021) (w 0x3361e784d1019a 0xac43c288810801 0x179a0efc019100a 0x4441ff81e183a6)) (q (w 0x197c45080408223 0x4443d187a50b62 0x64402807103be 0x1e2c2b487868083) (w 0x1f1c2b487c283bf 0x1ea42b487a483eb 0x77c0fa81e103ef 0xb842018b6d0082))) (q (q (w 0x1b741cc84cf1592 0xd4c07183cb04a2 0xa6c0d181ab070a 0x10600c83350b66) (w 0x99456481910999 0x2ac0734191893a 0xf3c01384d1019a 0xf8444089c4804f)) (q (w 0x6403885ef0222 0x2dbc0368058819b 0x3343bf86c30b62 0x16600c880500e2) (w 0x7d43d4819b0d9d 0x30c02c856903be 0x100c132834307a6 0xe641d68251099e))))) (q (q (q (q (w 0x6445b68197004e 0x992013c0190b66 0xcd4266805987a2 0x16044eb82da819b) (w 0x39e2f780470bda 0x2b2420181e116d9 0x39a088c019099e 0x90416d82e10e3a)) (q (w 0x11c2f685810222 0x3341cc81f70bde 0x9c00381df03ea 0x4409c81bb0082) (w 0x9e00c810f100a 0xbfc2a582ff0965 0x1060138011021e 0x9c17f871d064d))) (q (q (w 0x9e008810f0082 0x1060d580d30db9 0x43c14d81ab01c6 0x4401384ed0bf2) (w 0x16602c81ca819b 0x12745b6806d06f9 0x2034440889f06c6 0x22ec2ee887107fe)) (q (w 0x1c42f783e10bd2 0x54432f40e78032 0x1a8436183930223 0x1b2a073c80501ce) (w 0x3a0cbc6cf0ad2 0x2bf4005844502a2 0x76c36e888b1006 0x65c1c2835306fa)))) (q (q (q (w 0x11c1b185e90bba 0x39c0ef81f503ee 0x201402c8399075a 0x29c1d0400f8032) (w 0x4e406681bb001e 0x13b42fc84eb021e 0x441fc8011004e 0x1934110893a801f)) (q (w 0x28ec04e86ad0d52 0x14dc32385eb07c2 0x2da2013c01900e2 0x1e8402e8443031e) (w 0x20343d487a50e5e 0x28ec1568a32808f 0x1aa439a8685031e 0x203403887cd0f76))) (q (q (w 0x221c2f6405d8032 0x19a45458a3b0442 0x1742b486ad150a 0x133c2018047004e) (w 0xf2c02083990a8e 0xe141a980c312a6 0x20345b681ab1052 0xa6c24a84990346)) (q (w 0x123443283f500e2 0x64008810f001e 0x14dc2f7859c804f 0x1a82020c01900e2) (w 0xe6402086c30222 0x1061c9880d0326 0x11e3df85690f75 0x5042c485dd06fd))))))) (q (q (q (q (q (q (w 0xf3c1e580c30672 0x6a202ec01900e2 0xe640f485ed0ff6 0x7dc0cb85ef00ba) (w 0xe4c551804103be 0x1c44328027092a 0x3c246849916da 0x441fc80190022)) (q (w 0xe4c0108136804f 0x112424683f910ca 0x43c0078499004e 0x21fc19b400f8022) (w 0x121c13284550866 0x71c0e782c3166a 0x3c27288a30a32 0x642007c011021e))) (q (q (w 0x13941a885b31372 0x1f542b587688023 0x100c06440219182 0xbc489866e804f) (w 0x135c2e8402f8792 0x21c450e85ab128a 0x9c266404186c6 0x6402040278732)) (q (w 0xf2c21c8a128083 0xa8c02d405d877e 0x103c02e83fa80b7 0x2b4c205405d95a6) (w 0x5c1a4409d80ba 0x174569809d07f6 0x5aa02ec10b002f 0x18c4064853f0c2e)))) (q (q (q (w 0x17a44258615127a 0xd8c16a83df05e2 0x10ea04ec01908e6 0x1d343a8809d0732) (w 0x1d043a587530e7a 0x5c0078021083a 0x5c093805d03c6 0x10204ec00f0e8a)) (q (w 0x2db43928b770a02 0x1d2c3a9874d0ea2 0x127400c805b0e82 0x17400c805b000e) (w 0x1d1404e800f03c6 0x10600b8127001e 0x110c1ef81670bd1 0x1d443a4836308e6))) (q (q (w 0x1d043a587530e9a 0x26ac1cc801900b6 0x1740208265037a 0x3c3a2800f03c6) (w 0x104c1468a88813b 0x135c267851d0a32 0xf7c42586310a7e 0x291412e8399075a)) (q (w 0xd8c23985650032 0x1d043a587530e9a 0x2a9c3b440a784ca 0x17405340cd8316) (w 0x274007801703c6 0x10600787450082 0x116c11184470ba5 0x97c26f853d0886))))) (q (q (q (q (w 0x125415785a30e92 0x223c2e2860f0c46 0x140415388710fde 0x1d1c36d8725100e) (w 0x1d4c3a885630e7e 0x10202ec0190e9a 0x42c02e409d8932 0x176522834f0e7a)) (q (w 0x166a053c4950081 0xbc417781d70312 0x21b41578205040e 0x1584389888f0b8a) (w 0x249c06888710fde 0x1d3410f80a70e92 0x112442d80390722 0x29141a7805d01ca))) (q (q (w 0x1b6c0208461002e 0x158c168873f0e8e 0x1cf45b687530ea2 0x6404e8801001e) (w 0x1e7c05f874880bb 0xe4424a87250cae 0x5c52280070726 0x158c16887410082)) (q (w 0x2db400787530ea2 0x17604e805d0032 0x195a04ec2a708c5 0x195a053c38502b2) (w 0x87c14380630726 0x12645b683910e9a 0x1c943a0873d0ace 0x1e7c05f40d18032)))) (q (q (q (w 0xb1c55c84c716da 0x47c5a5856509d2 0xe4c4bc86570e9a 0xb443a4872501a2) (w 0x10400787410ea6 0x5c522812707ee 0x1cf2020c05d0032 0x69c35c83f7014e)) (q (w 0x1042248017024e 0x1bc2053c00f00ba 0x291402080a706b2 0xc8a00bc05d002e) (w 0x26cc00987510ad6 0x1d2c39287450e7a 0x4e1fa80590732 0x20dc10a819f0651))) (q (q (w 0x15a422185ab0962 0x127424987490e9a 0xdf2020c7250a02 0x6432b8b6d00c6) (w 0x44020875080bb 0x1774009839300ba 0xd8c1ef85e90c2a 0x1643a588050732)) (q (w 0x6443283f50e8a 0x4e0a986b88023 0x2743098393061d 0x63c246874d0886) (w 0x12645b684950e92 0x1c943a8856b0a02 0x219438780190e7a 0x3c00b87410022)))))) (q (q (q (q (q (w 0x15a422185a68083 0x1d44246874d0f3e 0x3c3a0865700c6 0x16600c849916da) (w 0x228c1c4848716b9 0x63c02c84e51542 0x2db44d684950e92 0x4402084990726)) (q (w 0x1c943a0801710ca 0x1b72008c019001e 0x2cd4486404192a6 0xe4c0d1806480b3) (w 0x5c39e88650112 0x17600b83f9001e 0x1c2b4871b0e99 0x17400b80190ea2))) (q (q (w 0x172007c00f0022 0x4400784e51372 0xad4573400f802e 0x5e12783ce8023) (w 0x3c4c981b915d5 0x140428287d080bb 0x1cdc27e873880cb 0x24bc40b409d80ca)) (q (w 0x27fc52240a79622 0x34600c8140817f 0xf82072c01907c5 0x641be40e78032) (w 0x44600c837e821f 0x173208fc0190b05 0x643f741278032 0x4e600c8590826f)))) (q (q (q (w 0x21c20a0c0190c85 0x6432341678032 0x62600c856082d7 0xbd20c5c0191311) (w 0x6451d41918032 0x69e00c89ea8337 0x1fb20d4c0191451 0x6442141bb8032)) (q (w 0x73e00c86408397 0x2d420ebc01916d9 0x644d741db8032 0x78e00c8a2c83c3) (w 0x15020f4c0190a45 0x6454142178032 0x88e00c8286843b 0xdda112c0190bf9))) (q (q (w 0x6404642298032 0x93e00c8a1c811b 0x86a128c0190785 0x64003421b8032) (w 0x5600c8014800f 0x17200cc0191275 0xdac4a3405d90f2 0x108a12ecb79119a)) (q (w 0xe541dd425f8586 0x3f448a86cc84ff 0x211416e81090512 0x8242cf85a110a2) (w 0x1cdc3a7818f03a6 0xc9c14e82bb05c2 0x153c2a6825d0652 0x1ef424687c50aa6))))) (q (q (q (q (w 0x9fc1a887d3091e 0x12dc24884930e3e 0x159c38d87d284bb 0x1e7212ec25d0eca) (w 0x163213fc7590ace 0x1962143c8f709d2 0x41c0f1428d82aa 0x25e408c827e83c7)) (q (w 0x46612e8391071a 0x139428c845910c9 0xa1c46683fa851f 0x283c0de8879001e) (w 0x4645bc83910922 0x1c1a0dec25d051e 0xb0c12ec4850aca 0x55c3434287858e))) (q (q (w 0x9cc24d8450851f 0xa6e138851e8523 0x115c37c8325046a 0xb2428e827308a2) (w 0x115c0fc89e300ca 0x114403282c9065e 0x8ac14d42a184e6 0x114422b86f9064a)) (q (w 0x194164851d04e6 0xa6e2ae82a10322 0x2882150c3bf0761 0xa9e43282a387de) (w 0x51c05880450c89 0x173c06989f90296 0xaa65bf827308a2 0x199c155cba50d55)))) (q (q (q (w 0x15bc0ac81530563 0x9cc14d87650552 0x2fe1f880be8537 0x1a1c19b83f70489) (w 0x2894139856f0536 0x9165bf82a700ca 0x14411a806f0129 0x97c06d851f0c8a)) (q (w 0xcdc1cb8295006e 0x11442e7804313fe 0x91414d829104e6 0xd5a01bc06516fe) (w 0x74c0e54245854e 0x2fc355429186c6 0xda15ac15d0553 0xad43b284a3048a))) (q (q (w 0x9cc228829b0d0e 0x1f2a01bc06516fe 0x9cc2288037091e 0x123c153845c806f) (w 0xe340dc897880cb 0x11740328961048b 0x1e6406e8065891e 0x1e640a982a88537)) (q (w 0xec14242a78d9a 0xdc39b876511a6 0x251a142c6cd054e 0x1f45a2832903d6) (w 0x55433342a98576 0x234c34382850552 0xdc39b82a70eca 0x3a422f42858d9a))))))))) (q (q (q (q (q (q (q (q (w 0x19437882bb1696 0x1cda074c0370e6e 0x199a153c037168a 0xa9c13882a904a2) (w 0x1104074871f00da 0x15742a786f11372 0x1f2c01b87370aaa 0xa6c3c486cd00ca)) (q (w 0xa3a074c2850f7a 0xf041bc4251857e 0xa6c28e85211106 0x1d94128828508ba) (w 0xdc39b86cd01d2 0x2c4014869281d3 0xf044308347069a 0xf4c03288230afa))) (q (q (w 0xdc39b80e3079e 0xf3a014c45d01d2 0x1cdc07180658542 0x1e6401480e9006e) (w 0x1cdc07180168053 0x5e0148055006e 0x24dc032c0d700c9 0xdc39b802900aa)) (q (w 0x5c0ab86cc80ab 0x1c3b280550d0e 0xa401b87370a9e 0x51c0898644802f) (w 0xc72014c47d15f2 0x15cc0ba829f05c6 0x61c0c681cd03a2 0x172c4428207040a)))) (q (q (q (w 0x34c3cc4037860e 0x33c065864480ab 0xb1416089468197 0x3443fd813881c7) (w 0xdac029894681d3 0x12543de4113898e 0x81c2588111084a 0x1e2433382210776)) (q (w 0x2c5405f879882eb 0xfe43e985650962 0xc9c1708b20839b 0x1f440e68215044e) (w 0x1f140ba81910226 0x2214307863106ea 0x5ac09c81370bbe 0x199c00b86ff0eee))) (q (q (w 0x29141a783f104ee 0x44e1fc87d30aca 0x44c0e6c0710e9d 0x2914085838b0f96) (w 0x12542be4113974a 0x183c31883750f8a 0xe4c00b81cd026e 0xfb410083c50946)) (q (w 0x1aac0ad8667070a 0x28e20e8c6870226 0x12ac07783d90062 0x1ef458a808d0a22) (w 0x14e425186ff0eee 0x4e42da87d1055a 0x5c09b86230c1e 0x18c41ba87c5092a))))) (q (q (q (q (w 0x1cdc0e681370c1e 0xfb410081d1000e 0x56c3338385002e 0xc634381130d56) (w 0x1aac0ad8ad10ccd 0xc43e986870226 0x159456887d28063 0x56c3338031011b)) (q (w 0xc634381130d56 0xc40e8c3950f95 0x44c355815b0cce 0x112c10340318d0e) (w 0x4e40f08225110a 0x5c3bb87b30776 0x3dc06782428227 0x16d40fd8288819f))) (q (q (w 0x1c7c0898139044a 0x44e00b80c30926 0x44c0a5808f01e9 0x158c3a782ed020e) (w 0x33c14e82c90fa2 0x6c57e8737039a 0x9dc3e981510d9a 0xfd41e386ab0f4e)) (q (w 0xe343338a4507da 0xc41c8839512f2 0x29605280f4819f 0x51c0be8181011e) (w 0xa0a089c14b0062 0x73640e83ef09ee 0xbf427b8abd064d 0x25d43a742018302)))) (q (q (q (w 0x126438f818d030e 0x8043e983750f8a 0x16d430786310512 0x7340938139026e) (w 0x44c06180cb0072 0xb2439b87d10ad2 0x1ecc14e82110572 0x1f2c01880170eee)) (q (w 0xe642f81dd019e 0x225202ac0550061 0x1540a58afd011e 0xe6018803901c6) (w 0x3da02acafd0061 0x7ac02a894704de 0x1560188329064a 0x19142f58b93009d))) (q (q (w 0x2d40b5808f005a 0xefc3d3812101ea 0xe4c1c28879078e 0x207435581510cce) (w 0xbf417d874f04a6 0x1b3400b81f103ce 0x22143078174816b 0x4e409b87c50bbe)) (q (w 0x1f4c13b821702d6 0xfdc1fc83f110c2 0x1c7c33381510d56 0xc9c10a822b046a) (w 0x38c3e88569016a 0xae416282c90582 0xc400b80550422 0xe436680cf0f96)))))) (q (q (q (q (q (w 0x9dc07e80e880ab 0x1aac1fc83f10266 0x1c7c333815100be 0xc7c115823503da) (w 0x30c01c86cd002e 0x15407880e30422 0xc416487d10ad2 0x3a205ac0cf0f96)) (q (w 0x544333809500ae 0x1d3c40e86ab01fe 0xc9c0f882fd05f6 0x3cc3e88569016a) (w 0x5c10882c901c6 0x1b3406787cb0062 0x25602a80c30072 0x42403684970f11))) (q (q (w 0x3fc448858101a2 0x20740b581390fa6 0x251c18b82f90e9e 0x2ab404682390e3e) (w 0x5c35581510cce 0x1b3406787cb0632 0x7ac02a80c30072 0xe604a8329064a)) (q (w 0x7ac01c8a511271 0xc404a8329064a 0x57c1c986668063 0x1d941fc88650d56) (w 0x18c415740398062 0xb9c09c81370b96 0x1ecc3a7856700e2 0x1f4c00b86ff0eee)))) (q (q (q (w 0xe41f88277069e 0x1aac52283910f96 0x156018876502be 0xe2c02a816d0fa1) (w 0x1aac52283910072 0x199c018876502be 0xa45cd80ca80ab 0x1bc3fa87988053)) (q (w 0x76439b408d80aa 0x221401b831d040e 0x20f410f81390b96 0x15c38f88110e9e) (w 0x2c3c04b80af0236 0x32c322814b028e 0x1bfc3bb87b3011a 0xbcc57c8567002e))) (q (q (w 0x1f4c02a80290d56 0xa601887650072 0xa436681530555 0x74402a80310eca) (w 0x574158402980aa 0x1d94014868702c2 0x74c0c540298062 0x5646980148063)) (q (w 0x196201bc701021d 0x1764087403982a2 0x236038873c80ab 0xe344bc882f0371) (w 0x46425c827f12c2 0x218c010c0cd0042 0x1d642b68796812b 0x63c124861c812f))))) (q (q (q (q (w 0x2be2a9854f0a9a 0x288205ac4930321 0xfbc04b80cb801e 0x25604a802110ca) (w 0x8604a871b0041 0x62204ac30b0119 0x15943c640978c2a 0x33e5408166819b)) (q (w 0x26e2071c3d90735 0xaec42e80f384e2 0x1e742b28007168a 0x1e5c000813f0366) (w 0x1a2084c13b072a 0x1e6c00388990ad2 0x1594290800680d3 0x56c34f82ff0f3a))) (q (q (w 0x42432e88d10cfa 0x70c0e088410f2e 0x52089c2b70652 0x19f400d88d300b6) (w 0x1a7c0a8815b0d82 0x19740898bb3035a 0xacc03440158212 0xc9c1928b45056e)) (q (w 0x609d8001002a 0x28d200ac3c70181 0x22fc367406984d2 0x42603887248183) (w 0xc9c19281bf0a11 0x46606d80008227 0x48629284d9039d 0x4e2099c85f0041)))) (q (q (q (w 0x9240c5413b9322 0xab4334413f8a0a 0x55c32741758c96 0x140c00b41898c96) (w 0x6b618a8b4e8317 0x64202ac055095d 0x29d419341b38932 0x2320e0c3f5070a)) (q (w 0x14453f41cd8612 0x189c0a040038006 0x73e118832880a3 0x3a20e8c22b0739) (w 0x2e2a074c135035a 0x1c4189870b093e 0x2aa4022885a835b 0x52c15d8a1900e2))) (q (q (w 0x1bb20ecc553000e 0x45442e8145071e 0xca43a0885b10c6 0x28640ec80df168a) (w 0x154c00382bb00e2 0x1d04449885a83b3 0x76403880df01b2 0x4240e681d9028e)) (q (w 0x127c0d68b4f16d6 0x2d1206cc0710e82 0x37e0558ab3013e 0x4d446e849f0e81) (w 0x1df206cc07101b2 0x1474133849f079e 0x6b600382bb052e 0x2d9a0e6c1d1000d))))))) (q (q (q (q (q (q (w 0xaec0ca851d134e 0x2dea0cac1cd000e 0x654194800701be 0x127c0d680070576) (w 0x126c375832881bf 0x65601280070576 0x1f419481eb1671 0x2d144ef88c6835b)) (q (w 0xaec1948239046a 0x1c720e6c00716f6 0x10c4f141d189ca 0xaec0ca81cd03b3) (w 0x7ac4b84195800e 0x98c19481b7039b 0xaec14b8299168a 0x7320cac195000e))) (q (q (w 0x2d14194807d04c6 0xaec0ec41b78576 0x2d9a0e6c00701be 0xca403e81eb01e6) (w 0x37c0ca81cd168a 0x2d1206fc0070576 0x15943c6883b035a 0x60a079c2bb0f0e)) (q (w 0xaec0e783290936 0x2dec14b802501e6 0x2c6a012c0df0576 0x21dc079c4850ad2) (w 0x1f602d807d1076 0x37c03e81b70049 0x3360668786804b 0x16a0c1c15b0d59)))) (q (q (q (w 0x10c0cac1df10c6 0x65406f41ad81be 0x6de15d8132832b 0xec0e6c15b0d51) (w 0x121446986850cca 0x6b401280df036e 0x944f141b7832a 0x7b60ca82bb035a)) (q (w 0x2d9c0f8c4f10b65 0x126424f82bb113a 0x7b60ca81ad03da 0x80615d81330e0d) (w 0xec103c15b0d5d 0x19ac469868b0402 0x6540db856503da 0x9606f8025035a))) (q (q (w 0x27e159809f0649 0x37e58d85630e0d 0x2d9a0cac4910049 0x9442088cf1076) (w 0x158c3c541ad832a 0x2d9a0f6c007036f 0x2d141948145046e 0x1e340f682bb1082)) (q (w 0x960ca8025035a 0x1aea0a2c2330651 0x4600886990072 0x8201ccba50cd5) (w 0xa1c010407d80fa 0x6b618987fc832b 0x247a0f6c0710a69 0x14cc592420189fa))))) (q (q (q (q (w 0x20e19a80828423 0x362001c17d0005 0xcd40dc417d9596 0x85e03882908373) (w 0x93a090c4fd0241 0x15a400c42258aca 0x89e5a782ce8033 0x16a121c52904f9)) (q (w 0x14941004195832a 0x93e28385708403 0x44a090c5630241 0x8dc06f425194a2) (w 0x16c19283270566 0xfbc370805a84cf 0x15a4332426f800e 0x158c3d542778cd2))) (q (q (w 0x158c334427d8f52 0xe5403e427f8cd6 0x9fc41d833c8507 0xa0c012821b00c6) (w 0x18c05a42859082 0x9414288cf04fe 0x3ca142c2830aa6 0x20ec0c881991116)) (q (w 0xa1413b805b00c6 0x1c01285530506 0x1d442b187528333 0xde01b80e48507) (w 0x1a2a0c1c1830d11 0xae40c18563040e 0xe5413f818110ba 0x60e46688cf000e)))) (q (q (q (w 0x41c0f985630d59 0x15fc06841f384fa 0x27c14b80c3030a 0x24ac10a82b30332) (w 0x154c10d801b0182 0x7cc06f826704c6 0x1c0c188410506 0x4d4082401b84de)) (q (w 0x22f200dc01b072a 0xacc00d80c11626 0x60c420800701be 0xc9c17081e28037) (w 0xd8c0e98217042a 0x111455c848d16c2 0x9bc00d883b10d6 0x60c10d88410332))) (q (q (w 0x27f406f401b804a 0x6640128007042e 0x6c01d886b0436 0x2d840c1884104de) (w 0x6c01d8ab9091a 0x1aa200dc1831082 0x54401dc6ad0ad2 0x16a04fc277032e)) (q (w 0x30600d800707f2 0x3463a685690ea1 0x60e15b8b130f35 0x15a40c18151032d) (w 0x1f4060803b04ee 0x27a0c1c0070036 0x1c00d807d0182 0x1f4589879680fb)))))) (q (q (q (q (q (w 0x1f600d82b70306 0x3c3cb85690f35 0x85410b81f509ee 0xbf4445832703ae) (w 0x20ec068807d01e6 0x6c00381f700b6 0x941b9826f0332 0x1aa200dc98f000f)) (q (w 0x1472012c6af0aca 0x7ac00d807d84e2 0x1c15d8329168a 0x20dc003c0070086) (w 0x3b4145401b812a 0x27e1f287aa812b 0x3063638b3d0d9d 0x43a0c1c2ff0db9))) (q (q (w 0xbcc3a941998c0e 0x3a0f9c8e30d2e 0x216210dc83d10c6 0x20f2131c11d0236) (w 0x28a133c81d07e6 0x14ac33b40338066 0x14ac33540a38d16 0x14ac357426f8cae)) (q (w 0x139c19b427f8d2e 0xa1e5d2802e850b 0x11da147c00f0d81 0x3a148c0dd0936) (w 0x1b0414882978246 0xbc03286c08523 0x89a032ca45000e 0x251424d86bf004e)))) (q (q (q (w 0x1594112816709ae 0x125424786cb0522 0x1b0c5718b4f16ae 0x9e43286d110f2) (w 0x1afc11384bb0191 0x126c36485650d86 0x1b241128167128a 0x1b3443c8ae3169e)) (q (w 0x159403280270ade 0x9e43286d10d96 0x9a032c249014d 0x76a013c48f092a) (w 0x1ae2053c6bb05e6 0x21e436186b700ca 0x1b3c522868d0da2 0x29a064c6cd10ca))) (q (q (w 0x2d3c36780c9000e 0x291434688650da2 0x135c2be40a78d9a 0x1b0424b805c8193) (w 0x3241124167804e 0x2d3c36581670d92 0x62c43286d115c6 0x29e05380270d8e)) (q (w 0x32601382450d81 0x125c14740a7814e 0x135c11286c902cf 0x1b443658ae310f2) (w 0x3241488b4f10ca 0x110c0d3418b814e 0x1b1c364857d0d9e 0x1b2c0c58b4f004e))))) (q (q (q (q (w 0x32414888650da2 0x29c43c8167014e 0xb140198864804f 0xce1fa83f902fe) (w 0x443283ef0195 0xd4c43240a790c6 0x7bc55b8001015a 0x2b61f783f503d6)) (q (w 0x3d2064c363021d 0x1a5a065c0f904d6 0x2dbc3a281010bde 0x198c0a886a681f3) (w 0xc9c05686dc8203 0x59e003818105fa 0x7d20c5c4e5038d 0x69e0fb80d1042e))) (q (q (w 0x60a0e3caf10ca9 0x62c02c4183800e 0x1ab40dd86a480b3 0x258c007418b8d52) (w 0x171413a840683df 0x9e409b81e9043a 0x1cca0f4c2e703a6 0x25c258421d957e)) (q (w 0x30648780c0844f 0xbc06b82950021 0x2e4434a40d7800e 0x7cc1758699000e) (w 0x14e434786a30d2e 0x290c12c821884d7 0x15a42888b3d089e 0x120426c852509fa)))) (q (q (q (w 0x11fc2e9833304d6 0x5040ed81210c3e 0x15a434d868f0d46 0x149426c84fd044a) (w 0xe641e8869e8433 0xedc2fb833f0352 0x96c2408a430aee 0x1a3c35181db0242)) (q (w 0x13f411285690d36 0x143c0da852509b2 0x6ec27e85690a26 0x62c02884d90a4a) (w 0x136427e85690946 0x1a62028c5250d5a 0x85418d818b8642 0x113428884b1053a))) (q (q (w 0x62a0dac2e10ad2 0x12c4574829d042a 0x164c19f8443167a 0x2c0c32681b10aea) (w 0x15a434786a307f6 0xee406781a904b2 0x12040da8219076e 0x484307862305c2)) (q (w 0x894028813703b6 0x149427e85390ad2 0x1aca028c6ad09b2 0x186a067c0e101b6) (w 0x14040d780cf023a 0x4860008505002e 0x5c0c5c00f0001 0x484406849b0a0a)))))))) (q (q (q (q (q (w 0x126c007401784e6 0x140400b86ce8243 0x64e0c98992802f 0x2001c06f0005) (w 0x23400d8807001a 0x2360038142801b 0x6c624c81a9801a 0x320dac19f0001)) (q (w 0x265c07241bb8652 0x259402b860f1096 0x14a40dd821502fa 0x6c43a583630036) (w 0x1d3206cc0d900e2 0x340d480d9028a 0x36600d81b500e2 0x44a04bc0970579))) (q (q (w 0xa3435d40e59762 0x51608386988227 0x76a0bec1590c95 0x1c433b41a985da) (w 0xe341c8805c8363 0xf141df84d0836b 0x6d624781b48377 0xa210cca79028d)) (q (w 0x125434141ef83de 0x2b44121868a84b3 0x19e4010815f0c96 0x90c09088548487) (w 0x19b417282290052 0x3f408e81150cfe 0x19e401086750292 0x2132090c9310cee)))) (q (q (q (w 0x19b2121cb1712c6 0x19e44b1815f017e 0x8411186810c96 0x19fc10b825884b7) (w 0x90c111868104b6 0x19cc41286290cea 0x1ec03c80450cf6 0x48402b804900de)) (q (w 0x19dc33c8021036a 0x19c210bc2190243 0x29e40a542199042 0x8c10c42438242) (w 0x48453c82170486 0x19e45d2817c8047 0x8c01780230cde 0x21341f780a28047))) (q (q (w 0x5b415183968147 0xbb408382288243 0x19b433f868b0aca 0xe4c5d2887910ca) (w 0x19d414b80290242 0x1a1433b8023000e 0x3760da80dd036a 0x6d41c5838f166d)) (q (w 0x19fc032868a82db 0xfdc336887910ca 0x8c0038675066a 0x5f606e86890cee) (w 0xd644118ac30135 0x5f41c2839706a6 0x2c5c12481390b6a 0x15a433b81b10052))))) (q (q (q (q (w 0x19d406e86890a02 0x1a140b68023000e 0x5f60b68297036a 0x6ec345824d0cd9) (w 0x2184431867f148a 0x160414b89210716 0x19dc0d880a30272 0x37434485010ad2)) (q (w 0x1a1401180070cea 0x19433640a3836a 0x2484522868b0cfe 0x1c33a838b10c6) (w 0xa406e86890cee 0x1a2a032c0230146 0x28841cc83ef0402 0xa4124805d0326))) (q (q (w 0x2c5c0a0861f0cee 0x1c33a85010146 0x6c406e86890ad2 0x8c0da868502fa) (w 0x7ec16c406580ca 0xa2051c2490b86 0x18439540dd94ce 0x1c02040618caa)) (q (w 0x2b4c12280008083 0xd44370848f0216 0x252a0bec7c30042 0x5f41b785630e36) (w 0x170a0c9c7c303f2 0x9242a9854f012a 0x253c0c785a1108a 0x18c01484570f72)))) (q (q (q (w 0x8e40e1866316e6 0x4cc19282f916c2 0x1c399886f0652 0x128c0fa88630f0a) (w 0x25601085650f92 0x1a0c04a81671461 0x128c0fa80210e96 0x2560c985650f92)) (q (w 0xb24568803313c5 0x15940fa87c9012a 0x7e401081930946 0x2a5c00f80848067) (w 0x7e00381470292 0x17204ac1b70f19 0x41c88193891e 0x159433241b1871a))) (w 0x159439a41b78cd6 0x70e01080070e76 0x252c2b281b10e99 0xce01981d3014e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,214),(1,6494033124102673408139),(3,1581239),(5,98967590600843),(6,1572927),(7,133605294268622),(8,105563720745104),(9,86865781145629),(10,98966516703378),(11,136347428249630),(12,4501550551669362114608),(13,1294399),(15,529900603615079837267882344592),(16,1572993),(17,118210386133016),(18,1135039057962737692),(19,13423067166),(20,1982578),(23,105563720745112),(24,316949526648469115558536011802),(25,128651517878315),(27,4501415424986896875534),(28,138549002207248),(29,1117024659453255708),(30,37783101309046414865981457),(32,74962256122560483270262928),(33,16711688361),(35,1117024664419311718),(38,111611101716619),(40,74959156763271189135605788),(41,136902151102633),(42,38689795678260987381022734),(44,1139547611231322284),(45,138555110064257),(46,126458267287752),(48,7600878292668978028559),(50,14429650968),(51,1134990677302829085),(52,136904768463029),(56,516155),(62,136901882740917),(64,85772108693569),(65,1121528263040737487),(67,927837191354318991),(68,85772108046394),(70,12953436223),(71,11275460745),(74,1135043459364692046),(75,1427417854162601749760031095761700504509743138),(76,12952510521),(77,1089998668676251814),(78,136355683680375),(79,9298212975317508284491),(81,52178486683627208446127590441239322671),(82,810733155346727048),(83,253),(84,85222285762590),(86,139104932470957),(87,21436154476303134535663187721095340074),(90,16173744174),(92,108203214805083494590242854),(95,133056410869917),(96,511826555561565755779890192313857715142686),(99,136905573802137),(100,1504261105521385486),(101,99516071198856),(102,1135039061318180942),(103,9150553421901131235448),(104,136355549028410),(107,118209782202524),(108,8389353535),(110,1017933926738837618),(111,9298276004824792498305),(113,470970902724739800220033574057265697333254),(114,136902151209131),(115,1558312547387064346),(116,316949526648234912983139139598),(121,9150666023438097121409),(124,981871590654599195),(128,1053928084376207391),(129,981872140411322506),(130,86871888822416),(132,12214329398),(133,1974429),(135,183623744045070),(136,183623744012302),(137,864777999537930265),(140,10671546515),(143,4612231017210124419128),(144,9187568551773005791376),(145,16309248215),(147,316949526648266451926372466710),(153,12349448321),(155,1860057023036440638),(156,1945625415956480062),(157,316949526648266451376281010198),(158,981864992377716859),(159,38690127751168515153149978),(160,1891582220428034110),(161,12215238719),(162,7084252335878412132379),(166,118208171499662),(179,139101174341784),(180,8080642278820653785222),(181,1927611017446998078),(182,15503909071),(183,94018043199622),(184,1117021362663121002),(185,124804368777350),(186,9150269686871960772624),(187,92918531571846),(188,95117554827398),(189,99515601338502),(190,1121524958733664362),(193,9335169500119573962904),(196,711652313672458256),(197,16309240014),(200,11677450286),(201,132505581240520),(202,1135039059909247105),(203,1117024659587473438),(204,199566662647822),(205,1558295504352665629),(206,1139544310817661106),(207,118209916428351),(208,1035927981531660455),(209,118210990170265),(210,55919534564749182701256838),(211,5030631863654675056550599845077006),(212,4612231017208379564061),(213,981872140411388050),(214,11142297321521979711530),(215,133605361377430),(217,15771090990),(218,1974487),(219,1135039057157431312),(220,126458267345102),(221,16309199026),(222,136905371951218),(224,9335133471323092009132),(225,138554572283958),(227,7121262966551993565200),(228,981871590654828571),(229,23879015334761403544584206),(230,1080949679992283153),(231,106115221545105),(232,76473745663680669208248497),(234,16711868623),(235,1425454),(236,9187559518733147160720),(237,563016481592819772),(239,1117024662808698958),(240,38690127764679864059576346),(241,3357640720776872411165),(242,118208171483271),(244,21270183535848821174927369975129047087),(246,32340979549720044529565710),(247,968387183139569778),(248,9335174029561348759733),(249,138548934615101),(250,1117024664687747178),(251,1117024663614005338),(254,1134993977985957913),(259,1134992876326035473),(261,819754099772031030),(262,76171477090076993397162136),(263,118208171556999),(264,13355924648408021327914),(265,55012618834602977765089422),(269,139102852407419),(270,8634112154473641828406),(273,38690127697123120131727374),(274,37783433399999682128470078),(275,38690127764709004137709616),(276,4722884429816101527578),(278,12416606359),(293,11289920813158069854226),(295,108203104088588605979025455),(296,869298093652418713),(297,133053122248883),(298,114856808354507320143331388),(302,9298239976027773534337),(303,136903493427381),(305,8080538682834816122944),(306,15705358563),(307,16241631355),(311,138548129783824),(315,1117024658647949328),(317,91281020652813374028300302),(318,1135043460169998426),(319,138548935090204),(320,98967590625448),(321,138555109154874),(322,136905641320648),(323,105563720712337),(329,5111761502069282085085689812615227),(330,14429634705),(331,16309215438),(360,16913219707),(364,11585104750433446281258),(365,11585104750433446281242),(366,11585104750433446215706),(367,11585104749883086422042),(390,968389382095683719),(407,136905372786872),(414,810742502202146832),(421,133605092876438),(424,139104932995265),(436,139104932765880),(442,14021182926793393184875),(448,1761487),(450,1736849),(469,87421510361227),(494,117108257243272),(500,37782879876059936313393181),(516,869296443176206390),(520,1116971880478384153),(546,810742502202245148),(555,136904701386921),(579,1139544861915488429),(602,134703127953589),(611,106114617548957),(625,105561371598912),(644,98967926169768),(659,11437499272096421175318),(663,1558304301049831450),(698,14315123789751604543522),(704,3547451),(713,3187043),(724,3186995),(726,1139535513248047272),(729,9335151511563211907253),(730,3547447),(732,10671513742),(737,11437499272096421175334),(741,3547457),(750,3481935),(751,3514703),(757,3514715),(765,3449191),(769,2973999),(778,3481969),(787,3449209),(791,1035908187906162790),(804,1080944184179867760),(840,702641815480746012),(874,1135043457754038391),(876,819735405792378934),(878,9150454358654328406168),(880,1974491),(881,1053922586415644778),(883,139101174407321),(892,136902151110809),(899,1135006073687965820),(905,927828388549615631),(907,138555177189608),(909,2072817),(910,9335151511563211866289),(913,1135044011536949432),(1003,133605361377478),(1011,2941231),(1018,118208171548814),(1020,2474746143630839403718395256160282),(1023,37783101309035419011506190),(1029,136353804632183),(1030,136354878374007),(1038,16913416315),(1040,118207903088787),(1043,138554573168833),(1044,106115087360146),(1045,851266649557827642),(1046,118208171557017),(1048,87421510426678),(1050,968361341327933576),(1051,12215107647),(1052,1035926881885814886),(1055,6973580914923319853086),(1058,3449143),(1060,16242073755),(1064,3416379),(1065,1117024661198004336),(1067,1134987379708313724),(1068,864771402066083904),(1069,80273610948666),(1071,12953518253),(1072,1736911),(1073,2072783),(1074,2072776),(1077,981883686357368922),(1078,3481903),(1083,139101174341777),(1084,1794248),(1095,3416445),(1098,106115221364872),(1102,1139516820946280621),(1103,1116992773750186014),(1112,2474746143630839399212046044315670),(1113,1139547611231699122),(1115,120410952949907),(1121,1121502420356202632),(1130,12684796050),(1132,133605092409491),(1141,7121294485151041167390),(1144,118211795402899),(1149,120407194738827),(1150,118208171581587),(1151,8486484158686758821927),(1153,1135011022362738844),(1155,1761430),(1168,1794255),(1173,12953493680),(1178,981870490875461722),(1184,11585073225236054728730),(1186,3416427),(1190,1859759),(1193,1080970025589129360),(1196,9187347845151808798750),(1197,7084252354570109820987),(1210,2028404386284037923462673126735878),(1211,12952477745),(1212,1974484),(1217,14429708423),(1225,1035946125889749192),(1230,103916064104594),(1231,136902151209113),(1252,282281160218219458583758716934),(1253,1121523863517593781),(1255,119857237680263),(1256,810742502202261534),(1258,1121528264047370440),(1265,8855306451275415355536),(1273,1135044011537105097),(1276,118211594150041),(1296,133055538454729),(1297,896375582879170236882296061994),(1298,138555177189577),(1301,16443654333),(1307,819751349247926335),(1310,79173092532240),(1314,1638557),(1315,869296444452053046),(1316,864791194617643062),(1317,106115020226717),(1318,106114684625049),(1322,106115221594269),(1323,7121294492848293650486),(1324,9298248963432396005392),(1327,37783101309035418944249882),(1328,968374535870103697),(1333,8966135553749580955794),(1334,8043748777478558138458),(1337,106115489996969),(1357,11585118260682304167978),(1358,1695901),(1361,927828394320977935),(1372,98967590600762),(1373,819754099772031039),(1378,119858981978175),(1379,120407194804371),(1380,134156727500975),(1382,9298276039463032791218),(1384,2072721),(1385,138553096478876),(1386,85765799485457),(1387,119861130453138),(1389,7121294487893108269073),(1390,136902151110825),(1391,8892199938323725557814),(1392,9335151511563211866284),(1400,7121262966551994310710),(1401,954860439459954856),(1403,716156463526002742),(1406,12953395353),(1409,1794193),(1434,124806650757288),(1443,8929287110394729808010),(1445,16711753912),(1446,136904835604649),(1456,1053941280395296874),(1459,927840490828922958),(1476,106115489980561),(1485,87421711687819),(1490,1286289),(1505,136905506693301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6c63d885650f6d 0x74e36885650d95 0x1c39a85690e71 0x1f9c12741fb8042) (w 0x158c39c4201835a 0xd2c14b42178e76 0x84003822d04a6 0x84192800104c2)) (q (w 0x8b619380208433 0x90e3e085650f75 0x2cc122c3cf0001 0x84003899d0156) (w 0x10c01040b38432 0x8400382168433 0x6b44bb85c2842f 0x16f42dd886d108a))) (q (q (w 0x842a6824905b2 0x2b34014424d831e 0xa0c129c24d049f 0x8419486f9042e) (w 0x99417080b30066 0x94c10b4259883a 0x107413280b30066 0x96e248872a84a7)) (q (w 0x1a54397826b87d2 0x93439d8a570dc2 0x94c0de82c702fa 0xb842518033000e) (w 0x2b6c55c42538042 0xa0c32b8677058e 0x964010826904a6 0x1efa129c0210652)))) (q (q (q (w 0x123c12cc7c10ac6 0x1e0c03180c884d3 0xb642de85dd0922 0x1ee437082490f42) (w 0x123c33087490e62 0x84003854d037a 0x9a412982e10066 0x326116839504a6)) (q (w 0x1a941f484910f05 0x1ee43a4832505ee 0x8ec41c82c30f82 0x123c01980c9046e) (w 0x1b8447f82538042 0x9a60108007091e 0xbdc392826b0d29 0x1b8416188ff064a))) (q (q (w 0x63c3998adf0e76 0x123c01980c904d2 0x96a134c021000e 0x1b84236872f06c6) (w 0x1c2a68733043a 0x272a10ec1bd0042 0x2ba12dc0210586 0x96c3838ab90a76)) (q (w 0x101410084690882 0x167c4a281bd0a9a 0x1e82057c5530406 0x5f405786e104a6) (w 0x80c2cf8945043a 0x128c2a9848f04d2 0x32410a82370476 0x1f1a057c0330042))))) (q (q (q (q (w 0xa20bec7c90ac6 0x844202818b8316 0x135401441bd87b6 0x6f4370827c8403) (w 0x167c4a28491012a 0xcc10a8259035a 0x2bc0be80c9042e 0x11aa04ac71b091e)) (q (w 0x11a2057c54d0332 0x63c20282090c06 0x77a064c5530a9a 0x2541f78863034e) (w 0x2b4579417d842a 0xc940df817d09de 0x7e4010822d0e3a 0x654192417d812a))) (q (q (w 0x1f0a0ccc0950042 0x20d3c7c90aca 0xf1438b8861052e 0x5f4192805b0a2e) (w 0x4820d6c021012a 0xce400081bd8fae 0x80e1b987a50222 0xce400081bd00b5)) (q (w 0x80c2b28111013e 0x2540d3805b06c6 0x1d320dec10f06e6 0x2e42e180c9094a) (w 0x90c267818f0052 0x6f4066849b04ca 0x8d4192829d035a 0x21142fd85df0332)))) (q (q (q (w 0x85410285a10b4a 0x2cc01985530a9e 0x5f40d380210386 0x2e60108327012a) (w 0x2722064c15b0049 0x5943a68249048e 0x1dd40e1818f031a 0xb643a6417d86ce)) (q (w 0x1534235846902fa 0x3340d382e10066 0x5f604a894510a2 0x9242c9803f1445) (w 0xb7416c857512ea 0x5f423d874d1536 0xcc2a687750f9e 0x69c0d880b905c2))) (q (q (w 0x126c0c6818702ca 0x2540e1818f0486 0xb6201fc94510a2 0x20ac064416592ea) (w 0xc0a064c0210632 0x5940ee895307e2 0x72c1b3809f0192 0x1594110877b0d16)) (q (w 0x154c2a68851007e 0xb8401981f90042 0x61c0d381b10172 0x90c24d80cd031a) (w 0x2540db81c3031e 0xfc2ed81bc807f 0x63c121849b019a 0x27a01fc0950386)))))) (q (q (q (q (q (w 0x43c43c836304aa 0x1a444785df08aa 0x81412e859f0b4a 0x154c10a81eb0472) (w 0x16c05c82e10066 0x8424d80cd034e 0x15943d24069812a 0x27e0d38363013e)) (q (w 0x16d42c080a30e99 0x72c05785e10952 0x1344014809f021e 0xe141f683c5077e) (w 0xfc0348329053a 0x63c121849b019a 0xcc01085530a9a 0x70c05c82e10166))) (q (q (w 0x1c8a01fc095034e 0x2d2c010851d050a 0x153c144829d00d3 0x27e0e1805b0aa6) (w 0x27c06189070001 0xfc10485a1108a 0xfe04a80330aa6 0x16c01f82c900d1)) (q (w 0x8201fc0950042 0xce4088406988ae 0x16f40c285dd0136 0xa412482d903da) (w 0x82c5b08b671166 0x126c0348ab90b5a 0x2cc01980070a9a 0xfc17c82fd05c2)))) (q (q (q (w 0x7b2034c0210172 0x2d8441c8249031e 0x146a04dcab90416 0xa404d82c70a8e) (w 0x1c03482651166 0xbe417e82e10166 0x1a601080b9007e 0x22cc0148b4d0135)) (q (w 0xb84059800704ca 0x2e401f82f905fa 0x219204dc0690042 0xfc034809b08aa) (w 0x26e1f781f680d3 0xd8c04d409f820e 0x11c24d81df021e 0x21b42ee8209031e))) (q (q (w 0xec04f82dd0b7a 0x1a40fd81f501a2 0x2e4170803f05fe 0xcc01085530a9a) (w 0x934100403f812a 0x39c13280470732 0x16fc0ef85eb0936 0x41c0f182dd06c6)) (q (w 0x153406883ef03ee 0x7d40fd80b30066 0x25402d83f90076 0x18c43081de80d3) (w 0x8b411a827707ea 0x1a4170803f0042 0x3ca04dc09500b6 0x82051c021096a))))) (q (q (q (q (w 0x2b84051832714e6 0x16c03482e10136 0x74a034c0950042 0x218c0db409b90c6) (w 0x26e551809b00be 0x74a051c21900d1 0x2d9a02fc1b700be 0x7c44e8806d10c6)) (q (w 0x1a401f80950042 0x1f419240af8146 0x2bc03ec19504ba 0x28c03480950042) (w 0x1f603e8020815f 0xa741b4838513c5 0xb7c2dd88450a4e 0x2cd445980290492))) (q (q (w 0x1f40f88ab90416 0x5240a580fd0186 0x1c2a680a3015e 0x2cc01981f90042) (w 0x1a401f8057012a 0x8416481668067 0xe2c4ea886080fb 0x2c0c09240a38936)) (q (w 0x6dc5d282350006 0x1f405180cd00c6 0x16e40a4885f0592 0xfc02b80950042) (w 0x332034c03300d2 0x74c02f806d071e 0x8443b809a80bf 0x254019806900be)))) (q (q (q (w 0x2b411f4033807e 0x13b42d9403f837e 0xbf417c80f280bf 0x53c34240698042) (w 0x1f42b2806680fb 0xc9c12e82fb004a 0x844958add0df2 0x295412e406780b6)) (q (w 0x2f0c010407d832a 0x17414b89f2812b 0x424a84970372 0x162051c0330137) (w 0x842728095090e 0x2c1408b4680b3 0x254c01980590086 0x840fc80a315a2))) (q (q (w 0x2c2a481c08017 0x2e05181f90042 0xbf442f803f064d 0x28c56881f90016) (w 0xfbc04d400b8042 0xcc24680330016 0x2c246805a8017 0x15a4342403f8066)) (q (w 0x8417c822c80b3 0x26e2468032812b 0x7e40c083f515e5 0x1b7204ac03f012a) (w 0x1c005809500d2 0x37a051c09b0042 0x25416680a30266 0x2560058021000e))))))) (q (q (q (q (q (q (w 0x10202cc0590d11 0x123c0fc822d0472 0x28e0058021012a 0x164056c15b04ed) (w 0x2c05182ff0076 0x2b44010803f091e 0x60c01040a3807e 0xe140ce8000815f)) (q (w 0x92401480ad007e 0x153c2a688b10482 0x7ec0518047031e 0x1b74068809f05c2) (w 0x2bc01d8021000e 0xfc005809502fe 0x23641d481aa8167 0x21b413d40b9879e))) (q (q (w 0x25043fc85bd053a 0x15c05c80290492 0x3140cb80010296 0x34404f80b30186) (w 0x153c2a686dd05c2 0x63c01080070aa6 0xec0fd80a3008e 0x2540bf803f015e)) (q (w 0x2c24680590016 0x29c02d400b8066 0x235407b40338136 0xd6c01a8005003a) (w 0x1be457e88950126 0x2c01982c9133e 0x56c01d400b8042 0x164118827707f2)))) (q (q (q (w 0x8ac11780f30dce 0x2c0c8822d0466 0x219200ec0210aa6 0x7441f780011442) (w 0x8400e8351045a 0x154c00581b2803b 0xe5a00ec01d0067 0xc7c034849f1696)) (q (w 0x644119822f0462 0x8400e85530016 0xa41208ac8806b 0x17b42c0894105b6) (w 0xfbc43581070a5e 0x1114170854d0a8e 0x2d9c0198b6105fe 0x154c0058191093e))) (q (q (w 0x8400e82fd05f2 0xcc01a8adc8067 0x124c03440338042 0x742a9800b0322) (w 0x1641c280ac807f 0xbfc249803b07ea 0xcc01f8a4d003a 0x154c0058191006a)) (q (w 0x2c05a40338042 0x2b740fd40358aa6 0xcc105822f006a 0x154c0058191000e) (w 0x8400e82f905fa 0xbf40298ab88067 0x154c005819105f2 0x76010801d0066))))) (q (q (q (q (w 0xcc00e849301a1 0x762a9800b0322 0x2c0c8849300b5 0x1474019c01d0aa6) (w 0xee010832504e2 0x8bc115825d032a 0x154c00581910466 0x84a01fc01d0042)) (q (w 0x2c0c88add000e 0x11e01980210aa6 0x1fc03c811902f1 0x6441948195008e) (w 0x7401085530016 0x51c058824480a7 0x1fc03c817900a6 0x74c1948195008e))) (q (q (w 0x842a9800b0322 0x644249803f003a 0x19c01fc5530016 0x1f2023c01d006a) (w 0x8bc01a801d0456 0x2c0c88021008e 0x54401240538aa6 0x11c11881b700a6)) (q (w 0x154c00581910042 0x9601f801d006a 0xca4117803b0a11 0x2c0c881e7032a) (w 0x7401280210aa6 0x94019802101ca 0x2934344400b806a 0x1b3c0ac81550ece)))) (q (q (q (w 0x35c393401d8cd2 0x3a010c2290eb2 0x44012c38f1606 0x8401440338002) (w 0x1da417686bb01fe 0x2c34c801115a2 0x3643a940218066 0x1cf201ac071158a)) (q (w 0xa4c39e40218042 0xfe00582268077 0x6240b081590cdd 0x14e3fa8000808f) (w 0x141412481ff0275 0x1660058313027e 0x1a543928a5f0da9 0x2e9402f817110a6))) (q (q (w 0x195407e8495047a 0x203400b889f0292 0x97c1c2405b800e 0x19e1d4802880bf) (w 0xed2034c00b0639 0x2c28840798972 0x1fe1d1802880fb 0x12c204ac00b0a85)) (q (w 0x2c093409b8016 0x28e0058136813f 0x502056c00b0271 0x2c0b540af8016) (w 0x2ce25c8a248163 0xa205ac4b91441 0x12e451540b994d6 0x33625c88488193)))))) (q (q (q (q (q (w 0x2962068cac90051 0x2c0f040d98972 0x3960d7802881bf 0x8a2073c00b0445) (w 0x12e440e40f38016 0x27625c809c81ff 0x152007c00f0051 0x2c07440558016)) (q (w 0xc6005803081d3 0x25a087c4b904cd 0x2c06040978016 0x2e00581e88183) (w 0xa205fc4b9017d 0x48c01441198376 0x49e14b80288247 0xa2090c4b90241))) (q (q (w 0xcc0144025804a 0xa602d80288067 0x27a00dc19f0035 0x924018405b8492) (w 0x71404787f48063 0xcdc1e383dd01ee 0x202a07bc0d30346 0x24c46140c7818e)) (q (w 0x291c07d41338df2 0x92a049c2350126 0x37c0cd84e10142 0x102404a81db020e) (w 0x24c194832705c2 0x18c42f581330e72 0x27e406380a30162 0xcdc1df83c7078a)))) (q (q (q (w 0x1cbc29483930212 0x16a4053873b1606 0x22c07581630b1e 0x25634a8319026a) (w 0x1b6400080db0529 0x21e4001810300e6 0x25456e83930416 0x49c39640039256)) (q (w 0x29c39d810903b6 0xc39c832705c2 0x2740144003871e 0x14a41db8091012e) (w 0x1ca436b872f07f6 0x4d4053873b0212 0x8f439a82150116 0x8c43848af104ae))) (q (q (w 0x17c58187390006 0x19d2001c00315e2 0xc32a815b00a6 0x29441840298d2a) (w 0x2254160800101a6 0x19d40148afd011e 0x1a54001865502b6 0x1ce40d487248007)) (q (w 0xf1c04983290592 0x1cec0848025070a 0x54432a8001014e 0x1adc34a814f0cea) (w 0x27e400040038006 0x19d458183fb077e 0x29c0a986b702ba 0xc393815f0caa))))) (q (q (q (q (w 0xa65d280038d2a 0x14e239836300a9 0x29141ad88350001 0x15601480031492) (w 0x1cc402fc4950e65 0x18c110801900a6 0x291c39c84c70e12 0x1cbc07d88c30a52)) (q (w 0x1cd41cb83f106b6 0xc053873b0212 0x1cac014865500aa 0xc54e80030216) (w 0x15608a88308033 0x6457b812b028d 0x15600180550006 0x13c086835d006d))) (q (q (w 0x131c29480870e4a 0xfc410582510e5e 0x2bf4098812f0256 0x6405d80a70e76) (w 0x15435b8a4900c2 0xde014872b0006 0xac029805f0341 0x131c38480870442)) (q (w 0x1cbc52380f1058a 0xfc4192835306b6 0x29c39d8131148a 0x42c39a8a4900c2) (w 0x195439580550d6e 0x2dc01b86d90052 0x2182014c0030032 0xa40018019017a)))) (q (q (q (w 0xa60598a448033 0xa41f88a9d0315 0x1c9a014c0a70006 0x19d40ab8155038e) (w 0x3c00f402b8032 0x295c09681db045e 0xe2c39386dd05c2 0x195452283f102c2)) (q (w 0x1adc0148ba50e72 0x29c39d81090056 0x7e00c86750006 0xb840ed800f0e59) (w 0x19540b08727064e 0x29141f8838b0726 0xc053873b0212 0x7c39c80190cea))) (q (q (w 0xc9c56e8a568053 0x2e9432a81610e4e 0xa400c86750006 0x2d4396401f803e) (w 0xa60018a4507e2 0x342015cba50ca9 0x295413682610052 0xfdc579801f0006)) (q (w 0x7c0c0817f0006 0x1c9c0b0802a8053 0x19d400180290057 0xac00140298032) (w 0xa452580190cea 0x3a001c01f0006 0x15c073401987e2 0xa60a2875a803f)))))))) (q (q (q (q (q (q (q (w 0x412015c05901d1 0xde1fc813515a2 0xfbc43280b50001 0xae282802a809f) (w 0x2e406e80ab01c9 0x2b42e5806880a7 0x46c08e885a80ab 0x7cc4ad876880b3)) (q (w 0x18610a80e680bf 0x17e02f81f30e79 0x16a034c079001d 0x36c42b405b821e) (w 0x44c33c407381c2 0x55401c4047808e 0xca201cc6d103fa 0x1e611980010036))) (q (q (w 0x50a043c01b0001 0x2aea03cc00700f2 0xc9419482f9045e 0x234045c89d000e) (w 0x6c28e408f8036 0x1fd45638a368127 0x26a04ac007106e 0x1e4038874d042a)) (q (w 0x1f431586150652 0x1d4426c8443055a 0x1c9403c874d0aba 0x1c43a48677000e) (w 0x1e4064809280f3 0x23c3a9801b093a 0xc94046809500e2 0x22c01a40718036)))) (q (q (q (w 0x1c400381430036 0x12740a1401b8002 0x14c0004071800e 0xd4038801b04ca) (w 0x1c0a18499000e 0x50c043808a8037 0x3600680070036 0x3408f401b8516)) (q (w 0x1c6006809e806b 0x2b203cc00d0145 0x34057407d801a 0x22e00680b0810f) (w 0x892046c00d03b5 0x34028408f801a 0x2e006800a80a3 0x6a201fc00d007d))) (q (q (w 0x3402d4093801a 0x36006805480b7 0x3e202ac49d03ad 0x1a456b4095826a) (w 0x25e003882880d3 0x832018c5050061 0x2c0c008409b800e 0x1cf40798726813b)) (q (w 0xbec17b833c813f 0x21e31380868143 0x14142e180ed0035 0x264038401b8492) (w 0x266282824901e6 0x28e2da818f0035 0x1d443a982ad0069 0x4940548820814b))))) (q (q (q (q (w 0x1f2053c1350206 0x1b8c24a862f0146 0x14c28285310062 0xc45b805902e6) (w 0x2e94053403181fa 0x79403280070062 0x1de03b800e8063 0x2640838ba50d21)) (q (w 0x30c536813d00ee 0x1de06d81e510b6 0x1c414e80910651 0x14c28285310492) (w 0x36c0b9885b00ee 0xc40a381490186 0xc60f280070006 0x38a029c4951325))) (q (q (w 0x444052875100d6 0x6e421983390a32 0xdd43a5846f0796 0x183c31885df0bd6) (w 0x1d143a087470db6 0x1e4045874d0ea6 0x3341e285050132 0xe544138385001e)) (q (w 0x3f402582d10186 0xeac568838f0296 0xc4026806f11f6 0xc603280070006) (w 0x2182025cad50cad 0x14dc04c800f0232 0x24d40a580c30096 0x3f408a8045023a)))) (q (q (q (w 0xc403280070006 0x7ba022c009012e 0x1140a4804900f6 0x197c37081d88093) (w 0x1c4083829d02ea 0x141451e82490132 0x4a40ad804b0092 0x7e403280070006)) (q (w 0x1140a380c30062 0xc9402180a0809b 0x278a035c29d02ea 0x63c02186a5065e) (w 0xa74156801b0d5a 0x92403e80710b6a 0x14140fc804b0a62 0x291200dc0070006))) (q (q (w 0x6c021c3f1016a 0xc4032804d0092 0x6e02281470186 0x182022c1cd0cc9) (w 0x40c330809b00ae 0x24840b6826f0106 0x126248886110c6 0x9fc081801f0d49)) (q (w 0x884431892102da 0x1244022804902b6 0xc403280070006 0x1254353401f8036) (w 0x1abc073803d0d4a 0x13c031822104fe 0xc326869d024e 0x194018804b000e)))))) (q (q (q (q (q (w 0x24c334403d803e 0x49c02781210cd6 0x12c251803d02b6 0xf600f80650062) (w 0x40c04289cf041d 0x7c01e80450dc2 0x6c01881f900ca 0x1cc04680ce803f)) (q (w 0x48402083cd05c2 0xfc44bc806906a6 0xfe41fb8a450032 0x6c00f88fd153a) (w 0x19aa00dc03103f2 0x1044356401f840e 0x2a7402180188063 0x2cc0c98120807b))) (q (q (w 0x11404980508083 0x104018809b0466 0x12c093804f003e 0x19400d81d7007a) (w 0x10e00d81d7093e 0x2b4448181e70349 0x2e241188075174a 0x75c02181e5039e)) (q (w 0x17200dc0070036 0xe3c021c393093a 0x1c4120824e808b 0x19a4280894d00b6) (w 0x2b7432b826f0652 0x12605082ff045e 0x3fc3308443007d 0x140400c8037017e)))) (q (q (q (w 0xcf433282c30cd2 0xc9410a822f0466 0x3140358049064e 0x131c003800302aa) (w 0x1140828065153a 0x21c06040378036 0x6405f83f901fe 0xa744ac86cb002e)) (q (w 0x131c19383250466 0x3bc02d403f953a 0x5c14e8019006a 0x8bc56e8329003a) (w 0xfc41f88eb0d72 0x1140828a9d006e 0x19400380030632 0xe4c01340178036))) (q (q (w 0x1b404a80e8803b 0xe3c093869d0a0a 0x5c0eb839310f2 0x14a40038003018a) (w 0x219401c88790d42 0x2e941c9801d029e 0x41200bc01b00ca 0x5e00d8017007a)) (q (w 0x2a7452280b50031 0x1abc02886a88033 0x23c24b81008037 0x1994334866b01b2) (w 0xe5c0ea801b02a2 0x13c2828ad3004e 0x9e0038003007a 0x19a433580930cad))))) (q (q (q (q (w 0x24c35c403582a2 0x6c01a86cf0da2 0x13c01389210082 0x49a00dc1b5007a) (w 0x3fc00d40278702 0x3a200dc027009e 0x154282802b0e26 0x9407f801d012a)) (q (w 0x30c1c7805d1606 0x940278393052a 0x2e9400380030036 0x3344fc40078036) (w 0x9c00b8007105a 0x19640ad8698800f 0x2e9402340178102 0x2914008401b805e))) (q (q (w 0x761ad8983000e 0x1c00e802d050d 0x1c00d401d9306 0x1a4186401b9306) (w 0x2f443083f1148a 0x6c06a80f5000a 0x32c07a8015003a 0x74002801b01aa)) (q (w 0xfc4003809c800b 0x7c0468030802b 0x248409183850242 0xfbc03283ed0dc2) (w 0x17c0a380d307e2 0x6e00383ef07e2 0x1a440ae89f90045 0x6c08e811704c6)))) (q (q (q (w 0x7645b8005000e 0x1a4400182e501e5 0x45c0b4826300b2 0x1400380fd023a) (w 0x6c00e8067116e 0x19200ac0150037 0x1c00c80f7002e 0x34c14a4017802a)) (q (w 0x5745d284448033 0x21640bd817902ee 0x760a68005000e 0x2d8200fc0db11e1) (w 0x87c24587ff08de 0x5e40bb88570c92 0x5cc0b7885b02f6 0x1d40eb801f10b2))) (q (q (w 0xe14568801d00ae 0x1941ca8005000e 0x5400c838f06da 0x87c0054005802e) (w 0x22435786a90d4e 0x32005c03b02ba 0x1aa410f800f0a0a 0x14a006c15d054a)) (q (w 0x1cf4014809f00fe 0xc00a800b001a 0x1941c28393072a 0x245308b9b00be) (w 0x10c0eb8ad1000e 0x27e2002c017000a 0x5c1c28005077e 0x3ca002c017071e))))))) (q (q (w 0x4c34b40098392 0x35c00180090017 0x2e94019802100be 0x1400a800715a2) (w 0xc01e80108007 0xb42001c007000a 0x16001801b0436 0x43c298800b09c5)) (w 0x1c0018005004e 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h43 h93 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1150,(R u63 Z2402 63),Z3801⟩,⟨Z344,Z1357,Z2768,Z3934⟩,⟨Z622,(R Z1548 u93 93),(R u63 Z3025 63),Z4012⟩,⟨(R u82 Z910 82),(R u119 (R u104 Z1990 104) 119),Z3339,Z4106⟩⟩,⟨⟨(R u65 Z126 65),Z1192,Z2598,Z3849⟩,⟨(R u1 Z426 1),Z1398,(R u119 Z2855 119),Z3951⟩,⟨(R Z667 u93 93),(R (R Z1653 u80 80) u95 95),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4032⟩,⟨Z965,Z2091,Z3539,Z4127⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2647,Z3882⟩,⟨(R Z510 u66 66),Z1432,Z2935,(R Z3970 u43 43)⟩,⟨Z750,Z1777,Z3199,(R Z4053 u93 93)⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3596,Z4157⟩⟩,⟨⟨Z309,(R u82 Z1316 82),Z2700,Z3912⟩,⟨Z556,Z1500,Z2978,Z3988⟩,⟨(R u16 Z794 16),Z1855,(R u63 (R Z3247 u55 55) 63),Z4074⟩,⟨(R u18 Z1089 18),(R Z2299 u46 46),Z3688,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1155 u55 55),Z2512,Z3809⟩,⟨Z351,Z1366,(R (R Z2802 u102 102) u114 114),Z3938⟩,⟨Z630,(R u63 Z1562 63),Z3071,Z4017⟩,⟨Z924,(R u119 Z2000 119),Z3464,Z4111⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R Z2615 u55 55),Z3861⟩,⟨(R u65 Z443 65),Z1402,Z2874,Z3957⟩,⟨Z671,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3127 63),Z4036⟩,⟨Z970,Z2102,Z3553,Z4131⟩⟩,⟨⟨(R u65 Z233 65),Z1248,Z2656,Z3886⟩,⟨Z529,Z1439,Z2948,Z3976⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1790,(R u110 Z3223 110),(R Z4059 u93 93)⟩,⟨Z1021,Z2211,Z3617,Z4161⟩⟩,⟨⟨Z317,(R u82 Z1325 82),(R Z2722 u55 55),Z3916⟩,⟨Z562,Z1507,Z2995,(R Z3995 u43 43)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,(R u63 Z3269 63),Z4078⟩,⟨(R u82 Z1108 82),(R u110 Z2311 110),Z3738,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨Z88,(R u119 Z1174 119),(R (R Z2538 u97 97) u114 114),Z3827⟩,⟨(R u104 Z389 104),Z1381,(R u127 (R u119 Z2840 119) 127),Z3942⟩,⟨Z638,(R u63 Z1569 63),Z3093,Z4022⟩,⟨Z937,(R u112 (R u104 Z2054 104) 112),Z3488,(R Z4116 u43 43)⟩⟩,⟨⟨Z185,Z1216,(R u119 Z2621 119),Z3873⟩,⟨(R u65 Z450 65),Z1413,(R (R Z2884 u40 40) u55 55),Z3961⟩,⟨(R u110 Z716 110),(R u34 (R u1 Z1669 1) 34),(R u63 Z3137 63),Z4044⟩,⟨(R u18 Z981 18),(R Z2112 u97 97),Z3577,Z4145⟩⟩,⟨⟨Z276,(R Z1282 u93 93),Z2673,Z3899⟩,⟨Z544,Z1452,(R (R Z2961 u123 123) u125 125),Z3980⟩,⟨(R u16 Z779 16),(R u34 Z1802 34),(R u63 Z3235 63),(R Z4063 u93 93)⟩,⟨Z1037,(R (R Z2220 u108 108) u123 123),Z3639,Z4165⟩⟩,⟨⟨Z329,(R u82 Z1332 82),Z2753,Z3921⟩,⟨Z594,Z1515,Z3004,Z4003⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3318,Z4091⟩,⟨(R u82 Z1119 82),(R u112 (R u110 Z2359 110) 112),Z3763,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1188,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2847 119) 127),Z3946⟩,⟨Z653,Z1606,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4028⟩,⟨Z960,Z2064,Z3506,(R Z4121 u43 43)⟩⟩,⟨⟨Z194,Z1225,(R u119 Z2632 119),Z3877⟩,⟨Z491,Z1426,Z2912,(R Z3965 u93 93)⟩,⟨(R u16 Z728 16),Z1746,Z3177,Z4048⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3591,Z4153⟩⟩,⟨⟨Z303,(R u18 Z1293 18),Z2690,Z3903⟩,⟨Z550,Z1469,Z2966,Z3984⟩,⟨(R u16 Z785 16),(R u104 (R u98 Z1837 98) 104),(R u63 Z3240 63),(R Z4068 u43 43)⟩,⟨Z1052,Z2243,Z3680,Z1052⟩⟩,⟨⟨Z340,Z1345,Z2761,Z3925⟩,⟨(R (R Z616 u80 80) u108 108),Z1539,(R Z3016 u114 114),Z4008⟩,⟨(R u82 Z902 82),Z1976,Z3331,Z4099⟩,⟨Z1129,(R u112 (R u110 Z2371 110) 112),Z3784,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1151 u55 55),Z2488,Z3803⟩,⟨Z346,Z1361,Z2776,Z3935⟩,⟨Z624,(R Z1551 u93 93),(R u63 Z3029 63),Z4013⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u104 Z1991 104),Z3341,Z4108⟩⟩,⟨⟨(R u65 Z127 65),Z1197,Z2602,Z3858⟩,⟨(R u65 Z434 65),Z1399,Z2859,Z3953⟩,⟨(R Z668 u93 93),(R (R Z1654 u95 95) u128 128),(R (R Z3123 u108 108) u128 128),Z4033⟩,⟨Z966,Z2093,Z3540,Z4128⟩⟩,⟨⟨(R u65 Z226 65),Z1236,Z2652,Z3883⟩,⟨Z512,Z1433,Z2938,Z3971⟩,⟨Z761,Z1780,(R Z3200 u46 46),(R (R Z4054 u43 43) u93 93)⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3613,Z4158⟩⟩,⟨⟨Z310,(R u82 Z1319 82),Z2707,Z3913⟩,⟨Z557,Z1501,Z2990,Z3991⟩,⟨(R (R u16 Z802 16) u48 48),Z1866,(R u63 Z3265 63),Z4075⟩,⟨(R u18 Z1094 18),(R Z2300 u46 46),Z3704,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1161,Z2513,Z3816⟩,⟨Z353,Z1367,(R (R Z2805 u102 102) u114 114),Z3939⟩,⟨Z632,(R u63 Z1563 63),Z3073,(R Z4018 u93 93)⟩,⟨Z926,(R u112 (R u104 Z2042 104) 112),Z3465,Z4112⟩⟩,⟨⟨Z139,Z1210,(R Z2616 u55 55),Z3862⟩,⟨(R u65 Z446 65),Z1403,(R (R Z2880 u40 40) u55 55),Z3958⟩,⟨(R u110 Z704 110),(R u34 (R u1 Z1663 1) 34),(R u63 Z3128 63),Z4038⟩,⟨(R u18 Z971 18),Z2103,Z3572,Z4132⟩⟩,⟨⟨(R u65 Z237 65),Z1259,Z2657,Z3895⟩,⟨Z539,Z1441,Z2958,Z3977⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1792,(R (R Z3225 u125 125) u128 128),(R Z4060 u93 93)⟩,⟨Z1023,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3619,Z4162⟩⟩,⟨⟨Z319,(R u82 Z1328 82),(R Z2724 u55 55),Z3917⟩,⟨Z565,Z1509,Z2997,(R Z3996 u43 43)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,(R u63 Z3271 63),Z4079⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3739,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R (R Z2539 u97 97) u114 114),Z3828⟩,⟨(R u104 Z398 104),(R Z1388 u95 95),(R u127 (R u119 Z2841 119) 127),Z3943⟩,⟨Z645,(R u63 Z1571 63),Z3094,(R Z4023 u43 43)⟩,⟨Z941,(R u112 (R u104 Z2055 104) 112),Z3495,(R Z4118 u43 43)⟩⟩,⟨⟨Z187,Z1217,Z2623,Z3874⟩,⟨(R u65 Z452 65),Z1421,(R u119 Z2889 119),Z3962⟩,⟨(R Z718 u80 80),(R u34 (R Z1729 u2 2) 34),(R u63 Z3138 63),Z4045⟩,⟨(R u18 Z983 18),(R Z2114 u97 97),Z3578,Z4147⟩⟩,⟨⟨Z281,(R Z1283 u93 93),Z2678,Z3900⟩,⟨Z545,Z1453,(R Z2962 u123 123),Z3981⟩,⟨(R u16 Z780 16),(R u104 (R u98 Z1826 98) 104),(R u63 Z3236 63),(R Z4064 u93 93)⟩,⟨Z1038,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3641,Z4166⟩⟩,⟨⟨Z331,Z1341,Z2755,Z3922⟩,⟨Z599,Z1516,Z3007,Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3325,Z4093⟩,⟨(R u82 Z1120 82),(R u110 Z2365 110),Z3765,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1189,(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2849 119) 127),Z3947⟩,⟨Z657,Z1617,(R (R Z3119 u123 123) u128 128),Z4029⟩,⟨Z961,Z2070,Z3517,(R Z4122 u43 43)⟩⟩,⟨⟨(R u1 Z205 1),Z1226,(R u119 Z2633 119),Z3879⟩,⟨Z497,Z1427,Z2920,Z3966⟩,⟨Z735,Z1752,Z3188,Z4049⟩,⟨(R u82 Z999 82),(R u34 Z2125 34),Z3593,Z4154⟩⟩,⟨⟨Z306,(R u18 Z1299 18),Z2691,Z3906⟩,⟨Z551,Z1470,Z2968,(R Z3985 u93 93)⟩,⟨(R u16 Z788 16),(R u104 (R u98 Z1838 98) 104),(R u63 Z3242 63),Z4069⟩,⟨(R Z1070 u93 93),Z2276,Z3682,(R Z1070 u93 93)⟩⟩,⟨⟨Z341,Z1350,Z2762,Z3928⟩,⟨(R (R Z617 u80 80) u108 108),Z1540,(R Z3017 u114 114),Z4009⟩,⟨(R u82 Z903 82),(R (R Z1979 u40 40) u55 55),Z3333,Z4101⟩,⟨Z1130,(R u110 (R Z2380 u102 102) 110),Z3787,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1153 u55 55),Z2499,Z3806⟩,⟨Z349,Z1363,Z2779,Z3936⟩,⟨Z626,(R u63 Z1557 63),(R u63 Z3031 63),Z4014⟩,⟨Z917,(R u119 (R u104 Z1994 104) 119),Z3462,Z4109⟩⟩,⟨⟨(R u65 Z128 65),Z1200,Z2604,Z3859⟩,⟨(R u65 Z437 65),Z1400,Z2870,Z3955⟩,⟨(R Z669 u93 93),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3125 63),(R Z4034 u93 93)⟩,⟨Z967,Z2094,Z3542,Z4129⟩⟩,⟨⟨(R u65 Z231 65),Z1242,Z2654,Z3884⟩,⟨Z518,Z1437,Z2946,Z3973⟩,⟨(R (R Z771 u80 80) u95 95),Z1781,(R Z3201 u46 46),(R Z4055 u93 93)⟩,⟨(R u82 Z1010 82),(R u110 (R u98 Z2160 98) 110),Z3614,Z4159⟩⟩,⟨⟨Z314,(R u82 Z1322 82),Z2710,Z3914⟩,⟨Z558,Z1503,Z2992,Z3993⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R u63 Z3266 63),Z4076⟩,⟨(R u82 Z1103 82),(R u110 Z2307 110),Z3733,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u119 Z1162 119),Z2525,Z3817⟩,⟨Z385,Z1370,(R u127 (R u119 Z2834 119) 127),Z3940⟩,⟨Z634,(R u63 Z1566 63),Z3086,Z4019⟩,⟨Z934,(R u112 (R u104 Z2045 104) 112),Z3467,Z4113⟩⟩,⟨⟨Z172,Z1211,(R Z2619 u55 55),Z3864⟩,⟨(R u65 Z447 65),Z1404,(R Z2881 u55 55),Z3959⟩,⟨(R u110 Z707 110),(R u34 (R u1 Z1666 1) 34),(R u63 Z3135 63),(R Z4039 u43 43)⟩,⟨(R u18 Z972 18),Z2106,Z3574,Z4141⟩⟩,⟨⟨(R u65 Z238 65),Z1265,Z2664,Z3896⟩,⟨Z542,Z1444,(R (R Z2959 u123 123) u125 125),Z3978⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1795 u97 97),(R u63 Z3232 63),(R Z4061 u93 93)⟩,⟨Z1025,(R (R Z2218 u108 108) u111 111),Z3620,Z4163⟩⟩,⟨⟨Z320,(R u82 Z1329 82),(R Z2726 u55 55),Z3918⟩,⟨(R u16 Z571 16),Z1510,Z2998,Z3997⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1900 u97 97) u102 102),(R u63 Z3273 63),(R Z4081 u43 43)⟩,⟨(R u82 Z1114 82),(R u112 (R u110 Z2356 110) 112),Z3741,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨(R Z400 u80 80),(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2843 119) 127),Z3944⟩,⟨Z646,(R u63 Z1572 63),Z3096,Z4024⟩,⟨Z948,(R u112 (R u104 Z2057 104) 112),Z3496,(R Z4119 u43 43)⟩⟩,⟨⟨(R Z190 u66 66),Z1222,(R u119 Z2626 119),Z3875⟩,⟨Z455,Z1423,(R u119 (R u104 Z2891 104) 119),Z3963⟩,⟨Z724,(R u98 Z1736 98),(R u63 Z3139 63),Z4046⟩,⟨(R u18 Z985 18),(R Z2115 u97 97),Z3579,Z4149⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R Z1286 u93 93),Z2681,Z3901⟩,⟨Z547,Z1455,(R (R Z2964 u123 123) u125 125),Z3982⟩,⟨(R u16 Z782 16),(R u98 Z1828 98),(R u63 Z3237 63),Z4065⟩,⟨Z1044,(R (R Z2222 u111 111) u123 123),Z3651,Z4167⟩⟩,⟨⟨Z334,Z1343,Z2756,Z3923⟩,⟨(R (R Z613 u80 80) u108 108),Z1519,(R Z3012 u114 114),Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),Z1971,Z3327,Z4095⟩,⟨(R u82 Z1121 82),(R u112 (R u110 Z2367 110) 112),Z3773,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1190,Z2594,Z3835⟩,⟨(R u1 Z423 1),Z1394,(R u127 (R u119 Z2850 119) 127),Z3949⟩,⟨Z659,Z1628,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4030⟩,⟨Z963,Z2083,Z3536,(R Z4123 u43 43)⟩⟩,⟨⟨(R u1 Z207 1),Z1228,(R u119 Z2639 119),Z3880⟩,⟨Z498,Z1428,Z2933,Z3967⟩,⟨Z739,Z1765,Z3195,(R Z4050 u93 93)⟩,⟨(R u82 Z1000 82),(R u34 Z2131 34),Z3594,Z4155⟩⟩,⟨⟨Z307,(R u18 Z1303 18),Z2693,(R Z3907 u43 43)⟩,⟨Z554,Z1471,Z2969,(R Z3986 u93 93)⟩,⟨(R u16 Z789 16),Z1852,(R u63 Z3243 63),Z4071⟩,⟨Z1076,Z2291,Z3684,Z1076⟩⟩,⟨⟨Z342,Z1355,Z2763,(R Z3929 u43 43)⟩,⟨Z618,Z1541,(R u63 Z3019 63),Z4010⟩,⟨(R u82 Z906 82),(R (R Z1982 u40 40) u55 55),Z3335,(R Z4103 u43 43)⟩,⟨Z1140,(R u63 Z2396 63),Z3789,Z1140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1154 u55 55),Z2511,Z3808⟩,⟨Z350,Z1364,Z2788,Z3937⟩,⟨Z628,(R u63 Z1560 63),(R u63 Z3036 63),Z4016⟩,⟨Z922,(R u119 Z1996 119),Z3463,Z4110⟩⟩,⟨⟨(R u65 Z129 65),Z1201,Z2614,Z3860⟩,⟨(R u65 Z440 65),Z1401,Z2872,Z3956⟩,⟨(R Z670 u93 93),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3126 63),Z4035⟩,⟨Z969,Z2096,Z3543,Z4130⟩⟩,⟨⟨(R u65 Z232 65),Z1247,Z2655,Z3885⟩,⟨Z524,Z1438,Z2947,Z3975⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1789,(R u110 Z3222 110),(R Z4057 u93 93)⟩,⟨(R u82 Z1011 82),(R u110 (R u98 Z2161 98) 110),Z3615,Z4160⟩⟩,⟨⟨Z316,(R u82 Z1323 82),(R Z2721 u55 55),Z3915⟩,⟨Z559,Z1504,Z2994,Z3994⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R u63 Z3268 63),Z4077⟩,⟨(R u82 Z1107 82),(R u110 Z2309 110),Z3735,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u119 Z1165 119),(R (R Z2537 u97 97) u114 114),Z3826⟩,⟨(R u104 Z386 104),Z1375,(R u127 (R u119 Z2837 119) 127),Z3941⟩,⟨Z637,(R u63 Z1568 63),Z3092,Z4020⟩,⟨Z935,(R u112 (R u104 Z2046 104) 112),Z3469,(R Z4114 u43 43)⟩⟩,⟨⟨Z184,Z1213,(R Z2620 u55 55),Z3866⟩,⟨(R u65 Z449 65),Z1412,(R (R Z2883 u40 40) u55 55),Z3960⟩,⟨(R u110 Z715 110),(R u34 (R u1 Z1668 1) 34),(R u63 Z3136 63),Z4040⟩,⟨(R u18 Z974 18),Z2109,Z3575,Z4143⟩⟩,⟨⟨Z244,Z1277,Z2665,Z3897⟩,⟨Z543,Z1446,(R (R Z2960 u123 123) u125 125),Z3979⟩,⟨(R u16 Z778 16),Z1799,(R u63 Z3233 63),(R Z4062 u93 93)⟩,⟨Z1032,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3632,Z4164⟩⟩,⟨⟨Z328,(R u82 Z1331 82),(R Z2751 u125 125),Z3919⟩,⟨(R u16 Z572 16),Z1513,Z3003,Z3998⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u102 102),Z3317,Z4083⟩,⟨(R u82 Z1115 82),(R u112 (R u110 Z2358 110) 112),Z3756,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1186,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),(R Z3945 u93 93)⟩,⟨Z648,(R u63 Z1573 63),Z3112,Z4026⟩,⟨Z952,(R u104 (R Z2060 u102 102) 104),Z3498,(R Z4120 u43 43)⟩⟩,⟨⟨(R Z191 u66 66),Z1223,(R u119 Z2627 119),Z3876⟩,⟨Z486,Z1425,(R u119 (R u104 Z2895 104) 119),Z3964⟩,⟨(R u16 Z725 16),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R u63 Z3140 63),Z4047⟩,⟨(R u82 Z997 82),Z2117,Z3589,Z4151⟩⟩,⟨⟨Z300,Z1288,Z2682,(R Z3902 u93 93)⟩,⟨Z548,Z1464,Z2965,Z3983⟩,⟨(R u16 Z783 16),(R u98 Z1829 98),(R u63 Z3239 63),Z4067⟩,⟨Z1048,Z2239,Z3670,Z1048⟩⟩,⟨⟨Z335,Z1344,Z2757,(R Z3924 u93 93)⟩,⟨(R (R Z614 u80 80) u108 108),Z1538,(R Z3015 u114 114),Z4007⟩,⟨(R u82 Z901 82),Z1973,Z3328,Z4097⟩,⟨Z1126,(R u112 (R u110 Z2368 110) 112),Z3774,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1191,Z2596,Z3837⟩,⟨(R u1 Z424 1),Z1395,(R u127 (R u119 Z2852 119) 127),(R Z3950 u43 43)⟩,⟨(R Z665 u93 93),Z1643,(R (R Z3121 u108 108) u123 123),Z4031⟩,⟨Z964,(R Z2086 u43 43),Z3538,Z4125⟩⟩,⟨⟨(R u1 Z212 1),Z1231,(R Z2644 u123 123),Z3881⟩,⟨(R Z509 u66 66),Z1430,Z2934,Z3969⟩,⟨Z742,(R Z1768 u43 43),(R Z3198 u46 46),(R Z4051 u93 93)⟩,⟨(R u82 Z1007 82),(R u110 (R u98 Z2148 98) 110),Z3595,Z4156⟩⟩,⟨⟨Z308,(R u18 Z1306 18),(R Z2696 u114 114),Z3908⟩,⟨Z555,Z1473,Z2977,Z3987⟩,⟨(R u16 Z791 16),Z1854,(R u63 Z3246 63),Z4073⟩,⟨(R u18 Z1087 18),(R Z2297 u46 46),Z3686,(R u18 Z1087 18)⟩⟩,⟨⟨Z343,Z1356,Z2767,Z3930⟩,⟨Z621,Z1542,(R u63 Z3023 63),Z4011⟩,⟨(R u82 Z907 82),(R (R Z1983 u40 40) u55 55),Z3337,Z4104⟩,⟨Z1141,(R u63 Z2398 63),Z3799,Z1141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
