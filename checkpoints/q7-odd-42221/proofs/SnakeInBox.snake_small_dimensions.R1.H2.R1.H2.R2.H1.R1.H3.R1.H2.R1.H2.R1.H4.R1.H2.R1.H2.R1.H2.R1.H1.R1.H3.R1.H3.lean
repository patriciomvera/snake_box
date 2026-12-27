import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2486948 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 30239992635415) (lf 107598382910851810972958756) (lf 3195211)) (node (lf 1237015) (lf 140200551833775) (lf 7315693645) (lf 1490998)) (node (lf 6375596055) (lf 14832738501) (lf 7986798679) (lf 6375596055)) (node (lf 1384489) (lf 119311374647496) (lf 3482023) (lf 1384489))) (node (node (lf 1122313) (lf 3825655849) (lf 108203214755541699262988326) (lf 3490145)) (node (lf 118209782210711) (lf 46734412161093) (lf 7449927727) (lf 118209782210711)) (node (lf 270353) (lf 14430150867) (lf 8523833403) (lf 270353)) (node (lf 3959808043) (lf 8389369947) (lf 3211543) (lf 3959808043))) (node (node (lf 1207006482650996740) (lf 9224227823600260169882) (lf 57731273269289) (lf 3244399)) (node (lf 828750302635278472) (lf 56630687899719) (lf 958563) (lf 828750302635278472)) (node (lf 55528088969251) (lf 119311307530437) (lf 114852565098911132447113276) (lf 55528088969251)) (node (lf 7449468967) (lf 6376087583) (lf 3391789) (lf 7449468967))) (node (node (lf 10805715081) (lf 4228309023) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 981886983952621714) (lf 119310502109321) (lf 2023635) (lf 981886983952621714)) (node (lf 30239724216359) (lf 9076798002144061472918) (lf 141304358887615) (lf 30239724216359)) (node (lf 1499315) (lf 1585317652275527712) (lf 3440961) (lf 1499315)))) (node (node (node (lf 1089541) (lf 93696104730989123407757334) (lf 130307497681093) (lf 3424597)) (node (lf 47830836387863) (lf 1144019320927797406) (lf 68726792429645) (lf 1638472)) (node (lf 12819112095) (lf 14832738445) (lf 17114783959) (lf 12819112095)) (node (lf 10920940896786378440712) (lf 6376087579) (lf 3195149) (lf 10920940896786378440712))) (node (node (lf 40133852274697) (lf 12416639145) (lf 9076870068535266394310) (lf 3391845)) (node (lf 1253401) (lf 11953868503918762827780) (lf 13503584176538450182190) (lf 1253401)) (node (lf 1335331) (lf 14430134419) (lf 16980599003) (lf 1335331)) (node (lf 10994736881380318601250) (lf 8389369933) (lf 3195163) (lf 10994736881380318601250))) (node (node (lf 1302673) (lf 8389107771) (lf 7047028777) (lf 3408241)) (node (lf 972878685320454280) (lf 14362935495) (lf 974947) (lf 972878685320454280)) (node (lf 55528088969221) (lf 120960574963908) (lf 1153060609606910140) (lf 55528088969221)) (node (lf 11745452199) (lf 12913288357382577635358) (lf 3408183) (lf 11745452199))) (node (node (lf 1204243) (lf 34638576148527) (lf 15906726059) (lf 3506557)) (node (lf 14832607387) (lf 8560262138234951729288) (lf 2056371) (lf 14832607387)) (node (lf 56628540203047) (lf 48934106603545) (lf 9445881521099733975230) (lf 56628540203047)) (node (lf 12550856883) (lf 6778806307) (lf 3547567) (lf 12550856883)))) (node (node (node (lf 2483134469) (lf 105015642742935) (lf 130307497435301) (lf 3424599)) (node (lf 10256777031044749778962) (lf 4094107681) (lf 139104127639781) (lf 1884262)) (node (lf 14966579355) (lf 663625) (lf 16577650871) (lf 14966579355)) (node (lf 101716168319113) (lf 14832853147) (lf 3211535) (lf 101716168319113))) (node (node (lf 92919001325701) (lf 101717040758936) (lf 9076870068535266164902) (lf 3359079)) (node (lf 84628054252200188107210772) (lf 117111478853765) (lf 139654017663150) (lf 84628054252200188107210772)) (node (lf 11476967587) (lf 46734814781461) (lf 17114816699) (lf 11476967587)) (node (lf 1351112876378849292) (lf 16980353243) (lf 3227943) (lf 1351112876378849292))) (node (node (lf 1187857) (lf 16980091067) (lf 128108474212521) (lf 3539313)) (node (lf 1270064574955216914) (lf 44535120453701) (lf 1007699) (lf 1270064574955216914)) (node (lf 15369281699) (lf 103367511432038939215151126) (lf 2089087) (lf 15369281699)) (node (lf 16040452263) (lf 122610177982622) (lf 3522871) (lf 16040452263))) (node (node (lf 82814444134824463330082835) (lf 69823216672815) (lf 15772442795) (lf 3408255)) (node (lf 120957017735308) (lf 1794253) (lf 1126035161941164210) (lf 120957017735308)) (node (lf 127004935774371) (lf 5973385289) (lf 2105598) (lf 127004935774371)) (node (lf 12685090995) (lf 15772459235) (lf 3227975) (lf 12685090995)))) (node (node (node (lf 11074117765) (lf 9076626847213796245654) (lf 1062975421309026468) (lf 3375457)) (node (lf 100615985504407) (lf 175926021685280) (lf 1957999) (lf 100615985504407)) (node (lf 1318945) (lf 5839167571) (lf 8389615707) (lf 1318945)) (node (lf 8560118009301034123400) (lf 14698569883) (lf 3375377) (lf 8560118009301034123400))) (node (node (lf 110511187435657) (lf 94905178124558541550665754) (lf 57731273498697) (lf 3539303)) (node (lf 101715094462601) (lf 954875284611965060) (lf 202317522337872) (lf 101715094462601)) (node (lf 12013854883) (lf 102762974726248130400632852) (lf 14020088513050675347548) (lf 12013854883)) (node (lf 1351139265865875468) (lf 16980353229) (lf 3457321) (lf 1351139265865875468))) (node (node (lf 10035389081661512712200) (lf 4228341807) (lf 1925227) (lf 3449251)) (node (lf 12550627475) (lf 99135754527527676485861384) (lf 679987) (lf 12550627475)) (node (lf 15369281669) (lf 9076798002144061571270) (lf 14093884496544902398014) (lf 15369281669)) (node (lf 1466419) (lf 6241787937) (lf 3277119) (lf 1466419))) (node (node (lf 945853788618670227) (lf 105015911309471) (lf 893035) (lf 125354526933016)) (node (lf 120958896832652) (lf 5167947789) (lf 2023543) (lf 120958896832652)) (node (lf 127005875298467) (lf 119311441764553) (lf 3252619) (lf 127005875298467)) (node (lf 12349489316) (lf 15772442787) (lf 3424585) (lf 12349489316))))) (node (node (node (node (lf 1204357) (lf 93694038668630720082395158) (lf 107598678058756990325784612) (lf 3244363)) (node (lf 30238247673875) (lf 140200551833759) (lf 893029) (lf 1523770)) (node (lf 6375858207) (lf 15906480325) (lf 7986798647) (lf 6375858207)) (node (lf 10920940896786378440740) (lf 119311374647448) (lf 3547567) (lf 10920940896786378440740))) (node (node (lf 22541666164741) (lf 3825655833) (lf 108203214782563297027211302) (lf 3514795)) (node (lf 819742003801809042) (lf 55531042054213) (lf 8523735087) (lf 819742003801809042)) (node (lf 10805829785) (lf 14698586323) (lf 8255266875) (lf 10805829785)) (node (lf 3959775267) (lf 68725718605909) (lf 3227927) (lf 3959775267))) (node (node (lf 13758472325) (lf 1548349) (lf 7047258185) (lf 3285391)) (node (lf 972865490711134344) (lf 179226167279687) (lf 958547) (lf 972865490711134344)) (node (lf 6778298403) (lf 990910679573217476) (lf 14020088509751603462204) (lf 6778298403)) (node (lf 7449600047) (lf 8523604055) (lf 3457325) (lf 7449600047))) (node (node (lf 11879587985) (lf 8523341879) (lf 16040960235) (lf 3416479)) (node (lf 12684894363) (lf 128107668906121) (lf 2023603) (lf 12684894363)) (node (lf 56628003282983) (lf 9076798001593970114710) (lf 140204578824383) (lf 56628003282983)) (node (lf 1532083) (lf 1859683) (lf 3473729) (lf 1532083)))) (node (node (node (lf 872488965) (lf 93696104730988573316399126) (lf 130307497681061) (lf 3473749)) (node (lf 47832447000599) (lf 4228358201) (lf 8389501029) (lf 1736788)) (node (lf 14966595743) (lf 15906480269) (lf 17114783927) (lf 14966595743)) (node (lf 10920940896786378424328) (lf 104576584825608357357961242) (lf 3244301) (lf 10920940896786378424328))) (node (node (lf 40134926016521) (lf 12416639129) (lf 9076870068535266394278) (lf 3424613)) (node (lf 31337759301653) (lf 117111747322053) (lf 140203773485287) (lf 31337759301653)) (node (lf 2617548835) (lf 14698569875) (lf 16980598971) (lf 2617548835)) (node (lf 129205167055019) (lf 68725718556749) (lf 3244315) (lf 129205167055019))) (node (node (lf 1433745) (lf 1024061) (lf 128108608659657) (lf 3441009)) (node (lf 1269787) (lf 15436677319) (lf 974931) (lf 1269787)) (node (lf 6778298373) (lf 120960776315076) (lf 1153060609606779068) (lf 6778298373)) (node (lf 12819226795) (lf 140202699612375) (lf 3424567) (lf 12819226795))) (node (node (lf 1543675923) (lf 34638576148511) (lf 16040943843) (lf 3539325)) (node (lf 14832607393) (lf 8560262142083443769480) (lf 1859795) (lf 14832607393)) (node (lf 10847144907794660253730) (lf 5973401673) (lf 9445881521099197104318) (lf 10847144907794660253730)) (node (lf 12282388643) (lf 6913024035) (lf 3178821) (lf 12282388643)))) (node (node (node (lf 4630618117) (lf 7010591510958326464662) (lf 1062977070778040516) (lf 3490135)) (node (lf 10256777044239291965458) (lf 1441185969646010400) (lf 139104127590605) (lf 2064508)) (node (lf 12819095703) (lf 5436416017) (lf 2056315) (lf 12819095703)) (node (lf 128105521160357) (lf 14967070931) (lf 3244303) (lf 128105521160357))) (node (node (lf 110511187370117) (lf 1531963) (lf 9076870067985174806694) (lf 3424615)) (node (lf 84628054252200188107210760) (lf 125907571875973) (lf 7449976913) (lf 84628054252200188107210760)) (node (lf 12013838499) (lf 51132995510293) (lf 16846250171) (lf 12013838499)) (node (lf 1351139265865924644) (lf 139103053717709) (lf 3375401) (lf 1351139265865924644))) (node (node (lf 1140957193) (lf 2072765) (lf 128108541542568) (lf 3359091)) (node (lf 10671579283) (lf 57729796874311) (lf 1007667) (lf 10671579283)) (node (lf 11342749829) (lf 103367511405016791359471638) (lf 69826438225983) (lf 11342749829)) (node (lf 16040583343) (lf 139652943790238) (lf 3359035) (lf 16040583343))) (node (node (lf 10403111059) (lf 69823216672799) (lf 9224444023324234498218) (lf 3441023)) (node (lf 120958896832666) (lf 1925339) (lf 8389566565) (lf 120958896832666)) (node (lf 100617059377319) (lf 5973385241) (lf 2105596) (lf 100617059377319)) (node (lf 12685090981) (lf 15369789603) (lf 3260743) (lf 12685090981)))) (node (node (node (lf 13221601413) (lf 9076653869361651826838) (lf 1892455) (lf 3408225)) (node (lf 118209782161559) (lf 175926021652512) (lf 7449960551) (lf 118209782161559)) (node (lf 270367) (lf 6107603027) (lf 8389615675) (lf 270367)) (node (lf 8560118009301034107016) (lf 9224371956933029675162) (lf 3457297) (lf 8560118009301034107016))) (node (node (lf 110512261243017) (lf 9224227824150620029098) (lf 57731273498665) (lf 3539307)) (node (lf 119307280507017) (lf 1026932878649892996) (lf 202317388120144) (lf 119307280507017)) (node (lf 15235113123) (lf 102762974708232082422267924) (lf 14020088513050675347516) (lf 15235113123)) (node (lf 3154468903) (lf 1826911) (lf 3506473) (lf 3154468903))) (node (node (lf 9731940489) (lf 4228341791) (lf 7449976939) (lf 3187075)) (node (lf 14698111123) (lf 119310502125765) (lf 111830139851395718072385586) (lf 14698111123)) (node (lf 1026913085091496068) (lf 8191327264458147414166) (lf 14093884496544365527102) (lf 1026913085091496068)) (node (lf 3959873587) (lf 1585318752055656528) (lf 3350935) (lf 3959873587))) (node (node (lf 46730922074131) (lf 140200551866551) (lf 68726792478821) (lf 1245208)) (node (lf 2214846487) (lf 7315628109) (lf 8523800679) (lf 2214846487)) (node (lf 127005875364007) (lf 119311441764505) (lf 3260675) (lf 127005875364007)) (node (lf 12617924772) (lf 1053968771944571042) (lf 3490121) (lf 12617924772))))) (node (node (node (node (lf 1335443) (lf 93696104730989123407855654) (lf 107598678076771388835266596) (lf 3342667)) (node (lf 47830433718291) (lf 860289795624386718) (lf 1024109) (lf 138550948364346)) (node (lf 10805829787) (lf 13758931085) (lf 7986667575) (lf 10805829787)) (node (lf 10920940888539839889416) (lf 119311374549144) (lf 3227913) (lf 10920940888539839889416))) (node (node (lf 40134925950981) (lf 31339772715033) (lf 131407277777063) (lf 3539297)) (node (lf 963857191877664914) (lf 55531042086981) (lf 69826438324327) (lf 963857191877664914)) (node (lf 10805780625) (lf 14295916691) (lf 17114833147) (lf 10805780625)) (node (lf 7181131819) (lf 6241820749) (lf 3277079) (lf 7181131819))) (node (node (lf 112159850864772) (lf 499771) (lf 7047258153) (lf 3342703)) (node (lf 972878685320454294) (lf 179227241021511) (lf 958515) (lf 972878685320454294)) (node (lf 2751766533) (lf 120960776315090) (lf 141304224768237) (lf 2751766533)) (node (lf 11879702695) (lf 6376054815) (lf 3522861) (lf 11879702695))) (node (node (lf 14027071633) (lf 8523341871) (lf 15906726115) (lf 3441021)) (node (lf 14832378011) (lf 7969930299079227113608) (lf 2056419) (lf 14832378011)) (node (lf 56628540153895) (lf 1777753) (lf 9445881521099734106334) (lf 56628540153895)) (node (lf 1466531) (lf 6913040483) (lf 3506497) (lf 1466531)))) (node (node (node (lf 2483101701) (lf 105015777091751) (lf 125909316706469) (lf 3359063)) (node (lf 47832446984211) (lf 4228358177) (lf 7315693645) (lf 1753174)) (node (lf 10671579287) (lf 1712209) (lf 16577781975) (lf 10671579287)) (node (lf 97318121824421) (lf 14967087323) (lf 3326221) (lf 97318121824421))) (node (node (lf 40134926082057) (lf 101717107875993) (lf 8781695141208057757862) (lf 3457381)) (node (lf 31338296188951) (lf 125907840344261) (lf 140203773452463) (lf 31338296188951)) (node (lf 2886000675) (lf 981902380739747986) (lf 17114816747) (lf 2886000675)) (node (lf 128654538793122) (lf 139103053766869) (lf 3326235) (lf 128654538793122))) (node (node (lf 1433759) (lf 1548475) (lf 128108608659625) (lf 3457393)) (node (lf 50031738740763) (lf 15436792007) (lf 974899) (lf 50031738740763)) (node (lf 11342749859) (lf 1761367) (lf 1139548160517701820) (lf 11342749859)) (node (lf 16040452267) (lf 140202699612319) (lf 3473719) (lf 16040452267))) (node (node (lf 1812111379) (lf 69823216705591) (lf 16846282987) (lf 3359103)) (node (lf 14832607373) (lf 8560262142083443753096) (lf 1859763) (lf 14832607373)) (node (lf 10847144912193109418018) (lf 5973401625) (lf 9445881518900173848766) (lf 10847144912193109418018)) (node (lf 12282388627) (lf 7181459491) (lf 3227973) (lf 12282388627)))) (node (node (node (lf 11074084997) (lf 9076653869361651925158) (lf 1062977070778040484) (lf 3490139)) (node (lf 100615582834835) (lf 175926021685304) (lf 130307833233612) (lf 2080894)) (node (lf 14966579351) (lf 663569) (lf 8523849851) (lf 14966579351)) (node (lf 8560118009301034123428) (lf 16846151899) (lf 3260687) (lf 8560118009301034123428))) (node (node (lf 110512261111941) (lf 94902964506261946789871642) (lf 1908841) (lf 3457383)) (node (lf 84628054252200188107194376) (lf 125908377247941) (lf 202317522370664) (lf 84628054252200188107194376)) (node (lf 15235063971) (lf 102762974726248130400632900) (lf 16846119099) (lf 15235063971)) (node (lf 1351139264657915916) (lf 14832804045) (lf 3408169) (lf 1351139264657915916))) (node (node (lf 5435957261) (lf 1564735) (lf 128108541313192) (lf 3424627)) (node (lf 12550660251) (lf 99135754527523827993837576) (lf 811091) (lf 12550660251)) (node (lf 15369314469) (lf 103367511432038939215052822) (lf 14093884496544902529118) (lf 15369314469)) (node (lf 11879694504) (lf 6376104017) (lf 3391803) (lf 11879694504))) (node (node (lf 12013756563) (lf 96114251522628260181950494) (lf 1941613) (lf 3506559)) (node (lf 990895282853200012) (lf 15705260236) (lf 8389566549) (lf 990895282853200012)) (node (lf 127005338443943) (lf 48933972287513) (lf 3195139) (lf 127005338443943)) (node (lf 103366442500260) (lf 15772475619) (lf 3342663) (lf 103366442500260)))) (node (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 108203214782563847118798918) (lf 3440993)) (node (lf 100615985488019) (lf 175925887434784) (lf 8523735147) (lf 100615985488019)) (node (lf 2214797329) (lf 5704933395) (lf 8523833451) (lf 2214797329)) (node (lf 1400875) (lf 1810525) (lf 3358995) (lf 1400875))) (node (node (lf 1155085) (lf 9224227824150620029082) (lf 7047274569) (lf 3162479)) (node (lf 119309428007063) (lf 1026937276964839556) (lf 974965) (lf 119309428007063)) (node (lf 8338730055520019054755) (lf 102762974726248130400518164) (lf 14020088513050675216444) (lf 8338730055520019054755)) (node (lf 7449468971) (lf 6376087639) (lf 3522857) (lf 7449468971))) (node (node (lf 10805715085) (lf 8523341883) (lf 7315742819) (lf 3219847)) (node (lf 14698373275) (lf 119311039013061) (lf 2056439) (lf 14698373275)) (node (lf 1368103) (lf 9076798002144061571222) (lf 14093884494345342271550) (lf 1368103)) (node (lf 3691405347) (lf 1585318752055656480) (lf 3375425) (lf 3691405347))) (node (node (lf 46730922074117) (lf 140200551866543) (lf 8389501035) (lf 1376296)) (node (lf 2080595991) (lf 14027432133) (lf 8523800663) (lf 2080595991)) (node (lf 819750800968704162) (lf 119311441666201) (lf 3326211) (lf 819750800968704162)) (node (lf 12617973924) (lf 107598678076773038304280644) (lf 3539273) (lf 12617973924))))) (node (node (node (node (lf 10872832132) (lf 93696104730989123407855638) (lf 107598678076773038304034852) (lf 3391829)) (node (lf 30238650343447) (lf 1144019321196232862) (lf 893005) (lf 125357748158536)) (node (lf 10805829783) (lf 15906611405) (lf 17114783975) (lf 10805829783)) (node (lf 89464347826474012186542088) (lf 1794139) (lf 3178765) (lf 89464347826474012186542088))) (node (node (lf 22541666230281) (lf 3825541145) (lf 131407143297191) (lf 3375461)) (node (lf 963870386419851410) (lf 55531042021381) (lf 69826438291503) (lf 963870386419851410)) (node (lf 88521290481808) (lf 14698602707) (lf 16980599019) (lf 88521290481808)) (node (lf 58827831861283) (lf 8389369941) (lf 3424537) (lf 58827831861283))) (node (node (lf 148437157003280) (lf 8389107771) (lf 57731139051561) (lf 3375473)) (node (lf 972878684850667656) (lf 127008023060679) (lf 1007735) (lf 972878684850667656)) (node (lf 6778331173) (lf 118761551708356) (lf 141304224653533) (lf 6778331173)) (node (lf 12819243183) (lf 8523603999) (lf 3359031) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 8523341855) (lf 16846266603) (lf 3473789)) (node (lf 12684845197) (lf 8560226109437932765320) (lf 2056403) (lf 12684845197)) (node (lf 56628540137507) (lf 5973401685) (lf 9445881521099734106302) (lf 56628540137507)) (node (lf 1466515) (lf 7181475939) (lf 3522881) (lf 1466515)))) (node (node (node (lf 1409392645) (lf 105015777091735) (lf 128108474179749) (lf 3408215)) (node (lf 47832447049751) (lf 4228325409) (lf 8389501005) (lf 1867876)) (node (lf 12819095707) (lf 663629) (lf 16577781943) (lf 12819095707)) (node (lf 92919941079177) (lf 16846135515) (lf 3162383) (lf 92919941079177))) (node (node (lf 9740205143287027277828) (lf 12416524441) (lf 9076843046387410583718) (lf 3539301)) (node (lf 31338296188949) (lf 125908377215173) (lf 131407344877742) (lf 31338296188949)) (node (lf 11208532131) (lf 1744981) (lf 17114816731) (lf 11208532131)) (node (lf 128655344124075) (lf 14832853205) (lf 3211559) (lf 128655344124075))) (node (node (lf 11678236816) (lf 16980091067) (lf 128108608430249) (lf 3482023)) (node (lf 50031738707987) (lf 1646665) (lf 1007715) (lf 50031738707987)) (node (lf 125905424130211) (lf 103367511432038939215151174) (lf 1153060608667254972) (lf 125905424130211)) (node (lf 12819226791) (lf 140202699579551) (lf 3506487) (lf 12819226791))) (node (node (lf 1812127763) (lf 69823216705567) (lf 16040943787) (lf 3383707)) (node (lf 103364831690892) (lf 181426532859980) (lf 1728691) (lf 103364831690892)) (node (lf 100616656707747) (lf 48934106505241) (lf 9408965512754617893054) (lf 100616656707747)) (node (lf 12550824083) (lf 15504023779) (lf 3211591) (lf 12550824083)))) (node (node (node (lf 13221568645) (lf 9076653869361651925142) (lf 1044961022799544484) (lf 3211615)) (node (lf 118207768879251) (lf 1441185969646010400) (lf 138554371817676) (lf 118207768879251)) (node (lf 14966841503) (lf 1728595) (lf 8389615723) (lf 14966841503)) (node (lf 8560118005452542083208) (lf 14967070875) (lf 3326223) (lf 8560118005452542083208))) (node (node (lf 92919001391241) (lf 94905178124558541550665770) (lf 7047274597) (lf 3506535)) (node (lf 119307817394327) (lf 125908377182341) (lf 202317522370640) (lf 119307817394327)) (node (lf 11476983971) (lf 102762089264516544363790356) (lf 2072701) (lf 11476983971)) (node (lf 1351139265865924620) (lf 16980353237) (lf 3424553) (lf 1351139265865924620))) (node (node (lf 5436088337) (lf 4228341815) (lf 128108407095464) (lf 3252619)) (node (lf 14698143899) (lf 99135754527527676485877768) (lf 811059) (lf 14698143899)) (node (lf 125905424130181) (lf 119311441649815) (lf 14093884496544902529086) (lf 125905424130181)) (node (lf 11879645328) (lf 6376071201) (lf 3522875) (lf 11879645328))) (node (node (lf 14161240211) (lf 105015911309487) (lf 7315742821) (lf 3539327)) (node (lf 120958896783500) (lf 5436448781) (lf 7852564565) (lf 120958896783500)) (node (lf 127005875314855) (lf 5973286937) (lf 3227907) (lf 127005875314855)) (node (lf 12617973938) (lf 15504007331) (lf 3375433) (lf 12617973938)))) (node (node (node (lf 882795696314450053) (lf 1515577) (lf 108203214782563847118798886) (lf 3473761)) (node (lf 118209782145171) (lf 1613893) (lf 8523735143) (lf 118209782145171)) (node (lf 270361) (lf 6107619411) (lf 8523833435) (lf 270361)) (node (lf 3154468899) (lf 6241869909) (lf 3277077) (lf 3154468899))) (node (node (lf 1140957189) (lf 9224218816401005428890) (lf 7047274537) (lf 3211631)) (node (lf 119309428072601) (lf 1630279) (lf 1007733) (lf 119309428072601)) (node (lf 1351717) (lf 121510599237843) (lf 14020088513050138345532) (lf 1351717)) (node (lf 4228243495) (lf 8523604059) (lf 3195179) (lf 4228243495))) (node (node (lf 11879456909) (lf 4228309039) (lf 7315742763) (lf 3375485)) (node (lf 120409073868947) (lf 128107668906181) (lf 2023651) (lf 120409073868947)) (node (lf 30239321546787) (lf 9076770979996205891734) (lf 141304358953151) (lf 30239321546787)) (node (lf 3691405331) (lf 1585318751787155488) (lf 3408193) (lf 3691405331))) (node (node (lf 1243006692703223812) (lf 140200551866527) (lf 8389501029) (lf 102266795671606)) (node (lf 4228112407) (lf 15906513101) (lf 8523800631) (lf 4228112407)) (node (lf 1035923583082487970) (lf 119311307448473) (lf 3350935) (lf 1035923583082487970)) (node (lf 1499191) (lf 107598678076773038304280612) (lf 3162443) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c12282570529 0xd0e15783428d2f 0x1a661a884d9040d 0x1a6e04783c504c2) (w 0x1a760b484a1083d 0x1a7e1d883b905e9 0xcde19b84c30679 0x88420f84d70409)) (q (w 0x4c4003433d82ca 0x1a8e28d853a8d43 0xbbc2bb86570c05 0x198c30346a58002) (w 0xeb41d982f48c0f 0x1a9e2c185e68767 0x15da354c64f0c59 0x15e600085778af2))) (q (q (w 0x11c2ba865d0b21 0x19642f046ab8002 0xc002815a8d5b 0x171e33785c68d5f) (w 0x19bc31846b18bba 0x1982359c6270c63 0x1ade2ef86b58cc6 0xa5a35cc2970a7a)) (q (w 0x47c35c46bb8d6e 0x11c2bf85968d73 0x165e32984da8aff 0x1772329c66f0cbd) (w 0x196430846bd8cde 0x172a35fc6730c23 0x1b0633985cb8cb2 0x12d2361c5830ced)))) (q (q (q (w 0x1cc05146c5893e 0x113421540a3821a 0x14ac27846c787de 0x1b2e113829a8d93) (w 0x1742366c66f0cd9 0x196431945838b06 0x179c36185588ba3 0x18ce35e866c8bcf)) (q (w 0x79c0fb466d8aae 0x1b0e36686468d7b 0x186a367c6b50c91 0x19861ee86610cc6) (w 0x1794310c6230c41 0xa72369c3dd0da3 0xedc2a546d58d6e 0x13ac1a084168daf))) (q (q (w 0x86408980a48db3 0x197430046db842a 0x1b7602382ef0b22 0x186236fc4a10936) (w 0x19b414a46e18d9a 0x8bc0aa81968cdb 0xdf434646e388a2 0x1b96117867c86fb)) (q (w 0x1e2315c6590c55 0xdfc34546e7864a 0x1bae274854c8dd3 0x17022dfc65d0b7d) (w 0x1bb62ef85c18cc6 0x16842d4c65d0b51 0x1bc6284835c8ddf 0xaf2379c4eb068d))))) (q (q (q (q (w 0xaf617582e905fa 0x8fa0fac1e503e9 0x198c31442eb833a 0x12ec20386490c53) (w 0x199c32785c28c93 0x1bd6084804e8b87 0x1bde0b781eb0425 0x105a10dc4e30435)) (q (w 0x193c33346f9855e 0x6e42e1853a8df7 0x109e213856e8b87 0x14ea37ec51b0a79) (w 0x1c0628a86ff8916 0xd7e163850d06bd 0x85a2f9c6430be5 0x13a381c50b0506))) (q (q (w 0x5cc02747058396 0x1c26366865e8e0f 0x1c12385c2510a95 0x1c1611e823f0212) (w 0xf0c2ac470d820a 0xedc19083448e1f 0x9f413f804e8e23 0x1c4e0aa81f884ff)) (q (w 0xbba38ac2450d09 0x36437346018c02 0x1c6616383628e2f 0x104a38dc511042d) (w 0x9e411e471d855e 0x134c29e427981aa 0x13fc13682068e3f 0x182632c86088e43)))) (q (q (q (w 0x1adc14c47238cca 0x1c9628d82570a7a 0x1c9e26684d30ab1 0x156a394c521046d) (w 0xd422adc55d098e 0xe5c1e9455d8632 0x10fc19e472b8222 0xcf627f8263093e)) (q (w 0xb22396c5150a75 0x12ea397c2cd089e 0x171c32f4731862a 0x194e32985d28e67) (w 0x105a39ac2630529 0xbd239bc157056e 0x112c20b4739856a 0xd2239dc3ef055e))) (q (q (w 0x190c2ec473d8646 0x9d602382750b2a 0x1cf22ecc66f0c19 0x196c2c3460d875a) (w 0xc5417780410bfe 0x1b5429d45ff861e 0x11040c3473d823e 0x1334336473f82ca)) (q (w 0x5940c1466d89a6 0x13cc38047418876 0xffc267853a8e03 0x1d1635b82948e87) (w 0x1d1e28d82570a76 0x1d2628181650409 0x1434163844b085d 0xc4416b474b87de)))))) (q (q (q (q (q (w 0x5c15c474d8892 0x65c20a84170606 0x1d3e35685a6832f 0x382159c2b3082d) (w 0x91414a4751821a 0x5160a2818a8ea7 0x3e23aac16f0429 0x113420a47578616)) (q (w 0xdd401680b48eb3 0x1d6e14f833686eb 0xcda3aec09b042d 0xcea3afc3710546) (w 0xffa19dc40309aa 0x1d423b0c3e50906 0xf941fe475180e6 0x1d9631485b48ec7))) (q (q (w 0x1a52301c60305dd 0x27c10c47678a4a 0x1dae18883e08ed3 0x16da3b6c6ad0bf1) (w 0x62c14d86ad8d5a 0x1dc636883e08edf 0x16da3b9c3050831 0x1ab40c545b78cb2)) (q (w 0x1dde0bb82148eeb 0x1d222c0c5810b71 0xd222dcc5e10b96 0x139c1a447798606) (w 0x1df612981f68ef7 0x169a2c8c591008d 0x13cc37f45a78cb2 0xff437d862c8eff)))) (q (q (q (w 0x22c28282068c5b 0x14ec36784ba8df7 0x1d8e15187628f03 0x1aaa3a3c2470e8d) (w 0x1bea3c1c0870106 0x76c14987858d62 0xce23c3c22304ae 0xd1a3c4c4f5074e)) (q (w 0x1bd23c5c1f909de 0x1bd610c8217039e 0xd1216bc31305ad 0x11d42a6478d876e) (w 0x1d043b283fe8f1f 0xa723c8c3e50876 0x1c7a3c9c0b30e9e 0x1814177471f898a))) (q (q (w 0xd2c190838485df 0x195c2c246058692 0x17b632b85ec8b0b 0xd3a3cac5150ab1) (w 0x6b218fc31f077a 0x2041ae479788de 0x5d4256842a8f33 0x1e7618884ba8f37)) (q (w 0x13762b684dd0ad5 0x15ae1408283009d 0x11b410a8177095d 0x142c26e856909d2) (w 0x137604a80c088db 0x85c10a80990e0d 0x1e7e18c83388adb 0x100a3d0c09706b9))))) (q (q (q (q (w 0x8f2198c4d50662 0x16521c7c38f0722 0xb1c1b045958c86 0x145429e47a38a1a) (w 0xd6c27083608f4b 0xd8628686c686b7 0x1e9e1f7850d0865 0xb461ed82d1069d)) (q (w 0x85a3d4c3310669 0x16aa050c5110142 0x15de06880010aee 0x165a2d5c5330475) (w 0x109c10e45978cde 0x1eae04f8216884f 0x174a3d6c3f30279 0x17a42eb45d38cde))) (q (q (w 0x15d62ba80008baf 0x1ebe28585310add 0x10a22cac595008d 0x1e5a3d8c50d058e) (w 0x9ec3d74797839a 0x1b8e01d86e28f5f 0x1e6a390c1db0e41 0x140c34e479b8a0e)) (q (w 0xcc626183308d3b 0x1c9234dc5050d35 0x13dc19d4725848e 0x15b6116856c8677) (w 0x2168c36b05a1 0x15ec000457d8afa 0x15ee2c980468003 0x162023c58f008d)))) (q (q (q (w 0x166c02c458f8b32 0x1c62ce807080b3 0x11821c5c6150715 0x195426d44618c76) (w 0x1c6337807089b7 0x19322c9c64f0c69 0x193c02c45998c9e 0x166e31185fa80b3)) (q (w 0xe2a2cec6230c25 0x198c2ea438b8c46 0x17e632c85f88bab 0x171226dc65909b5) (w 0x17a42de45c58bd2 0x17a632d863c8b7b 0x1622023c65b008d 0x19742ba45898cba))) (q (q (w 0x17ee32e86008aeb 0x168a2f8c6570be1 0x195c2d845a38cae 0x632180008b63) (w 0x16b22c6c5db0b19 0x176c2be45ad8bb6 0x176e06f80068afb 0x10b621684df0861)) (q (w 0xd1a300c4ef0691 0x14c411d461389ce 0x8f230ac1e904f6 0x1de22edc5350bb6) (w 0xfc42784623860e 0xd7428682ca8c6b 0x14d41cd463b86b6 0xbd4299823c8c7b))))))) (q (q (q (q (q (q (w 0x7bc1c783b501b2 0x190e2738344871f 0x29e0868073014d 0x193628384ab0851) (w 0x68410284c7046d 0x812327c1db02c2 0x51c0c5465589fe 0x105418182b88caf)) (q (w 0x13dc3b042b9882e 0x16dc3254659828e 0x1e0a32ec4bb0cb7 0x9a4327466382be) (w 0x193e0b0866284d3 0x198e01683770e99 0xa5411c85d50bbd 0xf40dc45d5848a))) (q (q (w 0x32c2ef80f50b82 0x175612285d5052a 0xdd416c833307c1 0xdcc01684490622) (w 0xdd6275835885b3 0x1b7216cc11f05b1 0x204390466f861e 0x79400c80068e9b)) (q (w 0x7f407980f900ea 0x8c4349825303ee 0x1b0c25d407583fe 0x1d8618e83388d87) (w 0x1c618e808300e1 0x1de601684490315 0xcea09ac13509e1 0x155a19dc4470546)))) (q (q (q (w 0x1c3a3d9c4fb093e 0x12742fd470f89fa 0xa5431987b28f6b 0xbba3dbc52104ba) (w 0x15f43dcc39f074a 0x120c18886488f77 0x155435f834e8c93 0x10bc0e884b08f7b)) (q (w 0x89c16c44b18852 0x18842f085f90b4e 0x148438742d98bca 0x1efe0e7817e8bf3) (w 0x89c08f82d90535 0x1f0e23184ae8f83 0x1c3a3e2c14707fd 0x15ea3e3c52104ba))) (q (q (w 0x162a3e4c26504ce 0x20410e458b8bda 0x94c2a547cb82ba 0x1f3e08f829c8f9b) (w 0x1f4e12287d1844e 0x3d601e839901e9 0x3d4278840b03f5 0x124c24881b905ea)) (q (w 0x170412284750a8a 0xbd207ac7d30bbe 0x149c2948413055a 0x1a2407a854d09ca) (w 0x1f4c2f085b70ef2 0xab60f08253044e 0x143c34a87b70d21 0x3d42a6440b8a16))))) (q (q (q (q (w 0x1a443db876704a6 0x1de434482ad0896 0x1f4c2f085b703c2 0x3d611382450816) (w 0x3d409f81e103f5 0x153207ac2530cf6 0x1a0a156c5270922 0x57421540f581ea)) (q (w 0x102e1ff818307c6 0x1022a2c4fd0d19 0x5b60b685af0b12 0x68c0d083e5054e) (w 0x60c25d82f700aa 0x6e40d983ff080e 0x170431485b70b32 0x51c2ef85e10bc6))) (q (q (w 0x111412287d30906 0x1a2c07a868f09ee 0x19ec11386810d06 0x3d600c815a80ab) (w 0x18a41ff84d70ba9 0x89c12e87530bbe 0x1a3c27b8147088a 0x144c2a784750926)) (q (w 0x149c29482f50ece 0x19ec34180550f9a 0x156202ac2530d16 0xe7c19c426f84de) (w 0xf9c1ff42f78636 0xb1c219447788ee 0x15603a80548b5f 0x89c08f82d90539)))) (q (q (q (w 0x15602a869280eb 0x19f216cc4db0ce5 0xa942fd405580aa 0x1ed2152c477080e) (w 0x175625d84b5061e 0x5041f483310b2d 0x14841e3826e8b2f 0x1ed612c829484df)) (q (w 0x7ec0fe81e10461 0x1f4e1cf83dc8f6f 0x6223eac25d0ea5 0x1642006c183001a) (w 0x175625d85d5062a 0xffa3ebc13f0305 0x9c42c847d98282 0x47c14b427184e6))) (q (q (w 0x1f6e31f84a884e7 0x17ea3eec07b0d49 0xa9623b82a50902 0x622135c26b040d) (w 0x76c11c44818f96 0x62c09581888f97 0x1f861f980068fbf 0x81a240c4810165)) (q (w 0x512327c2050c9e 0x143438c41458046 0x1f8e19384f08e33 0x1f961f7844b0829) (w 0x8e23ecc3e90fb1 0x16a406847e781fa 0x1fa60ed87488b53 0x143c1fb81790855)))))) (q (q (q (q (q (w 0x1fb613282948fd7 0xfa630183e90af1 0x9ae0ed808704d5 0xf720e0c1c10305) (w 0xcd207dc0fb0202 0x14f23f7c6650c12 0x79c27847f18d6a 0x91c39e47f38656)) (q (w 0x1b5429e47f58a36 0x1fde28d8247023e 0x1ae627a83a70d71 0x1fda3fac2270fe9) (w 0x1fde11384f5074e 0x12d418a830f0dbd 0xda43cf46df8976 0x1fe60f280068f3f))) (q (q (w 0x12143c047fb83ce 0xe8c3f7853c8f03 0xbba3f7c4f50636 0x8e422f80d10b5a) (w 0x117e11c806f046e 0x111c1fe84d50669 0x7440be45ad8546 0x1ffe24587c48ffb)) (q (w 0xbbc2cb81490af9 0x1364265831d0662 0x1fbc19a848908f6 0xa8c223875f0b5a) (w 0x199431586090cbe 0xdc41d384f50a7a 0xbdc15086dc8663 0x1fd2150c371066e)))) (q (q (q (w 0x155217bc4f308fe 0x14ea19bc4fd0786 0x122c23dc6a90cce 0x166425d44cb8ffe) (w 0x165e36784b48aab 0x105a2d6c6d50a85 0x15d2379c2af0de6 0x1e423f7c1dd03be)) (q (w 0x1aaa3c8c1470906 0x1a042c089010a 0x8623fac1eb03da 0x5f2400c1e10456) (w 0x10a4219844f0272 0x12ba09cc4e309da 0x4dc0d6480383a2 0x7bc06c823c900b))) (q (q (w 0x20160e48804900f 0x121414c86b70a75 0x202e2cc85e29013 0x322406c2990976) (w 0x46c14b480f8232 0x1a409c2611023 0x10442a64815856e 0x13bc1a248178692)) (q (w 0x1dd63ba829c9033 0x18ee04083bb0c75 0x205240dc3ef085d 0x7e43c581e703ca) (w 0x1ab635681888f17 0x2056248849305e9 0x1a40ec2270ef1 0xa4a40fc153029a))))) (q (q (q (q (w 0x1ac414d48218bc2 0x16e439a46b18e92 0x181c30745b984c6 0xc6419c834f0c1f) (w 0xd3c26883369047 0x18dc2e8859d0ce6 0x47c365441d883a 0x1b2e08583d08c6f)) (q (w 0x12e2412c4830969 0xa6a413c3110892 0x134438748298da2 0x1764366882b86a2) (w 0x20b61b682730bba 0xdb437d84d906a1 0xc54337482f8116 0x20c61fa84f08cdf))) (q (q (w 0x1b72419c1210535 0xc641a748358a3e 0x20d628e8834906f 0x11e02385870081) (w 0x172c2ce86731055 0xbec1ed45878b9e 0x147c36e85d50cde 0x46c09084a3093a)) (q (w 0x19cc14d855b0e1e 0x147e2f0861d0c96 0x8721efc31107bd 0x17560f5850f02f2) (w 0x1aea30ec24b0529 0xcd235dc72d04c6 0x2072415c62105a2 0x1d3c059481d827e)))) (q (q (q (w 0x1b343ca474f852e 0x1986330853c9073 0x1276251849d0db9 0x1b72044c08906a1) (w 0x19b21a8c3c5077a 0x98c11085b9093e 0x128e090829c878b 0x204c12f81210db9)) (q (w 0x180a2dcc295053a 0x14f429d82fb0742 0x1ec03e85748cdb 0x156437083dc9027) (w 0x136626c83528dc3 0x47c1b983a707b9 0x5840af86aa9077 0x20f631982728d57))) (q (q (w 0x11f628b847d0a75 0x1d240b284d7083d 0x35e06b839a8a2f 0xfbc3a587fd0f61) (w 0x20fe16383828e97 0x21060648107018d 0x7d21f4c3e707d1 0xc2c3b941f582a2)) (q (w 0x14bc28487e28ee7 0xb41bb80b48fc7 0x113c16384309087 0x13543de44318a1a) (w 0xdac1e1841d099e 0x84a1b5c2c109fa 0x53c00342138436 0x7b43b4414f82ae)))))))) (q (q (q (q (q (q (q (w 0x10761d3853c8437 0x91c3a487330a79 0x434052473383b6 0x47c1138842821b) (w 0x1a541e1868c8ed3 0x1a0a3dec50b0a22 0xffa421c24f04ba 0x1562422c3e5086e)) (q (w 0x13fc1388591078e 0x211e0e581ac84e3 0x1e7a307c60f0ab9 0x1764303855d0156) (w 0xe9c1ee86190c36 0x1c02055c36d09ea 0xa3c33046198496 0x2b430787888c37))) (q (q (w 0x2ae18c80ab015e 0x14843e381db05b1 0x78c127823c815b 0x9340fb40af8a56) (w 0x183e3cb856e85b3 0x2ae27e83c30155 0x14e20cdc1570335 0x1cc08647898d9e)) (q (w 0x436242872c80e7 0x2aa3cfc1770431 0x12fc29f40ab86da 0x13ac1a4453f8a86) (w 0x7ac3aa45438e6e 0x65400a819883d7 0x5cc1408214832b 0xd1418082ba8eab)))) (q (q (q (w 0xebc17a4301868e 0x150c1f88849876a 0x7e22a1c737056e 0x212e192881f09de) (w 0x20323b1c4f70ec5 0x120c406c11f0622 0x213e19684f0909b 0x44e10c81130429)) (q (w 0x2146189812107c1 0x214e194809f06c5 0x125a087c10f050d 0x13bc1ac485588c6) (w 0x5cc13b821490af 0x113440d417383d2 0x104e228841284ef 0x9de0bb850f04ed))) (q (q (w 0xbcc2ed8847047d 0x37c0f780050006 0x45c1c983d281bf 0x1a2c190868c87a7) (w 0x206e2f0829a8bb7 0x1cce28d82570e65 0x7e2423c2af068d 0x10fc0c1485982a6)) (q (w 0x19361fa864c90b7 0x86a429c51110a5 0x124386421b8a22 0x1d5628587548e1b) (w 0x37a21cc4390ec5 0x77c03840df8a6a 0x1d8e27987fe80e3 0x1523a5c44b0e95))))) (q (q (q (q (w 0x13cc26547ff8302 0x1ac611086b08997 0x20ba28bc5030a2d 0x141434c482f8a0a) (w 0x2b627e80ac8d33 0x1922399c2210e65 0x13dc15246498892 0x20b61e1882c854b)) (q (w 0x147a112c2250c9d 0x12c0eb451f8786 0x127c16241d583aa 0xf6c02b857b0be2) (w 0x70c2ae80ff07ba 0x19a431082d10e1e 0xd3c3328609066a 0x176418c84fd0786))) (q (q (w 0x197c366833706ce 0xe9c27a85150a7a 0x14b429782f480af 0x1c603d807083af) (w 0x1922168c24b1011 0x13f44164337828e 0x18f606e863c8c93 0xd12327c4470cad)) (q (w 0x1c9c3a446579092 0x17442c186731013 0x59421d84210c72 0x20822e8c3e509fe) (w 0x72c14346398b6e 0x20860898215027a 0x122624483a90a7d 0x20b613988390bb9)))) (q (q (q (w 0x16562ca85a50125 0x16ba2d2c3290f41 0x11a42d545af8932 0x14d406e823c8b57) (w 0x47401380b281bb 0x1e860a881fa823b 0x13cc24581470b85 0x217615b86009073)) (q (w 0xcde27b82a3066d 0x7da3b0c07b0ec1 0x9b432a485f83c6 0xb5e01582d684db) (w 0x1644006c00d0ae9 0x12f4263853a8cab 0x1bae37581fa90c3 0xc1e2a483070a95))) (q (q (w 0x1a1a431c47f080d 0x1c3a343c4450892 0x14ac36b48658a2a 0x1a3c23f869290cf) (w 0x135c264820490d3 0x10cc163832c90d7 0x21b6299846309e2 0x80e10484cd0405)) (q (w 0x13cc0a482a710c5 0x46414d4209888a 0x187435b8700899b 0xe9c2d647018496) (w 0x872431c24b09ea 0x76c136486f82fe 0x21c60b2820284db 0x103c00e82df0575)))))) (q (q (q (q (q (w 0x15fa207c349068a 0xdd421948738242 0x21d612781f686eb 0x7da3aec5110eb9) (w 0x86243bc1e10456 0x8ac0fc4879812a 0x92c265487b83c2 0x4de09b817c8997)) (q (w 0x11fc19a87230a71 0x1b12391c4f50546 0xc9400346c5886a 0x21fe0a8815910fb) (w 0xaea440c39d0f1d 0x94c43b4883803a 0x161e1e18586910b 0x221e34583b70d25))) (q (q (w 0x1bc06886ef0125 0x1bbe22287c481a3 0x11141ff48898906 0x132425e888887ff) (w 0x18f6193863c9113 0x12c2445c3790685 0xff2258c3ef055a 0x94443346a98d52)) (q (w 0x14cc29a82f490cf 0x14d61f782b509e2 0x3bc07c839101c1 0x222e190888a8723) (w 0x5f2446c3bb0cc1 0x12f437f488f825e 0xac41a546ff898e 0x224e1f984f09123)))) (q (q (q (w 0x49a44ac32909e1 0x3cc07b810700ba 0x9ec0f4821c912f 0x1cdc3fa84f09133) (w 0x18d244dc44d07de 0x9542b7489d8a5a 0x1a342808690913f 0x228624884188a03)) (q (w 0x10ca068c0fd01a1 0x10aa07ec4ab07ea 0x1a397c4330e5e 0xaa23d5c7f50f56) (w 0x1ad43d2458b8b16 0x22961ce83449147 0x14ea453c2a30c59 0xf442b745978b2e))) (q (q (w 0x22ae09280c89153 0x22aa456c039009d 0x26402748ab8072 0x15ac10a821702f6) (w 0x1b46368829c915f 0x1bfa458c45906a1 0x15ac2b646ff914e 0x229e29787388adb)) (q (w 0x1072459c1250181 0xa6a20ec4c7097a 0x49402748b58236 0x22e61948006916f) (w 0x3c23f2c8150fc9 0x14c4403405f80be 0x14bc1e5856e9177 0x26604c8702917b))))) (q (q (q (q (w 0x15ba381c2b7068d 0x1e245fc4ad0502 0x151434a48c181b2 0xfdc0a688208a8b) (w 0x2086114817703c2 0x230e0fc81530601 0x214a22fc7e708bd 0xca404f80790e56)) (q (w 0x214e09286f48fcf 0x25438b48c5817e 0x2dc429471783d2 0x181c2ce882a90a7) (w 0x20ae18c86710cea 0xf0c2fc86bf0ab9 0x842248184918f 0x30434485bd02ba))) (q (q (w 0x2541be866b1002 0x13d402b83a70a7a 0x5643498521000e 0x94c341813f02a2) (w 0x21dc16c81f90486 0x61611581e110a6 0x232634783370d11 0xdf4465c24b00ad)) (q (w 0x221434981851192 0x1f1c24286c2830b 0x112416c868d0d06 0x1a2c344837b0622) (w 0x8ac0f081850dd2 0x1a4a0c2c8850d26 0x612361c8850496 0x61633e86950a1e)))) (q (q (q (w 0x254464c81f03f1 0x6140bb8801119b 0x61628781e10456 0x1d7a467c11b07b9) (w 0xa8c31486070f52 0xee402180f88f53 0x10e294852705ea 0x1dec39c83050575)) (q (w 0x3e429385290086 0xf0c41b4043876e 0x1dee13388108a4f 0xd2205bc0b71189) (w 0x15c42a54837803a 0x15d41e38590918b 0x234e27b868e91a3 0x73c0bf812f03f1))) (q (q (w 0x144404d8801042e 0x8ac0f081850d1a 0x1a4c361805691ab 0x235644288d50d87) (w 0x2354346837b0d15 0x130c1d487a491af 0xc7c1a7811b0dba 0x166c2ce829905ae)) (q (w 0x19c433a86a70d6a 0x1a0c12e87c70cee 0x129c12183c3049a 0xdac1608877094a) (w 0x1a4c37486890882 0x235444288d70d22 0xb5e33e818506ca 0x1a5218fc7bf1001))))))) (q (q (q (q (q (q (w 0xc400342d785ae 0x1f9c0b7836b8182 0x1444116821910a6 0x1c1c109416f8136) (w 0x12960f687e68427 0x22ca2cdc123116d 0x48c1b54707806e 0x8b438386f70426)) (q (w 0x1e5434182550e2e 0x5ba091c3c30f8e 0x1c2430c416f83c2 0x1a3c44286930246) (w 0x78411681f902aa 0xb2c0b7868d0702 0xdf444286c28247 0xb5c0c281230dd2))) (q (q (w 0x78416b822d119a 0x4bc00341238d2a 0x6161df87d282df 0x31c06280610de9) (w 0xb62109c5110136 0x1a165c1e90456 0x5640a880c5012a 0x186414c868f0232)) (q (w 0xdae1e9823c85af 0x84a1ccc3990659 0xb5a109c22b03c2 0x19dc33886a70d6a) (w 0xb2c341825d0bf2 0x7dc12188850d26 0x8ac109868d03f2 0x1a7a091c12303c2)))) (q (q (q (w 0x9442a585490b56 0x232404a80c684a3 0x55443e8300818f 0xec01881f9029a) (w 0x78411680c70597 0xb5e0918694818f 0xc06180801d068d 0x171c318833d0d01)) (q (w 0xcf624f88270c8e 0x7642db87d703f5 0x59414d86b10bc2 0x127e19488c087a7) (w 0x1a2a5c2450d05 0x18660ac85f982a2 0x1a0219ec2d70679 0x234c345464784c6))) (q (q (w 0xcf619e867c8d63 0x129c012802b11a1 0x1cfc0ee81df0e4e 0x1b342de87490a2e) (w 0x189c31785c70c62 0x1ac415183e50806 0x1104345868f0d02 0x98c12e867e8057)) (q (w 0xf161e286808cff 0xcf4361c37d0d11 0x124144433d8d22 0x8fc18481cb008a) (w 0x14ac07780f3047a 0x914349868301b2 0x72e12180070496 0x90c0fd815902a2))))) (q (q (q (q (w 0x171c36688088613 0xc2416b83c48deb 0xc2616b867d017e 0x90c0fd813f0e81) (w 0x1a3c34086f50b66 0xb5c32383c3043e 0x1614153802e878b 0x4fc2bd81870806)) (q (w 0x1fb414b81fb0242 0x177431382530ef6 0x59437a86930b66 0x1ac402b843b07ca) (w 0x2a4374868f0d02 0x191c16783c3043e 0xd341c08309078a 0xbe16b833d0cfa))) (q (q (w 0x1a0c3a486c10f8d 0x7640f1867f0d02 0xb5c10f867d005e 0x100a017c691067a) (w 0x144c3e54187854e 0x13c434185d30196 0xca424f85dd00f2 0x54400381cb052a)) (q (w 0xc2634081fb02b2 0x177c35a84f50a79 0x1a4c2908753074e 0x90c12682530d06) (w 0x14341f78308867b 0xf1619b868e8613 0x1a34344833d0612 0x2fc10f837d0d16)))) (q (q (q (w 0x2f601782d7017a 0x3cc355839d10a1 0x8e413780cb00de 0x1b343108205040e) (w 0x17742f285c70ba6 0x242908753048a 0x1a043fd86830d12 0x7640f881e306fa)) (q (w 0x2fc10f8365017a 0x1be16b864705ae 0x81424c815d0859 0x149c393855b057e) (w 0x17742e385d90d9a 0x5640a881cb052a 0x1a041e1844b03f6 0x23435540bd867a))) (q (q (w 0x167a0f8c205040e 0x149c03f82c50be6 0x181c2ce808d0672 0xc642e485cf0b0e) (w 0xb1403f88228613 0x15d400085ef0b3e 0x814103815f011a 0x181c03f8338858b)) (q (w 0x1c9c00086710b3e 0xc2416281dd03be 0x2400c80f9073a 0xcd2184c3190786) (w 0xa9e18c82c5054e 0x3e42a6830b0089 0xa9c100855c885b 0x172c30486110306)))))) (q (q (q (q (q (w 0xe74222851f0b6e 0x354144804b085a 0xf0c295823f0476 0x1c0434981470d02) (w 0x1f1c31987528403 0x4c410082a78d06 0x106c0fd830902b6 0xc26347833d0d02)) (q (w 0xb3c05480bd0d62 0x20cc0f840bd85ae 0x23c33b86a70b06 0x1a0c00488c70f8e) (w 0x2f40ec81e30ff6 0x87c1b286e90d02 0xe0401782d7017e 0xb5c323806f069a))) (q (q (w 0x1be2d8816a805f 0x1aa2017c02f0cf9 0x2192047c60b099e 0x2f61e183a71056) (w 0x404048800d0b41 0x1bd443881dd03be 0x171c13181650e92 0x4060f186c8801b)) (q (w 0x10bc214812f0ff9 0x1a44220868883e3 0x42cf807e885b 0xcd40a08149063a) (w 0xa8c30387a90ebe 0x1fe08482888003 0xf120a0c1ef093d 0xc7634587fb02b2)))) (q (q (q (w 0x7da1e2c097093d 0xcf40fe8689063a 0x78c153431d8d16 0xc741be81f7054f) (w 0x191c017868b067a 0x78c43a402f85ae 0x7be0f783c4863b 0x1a02017c02f0cf9)) (q (w 0x110633e83c58442 0x1872017c2d7005e 0x149e335851f8d4e 0xaea1f3c3e70f75) (w 0x15c436b455d8036 0xdfc05f82530086 0x14a439c83488087 0x15d646282ad09ce))) (q (q (w 0x794300801d02b5 0x94c0fb81fd0aea 0x10e0178043076e 0x19da2c2c37b0d19) (w 0x1a4c432851f8a3e 0x1a0413185850b3f 0xb5c021867d078a 0x46c439402f805e)) (q (w 0x161641483de8087 0x7ec271c4e310ad 0x17ce16b86808b9f 0xd7c39584ef06d5) (w 0x12641ba435f8f46 0x134c39385570776 0x1434101820702ba 0xdd630c81fa86d7))))) (q (q (q (q (w 0x94c0f7c1ef03c6 0x1e8c040836a8c17 0x1e641034611858e 0x1842319c1d909de) (w 0x1d4a308c6cd0b8e 0x182c34185210bce 0x18622f3c2d7078a 0x20434181fb093e)) (q (w 0x1d24438826d03b2 0x98c2f3426d82ca 0x171c2ee87528bcf 0x98c348826d0c17) (w 0x22e2136c1ef0d06 0x7ec1ae815102b2 0x171c39086330102 0x9b428687530bba))) (q (q (w 0x179c1dd81ef0d06 0x98c345833d005e 0x1722136c2d7078a 0x7641ce87490002) (w 0x4fc23a81fb0dd6 0x98c1b8802b0872 0x5240c3402b8876 0x129c02183d28293)) (q (w 0x1d242e68593083e 0x17bc2fa81490fde 0x1744313802b0586 0x59421d83e50dea) (w 0x10d415e402b84c6 0x48435580090292 0x1a9c314829b0236 0x135c0ef86770ce2)))) (q (q (q (w 0x2e4103836b0406 0x78c1af88750102 0x98c345833d0a56 0x1ac434782d7078a) (w 0x1a9c34b4187858e 0x1a0c29085590cee 0xb5c1e28263030e 0xaf400e82e8830f)) (q (w 0x10d424187c4857b 0x21d40fd80b9057a 0x148434181e306be 0x19cc2ac8513099e) (w 0x61c2e485cb0c52 0x1a4419b8689058e 0xcf41a680a90056 0xb5c1e282630d16))) (q (q (w 0x173a015c6b10d1e 0x1acc0a440b9827e 0x168415f87ef0842 0x77c040809106b6) (w 0x5941a6874910e2 0x60a0a4c3e50876 0x164c21082bf0172 0xf940a485cd0b02)) (q (w 0x98c34881650876 0xeec358868f0d16 0x21b424a40b9878e 0x60c2a4830702ba) (w 0x7c421a85710d2e 0x13ac2738327027e 0xd642d985dd03f6 0x1a24163861109c6))))))))) (q (q (q (q (q (q (q (q (w 0x2e428685a5066e 0x9b4347802b0776 0x1a2c19e802f0152 0xb5c1e285f304c6) (w 0x52629387a48057 0x98c0f78683048e 0x7be28f8692830f 0xcc432f86110d11)) (q (w 0x13d41d385150f4a 0x1e541dd80b90496 0x13d40c3868f03de 0xcf40158693074e) (w 0xb5c05483c50d16 0x19f42f98263005e 0x2e602480448057 0x1fc024804501dd))) (q (q (w 0x6ac06c88070512 0xfc42488473000e 0xee434f815102b2 0x12640f188c503f6) (w 0x1c3c2ad86830a26 0x1fe1e182530f8e 0xa5414d81190395 0xf14153815102b2)) (q (w 0xd9c41582c48397 0x7c633b85830e92 0xe74355812107b9 0x1fec10288c50012) (w 0x72c0fd81d909d2 0x188434d8699011a 0x19d435385830b3a 0xf14131807f0cee)))) (q (q (q (w 0x231203fc3c304a6 0x72e092870501ca 0x1d2434883370611 0x1fc34783c50152) (w 0xf0c39382d706ce 0x1c3c28981e30396 0x94c3e3868304c6 0x4c43a0820084db)) (q (w 0x8400a815b0c9e 0x161c2c080810186 0x4fc0e5826d0b9a 0x1a0c28981e303f6) (w 0xbc05487c70e1e 0x1a3c12983c504c6 0x72e16b836700fe 0x9400783130b1d))) (q (q (w 0xfa40b085910086 0x117443585fb05de 0x100c20383a5073e 0x111c15180010676) (w 0xc22000c6290c0e 0x41b383c5099a 0x7ec09f87410d22 0x1fc34782530152)) (q (w 0x19c42de86a70d9a 0x167434c808d0d36 0x72c33b85830cea 0xb5c1e283670786) (w 0xf9c0f8400184c6 0x1a0c004815f015a 0x7640f187fb040a 0x167434c808d0002))))) (q (q (q (q (w 0x72c33b86750b06 0xc6403f868f0d62 0x2a434683c306ce 0xf1401585f304c6) (w 0x1a4a000c68b05ae 0x4345868d1196 0x1fc2000c67d0056 0x1e5437086710522)) (q (w 0xa2c30d400f8a2a 0xb62007c515001e 0x20d42ab402583c6 0xbc388402b893a) (w 0x77c355407f8002 0x2b61218148811b 0x16f4348843b0019 0xc0432f866b0c22))) (q (q (w 0x78c12581fb0f4a 0x1a3c190834d0152 0x3613180ad030e 0x14342e3874d06b9) (w 0x1ccc3d286910cbe 0xeec0068683048e 0x98c45281ef0f2a 0x3619086810d26)) (q (w 0x1b34103863b0f29 0x177430e40ad8b8e 0x1a3c1a382af015a 0x1a04131869309e6) (w 0xb5c1e2800d098a 0x1fc0008321005e 0xedc2ba400d8cfa 0x139c2b887cc80ff)))) (q (q (q (w 0x4017878d076e 0x1a9c131861c8003 0x1a3413188650cee 0xf143408693005f) (w 0xb5c00680010cfa 0x100426084068003 0x1af440f81fc801b 0x41178253015b)) (q (w 0x57e1e388ce8293 0x1e720c3c22f0159 0xa620e5c4430906 0x1b34353879507ae) (w 0x92c3d2865f0cd6 0x1a4c1d384f504c6 0x7c60c3800083df 0x1e9433586a70e69))) (q (q (w 0x16a2100c3a709ea 0x694150827100da 0x76c39482390342 0x1a24428824d0d06) (w 0x145433286090ba6 0xefc334862102be 0x197c36682630f2a 0x13d412183a70f4a)) (q (w 0xdf4036c6930d02 0x9b6121869300ae 0x80410f880f0531 0xe9c3d2866b0d4e) (w 0x98c01d84f50486 0x1a4c136806d0d02 0x1b40f7868080db 0x7c40a4800105ae)))))) (q (q (q (q (q (w 0x25c3fc406d8d16 0x32406280310596 0x5544614097845e 0x3ac05640c583f2) (w 0xdec1908345012e 0x90c0564097845e 0x4b4160806e815b 0x82c1aa866d0376)) (q (w 0x76c22f847d0e52 0x1ad42ce86830e5a 0xe8401285830bae 0x19dc33886750752) (w 0x1a241e18865001e 0x8bc0c0802f0d1a 0x3e28a836504c6 0xb04017c44d0d21))) (q (q (w 0x13b43fd834f0e6e 0x55433a81f90b3a 0x1a2434783c310ca 0x3c26184f30d1a) (w 0x2b41b2837f0d26 0x19c2007c263045e 0x212c43288a51146 0x1be131822f0d1a)) (q (w 0x13cc34781550f15 0x1a04007869300de 0x52404b822f015a 0x3e036800105ae) (w 0x2282036c44d082d 0x79c0fc406f87e2 0x2b624586ba812f 0xd1a096c16510b5)))) (q (q (q (w 0x526157873b10fe 0x1c9a007c00f0d29 0xf1c24e41bb878e 0xe9418783e083df) (w 0x80601180b483e3 0x7be2ab81ef0ab1 0x1532136c52b0e15 0x3c33d42718926)) (q (w 0xa4605188968513 0x1a7a14cc3b10c79 0x1fec0fd42a187e2 0x127c40f81fa854f) (w 0x1f7405a42c583c6 0xfc02981a50346 0x7da05ac1b90366 0x67c0da42cb83c2))) (q (q (w 0x1f42c6857d0082 0x152419c82ef08ea 0x144c268851d0ec2 0xc5401581ef097e) (w 0x1774366815f07c2 0x6142ef86070b82 0x47c2f2862103e2 0x91405a402b86e6)) (q (w 0x144c341847503de 0xe743e6826d0a9e 0x18840c281f10056 0x179436685c10b4e) (w 0xa6c2ee85df0bc2 0x1a02015c11f06e6 0x2d610f82230596 0xae14485710056))))) (q (q (q (q (w 0x57e295857104a1 0x954340868303c2 0xae015825d04c6 0x7da023c00b008d) (w 0x9460f081ef8452 0x9b618a87710535 0x43a165c5a71035 0xca410d8079039e)) (q (w 0x53440f87ab013e 0x43e0f081f902a6 0x9c2015c2530055 0x1b543d242718772) (w 0x1a4c1d384f50496 0x3c015867b023e 0xba612681fc85af 0x1a4c28a84f505a1))) (q (q (w 0xb0a177c289023e 0xfac211841f05a6 0x243e485790be2 0x1d841f080510d22) (w 0x13c0ae81770f56 0x5cc31886090c42 0x19a4050821503d6 0x154c3de865f0cca)) (q (w 0x19840f087a50d1a 0x14541d384f50156 0x1a4c34086830cfa 0xa2c33d8373044e) (w 0x954131825d051e 0x3c16b821f05de 0x1f4100402b8056 0x9ac360826e80fb)))) (q (q (q (w 0x2ae35f87268143 0x1a0a015c5510055 0xa220b9c25d05d2 0x4fc0fc41eb8aa2) (w 0x7ac111868103c2 0x5cc35c42018056 0x8040f585150496 0x1f3a0b9c02b027e)) (q (w 0x13d43d2866b0d4e 0x5cc125821f074e 0x89c33d417383d6 0x1a4c12781fa8403) (w 0xac0b981e3027e 0x1eda137c25d0d06 0x7840fc4289827e 0x87c11186810517))) (q (q (w 0x47c14d428f827e 0x4ac04185768587 0x81c1028239030a 0x17942e385d30c42) (w 0x28416182450bba 0x1a0434180090a42 0x8a408f83730ff6 0x78c0ec87b703fa)) (q (w 0x7ac007828f03f6 0xac09f855104de 0xae0b9869304a6 0x1f12050c50f0eed) (w 0x19f2095c3e50876 0xe8c29e4173903e 0x436125810c830b 0x1e20f5c80702e5))))))) (q (q (q (q (q (q (w 0x132a03cc09d01a6 0x1264205409d87ca 0x18a40a388250906 0x16642f085b70bbe) (w 0x892069c4450bc6 0x1d14086422589ae 0xccc058410d8496 0x1a42137c3fd010e)) (q (w 0x72409b428f8a1e 0x726182855c826f 0x226207ec50701f9 0x142445e42c38a16) (w 0xb5e28588be85a7 0x1b213cc1e904f1 0x7b403c406d87de 0xbbe28788ae80f3))) (q (q (w 0x226a096c2210259 0x143c41043058a1e 0x11e02980468613 0x109a029c4f30e85) (w 0x13fc30843138a16 0xcce179886c8663 0x9b219cc50b0ad9 0xfd4199426d8242)) (q (w 0xcee0c3867a8667 0xc6c1c5433d8cfa 0x112412587808637 0x84c1be86890622) (w 0x131c25e86930a8a 0x26c40081770cfa 0x15442a286910d02 0x13fc27e84fb09f2)))) (q (q (q (w 0x19ea04dc67b0056 0x1a0404d834f910a 0x1cf204dc02b09fe 0x89c25e84850496) (w 0x26c01584c70d26 0x50604f814086ab 0x1bfa174c22905d1 0x1a3c4348689086a)) (q (w 0x71c3638431032a 0xa1c123800703a6 0x207c17486830612 0x8a410d82150226) (w 0x1a441aa867d02ee 0x15440f086930a8a 0x13ec26484f9097a 0xac27f86810056))) (q (q (w 0x1de03b83988227 0x95412e815f0d05 0x6562a881e10226 0x12940e3c6190fc9) (w 0x1a3c22584b10762 0xb1c31482531112 0x1f0431b86890bbe 0x13ec2a28691032a)) (q (w 0x26c2a8802b09f2 0x13fc340409b8226 0x26e04d81958056 0x19f40e9c2290ef9) (w 0x26e08981e10136 0x44e35e817303f9 0x1c6a04dc09b0329 0x78c0f741958452))))) (q (q (q (q (w 0x8a4287879e850f 0x28611480a085d3 0x272184c15903f1 0xdec109409d8876) (w 0x1544000868b0a8a 0x633d81810136 0x31c1bd85450245 0x433d868b0cfa)) (q (w 0x3a000c09b0aa2 0x433d868109fe 0x7400340018aa2 0x92c245873c801f) (w 0x2b2063c22709e6 0x312056c4f30496 0x22c32440c59096 0x18da109c2630247))) (q (q (w 0x1bea1aac6630eda 0xb2c059435989b2 0x171c2ec83588167 0x9340fd42cb8116) (w 0xd6e0a3877486b3 0x24e22f81bb0125 0x145400080c70cf9 0xb620ddc6930d1e)) (q (w 0x6ec16cc1e90452 0x87c0f080c486bf 0xf0c05e882d0d16 0x15443468545070a) (w 0xddc34784f30152 0x9740dd80010d12 0x1a4c1af8683048e 0x316114810e817b)))) (q (q (q (w 0x15441af80bd0a22 0x88c05640bd8376 0x47c05e80ad8d02 0x2f634980010d1e) (w 0xf7a04dc09b0d15 0x43e344868d0786 0x10b41ce85350c09 0xc842ca848110a2)) (q (w 0x1ac087834d0a22 0x169c2db86210ed2 0x1f3c3c985e10bca 0x2a4125811f06ee) (w 0xb411381ff0d26 0x9540f486890002 0x26c05e826504ce 0x89c2cf410f8cfa))) (q (q (w 0xdd20ddc0010d1a 0x7a40dd8141049a 0x43e33e810f017a 0x1f542ee86cd0f8d) (w 0x433e868d044e 0x24a0a0c10f0d06 0xe843a7806b0b46 0xd9408f87690cda)) (q (w 0x1e9417d839d068a 0xb428a847d0e5a 0xc841a6824704ba 0x1ad42ee86cd0ba6) (w 0x1f542f085a70bbe 0x1d3a035c001044e 0xe240688377023e 0x12f426287950472)))))) (q (q (q (q (q (w 0x17742e986cd00d6 0x89c0ff85150faa 0x1a24000867d005a 0x43c341824704ba) (w 0x26c0a0834d0d26 0x97416c868280d7 0x554114828a8127 0xd62035c0bd00d6)) (q (w 0x48c34640d183c6 0x411186930496 0x43e035868104c6 0x5743d382bf06a9) (w 0x1a243a482050d22 0x43c0008223017a 0x1b342ab84990b8e 0x98c349851509fe))) (q (q (w 0x432091c06b0d02 0x18742ee8123098a 0x1a0413182230d26 0x48e000867d00d6) (w 0x4320a0c2730001 0x98c34980010446 0x1a42086c06b0d02 0x8140ae83610f66)) (q (w 0x155c24c810d098a 0x5042ee85c70d9a 0x88c349824b0a2a 0x48c27f82630002) (w 0x2f40358681021e 0x2f631c864e80d7 0x2f2086c83d0f8d 0x16f440e40bd848a)))) (q (q (q (w 0x161431288430f6e 0x1a2403580a907be 0x408f867d044e 0x48e0a3876e821f) (w 0x1a341b783c3021d 0x207a087c6890002 0x6ee06880f301b2 0x161c37d80ab105d)) (q (w 0x94434082630116 0x94c1e18001016a 0xdbc2a8854500d6 0x43c34480010d1a) (w 0x43e0f0877c8157 0x2f2086c25d0219 0x31434040bd805a 0x3162a884f909fe))) (q (q (w 0x20f4c25300d5 0x78c0af40b5816a 0x48c12282550d06 0x1544347844706b6) (w 0x7a405a811f00d6 0x1a24000867d005a 0x1ac2a8809b00fe 0xa1c340412383d2)) (q (w 0x1a2c01584ff018a 0xae09181e90156 0xcbc44382910589 0x14dc00080a904a2) (w 0x48c0f4806b0156 0x16640e540ab8056 0x1a2412281410bc6 0x9443408263016a))))) (q (q (q (q (w 0x2ac341812303d2 0x2ac03f868e8157 0x1ac2a881e90056 0x1f3c37681b28057) (w 0x20438f820680d7 0x177c1ae85c70d6a 0x20b413983bb0bba 0x554379407f84c6)) (q (w 0x1b1434840ab88a2 0xc9430c873b0df2 0x14fc1ce834309d6 0x24c33e40c5890a) (w 0x43498515018e 0x408f851505a2 0x47c056869309e6 0x24e34786930002))) (q (q (w 0x1864192838f0691 0x97434180d1049a 0xac04982af04aa 0x1c4c33e40ad8136) (w 0x2b4416821f044e 0xde434685450786 0x92c000802b0aa2 0x78404d80930d26)) (q (w 0x1ad42cc80c4815b 0x92c3e785df0bc6 0x2ac33e82270d26 0xac04d8093015a) (w 0x104c33e40ab8002 0x1c7c26f84750e92 0xe74348807f0a7e 0x222c2e386b50662)))) (q (q (q (w 0x17742ef83bb06f2 0x9cc416868d0bb6 0x88c13184ff0426 0x92c15780ab0d02) (w 0x1a4c04d832f0126 0x153203fc02b0002 0x1fa049c52b049e 0x15c443340ab84a6)) (q (w 0x3161bc8710815b 0x1a0c122810d0d1a 0x42a880b5015a 0x2ac03f809b0056) (w 0x5a40b387828003 0x1d72015c205040e 0x1c5203fc1e10456 0x14640c2409b8496))) (q (q (w 0xe8c18d40ab89ea 0x123c29f40ad8a32 0x4362428862816b 0x92091c2230d01) (w 0x4360868025843e 0x6dc0d980110081 0x2d61d580b48023 0x4320a0c15903f5)) (q (w 0x8a40fe410d823e 0x6520afc67d02e6 0x78433e815f013e 0xeec2b9856882bf) (w 0x47c1b983a70cc2 0x146c12384f50a6e 0x954340850b0d06 0x1a54086868304ae)))))))) (q (q (q (q (q (q (q (w 0x95c34041678002 0x65608681858d06 0x47c1b983a71119 0x13d429b857308da) (w 0x13a411487550a26 0x6540868683048e 0x19f20b3c16704aa 0x43434181670fee)) (q (w 0x1a12086c0010d2a 0x1a4a0b3c5250a62 0x8c418e4195821a 0x7a62228824836f) (w 0x186403584830d1d 0x67445d81fb027e 0x9540f1824f0476 0x654035c10d02ce))) (q (q (w 0x816093839082cf 0xa620b3c1670d05 0x7840e942138796 0x11140a3818283a7) (w 0x1bc409875a8447 0xc5430c81290b22 0x13c41f08329000e 0xbd42a683f1073a)) (q (w 0x94c13888150282 0x1bc111868e80df 0x1c64401406f8cfa 0xbcc1e582d3064e) (w 0x142410e815d00de 0x68c0d8406f83c2 0x15ec0fd8579027e 0x1e4c08e807b008e)))) (q (q (q (w 0x94c03780810162 0x177c30385c103c2 0x179431081f10b6e 0x1d4344811f00fa) (w 0x17842d381d30cfa 0x1a0400087670f9e 0x95412b825b04b2 0xdcc346819502ce)) (q (w 0x1ee002884e80df 0x37406a83d10c1d 0x93c0f1823b015e 0x78c11d81010276) (w 0x207c11840b1849e 0x22ec094c31d03f6 0x95c34181e3049e 0x59e12a80a90d02))) (q (q (w 0x1f342a484630d3d 0x1ec0bf424f84a6 0x9e41ce87fe80f7 0xeec1e883dd0216) (w 0x1ae119806a82ff 0x109434786b101a5 0x74417a84af04e2 0x11ac255807a81a7)) (q (w 0x5fc2b781d101a6 0x19f42f286210a16 0x49c02e80f680f7 0x1182069c397079a) (w 0x21429183ed034e 0x126425b83150cde 0x15423a80d30ade 0x1ec1c383b10a9a))))) (q (q (q (q (w 0x2a41a6811f04a6 0x8742f185990d4e 0x142c04082170452 0x1a0c12c868303c2) (w 0x8a433e807d00d6 0x43404080ff042e 0x17842d381e10a16 0x59c08f83690f9e)) (q (w 0xcbc12a80010ece 0x1a7c45883dc80ab 0x11d40dc407b873a 0x96c023807b0a9a) (w 0x4fc08e868304b2 0x9440fd867d00d6 0x7c402a879304a6 0x17942e085a70c42))) (q (q (w 0x47c3e785df0bc2 0x1d9c1b4816703c2 0x73425740558002 0x4ec0d6406b88de) (w 0x1dc23781cd0202 0x94c0f180af0476 0x152423182f481a7 0x1540ca40ff860e)) (q (w 0xfec278405580de 0x4061c9817e80df 0x7da09dc2c50cf9 0x1a3409d81810462) (w 0x95405780a303c6 0x1540ca82430152 0x1cc444083e08277 0x4ec3414167862a)))) (q (q (q (w 0xbd43ab854c8277 0x49c02781ab0d3e 0x1a240e3868e82ff 0x10fc22484450d22) (w 0x187c1868554834f 0xe7407283dd00ce 0x5424185ab0a9a 0x75434781ad0032)) (q (w 0x7ec30c81310d42 0x7bc11d80af0206 0x3740af81a70096 0x12e12a81e11176) (w 0x1a3c2db864b1049 0x7ec09f86190306 0x12c13a81c3037e 0x57c0bf8051034e))) (q (q (w 0x22ec11d81ff0152 0x9e412a81e101ba 0x40ca8767051a 0x12e02a82430276) (w 0x12a081c0d31151 0x37413c810306e6 0x6543b38243065e 0x142c000825500aa)) (q (w 0x914341813b03c2 0x10dc36f404b80aa 0x2c428581288277 0x2a405788bb00ee) (w 0x1d9c025834d065e 0x95402a8243032a 0xc541f0404b8002 0x1ee1ce807b0163)))))) (q (q (q (q (q (w 0x12e02a804b0a95 0x2bc06a80dd0205 0x7840f1818480ab 0x94c089404b8096) (w 0x12c1138693043e 0x12e0008695021a 0x81a06ac0010d29 0x107438f83c901f6)) (q (w 0x17ec30b83a71076 0x13d405a80ab08fa 0x171c35a86210d26 0x42ee85df0bca) (w 0x1a0402582950096 0x146c35c40ab86e6 0xa5c2698784816b 0x1a04025811f0d72))) (q (q (w 0x44a055c6930156 0x1eba06ec67d0452 0x7ec1dd81310f2e 0x1a0c31086151076) (w 0x1ae414b851b0bca 0x2ac0f0804b023e 0x2d434140ab8d26 0x2ac349804b049a)) (q (w 0x2d635682928157 0x21c25080270ca9 0x145c05a81df03ba 0x59421f874910e2) (w 0x47404640878096 0x22c37d869b0406 0x2d621f8658811b 0x1a4434d83bd0275)))) (q (q (q (w 0x159428485070d1a 0x166431083dd0776 0x178c2f285c70bb2 0x47c34782970bba) (w 0xdcc340824f102a 0x1f341d8839d0096 0x1d9c129854908ea 0xa1207dc0ab0002)) (q (w 0x6c0f180f90212 0x7ec2b782b90f36 0x1a4428383ef00da 0x12dc21a843d0932) (w 0xeec2a68475101a 0x1dac18883df073a 0x1d9c025832f059e 0x55408f82530002))) (q (q (w 0x153415084148037 0xf2c417868c8207 0x243f0410d8776 0x68c16d86a5082e) (w 0x8d41b186f1034a 0x28c06d81db00e2 0x84c1cd86830196 0xe1c2e980a9064e)) (q (w 0x76406f81288013 0x2a43c386fb0d06 0x142400440718d02 0x205408680710d1a) (w 0x1a2422881030a8e 0x1a0412981550036 0x16642ee85d90b8e 0x179431081f10bc6))))) (q (q (q (q (w 0x43b3811f052e 0x7ea004c04b0156 0x21140a5802b03b2 0x113c0c986910a06) (w 0x15ea00dc4830096 0x50c2bc86a50782 0x10dc422869d0296 0xb2a015c48307ca)) (q (w 0xb1c34680718a0a 0xac348864d057e 0x18c42e3804b0036 0x9b43b083dd08b2) (w 0x7c4025839d0d3e 0x94c0c08113023e 0x10dc13786de8037 0xa9a051c39f07ca))) (q (q (w 0xaa01ac0350322 0x20943b083dd0936 0x1d9c21b80a302ce 0xae08f81f10002) (w 0xc0c176883f05cd 0x1ec434640a385fe 0x193415f807108c6 0x113c051849508ca)) (q (w 0x12c054802b0d22 0xcbc358863106e6 0xd4015c4750d1e 0x72c344801b0a9a) (w 0x44c00486b10d1e 0xdcc129832f0302 0x177400087670d02 0x169c2ef86290c0e)))) (q (q (q (w 0x18842f185990bc2 0x2ac08f82970bca 0x1d2a004c04b01f6 0x8943e240a383ea) (w 0x120c06fc4451112 0x1ac4347844502ce 0x234348868d0146 0x1d403e80870d12)) (q (w 0x1884004867d0462 0x18a42d385b70b32 0x17942e385d90c62 0x17742ef85e10bc6) (w 0xdcc340811f052e 0x1d9c025832f0152 0x2605582530002 0xdcc08f86d30f9d))) (q (q (w 0xec407f85650776 0x43b387cd073a 0x6e2043c50b04a6 0x12d424d85ff0512) (w 0x604054843f0976 0x158406981ae8147 0x18640bc87eb027a 0x404195800705ae)) (q (w 0xfbc22587e309e2 0x20541c380a30d22 0x2a42a682ad0f1e 0x50406e850b0a6e) (w 0x6c2051c25303c2 0xef42ff86a5033e 0x1a4194868d00f6 0x13c43db813f0c32))))))) (q (q (q (q (q (w 0xf841ee845907e2 0x2a4051839d0d3e 0x6040f0850b065e 0x7c412980dd00fa) (w 0x7040b6407b86e6 0x88c41281b90fb2 0x11140a38483016a 0x1ac4347844502ce)) (q (w 0x188403e81f100f6 0x18a42d385b70b32 0x17842f185e50b82 0x1d414b86890bbe) (w 0x21c1b980dd023e 0x12c197800903fe 0x2ac12980010ece 0x1d614183d08013))) (q (q (w 0x934341851b05a1 0x87c0258113023e 0x1ee27a8009044e 0x87c03d810f0d25) (w 0xb9a004c0090246 0x8742b78313084a 0x11fc2d6407b8a16 0x28e35b853e810f)) (q (w 0x1f7c0c481630109 0x40048694810b 0x2ae26783fe8013 0x2d6349824b0011) (w 0x72c347815503f5 0x47c14d85e30b32 0x1a2400482430096 0x34e004854b03c6)))) (q (q (q (w 0x55422888150205 0xac00d809281f7 0xd407d86b10d1e 0x18a42d385990c42) (w 0x17842f185e50c0e 0xa6c10985dd0bbe 0x12c19782450d06 0x1a041b9811301a6)) (q (w 0x1d9c08f818101ba 0x405a80090486 0xae1e7856e8037 0xafc0aa81930579) (w 0x1774010807103f6 0x1a0c14d80b303c6 0x90c025832f048a 0x1a341c1808b0012))) (q (q (w 0xdcc340811f0036 0xcbc05480dd0226 0x34c0c080090486 0x12d41f185ae8037) (w 0x11143e2869102ba 0x1ac4347812b0446 0xd61dc82710f1e 0x9fc340805101bd)) (q (w 0x16ac358868f0c2a 0x24c156878f08d2 0x2a40db407183c6 0x185423787ae8117) (w 0xe741ee83bb0116 0xcbc01a82f500e2 0x17742e387c10d12 0x16642db85df0c52))))) (q (q (q (q (w 0x1f42f286210bc6 0x12c14d85e10b4e 0xdcc00d867d0ece 0x40048243023e) (w 0x152c05a82130a12 0x9ec02a40358012 0x1a042a581e10a16 0x1f401a868d011a)) (q (w 0x17842e385d90b4e 0xdcc08f829b0bba 0x24121804b065e 0x19f400080b50ece) (w 0x174079401b8036 0x15cc2b3403581ee 0x1561e680d68097 0x2400d80250a95))) (q (q (w 0xd2004c0010d2a 0x364175401b81b2 0x34409f881f0366 0x6ea012c24d03c6) (w 0xe740514071849a 0x95444b848b052e 0x7ac06c86e70d1e 0x78c068881f02aa)) (q (w 0x92c33e8531049a 0xa401f805880fb 0x1b7404186890af2 0x81c445866f0c06) (w 0xe741d483a104d6 0x1a2c242853f10c2 0x242ef86b50bc6 0x8dc0d081a3034a)))) (q (q (q (w 0x1bec346851b0ba6 0x47c14b85dd0b8e 0xa612b81db0496 0x1ad4014877f0d1d) (w 0x95c28d82970bbe 0x47c054807d0d06 0x1a4c12580090d16 0x1fec3f140298d02)) (q (w 0x1a3c2a188150812 0x1a2440681cb086a 0x176c388834906f2 0x1a0c0c287870d1a) (w 0x178c2e08599004a 0x153423a87cf0bbe 0x221c340852504a6 0x47c004868b0a6e))) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127),(4,696345),(6,13134568226422339960868),(7,108312969625746),(8,90679324412351241647374352),(13,990895284665082001),(18,77078355872681951861604377),(20,9408974484757285240857),(21,77078245480485829310136479),(23,128108473950310),(26,120958896783505),(33,27447902241),(35,342298862460968969),(37,9408974522153432891582),(41,940942028867007175288410308644),(42,9408965498459691565215),(43,572025877991956540),(47,990889235539247249),(53,16040902827),(54,1040457421158686884),(55,619044377214708616912591798434),(56,120958829797536),(57,117658147291287),(58,9408843900169905234103),(59,117661972979867),(60,115461003141267),(61,2843685333565536977274536052434933930274242696),(63,118210252169369),(66,402911604487639952316415214746885307826180),(67,37783211962496406251831328),(68,846786653651262990050518097945),(71,103065464543666207076425796),(75,12349374611),(76,9408668240540568117401),(77,16912957501),(78,563017030543646761),(80,1040435979809603753),(81,1445724207111176252),(83,117659959255191),(85,107598936367221066279755812),(86,15827869416879370706970),(87,139100973129882),(88,1585317652275134481),(91,9076775466001499431065),(92,112160857497732),(94,250085953119516790819138043929),(98,139102651064521),(99,563017030408937497),(104,1532068),(106,254),(110,12617965608),(122,1026913085091496077),(126,1148547113099509926),(145,12214280217),(148,76471494908670207914606738),(149,13134604257418516668457),(150,1333122118241820708),(154,9224480037823776596131),(155,100067035119783),(156,71939609568164878675763374),(160,125906699305093),(162,10920940896786378334213),(164,1040457422501224649),(167,125905424130194),(183,91820295078020),(185,11074158632),(195,12617851033),(203,4706086072897311371056559204647076),(205,70126146975193350909526149),(228,125357748953229),(229,24696889417),(233,16980041897),(235,17114816716),(244,202317522313257),(256,10201014313),(258,56826376422335304971714700),(260,13134644785965663854597),(269,968375087236694163),(273,1333121018797301798),(296,12617965737),(308,777520038636113978410867744809),(312,1139548160047816892),(315,1040457421293019305),(327,16577388646),(338,118790096327347690239860772),(342,1139539913710731452),(345,8560320698774203957381),(353,1148520721598955670),(360,563017031415742496),(364,12550856873),(372,1040432131183288470),(375,77077544224957612397109392),(379,563005482718273561),(384,8412688192243150422181),(386,75566387153117803982545065),(387,1153060609606656188),(388,125906430869637),(393,5172633488774475981678352253993110),(398,16980074680),(399,609136019610515423686621864086),(409,40878568383363870290218830233838338194),(411,55531042054185),(412,9408663734191557648528),(413,12617850904),(414,12616794136),(423,16980041752),(424,3911137633424881598480),(442,125906699305106),(456,6936813529217016938636),(473,139103926198485),(482,12214280233),(511,107598678076771388835045412),(519,8597173647378755453093),(534,126457259827241),(544,12215189561),(566,633902377326325287181832536233),(571,13134604256868827963428),(573,13171538285660035973180),(574,1711436585663029308),(580,1711436584656150588),(593,175925887434769),(621,127243944051482240049889330),(622,6789226065828122878088),(640,15436791927),(651,7261870194180952373618037546737705),(671,1711436585126035516),(693,140200551833744),(700,218255339962372),(701,217706389553168),(703,224853215133712),(708,3219725),(709,9924726655810712150020),(712,215507366297616),(715,37783433390989184003276860),(716,3481969),(717,11678261401),(721,3252503),(725,8744815141316982169778),(728,3252519),(731,3449129),(732,96717976684279712333627447),(734,3547433),(735,3219755),(736,3416365),(737,37783433390988081269866508),(738,3547437),(739,3383607),(745,3383611),(746,1040435979809480854),(748,3383639),(749,14160674900),(756,3187055),(758,3252549),(764,125905155539076),(767,477431043960446980),(768,120960574849203),(769,217710416576588),(770,990909029433245848),(773,170978219352120),(774,139102919499972),(777,138003206545604),(778,1148521271623344298),(780,15369281682),(782,175930249560120),(784,3514721),(785,130306423800013),(788,3416421),(789,3449189),(790,115154464449364470646194244),(792,3383655),(794,9224480051571094864050),(801,138003475005653),(807,10920927395334351822856),(809,3121467),(811,128657357709522),(813,3023145),(814,163284725334096),(835,125357748199465),(846,13208337187768711438383),(847,16980459741),(849,14020088509751603200059),(851,3547457),(855,125355601207443),(858,3416445),(859,3121473),(862,12617973907),(865,119307279974472),(867,9076870067985375895718),(869,122610177982625),(871,3121521),(872,194067829293088),(876,8560320693827207323812),(877,609131183648982553635815882898),(878,3911115109377417396240),(879,13577290084191503597598),(881,1031434826929193113),(882,12416393256),(883,959364587500781715),(884,119310501748820),(887,13134604257418382426153),(889,8560320693277451428004),(892,8560320698775009566884),(894,14020088509750529458235),(897,1031443076219551877),(902,9224218816401005355167),(910,8707908163813708046537),(913,309521885785499997353873653833),(914,4612208486565657632800),(919,74357719596934553090203814),(920,202317388120081),(923,8560320698775009304709),(924,1053968221517553861),(925,1040457422299799716),(926,37783433390988081270030361),(931,4612208495361750663223),(936,119859250946199),(937,175926021677112),(938,9408668240540568248489),(940,8707903660214080315556),(945,13134644787616005505065),(946,2924841),(947,16980598910),(949,1585317652275470368),(953,1031448573240443021),(954,31434285171493325225852936),(956,10920801285197929938969),(963,3210003717242388480025),(964,13614260143429065211996),(967,1139548159443697773),(968,4280108551391330885673),(971,16040419490),(974,202317388120137),(976,125906699305123),(982,8449410519962276364451),(986,1441184870067273775),(988,224307486367829),(993,131407546204334),(998,140754468946140),(999,175925887434777),(1000,175925887311897),(1004,107598678076773038303813667),(1005,14462814868371346866222),(1012,93695551328668561455898665),(1017,1126035161941237907),(1018,12282388612),(1020,12013682820),(1021,1466500),(1026,15704875175),(1027,1126004373065261203),(1029,3023169),(1032,1441185969646010399),(1034,139104127590618),(1035,626473226191728028211454902437),(1036,120960776315059),(1039,11342749842),(1043,202317522083881),(1048,9224480051571229081778),(1049,175926021652497),(1051,990909030104080517),(1052,4612235513111291174924),(1056,972878685253345416),(1059,1031443076219551945),(1060,15705284821),(1061,117112149835945),(1062,3837377671030286811161),(1063,619044376919506660841263349906),(1066,138554506059980),(1068,101167016517765),(1070,1031445275242553477),(1071,12617998520),(1077,11437427216151650689062),(1079,4990042272347110940979743367118998),(1080,93695551328666912121233430),(1083,12617965721),(1084,74355727132375418844422291),(1085,12282265753),(1086,117112149655684),(1087,125908377297061),(1089,1026932878649893029),(1090,16980041881),(1091,14832074836),(1095,819750800968704165),(1096,990910679573143685),(1097,9224480048271284650147),(1098,9224480046622352752787),(1102,9408947492308190380210),(1103,9408965512754617892927),(1107,9408970009756571443397),(1109,972888032779903121),(1110,905319193217540233),(1113,828746454143213704),(1114,175926021652511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486948,get4 s2486948 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486948 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4a4386801b024d 0x91434181e300e2 0x19f444380250486 0x149429b80090152) (w 0x11ec202401b8052 0x13cc09f8349053e 0xf4444f40258d1e 0x11ac04f86a7052e)) (q (w 0xbd4373866b023e 0xed41d780e90a82 0x13c41f18025073a 0x1e4004868b0a16) (w 0x1cba014c68f09e6 0x2840bb85630436 0xed401283e50d22 0x1394297852d05ea))) (q (q (w 0x554347848b0052 0x7e4425851b103e 0xb640f082290d06 0x24345850b04a2) (w 0x19f400d86930496 0x6e00d867d03a6 0x9624280a30f9d 0x852014c32305e9)) (q (w 0x38201fc12f0266 0xe1202cc3250646 0x1c60f081f90456 0x14bc15d840d09e1) (w 0x63c033407d85e2 0x15ac097815b031a 0x1d440f982170432 0x142c0f080f101f2)))) (q (q (q (w 0xe54179806e8107 0x15cc236406f87a2 0x236297839a8117 0x8440bb806f0115) (w 0x18c03082df0332 0x1e404f8127070a 0xd141a480070dce 0x166c4258153029a)) (q (w 0x7e412980e301d6 0x78411482510eaa 0x20dc0ad40938a16 0x7dc0fc80eb0143) (w 0x13c4235856e8147 0x1b9c17a820f0a5a 0x1c059c50b03c2 0x19ea046c08d016b))) (q (q (w 0x101431786a70fa2 0x1a4c2798485028e 0x13c41f1867d0d1e 0x23408583d1072a) (w 0xe1414f82b10556 0x38c07583450692 0x8ac285824304a6 0x2360f080930146)) (q (w 0x1a069c52d1061 0x154093803501b6 0x7415581d705ea 0x8ac42480d30692) (w 0x2340fd80930146 0x1560f0850b01a6 0x34c02a83850cad 0x24c051822b0a16))))) (q (q (q (q (w 0x24c050405583c2 0x2860f0808d03f6 0x2d206bc079000d 0x142c00e80d700de) (w 0x2340fd80930146 0xebc072805503c2 0x41c43740b5876a 0x37e285804d0506)) (q (w 0x28405a845305cd 0x49c0328061059a 0x784051822b01be 0xc0202ac09300aa) (w 0x2340fd8055070a 0x24c0f080a30456 0x1a3c05e868280ab 0x46406e86890cf6))) (q (q (w 0x9540f9822b043e 0xde402a408d84f6 0xbdc34940a1868e 0x28e33d868f0d06) (w 0x41c05240b582e6 0x28e051867c817b 0x3da06ec6190e75 0xedc129860d01c2)) (q (w 0x9ec2b5805d0146 0x2dc05e82e90212 0xb3406e81e10a16 0xc8c365831280bb) (w 0x1742ea80a109ce 0x2dc05e82cd01ba 0x28202ec50b03c2 0x7842ea807b09ce)))) (q (q (q (w 0x24c229806500c2 0xc8c1c6834880f7 0x194173807b07a2 0x2dc05e812700c2) (w 0x17602e850b03c2 0x154075812f03f5 0x15ca030c1e10692 0x4bc07a4065876e)) (q (w 0x15cc12981fb01ee 0x184273856900ca 0x41c082810b043a 0x186049850b03c2) (w 0xf4403dc0650ad1 0xd1c1a586130646 0x176285806100ba 0x152030c0650695))) (q (q (w 0x3ac19f81fb026a 0x27202ac50b03c2 0x94c2b940658a36 0x1541a48059006a) (w 0x78403080b7024e 0x156141827b0a16 0xde41e885730ac9 0x13c423583b7068e)) (q (w 0xbd428581e10a5a 0xc941a483b5075e 0x1b9c04a838480c3 0xe12050c1e101d2) (w 0x56a050c0a110ee 0x1b9c07481fb04a2 0xd1c03080a1013e 0xc00283250692)))))) (q (q (q (q (q (w 0x12a030c28303c2 0x11c430a8391011a 0x6429684f108d6 0xebc1db850b05ea) (w 0x7840fb81fb076a 0x2360eb81348097 0xde400180490095 0x7ec00e8321068e)) (q (w 0xac102404983c2 0x11c430a80490ad6 0x142c19084f108d6 0x7ec00c800310ee) (w 0xebc17a852d03c2 0x11ac2b2402b876a 0xc9427880498ae6 0xed41d782f5076e))) (q (q (w 0xedc05a850b03c2 0x1ec13d887703f6 0x78428583af07a2 0x12c43f86348097) (w 0x7ec1da850b05ea 0x75a025c3af03c2 0x640b740a1876a 0x45407786e7043a)) (q (w 0xa0c03d810b0222 0x7ec28580a10096 0xac003404b83c2 0xebc05082f50c6a) (w 0x7ec0258321011a 0xae0f0850b076a 0xbd4296863502b5 0xc84046802b0006)))) (q (q (q (w 0x7840fd82510096 0xe1da83af0a16 0x27c278806f0091 0x1c17a86e70a5a) (w 0x784046801d01ae 0xed41d783b70a16 0xf42015c00301d2 0x1e437380b3013e)) (q (w 0x3a41da83af03c2 0x8a442c40498006 0x227417a404b83c2 0xed41d7850b03c2) (w 0x1a44032868e80f7 0x1c025867d0d26 0x14b406984f107f2 0x1a0c28581e105ea))) (q (q (w 0x15bc015806080cb 0x7e4278806f08d6 0x12429680d3013e 0x1403c82f50dce) (w 0x142c0f0807b00ca 0x9341da83af076e 0x2d2015c00301d2 0x7e400a81590192)) (q (w 0x8ac012867a8093 0x1a4c0248061843e 0x12612181e1000e 0x1a42030c24300c1) (w 0x22ac04e82c901fa 0x2d40b9856b0d1e 0x7e401f812f02a2 0x1a0c349851b00c2))))) (q (q (q (q (w 0x7841d782f50092 0xc84192833f0a16 0xc12680eb0056 0xe1ce83b7076a) (w 0x15cc2b380750ac9 0xae285841908c6 0x17e2024c75101e1 0x14c406888070282)) (q (w 0x1860f0824d04f6 0xb8c17a8773003d 0xadc20b83850056 0x1c15b81590696) (w 0x139c19083250646 0x196115800309d6 0x36c373809f00e1 0xadc003873900fa))) (q (q (w 0xd241a2889d055e 0xc28581e100ca 0x227445384f080cb 0x7340d740718692) (w 0xb2409e80fd0866 0xfcc285873b02f2 0x1f0c02683d080eb 0x10642b985670ad2)) (q (w 0xc8c19084e70e72 0x784285800300e2 0xae157802a80f7 0x9c41568029102d) (w 0x1252014c25303f6 0xa4129854d05e2 0x1f60f080030a4a 0x3e402ac05500b9)))) (q (q (q (w 0xc2c19083250c0a 0x153411586230606 0x149401487cd04a6 0xbd204fc1e10006) (w 0x6405c407d80fa 0x28607980f900b2 0xa43e680550c09 0x185405083250642)) (q (w 0x142c23284f108d2 0x14942a6822b00fa 0x94c0f081fb013e 0x16401a40558006) (w 0x4bc10e82830ad6 0x2f402a801d02b6 0x185419083250142 0x1f4232846909e2))) (q (q (w 0x7ec2a68029013e 0x142c0f0852504a6 0xa611582290006 0xd606882f70d05) (w 0x133c2ef86290809 0x51c24580c70fa2 0x19ec114867d09e6 0x1a3c11586930496)) (q (w 0x38202ac29f0052 0x4bc161821d0506 0x3e40398019000e 0x17202cc50b01e6) (w 0x16430280b504f6 0xc8c190822b03e6 0xc02a8349064a 0x1a3c01a81e10052))))))) (q (q (q (q (q (q (w 0x1a4c33d82290cfa 0x6ba01ac22b0052 0xa04106813d08d2 0x1814015807a80ab) (w 0xc8c115841900aa 0xfcc038832100ea 0x1940a8850b0006 0x78401a80610052)) (q (w 0x1442b5821c8057 0x624040808502ba 0x17642de8353028a 0xb0416a85f70bfa) (w 0x1a24216802d06de 0x1404015829f055e 0xc842ed80750d22 0xfcc0a88071062e))) (q (q (w 0xcbc01a806100ca 0x87c001850b03c2 0xa433d82290cfa 0x1d94006402b8456) (w 0x111c0a3848b0c9e 0x1a3c1558689005a 0xd2403882f5053e 0x1394273852f0a5a)) (q (w 0x19f4349867b0056 0x87c114822b0052 0xa6001850b03c2 0xfc140859b0169) (w 0x20c049815b000a 0x72415d82f105fa 0x94c126850b0006 0xa40fc801d03ee)))) (q (q (q (w 0x22ac052402b83c2 0x15ac10c83210682 0xfc097808d0506 0x78401481f9000a) (w 0x17a016c2ab0a16 0xd610c819900e6 0x39c37382110115 0x5dc0c6806f00ce)) (q (w 0xdfc17082dd006a 0xd14207804f06f2 0x1d54049884b00f2 0xaac016815b001e) (w 0x94c28580030056 0xa40fc801d03ee 0xc94038402b83c2 0xac0a8840d001e))) (q (q (w 0x78401481f90006 0x124060402b8a16 0x6405a802d816e 0x94c126815b002a) (w 0xd2c425832303ee 0xac1a483250c32 0xa40fc850b0006 0x146c41c401583c2)) (q (w 0x1a4c341868f0cfa 0x1b6c05d802d007a 0x186400a812f0432 0xc8419283231096) (w 0x94c01583490696 0x7dc0fc8243049a 0x78428580030052 0x5612b87e88007))))) (q (q (q (q (w 0x1d8a00cc48b00a5 0xbcc24a4029888e 0xb1c427402b85e2 0x13c2016c00507ee) (w 0x18b429c40358a66 0x6e00d86948093 0x12340dc82f90019 0x14e15582f480a3)) (q (w 0x6202ac3ef0eb1 0x6635a8629028e 0x16611c86530a75 0x1404a831f042d) (w 0x12ea002c22b03c2 0xe8429c405d890a 0xdec1a2405f8a32 0xc40cd40618642))) (q (q (w 0x19e1d386fc80cb 0xcd2037c6d10ed5 0xdc41d38723011e 0x1152038c2a309ee) (w 0xfbc34840758836 0x1ee1fa869080f3 0x1a4203ec4290d21 0x10ac3484083885e)) (q (w 0x22e2198690810b 0x1a42046c44b0d21 0x141c348408f8a1a 0x27e25586908127) (w 0x1a42050c4ad0d21 0x5e434840a3858e 0x2ce0b88690814b 0x1a4205ac1750d21)))) (q (q (q (w 0x1cec34840b782f6 0x2ee09c86908173 0x1a4205ec3330d21 0x1b1c34840c7860a) (w 0x35e20d850081a7 0x1a4206dc2ef0d21 0x524348406d80da 0x37e13b869081bb)) (q (w 0x1a42016c02d0d21 0x106c035405580aa 0x1620d800480d7 0x1c426884d50091) (w 0x13d422182a308fe 0x23c2784049874e 0xa3c10e40718642 0x18e031804e81c3))) (q (q (w 0x38e11581e10611 0x4b2072c50b0009 0x1e427840e78b7a 0x1bcc36c834881d3) (w 0xdfc06e40eb855e 0x3c622882b281bb 0x2aa07ac1ed10f1 0x124438e40ab8c52)) (q (w 0x3ee1bf889081ef 0x9207ec24b0fa1 0x146c02c40258496 0x23403c871c80b3) (w 0x25e0aa809681ff 0x180a080c0010ecd 0xbd2081c2a90bda 0xabc07b81058c1a)))))) (q (q (q (q (q (w 0x78414784f081ef 0x3e098800e8213 0x55401786e3032d 0x28c22b410b80f2) (w 0x43e12d8810821b 0x262089c2490d45 0x182c00a409983c2 0x18a00ac22104ae)) (q (w 0x42c0648841038a 0x105c00b822f00ca 0x5e03c802f02aa 0x14fa031c22f012d) (w 0x114437c40658916 0x4560f38894812f 0x47601d837f0191 0x3aa078c15701e1))) (q (q (w 0xe341e840eb88a2 0x135c2678238824f 0xadc0ab801e8253 0x8ac04c80d4803f) (w 0x12e025867c8133 0x12c3fa822d03f1 0x22ca025c1730cfa 0xce401b804b012a)) (q (w 0x19f40008695045a 0xc345403783c2 0x19ec00080090d2a 0x10c0374003806e) (w 0xc94007823a8097 0x3e1a286430696 0x25a01ac07b0069 0x1cc070406f87e6)))) (q (q (q (w 0x386083804e80e7 0x7ea074c10101d1 0x41e1a486231106 0x2c2097c46f0115) (w 0x97c43540b18242 0x18c42e3869d02d2 0xe5c08883d08267 0x4d600186808223)) (q (w 0x1eb209cc65d0ef1 0xb2403a80a5025e 0x1ce415782b7000e 0xc8c30c84150832) (w 0x13ac2708321064a 0x4842c8407583c2 0x1b3c29f40a58236 0x7f2097c48500ba))) (q (q (w 0x434042413b8c32 0x1ec04784630116 0xb240a7806e811f 0x1be190832510fa) (w 0x4360ac808d0565 0x1e8209ec4830975 0x13cc043414383ca 0x1cf405585de810f)) (q (w 0x62055c2270fa2 0x51c05540198496 0x2ae12584f308fe 0x1920a2c22b09b9) (w 0x79444940658496 0x52e224879c8293 0x4ba0a7c80b0f39 0x12140a541578622))))) (q (q (q (q (w 0x31c39b806e8297 0x1be06f802f00f2 0x211a063c61903f1 0x38206fc32106f2) (w 0x38610a8217016e 0x4220acc0b70109 0x11ca0afc3230a52 0x11243444163826e)) (q (w 0xfcc0a886f882cf 0x5b6222867882d3 0x19e27a824700cd 0x5be28281db09b5) (w 0x18ac24586ef006d 0x22ca0b8c6e909ea 0x39404a80db0072 0x1a3c34a887b0c32))) (q (q (w 0x1a0c124817100ae 0x60411581e10dd2 0xc640b78681006e 0x1a0c28d86e909ea) (w 0xe605380c2806f 0x15e00c85df0c39 0x25634083c50e8d 0x29e0a381a30365)) (q (w 0x1b742c481a50021 0x46c25187b5014a 0x17a42544011853a 0x11e400840a58bd6) (w 0x964251810f0dba 0x116c25d4011852a 0x30e1ec87b90972 0x188c07b889d092d)))) (q (q (q (w 0x43407f887d0ff6 0x10fc0b480790126 0x35606a843502ce 0x44402681ad0481) (w 0x21f41a2404d87a2 0x39603c810c81b7 0x42a00dc0010035 0x13bc1ba40f7845e)) (q (w 0x436222813c8217 0x23a070c28f01c1 0x2064007408f8922 0x43e2988694801f) (w 0x1a5209ec50b0d29 0x14bc34a41678a5a 0x24e049869482df 0x1a520b8c27b0d29))) (q (q (w 0x157c34a41738ac2 0x286050869482eb 0x1a520bbc2810d29 0x27c34a417984fa) (w 0x5ee2b38694813f 0x1a520bfc5650d29 0x196c0f441858ade 0x1f40ae84990446)) (q (w 0xcc06440838106 0x13c403b823c8067 0x6a42df87da80ef 0x43c0b881848313) (w 0x634035823a831b 0x5c40be406b82e2 0x1e4084417d82f2 0x646091867a831f)))))))) (q (q (q (q (q (q (q (w 0x64e0b7816705e9 0xe20cac0090d15 0x3e4079804500b6 0xa6c14a81190486) (w 0x7940a681fa8073 0x7405f81fc808b 0x188c0e482bb01f2 0x22a00ec349068a)) (q (w 0x24c04f816702c6 0x3ce0a787ce80b7 0x53634784430d11 0x53412b82451099) (w 0x1a0c340868f0d12 0x78c300885d0562 0x79c00380090d16 0x221a0a6c1e103ca))) (q (q (w 0x7840918009004a 0xfa091c14d073a 0x3240ad88ad02ee 0x5dc07040338066) (w 0x22b201fc125009e 0x8ac07a8145016e 0x2de1888138809f 0x11a035c11100d5)) (q (w 0x3860c5818302c2 0x3d603d80a300b5 0x5ea092c2550c39 0x4e60498167013e) (w 0x152418384630929 0x6fc02381b8828b 0xc3c111818b0b8a 0x4bc2da866b0236)))) (q (q (q (w 0x6402b8065010e 0x120c222824b074e 0x19f43458693028e 0x8ea00cc4410d1e) (w 0x11e08781e3049a 0x44202bc49903d1 0x5c40c6824100fe 0x1fe0f0813d021e)) (q (w 0x15fc06783c10159 0x18fc3228579054a 0x1cc40f484a90c82 0x166433484450412) (w 0x13dc053812b0cce 0x6840d286650c56 0x19433585c50366 0x51c125848b074e))) (q (q (w 0x67403f8683010f 0x92c33585c50366 0x16642458057028e 0x1a3c1d380650cce) (w 0x11dc0de818880af 0x5b40f480870fb2 0x16640d9812b00ae 0x199433385c50c56)) (q (w 0x122c12580650cd6 0x51c34584f7074e 0xc349868f0032 0x24c27840198032) (w 0x40a02bc3e307ca 0x6e401484050026 0x16e42ef85c10c52 0x14ec02f8489099e))))) (q (q (q (q (w 0x122c0a384f308fa 0x67402340298496 0x171430e81b304aa 0x1a04014866b0d4e) (w 0x122c1258147065e 0xa404a86828053 0xf1434784f30916 0x2942cb40298032)) (q (w 0xdfc019405f8552 0x72c02f4033827a 0x1a1c028800d0026 0x6cc0d281a10066) (w 0xfc2e2862b0b32 0x20e433586650cce 0x1a0c28d8113013a 0x13cc197848b049a))) (q (q (w 0x92c43b80990d1e 0x21ec09f81e10456 0x1a4c33d80290032 0x2ac34740138cfa) (w 0x162c02040138026 0x18a40dc800d00a2 0x177c01380230b82 0x1a4a00cc7d10eea)) (q (w 0x7ea009c67d0026 0x28c0e780bb111e 0x5fc08b8127011e 0x1a043c880930272) (w 0x15243e688770d12 0x125433d876704a6 0x1a3c1838549028a 0x612011c2530ece)))) (q (q (q (w 0x95401680a3009a 0x46405f829b05ca 0x1254185830301f2 0x841868499017a) (w 0x62c08684b502ba 0x1a9c2de864b0446 0x11140a3862f0c56 0xac049868f0906)) (q (w 0x5e4447808a8043 0x22a013c09302e6 0x11c09b81310f2e 0x15c19680a3004e) (w 0x1abc01083ff07c6 0x1d9c0f1831d03f6 0x1a3c2418253028e 0x8601585470126))) (q (q (w 0x38409480cd0bfd 0x11dc0c5810d0016 0x16640dc805107fe 0x174c2e086290b6e) (w 0x17742ef85e10bc6 0x51c1228257052a 0xcb2005c483088a 0xec434f803501ea)) (q (w 0x840fd854d0d5e 0x24c005868303c6 0x1a2444286810f22 0x13dc19b80230cf6) (w 0x94c3b3868f0d16 0x39c041400b8026 0x72c27584e10ca2 0x1a2422b801d0592)))))) (q (q (q (q (q (w 0x76030868f028e 0x95412b800f0d05 0x3431786a70072 0xd2c0fd829f0556) (w 0x741bf80fb1032 0x19ec442868100c2 0x120c00583b70a9a 0x1a3c0a38767088a)) (q (w 0x1102005c01304a6 0x94c005867b10ee 0x2014039400b8026 0x5c42d58047015e) (w 0x2400c400d84a6 0x89c0a380b7023e 0x2ba007c483088a 0x1a0c0b8800d00d6))) (q (q (w 0x4f4062800f048a 0x15340fb82310d12 0x2a43b38253076e 0x2dc004868b0246) (w 0x120c2228227028e 0x19f400580130d1e 0xf6c05883508017 0x90c42f809a801b)) (q (w 0x46401e80ee801f 0x16439285c30196 0x76c34983a70a36 0x4fc42f868304ae) (w 0x1a2c27b848303fa 0x604372800f0d1e 0xf940b540138016 0x141401b820b0b62)))) (q (q (q (w 0x68c36180810af6 0x8dc06480c10342 0x464090811b0076 0x1c9434485c70ba6) (w 0x12428d865f0cca 0x76c3498113074e 0x4c126868304ae 0x2c0c086e5001e)) (q (w 0x1a3c34584f70906 0x3e34580090cf6 0x4640e5811d0d11 0x146c33382d10b32) (w 0x95c34984f30226 0x1b940c3824d0d06 0x1a3c241800b0302 0x64400d400f801e))) (q (q (w 0x6040ff800f0cf6 0x2c0c081350016 0x4e129833a801f 0x8ec34182450f0d) (w 0x11a423284f102ea 0x41c1bc80530d1a 0x54c43e80db0692 0x1140fd86810056)) (q (w 0xedc12887cd0a9a 0x24091811f0d16 0x1d9c00582530026 0xed41a4400b801e) (w 0x1ec04f8084801f 0x400540138126 0x7ec43f84f08017 0x6600581e3021e))))) (q (q (q (q (w 0x1f415a809f092d 0xbc0aa8055082e 0x6e005809300f2 0xb2415a819300e1) (w 0x55400d84170172 0x6e0058079005e 0x59c0c98739001d 0x186419284f102de)) (q (w 0x8c4007c00b03f2 0x404981230036 0x6e00580a900f2 0x7600586bd0275) (w 0x55403187f903f1 0x1e40178737045e 0x37400540218016 0x1a0c12680188047))) (q (q (w 0xe8435385c50022 0x52c09786510752 0x35412580118622 0x8c22086890cfa) (w 0x19ec01080010126 0x66005801b00f2 0x1e420c805b0e71 0x64349401b8016)) (q (w 0xa6157800a8033 0x2a015c1550015 0x1044005402d87e2 0xd6249800a8067) (w 0x2a01bc1510015 0x12440054039882e 0xfe39b800a8077 0x2a020c8150015)))) (q (q (q (w 0x1c0c00540458e72 0x12630c800a808f 0x2a026c06d0015 0x1e40054051811a) (w 0x15602a800a80a7 0x2a02bc0d30015 0x38c005402f805e 0x17e0a0800a80b3)) (q (w 0x2a030c0f10015 0x18c005406581ee 0x1ae075800a80c7 0x2a036c0970015) (w 0x1d40054017802e 0x7e00f800a80e7 0x2a03ac0ff0015 0x42c005407981d2))) (q (q (w 0x1fe072800a80f7 0x2a040c1490015 0x1bc005408381be 0x216063800a80df) (w 0x2a043c1430015 0x354005408b82d2 0x23e42e800a811b 0x125a005c18f0015)) (q (w 0x21f4005862308ce 0x1d4028808b00fe 0xd240b3804480eb 0x804008408b8016) (w 0x4d404686890496 0x1d414781ff00a6 0xc8c08440118002 0x64a03ac05302de))))))) (q (q (q (q (q (q (w 0x21f4005808b076a 0x4402c887b006e 0x64349800100ea 0x6604080068023) (w 0xde04f81630025 0x6202cc5370021 0xec02283230fe6 0xfc0158055009a)) (q (w 0x660808053005e 0x641188123001d 0x19ec000809300a6 0x2a007c0590d26) (w 0x104080806f00e6 0x2e008805302be 0x2d402b400f801e 0x14c01d805a8033))) (q (q (w 0xfe04780068077 0xeb43f980790102 0x13608080530646 0xc9402480350035) (w 0x1340228349020a 0x3c010803b0126 0x1c402387fa8037 0x3c029837b0642)) (q (w 0xeca01ac0110202 0xd4164801b0076 0x3c01180210002 0x152005c00b0022) (w 0x28400c400f8056 0xd5c03e40118126 0xc0c2cd80c110aa 0xc41c080530072)))) (q (q (q (w 0x2cc003807f002e 0x2c117806500c6 0x3e017802b001e 0x5e40be80130359) (w 0xca406c8077047e 0x1522009c08700f6 0xb2403b8041004e 0x7ec00381150fe6)) (q (w 0x2c02981e300be 0x5e04381010126 0x660a584850f11 0x3e0498011001d) (w 0x13c4005824d0025 0x460498053021e 0x24000867b001e 0x1fec028800b0d16))) (q (q (w 0x1adc3a9401380fe 0x55a00dc25700ce 0x2c34583a7086a 0x4c34480110043) (w 0x110400d868303c6 0x24125867b001e 0x2c34586930002 0xdc34f400f8d02)) (q (w 0x3c08080530a9a 0x65419e40138002 0x10200dc00b0302 0x1fc00980070fe6) (w 0x24c080805300a2 0x94c00080870036 0x12c3224007801e 0x11e43c784a9073a))))) (q (q (q (q (w 0x166413488270f3a 0x17742f185c70ba6 0x1a0c12b8245052a 0x1a2400b83710892) (w 0x6c33e8441000e 0x1a04005868b04a6 0x1e000800f0202 0xa3c02980a102b1)) (q (w 0x21ec0278048801f 0x264003828f0b36 0x400780090cf6 0x1c005868b00a2) (w 0x1a0c28d8018801f 0x412580210022 0x6041d3800f0d12 0x13d400381e10006))) (q (q (w 0x3e005868b0d26 0x1a2c0078009069d 0x207a003c00b000e 0xa40358349064a) (w 0xc9403d40099092 0x3e015806c8017 0x153400580330691 0x94c08083b703f6)) (q (w 0x4613088b48017 0x26004802d001d 0x1b7c18b83d50111 0x17642cc834900ba) (w 0x17742f1839d0742 0x23410080fd004a 0x35c34680090cfa 0x1a4c24280290106)))) (q (q (q (w 0x2600381230016 0xe11380030321 0x92c242843d01e5 0x2c00486930d12) (w 0xe00380030246 0xddc34480830d19 0xe33d800306da 0xe00181950cf5)) (q (w 0x3b400f40098152 0x7e43fd8031011e 0x19f437281870056 0x1784092400f8006) (w 0x60c06c85b7047a 0x344087813f0092 0x5434181e3049a 0x3c046800102ca))) (q (q (w 0x140244013800e 0xc000887b027a 0xf140094005800e 0x3c0c080050d02) (w 0x7940f3803e801f 0x3c349800b076e 0x24048400b8d16 0x3e21e80068013)) (q (w 0x2a009c43f000d 0x1b94001401786ce 0x6e28b80068033 0x1a00fc871000d) (w 0x61c0014021825a 0x5600a80068047 0x1a012c0630005 0x19c00540078266)))))) (q (q (q (w 0x2e061800a804f 0xa014c59b0005 0x14340400390ee 0x32002c181002a) (w 0x6d400b84870966 0x3bc2d1803d0012 0x1164021800b0af6 0x20cc00f801b0052)) (q (w 0x6740d680110536 0x1784325825502f2 0x18c400385c10c42 0x16dc11e823f0b8e) (w 0x3642d985b50b76 0x124009802100d2 0x19f410f8681027e 0x74001808703f6))) (q (w 0x78c087824d0046 0x16643ce40018002 0x9c3448667001e 0x1fec3498061090a) (w 0x8c042825309da 0x1a0c33e8019004a 0x434180050002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h32 h48 h56 h60 h74 h90 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u32 (R u22 Z1197 22) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u56 (R u48 (R u32 Z3284 32) 48) 56)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u78 := (R (R (R Z3977 u14 14) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486948 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1355,Z2564,Z3663⟩,⟨Z493,Z1597,(R u56 Z2765 56),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),(R u57 Z3013 57),(R u7 Z723 7)⟩,⟨Z970,(R (R Z2270 u112 112) u124 124),Z3335,Z970⟩⟩,⟨⟨Z141,(R u32 Z1399 32),Z2618,Z3762⟩,⟨Z538,Z1723,(R u56 Z2813 56),Z538⟩,⟨(R u48 (R u32 Z778 32) 48),(R u121 Z2093 121),(R u57 Z3118 57),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u22 Z1025 22),(R u48 Z2332 48),Z3424,(R u22 Z1025 22)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1499,Z2657,Z3821⟩,⟨(R Z593 u74 74),Z1773,(R u57 Z2916 57),(R Z593 u74 74)⟩,⟨Z868,Z2145,Z3183,Z868⟩,⟨(R u7 Z1148 7),(R u48 Z2386 48),Z3528,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u32 Z1559 32),Z2722,Z3874⟩,⟨(R Z651 u69 69),Z1859,(R u121 Z2937 121),(R Z651 u69 69)⟩,⟨Z922,Z2221,Z3246,Z922⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R u48 Z2461 48) u64 64),Z3616,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨Z35,Z1366,Z2573,Z3710⟩,⟨Z500,(R Z1604 u96 96),Z2770,(R (R Z4111 u60 60) u124 124)⟩,⟨(R u71 Z739 71),(R u101 Z1940 101),(R u121 Z3037 121),(R u71 Z739 71)⟩,⟨(R Z995 u24 24),(R u37 Z2291 37),Z3373,(R Z995 u24 24)⟩⟩,⟨⟨Z159,(R u90 Z1422 90),Z2641,Z3776⟩,⟨Z546,(R Z1734 u33 33),(R Z2832 u39 39),Z546⟩,⟨Z811,(R u121 Z2106 121),(R u121 Z3137 121),Z811⟩,⟨(R Z1049 u5 5),(R u48 Z2343 48),Z3443,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z320 71),(R u22 Z1509 22),(R u56 Z2666 56),Z3827⟩,⟨(R Z598 u74 74),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2920 57),(R Z598 u74 74)⟩,⟨Z880,(R (R Z2168 u74 74) u122 122),(R Z3206 u122 122),Z880⟩,⟨(R u71 Z1167 71),(R Z2408 u39 39),Z3574,(R u71 Z1167 71)⟩⟩,⟨⟨Z387,Z1564,(R u101 Z2736 101),Z3878⟩,⟨(R u78 Z688 78),Z1868,(R u121 Z2941 121),(R u78 Z688 78)⟩,⟨Z935,Z2227,Z3260,Z935⟩,⟨(R u121 Z1274 121),(R u57 Z2497 57),Z3620,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1384,Z2586,Z3719⟩,⟨(R Z515 u3 3),(R u32 Z1618 32),Z2784,(R (R Z4159 u60 60) u124 124)⟩,⟨(R u71 Z746 71),(R u56 (R u48 Z2028 48) 56),(R u121 Z3041 121),(R u71 Z746 71)⟩,⟨Z1010,(R u101 Z2311 101),Z3384,Z1010⟩⟩,⟨⟨Z181,(R (R Z1445 u96 96) u124 124),Z2645,Z3784⟩,⟨Z569,Z1753,(R (R Z2856 u103 103) u120 120),Z569⟩,⟨(R u65 Z843 65),Z2126,(R u121 Z3144 121),(R u65 Z843 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R u78 Z2365 78),Z3501,(R (R u22 Z1097 22) u24 24)⟩⟩,⟨⟨Z334,(R u78 Z1536 78),Z2689,Z3832⟩,⟨(R (R Z621 u5 5) u14 14),Z1819,(R u57 Z2924 57),(R (R Z621 u5 5) u14 14)⟩,⟨(R u90 Z899 90),Z2193,Z3211,(R u90 Z899 90)⟩,⟨(R u71 Z1174 71),(R (R Z2430 u103 103) u112 112),Z3579,(R u71 Z1174 71)⟩⟩,⟨⟨Z410,Z1571,(R u101 Z2745 101),Z3882⟩,⟨(R u78 (R Z700 u74 74) 78),(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),(R u78 (R Z700 u74 74) 78)⟩,⟨Z947,(R u48 Z2234 48),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z947⟩,⟨(R u90 Z1315 90),(R u121 Z2519 121),Z3645,(R u90 Z1315 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1391,(R Z2592 u122 122),Z3758⟩,⟨Z525,(R (R u32 (R Z1630 u24 24) 32) u64 64),Z2806,Z525⟩,⟨Z758,(R u57 Z2067 57),(R u57 Z3111 57),Z758⟩,⟨Z1021,(R u101 Z2320 101),Z3392,Z1021⟩⟩,⟨⟨Z185,Z1470,Z2650,Z3792⟩,⟨Z580,(R Z1760 u97 97),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z580⟩,⟨(R u65 Z851 65),Z2140,(R Z3179 u64 64),(R u65 Z851 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R u78 Z2375 78),Z3512,(R (R u22 Z1102 22) u24 24)⟩⟩,⟨⟨(R Z360 u24 24),(R u32 Z1555 32),Z2700,Z3861⟩,⟨(R u78 Z631 78),Z1844,(R u57 Z2928 57),(R u78 Z631 78)⟩,⟨(R u90 Z910 90),Z2217,(R Z3234 u64 64),(R u90 Z910 90)⟩,⟨Z1235,(R u48 Z2450 48),Z3610,Z1235⟩⟩,⟨⟨(R Z436 u74 74),Z1591,(R u56 (R u22 Z2757 22) 56),Z3954⟩,⟨(R u78 (R Z704 u74 74) 78),(R u37 Z1912 37),Z2999,(R u78 (R Z704 u74 74) 78)⟩,⟨Z958,Z2251,Z3322,Z958⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R u121 Z2532 121),Z3654,(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1362,Z2565,Z3665⟩,⟨Z496,Z1598,(R u56 (R u22 Z2766 22) 56),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),(R u57 Z3014 57),(R u7 Z725 7)⟩,⟨(R Z992 u24 24),(R (R Z2272 u112 112) u124 124),Z3339,(R Z992 u24 24)⟩⟩,⟨⟨Z155,(R u32 Z1400 32),Z2620,Z3763⟩,⟨(R Z540 u67 67),Z1726,(R u56 Z2815 56),(R Z540 u67 67)⟩,⟨(R u78 Z785 78),(R u121 Z2096 121),(R u57 Z3123 57),(R u78 Z785 78)⟩,⟨(R u22 Z1028 22),Z2335,Z3425,(R u22 Z1028 22)⟩⟩,⟨⟨(R u78 Z291 78),Z1500,(R u56 Z2659 56),Z3823⟩,⟨(R Z594 u74 74),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2917 57),(R Z594 u74 74)⟩,⟨(R u22 Z871 22),(R Z2164 u122 122),(R Z3184 u64 64),(R u22 Z871 22)⟩,⟨(R u7 Z1149 7),(R u48 Z2388 48),Z3531,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u32 Z1560 32),(R u101 Z2729 101),Z3875⟩,⟨(R u78 Z681 78),Z1864,(R u121 Z2938 121),(R u78 Z681 78)⟩,⟨Z924,Z2222,Z3252,Z924⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2488,Z3617,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1367,Z2574,Z3712⟩,⟨Z503,(R u32 Z1607 32),(R u22 Z2771 22),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u71 Z740 71),(R u101 Z1941 101),(R u121 Z3038 121),(R u71 Z740 71)⟩,⟨(R Z996 u24 24),Z2299,Z3375,(R Z996 u24 24)⟩⟩,⟨⟨Z160,(R u90 Z1423 90),Z2642,Z3778⟩,⟨Z549,Z1749,Z2843,Z549⟩,⟨(R u1 Z814 1),(R u121 Z2109 121),(R u121 Z3138 121),(R u1 Z814 1)⟩,⟨Z1064,Z2346,Z3445,Z1064⟩⟩,⟨⟨(R u71 Z321 71),(R u32 (R u22 Z1515 22) 32),Z2676,Z3828⟩,⟨Z599,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2921 57),Z599⟩,⟨(R u22 Z883 22),(R (R Z2169 u74 74) u122 122),(R Z3207 u122 122),(R u22 Z883 22)⟩,⟨(R u71 Z1169 71),Z2420,Z3575,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1565,(R u101 Z2738 101),Z3879⟩,⟨(R u78 Z694 78),Z1869,(R u121 Z2942 121),(R u78 Z694 78)⟩,⟨(R Z940 u3 3),(R u48 Z2228 48),Z3261,(R Z940 u3 3)⟩,⟨(R u121 Z1276 121),(R u57 Z2503 57),Z3632,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1388,(R Z2588 u122 122),Z3722⟩,⟨(R Z519 u3 3),(R u32 (R Z1627 u24 24) 32),Z2796,(R (R Z4165 u60 60) u124 124)⟩,⟨(R u71 Z748 71),(R u48 Z2029 48),Z3105,(R u71 Z748 71)⟩,⟨Z1011,(R u101 Z2313 101),Z3385,Z1011⟩⟩,⟨⟨Z182,Z1447,Z2646,Z3787⟩,⟨Z571,Z1754,(R u56 Z2862 56),Z571⟩,⟨(R u65 Z845 65),Z2135,(R u121 Z3149 121),(R u65 Z845 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z2372,Z3508,(R (R u22 Z1098 22) u24 24)⟩⟩,⟨⟨(R u7 Z335 7),(R u90 (R u78 Z1545 78) 90),(R (R Z2695 u120 120) u124 124),Z3833⟩,⟨(R u78 Z626 78),Z1824,(R u57 Z2925 57),(R u78 Z626 78)⟩,⟨(R u90 Z904 90),Z2194,Z3231,(R u90 Z904 90)⟩,⟨(R u71 Z1175 71),(R (R Z2432 u103 103) u112 112),Z3589,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1572,Z2748,Z3883⟩,⟨(R u78 (R Z701 u74 74) 78),(R u101 Z1901 101),(R u57 Z2951 57),(R u78 (R Z701 u74 74) 78)⟩,⟨Z948,(R u48 Z2236 48),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z948⟩,⟨(R u90 Z1325 90),(R u121 Z2523 121),Z3647,(R u90 Z1325 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1392,Z2594,Z3759⟩,⟨Z529,(R (R u32 (R Z1631 u24 24) 32) u64 64),(R u56 Z2807 56),Z529⟩,⟨(R u48 (R u32 Z768 32) 48),(R u57 Z2070 57),(R u57 Z3112 57),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1022,Z2325,Z3395,Z1022⟩⟩,⟨⟨Z187,Z1495,Z2651,Z3809⟩,⟨Z581,(R Z1761 u97 97),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z581⟩,⟨(R u65 Z856 65),Z2141,(R Z3180 u64 64),(R u65 Z856 65)⟩,⟨(R u7 Z1141 7),Z2382,Z3514,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z361 71),(R u32 Z1556 32),(R u37 Z2703 37),Z3866⟩,⟨(R u78 Z632 78),Z1846,(R u57 Z2929 57),(R u78 Z632 78)⟩,⟨(R Z913 u86 86),Z2218,(R Z3235 u64 64),(R Z913 u86 86)⟩,⟨(R u57 Z1248 57),(R (R u48 Z2456 48) u64 64),Z3613,(R u57 Z1248 57)⟩⟩,⟨⟨Z444,Z1592,Z2758,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u7 Z710 7),(R u37 Z1913 37),(R u57 Z3010 57),(R u7 Z710 7)⟩,⟨Z961,Z2253,Z3323,Z961⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z2537 u97 97),Z3658,(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1363,Z2566,Z3670⟩,⟨Z497,(R Z1600 u96 96),(R u56 (R u22 Z2768 22) 56),Z4063⟩,⟨(R u71 Z733 71),(R u101 Z1938 101),(R u57 Z3015 57),(R u71 Z733 71)⟩,⟨(R Z993 u24 24),(R (R Z2274 u112 112) u124 124),Z3353,(R Z993 u24 24)⟩⟩,⟨⟨Z157,Z1402,Z2627,Z3764⟩,⟨(R Z541 u67 67),Z1729,Z2817,(R Z541 u67 67)⟩,⟨(R u78 Z795 78),(R u121 Z2100 121),(R u121 Z3132 121),(R u78 Z795 78)⟩,⟨(R u22 Z1032 22),(R u48 Z2340 48),Z3427,(R u22 Z1032 22)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u32 (R u22 Z1502 22) 32),(R u56 Z2660 56),Z3825⟩,⟨(R Z595 u74 74),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2918 57),(R Z595 u74 74)⟩,⟨(R u22 Z876 22),(R (R Z2166 u74 74) u122 122),Z3186,(R u22 Z876 22)⟩,⟨(R u71 Z1161 71),(R u48 Z2389 48),Z3534,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u32 Z1562 32),(R u101 Z2732 101),Z3876⟩,⟨(R u78 Z682 78),Z1866,(R u121 Z2939 121),(R u78 Z682 78)⟩,⟨Z926,Z2223,Z3258,Z926⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u57 Z2490 57),Z3618,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1372,Z2577,Z3716⟩,⟨Z509,(R u32 Z1609 32),(R u22 Z2772 22),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u71 Z742 71),Z2011,(R u121 Z3039 121),(R u71 Z742 71)⟩,⟨Z997,(R u101 Z2304 101),Z3380,Z997⟩⟩,⟨⟨Z161,Z1428,Z2643,Z3780⟩,⟨Z552,Z1750,Z2850,Z552⟩,⟨(R u1 Z823 1),(R Z2112 u97 97),(R u121 Z3142 121),(R u1 Z823 1)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2361,Z3449,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u71 Z330 71),(R u90 (R u78 Z1532 78) 90),Z2677,Z3829⟩,⟨Z615,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2922 57),Z615⟩,⟨(R u90 Z892 90),Z2170,(R Z3209 u122 122),(R u90 Z892 90)⟩,⟨(R u71 Z1171 71),Z2424,Z3577,(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1566,(R u101 Z2740 101),Z3880⟩,⟨(R u78 Z698 78),Z1870,(R u121 Z2943 121),(R u78 Z698 78)⟩,⟨(R Z943 u3 3),(R u48 Z2230 48),Z3262,(R Z943 u3 3)⟩,⟨(R u121 Z1277 121),(R u57 Z2506 57),Z3635,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1389,(R Z2589 u122 122),Z3739⟩,⟨Z522,(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R Z2802 u86 86) u120 120),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u71 Z749 71),(R u56 (R u48 Z2031 48) 56),(R u57 Z3106 57),(R u71 Z749 71)⟩,⟨Z1018,(R u101 Z2316 101),Z3386,Z1018⟩⟩,⟨⟨Z183,Z1468,Z2647,Z3789⟩,⟨Z572,Z1755,(R (R u56 (R Z2881 u24 24) 56) u64 64),Z572⟩,⟨(R u65 Z847 65),Z2138,(R u121 Z3150 121),(R u65 Z847 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R u78 Z2373 78),Z3509,(R (R u22 Z1099 22) u24 24)⟩⟩,⟨⟨(R u7 Z338 7),Z1553,(R (R Z2698 u120 120) u124 124),Z3837⟩,⟨(R u78 Z628 78),Z1842,(R u57 Z2926 57),(R u78 Z628 78)⟩,⟨(R u90 Z905 90),Z2195,(R Z3232 u64 64),(R u90 Z905 90)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R u48 Z2437 48),Z3591,(R (R (R Z1230 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z1579,Z2753,Z3885⟩,⟨(R u78 Z702 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2952 57),(R u78 Z702 78)⟩,⟨Z950,Z2238,Z3319,Z950⟩,⟨(R (R u90 Z1336 90) u122 122),(R u121 Z2525 121),Z3651,(R (R u90 Z1336 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1393,Z2615,Z3760⟩,⟨Z531,(R (R u32 (R Z1632 u24 24) 32) u64 64),(R u56 Z2808 56),Z531⟩,⟨(R u48 Z776 48),(R u57 Z2074 57),(R u57 Z3116 57),(R u48 Z776 48)⟩,⟨Z1023,Z2329,Z3401,Z1023⟩⟩,⟨⟨Z247,Z1496,(R u56 Z2653 56),Z3818⟩,⟨Z582,(R Z1763 u97 97),(R u57 Z2914 57),Z582⟩,⟨Z859,Z2143,(R Z3181 u64 64),Z859⟩,⟨(R u7 Z1145 7),(R u48 Z2383 48),Z3515,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u32 Z1557 32),(R u37 Z2706 37),Z3868⟩,⟨(R u78 Z635 78),Z1855,(R u121 Z2935 121),(R u78 Z635 78)⟩,⟨Z917,Z2219,(R Z3236 u64 64),Z917⟩,⟨(R u57 Z1250 57),(R (R u48 Z2458 48) u64 64),Z3614,(R u57 Z1250 57)⟩⟩,⟨⟨Z455,Z1594,(R u22 Z2762 22),(R (R Z3996 u60 60) u124 124)⟩,⟨(R u7 Z716 7),(R u101 Z1932 101),(R u57 Z3011 57),(R u7 Z716 7)⟩,⟨(R Z964 u67 67),Z2258,Z3327,(R Z964 u67 67)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),Z2562,Z3660,(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1364,Z2567,Z3708⟩,⟨Z499,(R Z1603 u96 96),(R u56 (R u22 Z2769 22) 56),Z4108⟩,⟨(R u71 Z736 71),(R u101 Z1939 101),(R u121 Z3036 121),(R u71 Z736 71)⟩,⟨Z994,Z2276,Z3372,Z994⟩⟩,⟨⟨Z158,(R u32 Z1411 32),Z2639,Z3775⟩,⟨(R Z545 u67 67),Z1732,Z2824,(R Z545 u67 67)⟩,⟨(R (R Z809 u96 96) u112 112),(R u121 Z2102 121),(R u121 Z3136 121),(R (R Z809 u96 96) u112 112)⟩,⟨Z1041,(R u48 Z2341 48),Z3434,Z1041⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 Z1504 32),Z2663,Z3826⟩,⟨(R Z596 u74 74),Z1799,(R u57 Z2919 57),(R Z596 u74 74)⟩,⟨(R u22 Z877 22),(R (R Z2167 u74 74) u122 122),Z3198,(R u22 Z877 22)⟩,⟨(R u71 Z1163 71),(R u48 Z2392 48),Z3572,(R u71 Z1163 71)⟩⟩,⟨⟨Z386,(R u32 Z1563 32),(R u101 Z2734 101),Z3877⟩,⟨(R u78 Z686 78),Z1867,(R u121 Z2940 121),(R u78 Z686 78)⟩,⟨Z932,(R u48 Z2224 48),Z3259,Z932⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u57 Z2493 57),Z3619,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1373,Z2583,Z3718⟩,⟨Z512,(R u32 Z1612 32),(R u22 Z2773 22),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u71 Z745 71),(R u56 (R u48 Z2025 48) 56),(R u121 Z3040 121),(R u71 Z745 71)⟩,⟨Z999,(R u101 Z2310 101),Z3382,Z999⟩⟩,⟨⟨(R Z163 u3 3),(R u90 Z1434 90),Z2644,Z3783⟩,⟨Z558,Z1752,(R (R Z2855 u103 103) u120 120),Z558⟩,⟨(R u65 Z840 65),Z2117,(R u121 Z3143 121),(R u65 Z840 65)⟩,⟨(R (R Z1073 u69 69) u86 86),(R u78 Z2362 78),Z3500,(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u90 Z1533 90),Z2683,Z3830⟩,⟨Z618,Z1818,(R u57 Z2923 57),Z618⟩,⟨Z894,Z2191,(R Z3210 u122 122),Z894⟩,⟨(R u71 Z1172 71),Z2427,Z3578,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1569,(R u101 Z2742 101),Z3881⟩,⟨(R u78 (R Z699 u74 74) 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2944 121),(R u78 (R Z699 u74 74) 78)⟩,⟨Z945,Z2232,Z3263,Z945⟩,⟨(R u121 Z1280 121),(R u121 Z2516 121),Z3644,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1390,(R Z2591 u122 122),Z3752⟩,⟨Z523,(R (R u32 Z1629 32) u64 64),(R (R Z2803 u86 86) u120 120),Z523⟩,⟨(R u71 Z751 71),Z2064,(R u57 Z3110 57),(R u71 Z751 71)⟩,⟨Z1020,(R u101 Z2317 101),Z3390,Z1020⟩⟩,⟨⟨Z184,Z1469,(R u56 Z2648 56),Z3791⟩,⟨Z579,Z1758,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z579⟩,⟨(R u65 Z849 65),Z2139,Z3158,(R u65 Z849 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R u78 Z2374 78),Z3510,(R (R u22 Z1100 22) u24 24)⟩⟩,⟨⟨(R u7 Z343 7),(R u32 Z1554 32),(R (R Z2699 u120 120) u124 124),Z3854⟩,⟨(R u78 Z629 78),Z1843,(R u57 Z2927 57),(R u78 Z629 78)⟩,⟨Z906,Z2205,(R Z3233 u64 64),Z906⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R u48 Z2442 48),Z3596,(R (R (R Z1234 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z1590,(R u56 Z2754 56),Z3886⟩,⟨(R u78 (R Z703 u74 74) 78),(R u37 Z1909 37),(R u57 Z2954 57),(R u78 (R Z703 u74 74) 78)⟩,⟨Z952,(R u48 Z2241 48),Z3321,Z952⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R u121 Z2529 121),Z3652,(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1394,Z2616,Z3761⟩,⟨Z535,Z1712,(R u56 Z2811 56),Z535⟩,⟨(R u48 (R u32 Z777 32) 48),(R u57 Z2076 57),(R u57 Z3117 57),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u22 Z1024 22),(R u48 Z2330 48),Z3417,(R u22 Z1024 22)⟩⟩,⟨⟨(R u22 Z259 22),Z1498,(R u56 Z2654 56),Z3820⟩,⟨Z591,Z1765,(R u57 Z2915 57),Z591⟩,⟨Z864,Z2144,(R Z3182 u64 64),Z864⟩,⟨(R u7 Z1146 7),(R u48 Z2385 48),Z3519,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z363 71),(R u32 Z1558 32),(R u37 Z2710 37),Z3873⟩,⟨Z644,Z1858,(R u121 Z2936 121),Z644⟩,⟨Z919,Z2220,Z3244,Z919⟩,⟨(R u57 Z1251 57),(R (R u48 Z2460 48) u64 64),Z3615,(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z1595,(R u56 Z2764 56),Z4034⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),(R u57 Z3012 57),(R u7 Z722 7)⟩,⟨(R Z966 u67 67),Z2264,Z3328,(R Z966 u67 67)⟩,⟨Z1341,Z2563,Z3661,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
