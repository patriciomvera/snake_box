import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2470634 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17046683655) (lf 155655) (lf 155655)) (lf 16040452263) (lf 139103053766813) (lf 141304291852528)) (node (node (lf 927837191354318982) (lf 15301640250) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823216672799) (lf 1892455) (lf 3260715)) (node (lf 4093878293) (lf 14564237449) (lf 13429734148748914294828) (lf 3318163)) (node (lf 127005338443943) (lf 6107603027) (lf 9445818464106941382832) (lf 3473791))) (node (node (node (lf 1220741) (lf 15301640209) (lf 1220741) (lf 1220741)) (lf 1548437) (lf 52232909938767) (lf 3547567)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 5033730115) (lf 1071984270166769830) (lf 3522875)) (node (lf 4228112411) (lf 981897982156300482) (lf 139104127590605) (lf 3408231)) (node (lf 8560081976655523119240) (lf 119311307415701) (lf 140754200363224) (lf 475141))) (node (node (node (lf 6198790635083801870468) (lf 117657945423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11585104751533025091626) (lf 1144036915530088606) (lf 3293455)) (node (node (lf 118208171548823) (lf 131956831289446) (lf 118208171548823) (lf 118208171548823)) (lf 11953940561512599404548) (lf 128108608659625) (lf 3342661)) (node (lf 2214846489) (lf 15906480325) (lf 16175194319) (lf 3482023)) (node (lf 4094009381) (lf 122610110881943) (lf 208915598884924) (lf 16912449541))) (node (node (node (lf 918828892453732484) (lf 136350717116456) (lf 918828892453732484) (lf 918828892453732484)) (lf 1564735) (lf 59930162520133) (lf 3195163)) (node (lf 7969822190145161560200) (lf 15503777987) (lf 16712016041) (lf 3473749)) (node (lf 10773348923200854310916) (lf 16040730831) (lf 62129856946225) (lf 3187075)) (node (lf 3288719399) (lf 16711884953) (lf 14093884496544365527102) (lf 14227767303)))) (node (node (node (node (lf 548883) (lf 11274616849) (lf 548883) (lf 548883)) (lf 7583703087) (lf 1135028616763637916) (lf 3195139)) (node (node (lf 401425) (lf 16912449594) (lf 401425) (lf 401425)) (lf 139650795946142) (lf 13208364209916567371846) (lf 3211569)) (node (lf 14832345243) (lf 1044949476048404616) (lf 16175177933) (lf 3473761)) (node (lf 26940786663461) (lf 5839151171) (lf 811091) (lf 1105925))) (node (node (node (lf 73735) (lf 16107044881) (lf 73735) (lf 73735)) (lf 170428463505446) (lf 69825364451359) (lf 3227913)) (node (node (lf 10182728842672787832836) (lf 139652339056726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6644359235) (lf 66527500755045) (lf 3350935)) (node (lf 10805829787) (lf 7315497035) (lf 69826572574823) (lf 3539303)) (node (lf 1400875) (lf 118761551593620) (lf 1153058409375531192) (lf 14362001413))) (node (node (node (lf 630813) (lf 131951596797976) (lf 630813) (lf 630813)) (lf 1548349) (lf 23623090256) (lf 3195157)) (node (node (lf 117658348609670) (lf 136355548954736) (lf 117658348609670) (lf 117658348609670)) (lf 125907840311491) (lf 16712016103) (lf 3342663)) (node (lf 270361) (lf 5436465223) (lf 132507192058031) (lf 3424627)) (node (lf 11611234469) (lf 118761685827734) (lf 139104127525053) (lf 139271))) (node (node (node (lf 647175) (lf 14227767350) (lf 647175) (lf 647175)) (lf 8523341883) (lf 13134568226422340206660) (lf 3178789)) (node (lf 50031738740763) (lf 127008023044291) (lf 15973843114) (lf 3408215)) (node (lf 1026915284316102788) (lf 14966972615) (lf 13577312605488510992432) (lf 3309947)) (node (lf 4228243495) (lf 12765570287405265141786) (lf 141304358887615) (lf 14630469639)))) (node (node (node (node (lf 1597575) (lf 475153) (lf 1597575) (lf 1597575)) (lf 91882494582086001678942224) (lf 6376087631) (lf 3285391)) (node (node (lf 1450129) (lf 125358553464916) (lf 1450129) (lf 1450129)) (lf 4094042145) (lf 13208364209916567142438) (lf 3408183)) (node (lf 14832345237) (lf 1663051) (lf 15906676909) (lf 3309923)) (node (lf 10920940888539839889416) (lf 102157552558725185994768402) (lf 25233924200) (lf 1089553))) (node (node (node (lf 1122439) (lf 16912449553) (lf 1122439) (lf 1122439)) (lf 12416524441) (lf 140202699612375) (lf 3244301)) (node (node (lf 954848893111279748) (lf 136354072559706) (lf 954848893111279748) (lf 954848893111279748)) (lf 13624713411) (lf 66527500754985) (lf 3473729)) (node (lf 10671579287) (lf 14027432139) (lf 69826572574767) (lf 3342701)) (node (lf 1417261) (lf 52232641470487) (lf 8389615675) (lf 15301640197))) (node (node (node (lf 1417361) (lf 11274731560) (lf 1417361) (lf 1417361)) (lf 68723570860077) (lf 23622975520) (lf 3162391)) (node (node (lf 1261021641035644936) (lf 139654620758136) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 15369674949) (lf 16175145189) (lf 3178833)) (node (lf 2885984291) (lf 6375989323) (lf 16040911023) (lf 3252619)) (node (lf 12685025453) (lf 136903762043093) (lf 139104060407996) (lf 10200743943))) (node (node (node (lf 1433745) (lf 15435874358) (lf 1433745) (lf 1433745)) (lf 8523341871) (lf 13134568226422339960868) (lf 3309863)) (node (lf 10604478619) (lf 14564335815) (lf 1941613) (lf 3539287)) (node (lf 30239724216359) (lf 1712209) (lf 141303419363561) (lf 3441021)) (node (lf 11879702699) (lf 122060556427466) (lf 140754602934462) (lf 15435874311)))) (node (node (node (node (lf 172037) (lf 14362001425) (lf 172037) (lf 172037)) (lf 1080961229026328720) (lf 8523604055) (lf 3416479)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 175926021586976) (lf 130857454854342) (lf 3522871)) (node (lf 2214846487) (lf 14698520779) (lf 132507057823949) (lf 3457381)) (node (lf 101716705222821) (lf 1531270608053633044) (lf 141303956185305) (lf 11274616837))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 136351858360472) (lf 140202699579599) (lf 3162383)) (node (node (lf 47832447000599) (lf 131956697071716) (lf 47832447000599) (lf 47832447000599)) (lf 46734412128323) (lf 66528037642281) (lf 3391811)) (node (lf 14966579351) (lf 14027432133) (lf 13503584177088541343790) (lf 3375473)) (node (lf 7315234859) (lf 1540282755446358038) (lf 13946306041455445753914) (lf 16107044869))) (node (node (node (lf 1679493) (lf 119858042454056) (lf 1679493) (lf 1679493)) (lf 11658900734477227884572) (lf 6913024067) (lf 3424537)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 15638241449) (lf 3342675)) (node (lf 55528088969251) (lf 7449862223) (lf 140203773452463) (lf 3449251)) (node (lf 15906349229) (lf 136903762043033) (lf 69826438225983) (lf 442375))) (node (node (node (lf 1695879) (lf 17046683702) (lf 1695879) (lf 1695879)) (lf 69823216705591) (lf 129757943210148) (lf 3457321)) (node (lf 1946378261) (lf 15637995657) (lf 68727060930637) (lf 3473755)) (node (lf 56628003266595) (lf 16174948559) (lf 9445818464107210014928) (lf 3359103)) (node (lf 11745452199) (lf 121510733455565) (lf 141304358969585) (lf 16643981319))))) (node (node (node (node (node (lf 286727) (lf 17046757502) (lf 286727) (lf 286727)) (lf 16040583343) (lf 139103053717709) (lf 141304157634800)) (node (node (lf 1187857) (lf 15435874362) (lf 1187857) (lf 1187857)) (lf 12819218590) (lf 61029942616135) (lf 3309867)) (node (lf 10805813403) (lf 15637979273) (lf 13429788193594314162220) (lf 3375457)) (node (lf 95668787273862) (lf 5704933443) (lf 9445818463007429755056) (lf 3506559))) (node (node (node (lf 1351813) (lf 15302008932) (lf 1351813) (lf 1351813)) (lf 1351829) (lf 69825364451415) (lf 3383707)) (node (node (lf 46730922074131) (lf 131955757547606) (lf 46730922074131) (lf 46730922074131)) (lf 5570601027) (lf 130857387475110) (lf 3195197)) (node (lf 6375596059) (lf 1679437) (lf 139104127590573) (lf 3424615)) (node (lf 8560118005452542083208) (lf 121510330671253) (lf 140754200363192) (lf 1089594))) (node (node (node (lf 237585) (lf 119856968712216) (lf 237585) (lf 237585)) (lf 11585104751533025091610) (lf 1144036915530023070) (lf 3326223)) (node (node (lf 86871620378758) (lf 136354877866086) (lf 86871620378758) (lf 86871620378758)) (lf 14295802051) (lf 136905372803303) (lf 3162439)) (node (lf 270367) (lf 15906611405) (lf 16175194287) (lf 3506545)) (node (lf 7315234853) (lf 122609976533143) (lf 208915598770236) (lf 16912523388))) (node (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 4228341815) (lf 55531981545509) (lf 3244315)) (node (lf 1269787) (lf 14430101703) (lf 9150666052579048063144) (lf 3490133)) (node (lf 11611218085) (lf 13893198023) (lf 62129856716849) (lf 3195259)) (node (lf 4228259887) (lf 1117012018962530456) (lf 1720444884026638398) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 11275477032) (lf 548899) (lf 548899)) (lf 3288703017) (lf 1135028616360984732) (lf 3219847)) (node (node (lf 663569) (lf 17046683706) (lf 663569) (lf 663569)) (lf 139650795946142) (lf 13208364209916567371814) (lf 3244337)) (node (lf 10805813397) (lf 1044953874094915720) (lf 16175177901) (lf 3490145)) (node (lf 22542605918217) (lf 5839151123) (lf 203417839222866) (lf 1089543))) (node (node (node (lf 188423) (lf 16107315312) (lf 188423) (lf 188423)) (lf 170428463505430) (lf 69825364418639) (lf 3326217)) (node (node (lf 10537345173) (lf 125358956118106) (lf 10537345173) (lf 10537345173)) (lf 6644392003) (lf 57731273498665) (lf 3375425)) (node (lf 10805829783) (lf 5436448837) (lf 62129856897103) (lf 3178861)) (node (lf 1342097980676988962) (lf 120960574849172) (lf 1153058409375531192) (lf 14362386518))) (node (node (node (lf 630829) (lf 136349643374616) (lf 630829) (lf 630829)) (lf 4094124077) (lf 23623090208) (lf 3227925)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 125908377182403) (lf 136904835915945) (lf 3162443)) (node (lf 88521290514576) (lf 6376005711) (lf 140203907735727) (lf 3473779)) (node (lf 12684992683) (lf 999917878962077846) (lf 140754468831452) (lf 1187847))) (node (node (node (lf 647199) (lf 14362001462) (lf 647199) (lf 647199)) (lf 4228309039) (lf 13134568226422340206628) (lf 3195173)) (node (lf 50031738707987) (lf 8486466157489704943750) (lf 130857723052202) (lf 3424599)) (node (lf 1368103) (lf 16040714439) (lf 13577312605488242360368) (lf 3375485)) (node (lf 7449468967) (lf 12765696389844703002650) (lf 140203773386943) (lf 14630838362)))) (node (node (node (node (lf 13020217476) (lf 1187898) (lf 13020217476) (lf 13020217476)) (lf 97318524526761) (lf 8523604059) (lf 3293443)) (node (node (lf 1712273) (lf 126458065109076) (lf 1712273) (lf 1712273)) (lf 175926021685296) (lf 13208364209366475784230) (lf 3424567)) (node (lf 14832607389) (lf 50033081294923) (lf 16980484301) (lf 3375461)) (node (lf 10920940892388331929608) (lf 1744981) (lf 3080313) (lf 1187973))) (node (node (node (lf 1237127) (lf 16912621692) (lf 1237127) (lf 1237127)) (lf 16711622825) (lf 122610245099679) (lf 3260685)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 13624729795) (lf 66528037642341) (lf 3506497)) (node (lf 12819095707) (lf 13758980293) (lf 69826438291535) (lf 3285391)) (node (lf 3288703019) (lf 47834326425623) (lf 8523833435) (lf 15301910628))) (node (node (node (lf 1679505) (lf 11274764328) (lf 1679505) (lf 1679505)) (lf 68723570860061) (lf 6913040483) (lf 3227927)) (node (node (lf 1261025489527685128) (lf 139654889193596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8412670172895966150788) (lf 132506789388457) (lf 3211601)) (node (lf 2886000675) (lf 7449731147) (lf 17114718415) (lf 3375481)) (node (lf 15906250925) (lf 119311441764505) (lf 2089087) (lf 10201653272))) (node (node (node (lf 1695889) (lf 16107044918) (lf 1695889) (lf 1695889)) (lf 8523341855) (lf 130307766132933) (lf 3375401)) (node (lf 14631010459) (lf 15638077639) (lf 68727060930661) (lf 3359067)) (node (lf 56628003282983) (lf 7583965263) (lf 141303419363505) (lf 3473789)) (node (lf 11879702695) (lf 122060556427418) (lf 140203706269886) (lf 15436144742)))) (node (node (node (node (lf 303109) (lf 14362484822) (lf 303109) (lf 303109)) (lf 1548473) (lf 6376054815) (lf 3449251)) (node (node (lf 5570224147) (lf 139652204838996) (lf 5570224147) (lf 5570224147)) (lf 175925887369248) (lf 130857454854310) (lf 3359035)) (node (lf 4228128799) (lf 13893198019) (lf 132507057823917) (lf 3506533)) (node (lf 101716168319113) (lf 186922681532436) (lf 141303956185273) (lf 11275378728))) (node (node (node (lf 9739988966106397196292) (lf 10200989720) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 34638710399003) (lf 140202699579551) (lf 3211535)) (node (node (lf 47832446984211) (lf 136354743648356) (lf 47832446984211) (lf 47832446984211)) (lf 55531042021443) (lf 132506789404901) (lf 3490115)) (node (lf 14966841503) (lf 14832771277) (lf 13503584176538181550126) (lf 3408241)) (node (lf 3288703013) (lf 1540278906820018198) (lf 2072701) (lf 16107217008))) (node (node (node (lf 1417373) (lf 125355600674856) (lf 1417373) (lf 1417373)) (lf 16980091053) (lf 6913024035) (lf 3490073)) (node (lf 7969822190145161576596) (lf 12027664488512300269574) (lf 16712081641) (lf 3375445)) (node (lf 55528357404707) (lf 14027448523) (lf 9372026984762097385646) (lf 3473785)) (node (lf 8707709976289488486564) (lf 16711885013) (lf 1720444884832075870) (lf 1105974))) (node (node (node (lf 1433759) (lf 14227767354) (lf 1433759) (lf 1433759)) (lf 69823216705583) (lf 127558718357668) (lf 3522857)) (node (lf 4093878299) (lf 14564335813) (lf 68727060930605) (lf 3490139)) (node (lf 56628540137507) (lf 16174948557) (lf 9445818464107210014896) (lf 3383707)) (node (lf 12819226795) (lf 139103053766869) (lf 141304224751857) (lf 16644104312))))) (node (node (node (node (node (lf 548871) (lf 10200743953) (lf 548871) (lf 548871)) (lf 1450033) (lf 139103053717661) (lf 3162371)) (node (node (lf 139273) (lf 16107044922) (lf 139273) (lf 139273)) (lf 17047216302) (lf 61029808365607) (lf 3457327)) (node (lf 10537361557) (lf 1044953874766020804) (lf 16175177957) (lf 3408225)) (node (lf 126455515504774) (lf 5704933395) (lf 1007715) (lf 3539327))) (node (node (node (lf 1613957) (lf 15435874321) (lf 1613957) (lf 1613957)) (lf 12684927125) (lf 52232909938719) (lf 3178761)) (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (lf 6644342851) (lf 1908841) (lf 3244349)) (node (lf 6375596055) (lf 5436448843) (lf 9298240007367613317292) (lf 3457383)) (node (lf 8560118009301034123400) (lf 120960776315076) (lf 140754200232120) (lf 14227767301))) (node (node (node (lf 368657) (lf 125354526933016) (lf 368657) (lf 368657)) (lf 11585104750433446215706) (lf 1144036915261587614) (lf 3522835)) (node (node (lf 117657945956486) (lf 138553901154406) (lf 117657945956486) (lf 117657945956486)) (lf 15369543875) (lf 16175145191) (lf 3211591)) (node (lf 2214830105) (lf 8707854109071898132676) (lf 140203907735783) (lf 3359091)) (node (lf 7315365933) (lf 122060287959238) (lf 141304224653533) (lf 17046683653))) (node (node (node (lf 385041) (lf 139649252048936) (lf 385041) (lf 385041)) (lf 4228341807) (lf 59930430971973) (lf 3277083)) (node (lf 32437539397651) (lf 15503843527) (lf 16040960203) (lf 3539285)) (node (lf 15369314469) (lf 14966972619) (lf 62129722499121) (lf 3219847)) (node (lf 7449485359) (lf 1794139) (lf 14093884496544365527102) (lf 14362001415)))) (node (node (node (node (lf 9518817198302440767492) (lf 442385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703085) (lf 1826911) (lf 3227907)) (node (node (lf 1187977) (lf 117661971955796) (lf 1187977) (lf 1187977)) (lf 4228358193) (lf 108202919607636519910162470) (lf 3309873)) (node (lf 14832378013) (lf 1044953874766020744) (lf 16980484325) (lf 3514795)) (node (lf 57727649128487) (lf 6107586627) (lf 2039929) (lf 1106053))) (node (node (node (lf 319495) (lf 16643981329) (lf 319495) (lf 319495)) (lf 170427993604118) (lf 105785658223678075989245982) (lf 3178765)) (node (node (lf 14295441557) (lf 126458467762266) (lf 14295441557) (lf 14295441557)) (lf 97322144410151951708749891) (lf 66528037642343) (lf 3408193)) (node (lf 12819112095) (lf 7315529805) (lf 62129856897071) (lf 3195245)) (node (lf 11745468587) (lf 990910679573102740) (lf 8523849851) (lf 14630469637))) (node (node (node (lf 9887797121271134814212) (lf 138548666662936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094124061) (lf 193520355377184) (lf 3277077)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 14295867589) (lf 15638257833) (lf 3195211)) (node (lf 88521156264080) (lf 7449747535) (lf 17114718439) (lf 3506547)) (node (lf 15906218155) (lf 122060220711062) (lf 140754468831420) (lf 1105937))) (node (node (node (lf 9961593105864873607174) (lf 14630469686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228309023) (lf 13134550210374361710628) (lf 3227941)) (node (lf 10404224882845128286226) (lf 14564253893) (lf 15839346858) (lf 3473751)) (node (lf 30239321546787) (lf 16040845519) (lf 13577312604388730732592) (lf 3391869)) (node (lf 7449600047) (lf 12765696388194831515674) (lf 140754603065566) (lf 15301640199)))) (node (node (node (node (lf 1089541) (lf 14227767313) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 6376087583) (lf 3326211)) (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (lf 175926021685280) (lf 131407277777095) (lf 3473719)) (node (lf 1302559) (lf 1486230763086635074) (lf 16980484269) (lf 3391845)) (node (lf 10920940892388331913224) (lf 186922681647172) (lf 25233924200) (lf 10200743941))) (node (node (node (lf 1368199) (lf 17046683665) (lf 1368199) (lf 1368199)) (lf 16711622809) (lf 140202699612367) (lf 3293453)) (node (node (lf 30238247673875) (lf 139652607492186) (lf 30238247673875) (lf 30238247673875)) (lf 111063963566275) (lf 62129454227497) (lf 3522881)) (node (lf 14966579355) (lf 14832738507) (lf 69826438291503) (lf 3309935)) (node (lf 3020251173) (lf 52232641372183) (lf 8523833403) (lf 15435874309))) (node (node (node (lf 1286277) (lf 116559507521576) (lf 1286277) (lf 1286277)) (lf 8389107757) (lf 6778806339) (lf 3375385)) (node (lf 1261025489527668744) (lf 1630279) (lf 16712016101) (lf 3260753)) (node (lf 6644097059) (lf 6375989319) (lf 17114718383) (lf 3408249)) (node (lf 12684992677) (lf 16711885015) (lf 69827243663455) (lf 11274616839))) (node (node (node (lf 1302663) (lf 16643981366) (lf 1302663) (lf 1302663)) (lf 34638576148527) (lf 128108474179749) (lf 3408169)) (node (lf 1286173) (lf 15638143175) (lf 62129722662989) (lf 3391835)) (node (lf 56628540153895) (lf 7583965261) (lf 141303419347177) (lf 3506557)) (node (lf 12819243183) (lf 120960977551514) (lf 141304359002361) (lf 16107044871)))) (node (node (node (node (lf 565253) (lf 14630469649) (lf 565253) (lf 565253)) (lf 1515669) (lf 8523604047) (lf 3482023)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (lf 1597507) (lf 1071984270166769830) (lf 3391803)) (node (lf 6375612447) (lf 14698537163) (lf 139104396091597) (lf 3539301)) (node (lf 6789194545579406164104) (lf 121510599237829) (lf 141303956054201) (lf 442373))) (node (node (node (lf 9740061023700435124228) (lf 10201022488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 67624059232299) (lf 1144036915530088654) (lf 3244303)) (node (node (lf 47832447049751) (lf 138553766936676) (lf 47832447049751) (lf 47832447049751)) (lf 55531042086981) (lf 136904835916005) (lf 3178821)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 16175194343) (lf 3441009)) (node (lf 4094042157) (lf 1540282755446259734) (lf 208915598884972) (lf 16643981317))) (node (node (node (lf 1679517) (lf 126455112319016) (lf 1679517) (lf 1679517)) (lf 16980091037) (lf 13060754226330580041762) (lf 3522841)) (node (lf 7969822186296669536392) (lf 12027736546106338197510) (lf 136905372803241) (lf 3391829)) (node (lf 55528357437477) (lf 14027448519) (lf 1974385) (lf 3506553)) (node (lf 1433647) (lf 14564368537) (lf 1720444884832075838) (lf 475143))) (node (node (node (lf 1695903) (lf 14362001466) (lf 1695903) (lf 1695903)) (lf 69823216705567) (lf 129757741613220) (lf 3195179)) (node (lf 2214830101) (lf 15638077637) (lf 68726792429645) (lf 3539291)) (node (lf 56628540203047) (lf 1080978823360118928) (lf 8892402629997261095088) (lf 3408255)) (node (lf 16040452267) (lf 121510733455517) (lf 141304291885304) (lf 16912449543))))) (node (node (node (node (node (lf 286739) (lf 10201735192) (lf 286739) (lf 286739)) (lf 3288719401) (lf 995415378645057692) (lf 3187075)) (node (node (lf 270353) (lf 16643981370) (lf 270353) (lf 270353)) (lf 17047216286) (lf 61029808136231) (lf 3178801)) (node (lf 12684861595) (lf 972891882010476680) (lf 16980517101) (lf 3440993)) (node (lf 1384489) (lf 6107619411) (lf 1007699) (lf 57349))) (node (node (node (lf 1105927) (lf 15436226662) (lf 1105927) (lf 1105927)) (lf 103366442385556) (lf 69825364451407) (lf 3211529)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 5033746499) (lf 62129454243941) (lf 3277117)) (node (lf 6375858207) (lf 5167996997) (lf 1957999) (lf 3506535)) (node (lf 8560118009301034107016) (lf 120960776315028) (lf 136904768684216) (lf 14228168788))) (node (node (node (lf 630801) (lf 126454038577176) (lf 630801) (lf 630801)) (lf 11585104751532957843482) (lf 6376005665) (lf 3178773)) (node (node (lf 963857191877664902) (lf 139653412798566) (lf 963857191877664902) (lf 963857191877664902)) (lf 117111747289283) (lf 132506789404841) (lf 3227975)) (node (lf 270365) (lf 5436465227) (lf 132507192058063) (lf 3391859)) (node (lf 11879686315) (lf 122060287959190) (lf 141304224522429) (lf 17046741118))) (node (node (node (lf 647185) (lf 475190) (lf 647185) (lf 647185)) (lf 4228341791) (lf 59930162274341) (lf 3326235)) (node (lf 50031738724379) (lf 15503909063) (lf 15973843146) (lf 3359063)) (node (lf 15369347237) (lf 16040714443) (lf 13577312605488510992464) (lf 3277179)) (node (lf 7449468971) (lf 12765696389844703002698) (lf 141304358887647) (lf 14362402902)))) (node (node (node (node (lf 1597573) (lf 1187894) (lf 1597573) (lf 1597573)) (lf 7583703081) (lf 6376087639) (lf 3260675)) (node (node (lf 1319057) (lf 119860995244116) (lf 1319057) (lf 1319057)) (lf 4228259873) (lf 13208337187768711561254) (lf 3359031)) (node (lf 12684861589) (lf 1044953874766004360) (lf 15906676941) (lf 3539297)) (node (lf 10920940892388331929636) (lf 6107586579) (lf 25233924200) (lf 1187845))) (node (node (node (lf 581639) (lf 16644186232) (lf 581639) (lf 581639)) (lf 1396149973036613654) (lf 122610245099727) (lf 3195149)) (node (node (lf 14295474325) (lf 131956025983066) (lf 14295474325) (lf 14295474325)) (lf 13356277955) (lf 62129454243881) (lf 3440961)) (node (lf 14966595743) (lf 7315497029) (lf 69826572574799) (lf 3309933)) (node (lf 11678351531) (lf 1761367) (lf 8389615707) (lf 14630821978))) (node (node (node (lf 1286289) (lf 139648178307096) (lf 1286289) (lf 1286289)) (lf 8389107771) (lf 193520355377184) (lf 3326229)) (node (node (lf 1261025489527685140) (lf 138555109113976) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 15369609413) (lf 136905372803301) (lf 3342667)) (node (lf 2617548835) (lf 5302214727) (lf 16040911055) (lf 3539315)) (node (lf 11879686309) (lf 14564384981) (lf 140754468700348) (lf 1187975))) (node (node (node (lf 1302673) (lf 15301640246) (lf 1302673) (lf 1302673)) (lf 8523341879) (lf 13134568224772871192612) (lf 3227943)) (node (lf 10404368998033204142098) (lf 15637995717) (lf 15973564586) (lf 3490135)) (node (lf 56627600613411) (lf 8781650092566125297862) (lf 141303419363565) (lf 3416479)) (node (lf 91277957943850287122169894) (lf 122610379350219) (lf 140754603065534) (lf 15301927012)))) (node (node (node (node (lf 73733) (lf 14228267092) (lf 73733) (lf 73733)) (lf 797232803100295312) (lf 6376054863) (lf 3350935)) (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (lf 1441185969645944864) (lf 131407277777063) (lf 3506487)) (node (lf 2214846491) (lf 1486237360290627659) (lf 139104396091621) (lf 3424613)) (node (lf 101716168335525) (lf 186922681647124) (lf 25233924200) (lf 10201636888))) (node (node (node (lf 1630343) (lf 17046839422) (lf 1630343) (lf 1630343)) (lf 136901614182553) (lf 140202699612319) (lf 3326221)) (node (node (lf 30238650343447) (lf 126459138850916) (lf 30238650343447) (lf 30238650343447)) (lf 1613893) (lf 66527500738601) (lf 3547567)) (node (lf 12819095703) (lf 15906480331) (lf 13503521126143398363182) (lf 3342703)) (node (lf 4094009387) (lf 1540282755446358086) (lf 8255135803) (lf 15436128358))) (node (node (node (lf 1417349) (lf 117659019165736) (lf 1417349) (lf 1417349)) (lf 8389107741) (lf 6778806307) (lf 3408153)) (node (lf 6789122479188201341064) (lf 56630687883331) (lf 136904835899561) (lf 3342673)) (node (lf 1351717) (lf 7449731143) (lf 140203773452495) (lf 3424633)) (node (lf 15906218149) (lf 14564384921) (lf 69827243663423) (lf 11275395112))) (node (node (node (lf 1433735) (lf 16912449590) (lf 1433735) (lf 1433735)) (lf 34638576148511) (lf 129757943210180) (lf 3424553)) (node (lf 2214830107) (lf 14564253833) (lf 62129722662957) (lf 3440987)) (node (lf 30239724199971) (lf 12396716465226540220432) (lf 141303419314385) (lf 3539325)) (node (lf 16040468655) (lf 122060489179290) (lf 141304359002353) (lf 16107233392)))) (node (node (node (node (lf 1122437) (lf 14630920282) (lf 1122437) (lf 1122437)) (lf 1548453) (lf 8523603999) (lf 3514795)) (node (node (lf 10109185061857406386195) (lf 125358687682646) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4765294659) (lf 127558852591782) (lf 3440955)) (node (lf 2080595991) (lf 14698504387) (lf 139104396091565) (lf 3359079)) (node (lf 8560118009301034123428) (lf 121510599237781) (lf 136904835801273) (lf 1089590))) (node (node (node (lf 11342651529) (lf 116558433779736) (lf 11342651529) (lf 11342651529)) (lf 11584834534455803985946) (lf 1004422578034032798) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 139653278580836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11953868503918561476612) (lf 15638257893) (lf 3195205)) (node (lf 1318945) (lf 14832738501) (lf 17114734831) (lf 3457393)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 1711436586065690684) (lf 16644087928))) (node (node (node (lf 1679533) (lf 131952670539816) (lf 1679533) (lf 1679533)) (lf 138551150084252) (lf 1876069) (lf 3162395)) (node (lf 7969822190145161576584) (lf 14430036163) (lf 16175145129) (lf 3424597)) (node (lf 10773096719422698307588) (lf 14966989007) (lf 62129856946257) (lf 3539321)) (node (lf 3288719403) (lf 136903762026649) (lf 1720444884831944766) (lf 1105978))) (node (node (node (lf 1695919) (lf 14630469690) (lf 1695919) (lf 1695919)) (lf 69823216672815) (lf 1062977070777794724) (lf 3244331)) (node (lf 4093911069) (lf 15638143173) (lf 68726792429613) (lf 3277151)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 9445818464107209818288) (lf 3441023)) (node (lf 12819226791) (lf 139103053766861) (lf 141304291885296) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p2470634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x299629385ec94c708cc2d14a6186fe0e5a52fc95908d523a62c588e90b2929762fb85cc94b709a452cc14905291ad62fb85ca8c43188435a4a578832176a52ac149019d294e254858e94a30e243024a4f81722936131822a949705d42474a4987060e144814a47809e1e4c0588226948b130c2fd85a294871a3c3bd865494831f2c3c780830146029c48146098eca182251fc149053528f60a3862f8c5e01b251dc1c103760a6a51cc0b9045928de0a1826d053128d611981a68d03024c04885f70d0123b626684988c5b18b402646e191da1d5a303c6e108d11816303860494671d7438c8396946301b429b86410e021cd22f0c2690bc11b2e3b086ca945f0ac419982d2936f173c2e68405136d28b6229853d118528ae4918320944b0ba424c849f0a92060a511c33f05a5283e44f84a71141241e200890694130b9424c4a0787a60f224f1c53d0931251e168867987ba237a30ec4c5093506464ce8a250f32190c3ca801b002e1e7451187a9141e1e941ee80ad140e16543a9875b0c4618743bc8679032206540ba820f0f6a1ee426289470a8a28244f187c494530b1423d4a278b6627c2512c6430f2a289c1ee8a24944f190c3ca80b3007e08c406e80ad144b1e9451187a9141e2672511c6430f2a02cc1eb83c90f12005416f801294431dfc50fc9ad0b1d28762788476943705ac2514a19881e112a50bc2d50945285624d8263142705ac1144a1184f22732507c593132e28364b587548dc71b8c2c8861f0eb9282e0ea80609413149c2a287c5140b09bc2ee4947940a1ec425b894702d6126a503c4b70f62281616883a894070f84500c2350b4927fe11a85a293fb16f44fdc9630ed527e61ec85a693ef129426a84c913c927d629f892493e710644f8499d933a1ef24f8c26f0bbd27be49f83b693db1d64375490992120eda4f5c77b0dcd26763218795046a26744f4c3e10b4926764f48599133927a6321879513cf08d44eec3e10b4d26764d484c9133a1e643da81750f39267625284d5099227744ce49e593ca1ed24eec7b513ba1ec24f2c9530f61278e2da87a08d471d9435149e18a0e172a269c16509a626e628284788cb70d2c4dc4657803a00641cd46438cae1ef400c80170b261d7430f865b13bd185e03686170c85158e2f182990ac6113a32bc65701721e724e0c387081e0faa4d2c9c10735195e3d480b3003a006400b814901aa195c32c86190c361b7438389e1125626924f0c40d0895277e0a480d493bb272c4a945198a32018233dc6210cf5276e29985da8cef1d6433b49d9883a178a4a9c01d0036254a4ebc2d108ed26de28e89b691d723ac36f49d58a52274e229848893a3114c24749cf88a614a4253848a939b10642ef49cb8e2a19d24e4c4390aae17b24e3c2e7093127164b18702938707fc04049c18dbe11444dfc61b0e0d26f626185a093770b5424449b9869a176a4cec01b002e1294270899c8e2b1dbc38a49b78a3e01824dac70d0cb5259e46e852912cd26ae4d585909367136c2d049b18d1e26be3bd86aa935b186c3ab496592ca237232fc7610cbd26ae3ab87590d5d26a62708968934f177c1ac85dc934b0e6c3d246618eca19824d1c4f3094e24b24d0c59312ca177a4cfc3b706ae176a4cec1910f31265e00e8019132d266e0b284d908f126663ad89190915265e1bf8398932b093c2e049938c3a19e24c8c2c70749263e2918060931b15142f7498b8b2a26262e08755130f1dbc3b64937803a006449b498587aa16824c1c6190e41260620985de92ff10341e349478036005c4a3819092fb1a3c4bdc62312f31d4c2c949778a7e17b24bac31f07ed25ce36e89718c3225be3aa859292db25942c947198c3e1b8a370c3990e321d04370496b8ede1b724b4c2330b4d259e2ee89658ea6258e3bd877892bb114c4ae49618912257e498875292bb007400d895b88da256648f859492af1d5c3ac873c92ab10c41e646118c2203ba4a9c45308d919be3a8866e92a314f424d469b8c461a6a4a7c6230ea616524a6c2e71269251e4a3867892970b441874949897a16824a3c61d0eb616524a2c50d0b99250e1ed85a092830b641db8359091124fe37587590efd24f631e893b8ea21b1a49cc38708420b641db493787020e6249ac3cf07911a062a285808c2319943088681035524ce17384c9093d24c63bd871e925f0cfc030492d88a611aa491c335124524ae1e883c6924f0dac49349298a7a13ba493c203010124962fc85ec92470cdc2e54921872a0b5415b82b4923f1c543b78754923b02f405d88f292371a5448cc7410e49245e0508396922b1d6c23489138c3a1c62488c0b90455243e0ba8228921b0ee41cb890992121b9a485c53f0bdd242631186da920f0ffc030463b8bea17c2317c63b0c170134305862e8c0b18140064905863e13b2481c00d009a18143b0862c920308a43a988ff8ef61a3a47ec6390ec21b4247dc5150a26018247cc31d086a0fc247bc2790bb923d617383c491e705ec0be88f1801a01b430487650c7523be31d806c91db16f4475c61b0ee123a63a2877b0ea5239e15884e691cb17141d548e389661642470c22300260b2c1d448df815a0ea246ec4ad0b1d236e0b2847a91b3224c256889491af235c45d88c3094e232246bc8d7116e12b445c48d7895212cc46048d580420414078806f00c1) (ReplayFast.packedGroup 6 0x29c441b47798b66104c5378ad48c37031c30d8779106e29cc2f847799652207c20985b30c362384411839d0ef220ac53789bd104e114c2ed877f0eb21c8c54d880f094a137453e4a6f812602445374779903e104c2d98b2b0492203c13789f10ef21dec35585a5052a0a4c0a4820f100e08dc4054b2b903e104c2d988230b9a13c45638093011a2ac441384a70a522c842ef82d50f021d0439f8569041e202c270830c956313242d0461b96522384411839d103e031c2fa85fb106e20ac2d984130c36206c56383c505aa2ac4590c4a713aa2a842ef461b9652207c2fa8837082617ec415839d070e2cac3bf87790eb21dec37586ab158e2c84049808f011a0c1c18683a309c2202c10782990b36038430d4b2b903e16cc56389cc9653013c029840891c3013c02988e108112c9e3ac87570b25287e4ca8a1f0ee1252e26a894a964b12944a54b23856e1b8a559c093011a12942568ab30619252e049808d12952c8616a83b6963f1e042b58b1d8e821cfa53eca7d09152386286804f00a6101c1ce87930f9e0b44470847c96371e4c3e780129633145c04980910bf6133c2c14b1782ca130423d4b1584d21772371c6e307292c4e05c8a7b04de2a4c1154b11845623fc36d4b0f845624741144b0d8c7a01b24b0c9610b1d2c2e2a685ec873b207c0278053080e0f741ce4a6f8a4e29ba1cec39d07b620ba584c53d15712a0e28b8a5c873b201c1ce83cf10360e1c2078a830eb22bfa583c14908a12c162fb897696071d5c3ac87071603103c5424aff8e0e2a12541c093011a1bac3ab83b705aa2a0c1844af3938a112a4dfc149137e112a573c97d04551c2e386870a8c47203c13080c70b261d4c311868f0dce2b9c40d83c7016608aa573c093011e02341c3840f15220ee41db8807157f02cc16a8abe95b7103c5484a6d89e611a230cc53f0c05031e40780c715e620bc5738a6d103610344198aff0e061c1431186190dce1db456c880714f6161c56d4ad9811e023456c4aff811e02342258149100e2b661ed823515b12bf61c38a7a95f7098c4094af989aa168255fcabf01b12bde05983b895e725c45738af310652bd63aa86190eda2bce40989958b622652578c5b110252ba6049809115d125c64b8876c95df13c429f857e95db18643b685bc95d71314268882708a6208a574c53f0b012b9e53680c700e601bc1fd843e95cb14a42ed46e191c613cc3704ae39542124256ec45314952b2e498876a94db29b4565840d15b92b863bc8adf8ef61ce256ec833101e20dc2d689f10ef2188c3b58adb8b82093c4094ad9815a038256bc6e10b212b5651085da95a7169c2d284db0bfd2b4633d8194959f112c2e08acd930e1c12565c0c700e601bc1fd8442957f0e8c1834a6d818e0f3c2068abf018e013c0298431081229b44178acb1522201a565c0c7012602343e7879315960c1c16180129597023c04683c3159302b406c4ac584c208a2536c5f507a2168453684e1101529b62fa83d10b422abc53684d5104529b641384530bea168425285a510562804403880f029205d41078a730bde149c245871f0c461aac39c829b14da092427885cc958309842b485270bdd2afe02780530862102455ec5f714e1186e0a48806818f014c02780c70c3610c4203461b92421034029804f106e101c1f7861b10562b0404880930a0e15fc2938abf158a188c3bc8abc958f09a44094ac5894a1d4c2c784db105d2b0e1ec8a0095832afc283857109cd2afe283809301222aec29385830bf620bc4b68abd952a176a55dc093012216042e2857c9573024c04885fb156f130c2c0461b818e203c41b840d0c362a5441b4ab589e211a2559c2e7104d2a562da8812927b0b6c49e806c8c37186c54a882e937f26fc2c7461b8c362ac64138aaf81260234555c2e709920f54186461b8a52176c3bc877f0c46186c3a98723155623744178aa9155b0f542d34aab8a52176c3bc86230e061d4c55588dd105d2aae11a8a85100d2aa625284d509c2208c4058453154f05d4245498382ea162c24589830e8d2a961148aa38efe1a4e3ac869295431dfc54fc7590e452a763c1871907292a6e04980910a0e160a54cc973072d28ce5198594952f149c2734a9592f22a2e311877913e12486029804f0815031e0378073087e0fbc40b881b018e10343e78793151620bc009859306fe1d4c3aa86230c321b9c36e8921076d2a2e1f0881710360dfc5454a938dde1c3434b4a8d8dd21dbc3a34a7d82ea202a063c81710362a3441780c7081a023c0468a91100e03640508a7c952305242c9844b137f26fc3ab4a8d80e601bc029804f151a11142fa840a951b2a342d2490992122982547c20f03252a3640b881b06fe103411a8a8b901e201c544c0b902920ee437386230e06112a543c705150b052422540c7902e10340634a8186fe0ee44bdc97b0dcd24362a685ee818f023c046806f0f9e2434540882f018e08d40704a818166206c1bf8093011a0ee437386230db61d4c1ca82b715012a0e252859495031654252830e921b02cc40d80a106fe243253fc9eb0ea5187e37780b904c6187c34b822a94fb25cc5304a7b81720ee253cc6db0172188c37383b894ef01c40288a75835e13a2539c07100de0a0a538c093012214fc537c5070afd29b6119880b14d7083c2b44a6986fe0e52533c2d50611)) (q (ReplayFast.packedGroup 6 0x1bd63b78746855b1dbc15646f38ede1bd234ec76f0d3919063bd86408d6f1dec379409f8d6e027a350c6b70d41197635b865c8c6f1c3431b46ef8e1a1bea36cc70d0ddd07be3a081ee8b731d9c2dc46bb8ec616e235cc7690b71162e3a7858a8d0b1d342c546458e92162a320c7450b1518fe3a5858a88bb1c4422e43918db20e42156c6b9055918de35d82ac83df1a140f7409f8c8a027a036c64100d918ce31f806c809b18dc02646318c62013230ac6330099003630a800c8c27184c006460f8c1e0032306c60d001928960088a24923b00ac48e48f3805a23ca4afc45312bd17862da85e0942316d450845a9846e16a25b0c23716c102fe01580be8423022410848f78b6a23da0b0c01b02c1057e00d815e82ff00b40bf42db805e0b6a16ec02f05b90b0600e82c0857f007415f403b802e00ea1bbc08b06ed00f600b803c815300640544b8f8b5a17725c6c4d515592e260488b889447009451142eb806e0baa1bec09306f902c601080b0842f024410b4041806201020a6c08f0299249e01b8926818700cc06140c5806603120c1c0350305032601980c88433024410c414b811e052a0c2c03503090b4e01282d282d3008c0b44a2f804a28ba5c5c4d70b4d2b9e05c8ae69713071c10c4b8795c217725c2c31d0a9e139a1b7c31d06dd1db63b68592970700fc0704b818a1e139c19984768edb1db43aa4b7f8a12142c0304b7d91f6173231cc63900d92dee0f681eb04512de61408b77883e177a31ac04d0e0218d25bac42316e70e1c1db473f8b1211a2384c73f0e821c225b8c9870dd12dbe2d685be96db114c44846098c1200325b5c1e303c208a25b4c6d30d7f1d9435f4b6789c2168a2d4c4e107c216a25b2c03f01ad2d8e2a6849a96c300fc1f080de96bf16bc2de4b5d817220fa5adc93f14f51db63b7876d0b7d2d662a685f296af149c24c4b5582f6116c2454b5389c20f542d448fd86ee23f403646eb88261baa5a8c2df07912d3e16f83c4969b0adc1b883069697135c2d14b4389e616fa56fc4f316851c7e56f871e969313845564b4789c2169a5a2c387111d2d0e2b485bf1683261c39d451b80da18e431245198a361462361c7610d852cfe2a68892967b11ac2388455057d1c8e3ac872309152cee25a8a6a935f09e4121428787f6173c1f983f103b2041c4918060850b0a1c03d82848dcf052453d8295135e1b9a59cc7710e0e1c942e04b37880a100c0304b3588262a42599c417089e0d241db495f895216444af848e9663009423d4b2f84c608a2596c4dd14c51d1e3a3858a965705d455d8488965317e44d949c3806a270a592c021004a0ea24d9c3d5136511fe267847e95ff0cec2e54af58ff60202578c137079918e63b0863895d70f6c4584a8d8b162a341db4ac9804200941d54ac78c0617b255fc9710b792aee48d8228956717d42f64a9b8bf2168252bc5ad14ad29de2d685bc940b13c44a5c20f0ad9248657885bc91c3129c23447cf95e220ca3bcc20f0ad51d5e1ce80c70c7b2c6c18f863d07ed1c5e1ed894a8dbf1d6436f46dd8eb21c5a30dc81b0c3620bc1ea861b105e1b74063807100de1d5c2fa82830be119663ac86588eaf206c30d882f0dba1d5c2e285fb00e201440398aaf0ab629d23abc0c71036186c41783c70b4a01bc3e7823501851b7636e861b105e206c027805307a2102a36ec9210c3620bc063881b078e01bc3e78ad901851b1e14a89b10455186e40d86c70c351a061e788f48c371a0441b88330c3620ac40786dd0b2616b404980910eaa1d5c3b787590eda1dfc2de84f10afe149c502472581fe112a36ec6810b1a17f2363c81b0d0220dc40780c70d8e0f340598ac715cd1a6635b86988d8f1a0430d882b0d8e209c16a839d07f6205c41b87790a4e141c470826f0b261d543ad87570ede1d043ac86dd0e4a1dfc2ee85850b0e12241ca84a9056e11dc41148e1904e0b54252858f0eb61d043928aeb09111de641382d5157612942c7875b0e821c9453b85c50a2e29bc4e988228d8f01c402885070a7a29d2340c61b10562af4419804f00a6102c340868f95ea163a340c61b1056129434088270a8a271a340c4a910460f3c592461b8c46031c1e6861b00de1f3c1eb80c28c7b01bc02780f08c470b7c58d461b818e2acc2c787530ef61a3c1e380b3101e2bec115439d809e014c20388e110460e7440f8093011e023430d882f0d0220ac259862310360e1c207858f16061d4c403877b0dce0edc55f83b88c47031c1ce862311ea209a311c0c7073a207c47088230c3620bc340882b0c7a20dc1e282d50966114c46e875b0e821c9424485270c4617ca31ec4b3082618f441385290dd518f624088f510360e1c20985b30f96020c375858f0a6214bc3aa87570ea61dbc3ac877b0dea1c1c3bf86e70896177c08d806d0c7a1d4436383b707ce0a9c16e4681873a031c3bc868111ea206a340c61b105e207c1ce808f011a0e1c2078681094a163c3ab87530eb21dec57f86e7100e0ee40598ac894fb17dc2a285ec8dd716cc56a46819652207c20783870ef20e74049808d15761a0429388370b66176c3bf87590dd60edc16a830c94e70edc2448a7192321bb24a7c94f0e3d1de641387790c3620bc470882309522ca440f85f7106e104c40f85b3158e28842ef47798c3620bc41388e1104612a4594881f0ef2) (ReplayFast.packedGroup 6 0x2b342de4cb182920a62657c385012a2a62656c45b02de122a655c60b0286081c4774ca98c5218c2653c6210e1d3296224811d08a1328e1ba832f0acd32861c08394993f0f3c1d240bf812a02fa64ec453118d326e1fd83a699330f3c1d34c97988e11aa64ac3e10edd324e4c386909923135423c4c8f8eee32363108a5899170e241db4c8993da0efa397c08b175914063978500990f0b54642c37f076d320e26489c68f5f0f843d748f587aa23d219ec30f08ee0c2c19e835d86ba0df2640c3db18a931de63b83f098ff141423b4c7d86ea112263dc2d117e531e613c8910942f05ac50b4c77826a0fd263ac69d0d5931ce34088ac98e312fc4e34c6f8a1a1742636c2df079906e612885bf03720902635c9950eee18846334c6989fe1d92633c26914b131962588175120324042c84c6398be1df252cc24f14b131862c9875518bf261c4ca4c5d821a03823e4c3150d9e01343e4800c98b70c94224411f823e02640774c598b261fe262bcc4d0ee906d60a881b50355190e04a838b0771034600c80170c86034262ac2d10749314e1c580990771267e16583a4885710ac4cf49ef885627bc4ed465b883a196a628c783189f0524626c70b0895148e2e785cd0a46241a625c63911de310c54c8395057a0aec31680a50c11312626289c6988f115c22a8608988b10646144c4387060e143044ae588322b92619c639161a1834619862c98831a443be822b0bbe25fe059897e987f143423c4af987c22be261ec37f115130ee0d484e8987307940f5818e986f0a9437a4c358c7218b415e839a98670e0c15c83948ca708ac5bd8653017d30c61eb83c68cb7196c2244ab187aa2ac2617c50d0f6530b61f08ab098570f541874c2986fe0ee2613c1430529309605c883898470dfc3224c21828e112a60fc01100693076288847c850f13d41ba8566821f0fec2e785cb03b22b241438c1d021e01844918b95972a0fd260ec3fb07b60e9a60dc50d08f9306629488f6982f13544c24c1587060e14302492b881a02cc4954c13871e1832398c503009a1cc2608c8250fe218ba607c14901a530361c686f4981705cc0b788f0972f2e5c2c84c098d861af2603c20f147d30161c7838d01d223c2601c113080d3006310878497ff2e4413c8bfd82ea2a925fdc20f05252fe613c822a97ef1bd43be85da97eb29ec4394bf38a1a11da5f8c4bd09312fbe13e827b0c5d2fb6066844a97d7130c2d14be981d6240a5f3c26310f12f961ed8ab097c7022c043844e97c3114c2a6888297bf227c20788aa903f207c008870c97bb19044bc4bdb841e1da25ecc2c1001a1b0259fc453167d2f5e229854d11592f3e2298457179d2f562da85b71169194e3298b0c97a72e445e8c6f50ef90d0649182b506820cfc2e54bcf805e0d3c16e800d0d912f3615e839497971d545e4c4530de92f1e207887c978b15344504bc391de19240544b978ea6258c5cb4bc18b6a16cc43f4bbf8b6a2e4a5ddcbbb177b104c20c889c977722a420788b4977306b42754bb787520abc1e44bb5887210ec0084bb386be0da41864bb184c62ebe1278292975b0dd41b9862e975702e41de4ba9917e12dc4324ba796fe139a5d2c07f06ca2e8e27781cd035d2e862628498973f12dc4df4b9d806e00cc1e44b9b907a2e4441d4b9986d20baa5c9cb93172f09a42ef4b95826a03c25c9c9f110cd2cc60118b30972309e42ef4add917e21944638add10f12e261b6855b088301ec222443d888201f421e4a9380f201d422245718ae215d427349d58b6216b4445495d8b0e0ee4401ca9304591ffe16183068ff704e406447f7896a12e445d416982d2089a3f9c843017221b23f7c7e70b791fae3e1840907491f0e1d481110749031e06383f90f851f9e2d785b110fd1f5e0e384e8858f0ac416387d68fc7126c17a84a28fbf008c01082268fb700dc01a84a287670ecc11647d789ce073429247d3897216423e6c4a710b91f0e1f783fd039a01823dfc3db0f5f13242d3478d84c60a4a3c4c31f05691dee1ed876f89aa169a0e6c4e7039a13ba3b4c26302ea08a44d882928ecf05d40c98a7b00751d960ae892c8e131134384856c8ec7129c4ea476189522572009c7bb00251d463d587508e9f1e9c3a7474d8f3e1d323a5c7c30e951d263df87488e8f1f1c3a347458f2e1d123a0c7b70e811cce3d987328e5b1e6c39647118f461c42386c7af0e1902063c980808e031e443804031803e00c2013c78b004d1aa600a86a88eb307c45c44041803e010201dc085007500f6042803c807700a401d403d805200f2040c78d01010046008808080271fdc00947518fce004a3a7c7e300251d363ed80128e971ffc00947498ff6004a3a3c80300251d163e980128e831fcc00947338fde004a396c7d700251c463ef80128e1b1fac00947018f9a004a03bc077002501d603a8012806f00dc0094035806a004a018c0310025009e01380128d531e24009407980f2004a019c03300250136354804c801b1aa4006462b8d5218aa327c6a90c9d199e354866680db1c0403646138e02184a319c7330c65185639986148c1f1ccc30746d58e661b52306c7510c1919b63a8866c8ca71d44329464b8ea2192a314c7510c511aee3b286ba8df71d9439646cd8eca1b3233ec7650cf919ae3b2866a8c931d9432446518ec21942322c7590c89))) (q (q (ReplayFast.packedGroup 6 0x2c941e987968f572c541e087c70bde1e7c13088ff045205ac11589eb0bda103400787910f1600543d580bb017a310c1db82d509461d040be817b19ed310e0128021001e0e1c1bf870d0e9e31061fd83aa8783048c00781e70ea623fc4b18755130e1e443c58c410f3e09bc11587a30b6a2efc47b89a7024a2dec47786170e6e0f043a7859b132a1d2a1e0c8ff16f608a42ae800f18860f043964c438f221e2c0078015098e08c43a0874502f6310c6714c41801e1d340078b150246079c3a988ff1882126c3a0875f0c42007c011826f045205d43cd81a1040a0a64118800f1a0705243a24c4182d61e7c598c26f04512c560f3800f0a7e1f1c293875312c61c444bbc5b516291f7e28b847c8a6f261c12f85bc878305d429b435d8a7a312212fc96b0dea11841ca41e7801e02042c98748831b2cc43d9412380ae01543ef87a30f3e09241ae83c10f8e097c0c6859b0f4e003c04087490b6a1e443c580150b261d543a9875f12d61a744b188ff0c4226bc12085dd134e08a411582950526048c0f38153013203dc0d98c328b370094010800f07560fec209870c831b003c04087490f3e1e8c00f8023177e1dfc3c28693135a1884114829302d608140ce872d031a165a1e0c35d0fbe092402a8021003e166c4bb8d0117621e5c06b83c11a4d2ec600780810e922b9e0a4890b852a2c9c357459b92ee1eac1ae879f00aa008400f87fb0b36340c3cb459b801e0204573874886bb1e7c3d1826104f2242c3e3408186ba1f7c2cd808100ae01542fd825e8103166c4d980808b370d7400780130b361e6c2708d22968730543ddc66902bd166e3cf835d0fbe1e8c13182490102083c14987690d5e1edc349822902d624ca1aec08107aa0d722a4c49f0a92060a1aec08106ba166c5a189b30f752d0e1ae8b4309921eda5a1c00f04661cb41ae859b094a1e7c3d18263046a1d14040817504521a5448c84d50f66114c4e78b4309161f1c3a585271a0a17b25a1c24f0b62083c3b48bb10f6e1ab44a4898716861eca1aec0810b421e7c3d18263001e0d742fd85f90e961f1c4ea8c41130e3442693c0550042007c07080dd0182052a692c45508ae1812691c057003e008c690c1a3034e07cc10c4d1f846e169268ec20f031d346e1078d1982ea063a68bc20f0f192b2624c849f0aa2060a040c00f159234643a58d170102346c2d246c781c20374095814a8103345c3d580810f8e003c68c874b15920f6c36387b70992168c68dc5c70fbd1b1e00787a71a360f843a286c70f66114c68e85b50f45345e3d580810f8e003c68c874b1a2e347c2fd859d0b360d76012801f00b20c2c1ae830e9a3f1e9c1bf8d1b001e280c3a28b130f3d34761bf800f0dea1ba4617ca7b0e991b1e011845f185e3242040c00f1a321d2c56486c700aa016404084371a391e4e0ba872c8103003c5648d190e961b1c2fa87930bde0db404047938f56003c68c874b0bea346c130879f14061e4c3a246c780aa01643638d1d9a2e101a68dc00f081a106420787c70e1a1b1e2fa85f11566080c14186c70266173427283f69a332b2402a80590b76102c68bc3db1649313e62787749a1313cc0094ac9801e2b243a587ab0f3e34243cb805700aa08d412f87de9a2b0af415d89029a13003c05c8d090eee343a689c5b10e2134460078d0f932a1c42686c4f109e611f43d94cff8c821daa040c55501012b2667f87c70f562b243d3879f06fe106458987970042007c11a87a3177e1dfc3c189ed0e1630a405980d7027e112a67fc5f50b9e1b1e02a800f043633fc36387449a1704cc1414d09801e1a641158d0784c61c42682c40d0bea015402c8431087610e40408d05080e173c124814908961c3c310829504c215542f74d0587a22c923c9c793001e02e411586970db229ec61483870e9e043c38646c78f3e1f7c3d18263049217d42d2800f0d8e0f543a846c7829202e43634cff8bea1694010801f19fe0f643fd8d0381ae3406097814a99ff2acc2f88203050604dc09680d699fb10645df4cfb89fe09542e14cf98a22143c0304a71877629c42474cf785ae0b644784cf584b60974030492f8b9a172c12d825d125d282e2e685cb08f2044c5054cf38d32162a678c2af05d533be20b8baa99db093c5ed49578ace255c2c84ceb82ca11e2674c20f097215aa0a2c257028a0a6a672c22b19be09b431c473b8bc22b8459d428d8b5a13cc22984a70a522bb42ee873b09121c8454f89870e7a16fc14685688e7716b4279873b0b5a14a457685db06aa00bc2ee8ce5024e129c22984f31992185c3648ce706aa0a7c20c82da95db16b427989fc8e772bb439d4ce788d2244c3b985bc99cb14a425384f303d2078c4e7871f0ad1338e47f8641045608a422c80b5016e23ca670c1310185337e11581e90459337625b859099b70b3464f4cd9802200ca213c42713b5335e211889e99ab0e041f54cd38966216a280c6350a0133463b586b707cd1a863508776999f1c643424ccd84120a4a665c37f10a9332604580890ad5331e2da827b0a6217724c7c521131d3316017802b0775330e02686d6998309a42da8c630bbd32fe2448589076d32f626185a6984f309c4774cb9997232ec31684f90b7932ee12985c09973094427d85be996f27b436f8c29019a298265ac2b714d12fb636f89ed0e1629845f68c289967) (ReplayFast.packedGroup 6 0x13b46a3c3330641281e0e581ae8f27003c01a8037094a12b43c94107801e01d42e88107163608841d58cf504ba0ccc5ca46b587a22e7207bc00f00ea00cc01b807901ee172c2e886b50bf609243a387491a8a351c0838445140e2b9c3a2410787e6041c0784d478e8e351438689a18b66104c4d04d4584de1d3207bc00f163601d4019803700f2009c38086a9166e0fec0d8870d1a8a26dc52e85fb0e8e110c3a485b308260f343a883870b261d543a9875d0de6258c38583eb07ce177c32d844908960484192827101ee18ba6a2c00f00f2100c1fd832116362cdc0e584ec9a8713cc4964d418222101c1d1839f060d28ae0e481ae8f27127c3a040d5801e03543a48b1b11f6141c009850d0e66144c27887110e9a1e4c3a385b504f2238c3a989630bba149c29487db0e811e4e007874d0e2212cc03a807700f2009c38086a90506098c47187550eb61d4c38a8b1d11fe27ac3cf822904561e4c2938ba30fb617cc1908741081a10c4229852b090e1d4423483b705462c3a3c9c00f11c61d6c58e84b301ea00cc01880270d52255c2b48b3b041a1cb439780b7017a1d143a8823101560f5c06e40d5801e2c6c47d825d0a0e004c28687330a26145401b8077006201e43a680d50bea173c20289070e9e0b4c1be870d14560e045d187110a4e15342db874108a6129c37a87210612122c2708792992f0df418340d5801e13c428380130a1a145458d88fb0e8e1d3412e873300ee01e406a8711043a08d411987450e5a325c2e789070e1a28ac2098ba30a4e1cea64bc00f0b8a16745ce83a70ea21d3c32cc41903170dfc58940d5801e1d1c38885b5006a1d3413785070026145403b8219163623ec12e850d0e6613c401880270e021aa46a080a10156088c3a2819d02921cb410784b519621abc35886ab0dba19643498b1d12c6033c06a879f0f1608a44d380b511de062c64b4d41801e00d4018816909c2069269fc419089134ee0078035006e129425487410a7a127269cc4531a6e240c69c8d3a9a7b0eec1aa83b8920724b43b289029a77302c477818f037e182a69cc1731872122a69bc15d120705644814a0d8172033a1ccca0d073134d617284a29a67139c18883e69a6317dc2f74d2f870e103c1db4d2d841605740c74d2b84ae1702694c4290bbd349e14680129a270e1c6894d2386e20c22689c42307713446139862e9a1f16cc21185de9a1b0e1c20783b89a0f10342f84d0586fe0eea4c4c9890b2534061f88ce386da139a65cc553086a17ca08ec11b023a177a657c54d09452ec61498b778b7e2c964c386ac93b307a40f08292937b11441a58376933311442b2829a8fbf02e461447c78b5e17023dbc5fb13791ece1c083968f5706ec14944a1830212823d1c3d307511e6e1aa8488825704ac0644797881e29ea3c8c4f30b850a06140822b024a177a3c5c281016e08aa353c5930b3729fc1dd45738c2a1a9a13ec6970db229ea10dc0bd0771079e47f822c824716c465c40818c821d4a00ac17513321f4a007c00f002a1d3202cc40d0be5015e2da827d16ed015629789d8804b0a6407f829280470cac5344021803e0a5407e8a60803f0404530401580b2003c0f3875311fe166c11580b30452015409180130f160054010801f00461cbc05e80b70ea230c43cb40238b36003c0f3875f0c42051c14a824d0e21007e0b58057003e008c0ee817102fa08643cd87b7099a0682010c00f03ce1d7438580590ea623fc2cd822b0166048c0098021003e1144224813f023a05240a3879701ae009410782310f35009600781e70ea623fc3ad8b1d0102048c00987910f16009400a80230ad615b45bd835909e223bc23e860b09ea1eca02cc59b001e079c3af86210246004c10687df05250156007840d03ce1d4c4b180550f8e310c4f840558ae6015c3d584f100aa172c02c84e709da15540d74059801e01645924055995e092400780550042007c02c85e71a02139c1b283210f4610dc2188263043603245d880d70f2d32be2b9800f00b217342e885e709ce2c961b283ef06411eae0f3875d0e161034610800f0246004c0f3875f0c421eac10687df1a0e0a4a3efc00f04961c423d5c00f0246004c04081e70eb62c743a988ff0f3e1d74385840d0892003c0f3875d0e16103409180130f16005439787a78286112a3cfc20916f615a22b9c00f0ae61d2a0c6c24f0b7d02060078123002602043a484a5096606322cdc2630f4515ce0f38755130e15cc68985bc8ae7003c0918013004a008c6864123801e02043a487ab0f8e164c3a988ff0b361e9c3cf826f04561f7c0918caf1649048e3d587c70246003c3cf826f01021d242c9875311fe08a40b5801f004605b40bd879b0f6e131c0d0857309351f7e3ef87b30b361e9c00780810e92164c3aa896b07060aec1ca4b258f561f1c007879f04de02043a485930ea623fc4b187910f1600543048ce316f217744d38b7b11dd1f7e0078b250e96009401187de99c7003c3d587c7188716d4388459b801e02043a48b250e96164c3a989630f561f1c01280210756166c1fd870d0b662e4a592c5bb0f56048c04085fc962b09fc5bd85dc8f57079c3aa89870246003c2fb83c19a1e1d2a091c1e70eaa261c0078753024634443a5412382462c541e087c70bda103400780810e92015402c87ab0862086c2e784071522)) (q (ReplayFast.packedGroup 6 0x1dfc4f68c2880ab013c584882b0afe203c13780550d56258c2f18419155e206a02ac5611016083c2bf804f0eae16ec407826f0f96020c01282990526050c12485d109e215a45c3873d0e7216142da86dd0d26258c2358b3100aa05740b882590d4623ba2bfc04f0ac2202c293857f0efe26b466e882f14de209c55c882b096a1c8a537c529105617ec5374723809e203c2b0880b0afe1dfc4d68cdd105e1e143108781163a27b436e85270eae09bc3e580830f1e2ae4415820f0a5e14c46c88cb1004a0a64149894b100e050c1ba84470e5e18e40e08aaf07c21af459e8af7103515fe4078757152a15fa337c4c9093515fe037807100e625fc391881e809f203c2b0880b04de174c0498091106616b4027866f09e615fc415466f80de01c4039880f1066289c40f804f0b5a1584405826f0cde20ac5c38d45152d2e1e5c38b3a8cdf203c41985611016013c2d6826f0ba6024c048857f8cde15f42bf84db0bf9013e027883295b3081c31c404f901e01bc038807309e2289c027881e8e4727c42068d4a8cdf149c29e85dd104e1dfc22984ab02ea1c8a027cb1b0eae013c18f8563972a0fc22b0c0930122023403880510ac220ac2b185270cde20bc26e85810afa17ec11981a517460612513c97f13f629da337c5611056158c293858d0ba6137c337497f8826289a337c093012216042be85070bf9158e2b1882f12da18f64bb88128ac71584415880f04de1d5c2b185dd0b5a20cc2fd89e08ac7158441584dd101e09bc048808d00e21dfc349863d046606940c28aaf103619bc2b188168c7b01c40378073081a104c31e881e8cdf2b6448888068ac727b426e837f1afa0eda2b0c55d030e203c13785d30f96020c3c78d7f105e180447184b30ea61d743af896311fe1c2c310805512fe05242b18295053209241048b0d11de19bc6dd85290ac208ac59880b502fe311c0a78a5e9b77203c1378b8f10661d5c2e7497f905e238c3a989eb11fe258c137880712fe205c6dd822b0bc602cc206841910360f4c1e34dbb8a4e14a44138dbd1b76206a6dec41913e6161c1db8a17166125fe41788e30ea627ac4b1897f103610641bf83b70bc60b54293852911da209a4bfc80711c61d4c47f896307ae36ec115897f0bc536ee2938529104e13344e3456384de107c0a185629b730f644d44d7f9afe36de2708db587aa25a26d9c26f0de227b431087070efe158a6bfcdaf102e203c40d841906fe35fc58988069aff08dc1f08d7e9b63132c0c2819c9b5f0f6c4d44dad824e23ca163c2cb058d36ae1bf86e295ef0dfc047808d046a2bdc06f4d4d841235326d4c4fb041a15a24b9c97314d12ade04980910a8a2ada6d3c4bd0b45369629b82c09b4714c413f8b8e885727ac4b1842a9b4314146ba4d9f8efe1df436f89871ae20e520c6c5b10319367612a82929b370d2c1ac85669b3309bc4884d97863e0fc2560cac1052536562b082969b2706fc1494d9189e215842e8824905250e761fd839c9b1f0adc1688a69102d36362c7882e9987330c1bb4d8b8da60dda673c4f319cd35ae206840f1ad5362654f84889b0f16742cc81a69b0b2c9414a4d8398a227c2577c09301222bba554c823104e08cc405880f16761c7c5544d818dea1a444884d7f811e02340378d729afb0b544f14d7b82da2cc26bcc4f114ed35de47782550c1535d615b84769ae7032406f4d71856e287650e85bc9adf14344194d6d809a182c36b88ef023a0ddc2274d6b87e2207a6b4c0ad074d359e17582b309cd3596127886698eb1e1431082928f1b098c3c68c7504811cde30b87369ac7132c4b44cbf926227ac65f4d61846608d40204c138686044c030438d871a304a090c6f30b660f9c66a85df06a6048404b81ed11de311c37a465b8b66104c2c787550ea61d7437586e30de6258c38582bd19aa177c32d8449024207b447e4d5f91f609742e741818302126a6aec80f00221d326adc139018535664448b2f10ed2e8e3ed8ba3066e0ac415984990946060c58b84c70a4911c600e801b08e1355e2f983cd026e030a50dc27911ee08a42938a1a9aab201c00887449aa70dd469f4d519a9e08a411581750172211a6a7c90f11413536106862e95b701c403780731a9a2b6c40f4d4d9a9610345484c8b853e322a6a5c3f11a8b0c7c58d40cf856e033c05083aa819f165c3ae89b50292033c1da89be9a830adc64f4d0389e21584497c5d104920a6a007c00f125d33d60078cf499b3003c66c498f801e263a67cc00f19f12df60078b7c9417003c5054523801e148a60fc00f183d01de00780769527003c5494ba7801e2e9a063c00f018d01d600780748067003c0194079801e01e201ac00f00692e760078b9c806f003c01b47db801e1f6a59bc00f166d1466007851896ff003c5bf49b7801e26da483c00f120d0186007806091f7003c47d4793899a209a083c5b30846176a07bc0d5001e00cc01b80f7126a1d4207bc00f1a8a1d2407b80130f26041c2c7875d0e1601e4201837d07f61c3401980370062103c225813f1a82340c6a4c3dd01b1351635a8d450ea11ad600786b49a8b003c083840500ea100c0a5807901ee0df41fd870d002600cc01b8031081e35041ed830d09c21cb410780d90e8a0524225870f0c420a6c65882491a8a17342fa8746820f003c03b85d1140e041c03c82210756) (ReplayFast.packedGroup 6 0x204c40785b10b7a1ddc31083b3099e1a3a1d9c8130b6216f43bb8621101e024440583b30d1f20ac24bc24f1a2d0ece40985b10b7a1dac4b18497100e27fc11a85a70bf20f6441b8cfd10350246027882309ae0244046808e844710744ed40c995161daa047c1651469020e1ef82370b4d014e1d98a7a80a308dc5a3404f80a21d5c0278837011e088402984f10ba220cc2798a390bf220aa029c08f0446020c4058813101e013c41b805100a6201c0648a010bea17e4419882b069b093c0c680cf964a345a064c053100e0f84028408f80a6201c0288235011e023403780d701c20f64064408380a2014c4038091011a01c411b8db1034d01464078afb009e20dc067868f105e1ac42c7875f0c4217dc41587931016083c1498249146e1e3c3a988ff0eb62c743aa896b08be1d5c02988070f96020c02881690ba2028405684f1102e252c59d834d072e29841c286528f27204c347882f0f1e1ac42c7875311fe1d5438a875700a6201c048808f011a098c114822b02d602cc0d2819d01ae055c11285d109e224b43c9478f905e1ac40278837019e1a3c2c7875311fe17dc415875700a6201c409880f04c608a43c7823110151e3e407875f0c421d6c58e87cb01061e3c68b820f02e20924125824d146e17445d68a048f9f00ec0c945738ae60962347c833105e1ac4347473f815a0eaa358c82f094a12a425988271056278c1708d3a819f20bc35884a50966033a358c82f0d6220cc2cb8a390eaa261c49046b18d6220ba292c96b0e2a1492358c8eb10561d5c2e585cf09e20924358880b011e014c403873f102e08c440980930122023447187550ea61c544b588ff0f9e028411281a7033a13340b5882712be114c16a8469056e0c1c1eb8a6110351f3e0478053100e08c45b280b3149a203a39fc23107ba02b45c146b1809e20dc2c7820f0eb61d7c58e86211581033e358882a80a7014c39f88331472033c48987730b7a1cfc3e74a39809e20dc2798aef10551cfe3ab8053019e1c7431085cf0492052439f4053819e244c3ad8053009e20dc22f8a390bee17d446b8d8c9473033c48987730eb6014c413804f106e20cc529882f0bf220ac279892092fb18e416c8cee819f25f441980cf092f0524409880f0b62093c1318d850b7d033e067882b009e20dc29f849693330a5414d81e3042125f6067882b11d7013c55e88368d63013c57488368b3f161c54c40cf80a6209c22980cf106613cc2538469056e350c0ab855d012602342cf86030d62202c47584e1061d23ae048808d1b0d1ac6107880f1026093c3b4459f80a6209c2cf882f019e20cc253858f0ebe18843ae870b0ea623fc3ad8b1d0eaa261c2798d430f96020c3c7814914762a443c884511b36095c407879f0e5e0dd4316812519c9167e027883700a6209c22980cf106613cc2538469056e350c0ab845f01260234334880b041e31a40ac86b1101e05d42cf830f060e2aa416a8527091e17bc39482610c4232c22cfc2b700a6209c2298093011a0f542cf83db10360c2440b80b905aa0dfc53846b1819616941ea83db1036205c52382bd057609245208a6111d61e42334c23316cd033e067882f0292013c41b87570bea172c2e7824909e201c40378813101e0a0c13185ef052a149c35786b10d262c744888b3b1036202c24ac23316a5033e029882714a61d7c310875b12321d5c2538453092a05243348489019e13c42e882490e7f0a544098263101d033e029882708a6033c2344669892a014c4138a530ebe18843ab84a708a605246818469056e19a2067c0cf1a82206a334cc9f15b6206a24ac053104e294c24a85270ebe18843ae870b0eae19a427885d1049205244cc45658aca1142334c053104e129c529875b1232114c24482d50ac2205c58e858d0196024c046892d08d2159c2b48737056e0aec1b981bb0312057c183866907c61b0c1d782da892b014c413858d009e20dc25384530196024c0468495092e11a415b830707c6355c20689be892f01c402884f114e9125640b8053104e294c3a989eb0eae188c40d837f05aa01c4037807310360bac1db82b31ad5014e02984cd092a125c4be882f00a6131441588e30ea623fc55c82e7103628e44074497892e128a292c73f0729125e0388182892b125c24a8aba80a725f4292804f106e032c22f854d00a525f602788370a9a132424c82e11635014e049808d00a612644e382e107c60b4c18745258a4a20bc55c880f155e25f4116452588be013c41b807100a2014c2648ab707b616842fa85250a9a29d255bc5f9156d1cde22b814f08d514ee39b853a95732ae44074abb809e32bc41b4ab9809e20dc0b5861d10562c2455c86990ebe238c55d4b09809e20dc0b580b916112ae60b58ab89613206c57bc2e7195d2ae61158261009e20dc55c8abb905e13245b14ab9809e20dc30e882b11c61d4c4f5854d0be6128c20682d505ce2eac40d461d8a8a1872557c0b30172253440d4a978a6a2e3c0f48560952b2a842f14a6f92261dcc53b47b7857a1b8a391c1bf038a0a6a31ec32d08a106f60de82108aff162412f456188a6122a027c80f0ac2202c2bf8055104e013c4178cdd0ea6258c31e46a389ee18b202ac26f08a612ac0ba8abb0915013e027857f101e1584405826f00aa12d44158aaf0f6e206c1f083db0832201c40b85e30172)))) (q (q (q (ReplayFast.packedGroup 6 0x23ee02788fa97bb0dfc5ee4c1187060e144794c0b88a612a42344bed8a0e13aa5e7c04f07fa0fe40304bcb815a2eb608683a695eb013c57a4ba5809e10d421b8af4974709bc4664b9192da343a5c3c1d903ae089a5b3cc67164a06325b1c4491842330a5a9c04f09920c2418283e100812d1e02788fb09d12d061e283cd07ae030a59ec04f00221cb2598cb410acd2c661b3895587ee25541f88131821204c2584c20f096a20c43fe87c102ea22242298a3705260094114824b0d2a2c7448c848f09160d5c296872f11de15b427a860a95f72a842b04a958a522a544e74af784de178a577c58708322c4a55ecabd11a616bc45a4abd8b5a16cc4594abb919616b44664a078b0a12cc52f45c9957a1bac55c8bc11116281c2838abb0a1a2204577807f00f615542f785ed03fe10fc2e484a715ee220a2e4c04f157a1bac50388fb0a0e2ae45e0888b15de15542f7807b00fe17b421f840d0a2a2b04130886706860df4202850d022217242788afb110e13bc51780e516120f546b0830695f7163c5488753107a23fc1eb822b173a02cc5a84aef957a1bac55c8bc111162bbc2f785ed02761b9c5744aef809e2af43758a0711f6101443d8ab91782222c2838abb0a1a220443f87a11022043408885150b9213c429385530a9a2ba44418115094e2bec43e843b0be204dc4338b0915de20f458c888716370f541e34b19894e161c2c288dd0dc62a4454c875b05761044051891911e6122a584c8810b0a089c0b4815716a6297c4434afb9102220c25381150f4220442078b09026e2bea584c8811106129c08a87a1102217c409c8afb90ce2bec41e8aef16ca05a257dc5850b0e29cc16b82d914f61ba4376896b12320e5c24580a311e5281e02786eb140e17320d7c4ed09ce07f40d74aef8b0a08d41188867110e00544294ae9809e00443884adb84c62c3a55ec04f0dd62af42e48a0799ea0cd427684e703fa281a560c1fb035d2af602785b70dd62ae45be8405111e17342838abb022203d44a288ab0a2a13c44368ac111622af45b38168957b16dc2c38585046a08cc421885904c6083c25a8cb10d5e1ab436e86df0d261494235839705760af455e4ac18b6e1fa43d6881d0b0e16142598a5f0b1e1b8c0ab87550eb61d4c3af82bb057a089c38a896b163a23fc3108397157a2164118884304c61e7c5488149014608a41158d9b14761cdc0928c32957b16dc3f4881d101602545264abb910a16dc4574ab9809e0ffc2008cf516f91bae0278d5f0b950d8e02782d118aa11dc23d87c30686075c03040e586c60acc190409f8c16182405280e5013d196e25486eb070214a432d4131826203c255bc20303f613a2554c13b15512abe25f849a955304cc1f94a8b9796163a53cc17502f6057a1f1c03f07c529d620c837f0b5a1dfc3be87830dbe27b44c3870b14d229841db8a770b8234fc15e810105b213fc66140c98b5a032453b4a4782861cba2f2c2790dea1df42f24a41831a27ec5df4a3d930e06321a9c9630d6e177c2ed83e703da0d4c5184a39881e112251ac45309e628261bf89c599fe16f24e1c137050526be1fb83f1021203c2497c05b0815248644284f3110123861318a58906f013c66c482f88a620ba419c45311c120be24484ab094e217a415c35b07ee0fc4084833b08150d6e1ad833106f9209e51783f707e2042419f840a90470dfc546858b05b20b5c40dc699161d205e02780110e95204e185830d06720b4a100c201101f013c60f480b803634da00ac4b10029201e0178cf6837316c40dc478f805a302a3b2c7b518211d5e2d88cba8e2f12ac3b242ab85562f3a373c36d17491ac62558c68884f16cc21346238b6a2e4230dc5b5135d0e760fc81ae8127013c008874081232824046c04f00221f6a039c04f138501c62c285da80df09e4114404f809e208c407806f105e01c430d80731066023425284d909a2165c405882b0ebe188435886e6811b01c440d8093011a024431183088123013c497882280e7013c411809109e201cc497847680e7203c037882f0b261d7c310804f10461364268880b1056125c409407180de01c44198073073a205a039c073009e208c3c7806f105e164c3aa896b196901ce037882f101e013c41184a509b2134425f8597101620ac41387550eb6083c0ba896b1326063c35880728dcf17441248d17102501c6407806f105e013c41180910b2613c43aa875b12d6264c03884a509b2134425f880b1056209c1078175031e01ce0ab8d8f08f901c604884f1009e208c23b89c505a2205a037c80f009e208c3ab871709aa205c51a881b06fe01c464a880700de20cc0398a79138901c640d8235100e052402788230e2e205c26a875700de20cc4e2896b0e0a2482037c04f10461c5c40b837f0eae203c038806f163220ac51c88370bea173c1248283102617c4131840d0dcd28e605c8149083236cc6224a35809e208c26a8093011a0f54187892f858a2c6a1cec04f10460b44417839d0d6211dc25284d909a21cfc2cb880b1056201c3af820f0292188449749c5809e208c04884f11aea29a2490c073089523ae0a18a3c8f97271469f479392d629a23c7c6b108ed01ce038806f00e610342078d4b103d1ac6027882309e202446b7468f8ee22fb43ba43b38b5a27ca048c091105e204c2d88abe8123013c41180911016) (ReplayFast.packedGroup 6 0x393a220c07f0881399e03b807900ea253a727c05d09c2393a732c8c5117a232c43188771cc714a402a4e61851a2202648cc9111a5397e3bf8b929cbb222c46388cd10ca2f6c43c4c919116231c466886519da21e217ec05d1922132417e4c9180ba17d408785cb0b9a288c48381d519210bf602e84db05fa1d2a72dc8771c8e396613186930d5e2c2217ec2fd0e21395e7238c939926265272ac85b19da21ba17ec4e105fa0bbc1b7872d00ee01d43a08e53802633b46ae4e5184c621c2727c72d0e22004c3a6874119da1d2a726c4d500b9392e1278bdb10d127ee4ca89fb12ed392629489769c8f05d45974e458b0a16c44298883110a00544334e439116287c4694be797ce222a720c269110538fe6e688d0987b30f444d4a5792ee295c4444e3d92ee38842ee4103820603c2680c31d1a0138ee20c887c9c7326544454e1d95d22efc6c7405d80ba12fc70e4e37943e222a70ec05d09b2387271ac8a114f6211a714ce2900c138ce5748a1f102d38c643e886b04c6353a711c88710c2230c4648ced10e9387e70f8887114a212c43a8263047e2444349869e9c3f37bc2c787550d3a08fc3718a6c9b0f256c23484f702bf361c0af4e0384c621ca536c26310d101765368e1500ba31dc18c8dde9bdb02ec4034d6b9bda219a02eca6d1c2a01745c2ce230ba1017670a82d3145e017407883f49527139c0fe84ec94db35ac7018a6d08662a4a536ce1f170a13346b58e0314da2e24222831d09cd29b670f8b85099a35ac7018a6d1bd132765ca852910e6188c4424b959106188c4384a6d899a10bc4a782ff172a0b3415b84a514da0e9c5e783ef035a13b2536c42f129e38c420681ad09d2149c2c887550e2a38cc45f8c9d14d938ce6f18ad4929f205c049894f1b1d38c605780609c5b25647004e03894a0adc70f8b85099a35ac17782fd06de380c21b8e2c9c5f15545dc4e2d8b1e1d5438a80771c03205c0498733002613cc6054b9594460b4c517805d172935ae70f8d6b1c0138ae2e185c10b622482714c555035a13a2701c8871176233c4618e03119135ae70f82891ad52e1670f828909c60bbc7008b59170a243421b85e7195e13a40fc808c9c4f128c0d6839c9c4b21bc14688729c470b346344e2184de219a09ac3f1026a0fd270fc4df098a3872485c149049e098c4854e1d8e821cb438887490e9a386e1318c649c33098c43b4135826a338a095c0e10256037270bc269111138561fd8a229bf7222443b82631bf511d623a8c9083b707ec0fa81da94db22fc4668a6d11a5384e2d686e086df10d42a9836e9c2314fc2744e0f88620f126f8c137106d0a2e300800e851337c455b82891bea1b9c09d801085130a2455b828a9c0f0fbc273836d0ab5295e52b887c851701d41454289851237c470584d51c0d38364d88cf8964b2c942e04e0b87de17ac2734e079be237d414484bf09b2381a704cdab0e9d381e13087410e921cb4632874c9beb0c7c6fa4dff91320dfc4534def90f6376c37142899be237fc1f78def0276381c14485eb018d381e51186e7002138063a387490e661d2c0098de30dc137fe6f88e01058637fa702c733002616c43704e038b62114c6734e01945e37d26ffcab71bfb01d41414dfb90ee23144678c6510c537e64ca88809313093c4c44df59bea0fda6fbc8911b5622ea38dc71b12261c643ad858f112e29a44524df5821204cc0784df1955237c41414df385fe0e9a6f8c20311ce01da6f4c8bb11a2233c6f488c29bdf080c2734d4f90d6353c42b40d181a21e526f6cddb10fa29ec41e4deb80fe0a0a6f2cde5177d37a614688c89bcf17fc2d24de59802319a6f1c9d50b6a22226f0c5df0bba37442948dd29bbf31a42e84ce3820a03c21b2c36519c50e661cc858e9bbb22541bf88a29bb721f41bf887a9bb30bfc17783c49baf234c20c88a69bab106444f4dd3883222826e8c8cd0832228a6e7cc0119f1373620c88a49b9713c42de4d2791e608a24a7cd270e65147e254894f0ac109de13a827711dd096e12d851f0b99014e374869100a537265348395070222726e3c4cd1b8b15344e34dc387a61e8c05683a7067e2cdc6348dc182c6089a6dfc3e70d6e1d4a3d1c0ad0f45291e523829897d3039c5f44dbd83fe060a6ddc2e713c536ce5178308936f17dc4db46a18d42090a698c54b1a61266634689989b630ba401b4d9b85d2128a6c9c13b06da080c6c7c0110e8d36362c0857903a6085a6c3c66d0c61361618f81ae9aff00443a84d75849a1cba6b7c6390c4a00f26b5c6030be126ae25c89ab19f135861278a591a061ab26afc1a50346073c10c4d57930e2d7a6a5c5570ab220da5dacbb50799166e1bf859b0b1d3516349864508b22c3a67bc3d1078926de4db8cf71a81350e1ed84db153535062e685cb080631a269bca370e5d340e4c387c699f3083c6584cf78a3a31a267ac99510f933be2798b5e946317744d38a3099b307146c947ab83821eaa65dc8fb0ba1304e609885b096222da609c4a9096e2172027c04f182532d60278d60801f013c0074c69809e33d24c7c04f131d307e0278cf896fb013c5be4a0b809e282a291c04f0a45043e027810e974f013c5d34011809e00425dac04f17692cde0278b368a33013c28c4b7f809e2dfa4dbc04f136d241e02789068083013c0204927809e249a030c04f00c1)) (q (ReplayFast.packedGroup 6 0x1d7438a89871232258c38589531cea39ec5f180ff113216b47418e7713b6177c13988ef0c721b4473940ff99ba1d6c48c8e7b08a639d43aa871512a61d74385896b0aba03fc2c385ad18422f3410382730bae1224224834911f9081e3a98963177e1d7c31085e31c9e14cc61340ff99ba1d5438a875312c6177c07f86b11c2d03fe3ad89191cf6114c73a87550e2a254c3a9896313b6177c70b8049930e39dc688400b8aba12946ce80ff00162174449858f0eb61d4c3af899312c6188444185b5083e1ed43f888251c8225dc0248a3102ba30e2024c41f146217741038c3903d600946588159032600ec3128627182a1edc305400b8aba129400587990faa202442a858f0ea6258c42985b50e2e25dc29a858f0ebe18843aa871508a601243d58cd908d5012620f841d11de19243af86210ea6258c3aa896b0d7e390c024800703c602a461a471784d2214a35fc5dd0a6a23bc31c860b0d0e0844012400b894a1644252800b102a16ec2ae86fb1c9e1afc0df46fb84d221ea35fc419111a114c20681e310d220fc1eb8e4c83c71d7438587550e2a052431e84510656302a0dfc41f0eb6246473d84531cea107447786fb0d7e1d5438a89530ebe1884281860b181624b40a382bf053e122424785d903120a62005c75d0e163a04252800b0eaa1c5438b84530eb6246473a89530ebe18844c9896b037e3362005c4a5001503fe6ce855d094a39ac41287f10f6a217444988c50b5a163c3aa875b0ea61d744b589871326258c3858a77083a107c2e084fd09fe03fc7448c39171e078c0f4818e9d130564233839b0dc6040452440ff8fe2209431c80ff0ec939ae6ce84a51cd63a1e3cc87d51012218c2c78e858eaa1d6c3a989871cee24644b18a77152e13fc73e4e8389fe09545b74e6b894a163c7358d9c81ff1b4407f8e7f86ee1142005c75b123239ec2298e750eaa1c544a9896b0832107420f8e4300162c32735c4a50eb6246473d84531cea1d5438a89530ebe18843a98963132625ac73f88311132107473581bf0baa393c6568e429cff1d743858e7f1d03022c04384509cff1d5438a86b11cee12943ad89191cf6114c73a8953130e39f62d6841d083e23bc695860a9cf705cc29a85609c9f1d7c31087550e2a393a73cc755130e34aa73bc98709fa29da73ac02f005a123a6cec015094a22dc42d858f0ea623fc4408e4710dd2ad618c83448417082c6ce400b9276002a078c4a5056e2ad40784e738c160ddc226c1470899309e3058573184d34466958d109cd7107c20e8419037e177429a8b0d1276002c6258e4f99b21c5a0dfc41f083a17641388cad1c862c3438b815d037e07143148195147e00ea726c75311fe1d6c48c8175091e08bc16a80b30795390e20f8c4a8017002c0b782db091d389e15e84fd08d1387e0a384509bef2b5424482d5081a31be1e783c483ab07546374015925e00546f7c50d183131be0b3890718dd07560ea850d18d20c640d74d8792ee21ea60cc47d02ce241c0d78c6f063231a200ac01511a21294721410987ee042460f4015802a230c26888c90a52221c467892f10ea23dc3be89871b0e059460c847c9b0f00542688e23119d3066278818c802b378c268892f094a136400a8c190b1d35e6055822698331d4c4b18d79118a232c60c88769af335e46c34da38a5221c26bcc5270eaa261c6bc82ff08fa13a403b8a2a9b0f1d4c4b18755130e23dc53b84f105fe1d32588c4590911005644488850b221d6c3a9891912c623fc00a4abb947a1d524fec3cd05ea0f1a00ac7dd1022220c42988670a5200540ba8da30502176c22c822d09220ed41aa893c851702bc145492f88e603c2473c71b157616b446288770a522bda38dc5df0bb6158c2948e408c77393c4684571979e0fca17fc31f056a139c1b5833285a727f42ee428b979e0eaa144c2df0569091602f892e8397183433f405d81e21324078805d05122d640788e75098a0a2a078c05d051239d4078863b039503c67398e4d145e39ac19f82d300ba39d41fb80e3120e100418182ff05de0adc25281cb1c1e03c403d857109c6239c48281a9038e07240c38185033a08c4122889710ea2294425888704c629a405c8b10848b37dc713871b0a4e37bc2c88e770eaa1d6c22989531816147c34e8b1d08da13d40a78cc91b0e093412285871c3d39de4498dab114115c621782d2839739cc7268a2f1cd6017473a83f7080203c403e83331ce639345178e6b067e0b4c73a8907120a072c2b84e759ce6393402e88269bef37dc44f4e4d858a3932736c26917cd389e46488951bba1b8a704caf51c1235fa5d1c85502ea21a223ace19111110be29f88e685fb00dc01983ca80bb017473583ef1c4e0bf4218842f09920cca17ece6d086e10d473583ef067e0bf423a8ba305a511d623a805c85fb39b47358bcf086e10d41f782fd1c5e0042736ce2700ba39ac22084c91c0d389e26d805c881717e4736436583fa389a02ec05d1cd60fbc19f890506ca2a4c00884371ce606bc02d81cb08160a2c2b8c5710b9939ce161805c9ce331844454e6f885e10cc0084e6d886a10dc2f7854b002139ae02e82b11a0139a613188809c9f09bc43a4e1593e221ba680cc771a022e8e54980108ac72e8c439433389ce2a4c2ad405d80ba393470a85d104ba31a4199856280bb0174264805d09b6) (ReplayFast.packedGroup 6 0x58c2f981db050532b66ec8e0e84eb365c03a409f8bb2149c6e588c5013e136443184a50b1e1d6c48c8cad0ea623fc00585530aaa205c08a888910621f044978e0f114e21dc0ba8c65045a124413a8dec9b97027c26c85d9001615542a98527125e317c252858f0eaa261c7198e451b9611f45158e7f920a01d2122cd97048a0422707c289006627f268cc8531a32219a6f9cbcf1b0b059c60e4109863e365c0848d849633038c1234ac787fa2f3c60f8c1d039213a20c8c31d0399027e73f8c5f001612940c888cb0f821ff441888c5117a22242298ac71132163c3ad87530ebe2c7448c89eb0bda149c1438561091221dc5aa817d1632229c1bf82d905ae2474614841b013e23ba58ccb190be12b1e0c88889001612942ec852710ee163c46288bd08a620c43fe87c1094a1d6c3a9891911fe122416a8ac7114e0b6416b8ada958f0f3c70745d998be2b1c00541918016317c73f85f10bda2c642938261094a163c2ec87550eb637cc4c3891903221424745856108a616c4244881110fa219c16c8e4385ae247258cc2031c8627f44938b19106d35ce6b9812d026e037a6f9c7550ea6261c47f8df31d1716f42e0824f1241027e04f84f714be06ec2b44e8995d20634684cd090e653a1e46088b711063a16279818c9d07377437a4e7f98be180a702c0111c0a2ba21a2c345118539f65d1822910d104ce1f983ab0266338a739cab71b3b13a4515847c9b1336243b84c5f9b3a002c62f8e73160a34c45d24e739b3a002c62f85f71ce62e942f58bed83f62fb41f789e09ce72c140054c5f9b3a317c4434c3b849e16c44c3869d031a09042788c3a98bf3674461887518be1a4472384df10c1317e6ce8c5f119d39ae05e88069c9f00443994e4d913e21bc70988449c8710c409b89fc9c2705245064d01863e34021e0c01107810a2e02d828a9be716c411588669b3b12940058d6d0a7e37cc2ba850b1b3a0c7c2778ac10bdd37de21885ec99eb33d44534df3801614fc6b684a50b1e1d544c384e7063e0f025b1cbe316c536763a58a1f0e2135b62fb89529a23246458e852d0ac207842b44ca58a5a157c65288ee98df04d41d54b8f86b60df41b084e6970f0ffc2e5401588a6297a005c01500162ae6300895395721baa024c6a705ae23cc11640158092002c4668015117e234c27988c71bd2294c3aa8987031a222a46acb87179d09c653d88788093002c00a8de90092230445b8e131189012625280490f6220843f688b9117a14a42d688dd0eaa1d6c3a98987163a258c53b8da9171e176c27c82711cf9012625280490b1e1d4c4b18c3880930a342d688290f721fd42c787550ea63a144b189db0e2a254c4c384530bb6177c29485351052232c46a80489873232c7248888969f2d3c5ce4c27907a26544264bb9912a0a3444c4b9f91460a344534b97870a02a25b7c3dd1ad129be16a89d08017002c5374ad58c5a182c31c86d3028639fa537c8d11116231c252858f0ea623fc26f88651c8e21e2518c3fb13c128861bf886893772dfc2a18bb891fb052405448d589fe297c0e08b6e8e2f047422541e98ac207a42ee46d189fe09445b745d98b1e1d544c38df88ae30c7c0e64509932a220a005c4df0016141c2b8400b8016230c2ec8861110e2efc284877e8bb338fc02e82890e9117561388d1085fb0f3c14482fc8ae3002c4618861119e221c4ca87710a131a4c1a2ce4710e903fe27e8a6f1c4d002e0058345001606fc07f83fb1bbd0a2618f828881ff129400a80ff0016017433c858f0ebe188442288bd18ce220207fc00b037e03fc1fd85071bbd03fe00580ff068b142c5bf8bcf051602bc6f940ff8016017407f84a5068a19e45cb8a9110790d162d686791522213207fc00b037e03fc46285ad1312220a0dfc50906320dec16683f9068903fe005840d094a03fc2858bcf0ae223544ac845301e20eaa07fc00b094a06fc2d685d510c6114c66e875b01fe24644dd41bf894a3a1c2528a21094a163c3ad891900ba114c005855d094a06fc2ec8df714ad06fe3af86211c9e175c1c98679037d175e04380890531081e1f98d97075601d467141bf8eb6246473d84531cea1d5438a8953040e21340f181be840f261c73b8e7c81ff10346378dd68017129400580ff0b1e1d4c4b18b9481ff002c00a84a501fe081c2c7875312c638542da8880840f1574252820710aa163c3aa87530eba1c544b1870b0bae16d442945d790121f5422985db13b614d436842078a0e017447e84a50e2e16d443d85070b1e1d743858be3040d0a3e1a48488840f163c3ad89191cf6114c73a85870eaa25ac5e6871512a61d7438589930b76308410385d704e6377c244828f0692112238bc717172e21ea38bc45319ba2b543aa875b0ea61d7429a871512d6264c48c89630e16254c73a8be30e2d23f6283831906f60ffc1a246d18896112408e86390da20ddc15e832d08d11c5e2ef89db0a0e09cc1478ddf06321afe1bd8344851f18e4312890708962e7c0d8828f0076312c0ac819481ff002c00a855d094a03fc3d888210fda22f42d6858f0eaa1d4c3ae89ad1672261c4b1870b14ee17042ed89db0892071429a832d1ad903fe00580ff10c6129440487d50f3216b42c88ad50eaa1d4c2998535130e258c74180490bbd15de2bb830681ff114c005855d094a33743aa875b0ea6))) (q (q (ReplayFast.packedGroup 6 0x234c1198e648d431a841198235191938262cc85ff013a168a5dccbb91121323664688791cae2192646c9950ee21ddc349862118ce20ec7238838820b027455640b1820a02c22ccc599013a332c64685a7199f08d47224c8d87b239122ccc599169e0f542ccc55d1c1237646678dd9191a1662704c55d1c1208d404e85a69c9728ac2764e099bb238246674dd99bb221ea722c883118a323e4638e41108e323c2844e099bb2332c2cc83e11919166646988bf187a27542cc4c8d991a21dc4538dd71be7062c4264c8d84d233044ca84190eee32344204dd99132226c6b3c1331119333e3d08811199e21f2665c883118a332c4634ccf91162224440886714ea0eca2ccc99508a633fa099c4191981027604e81330a46043c1fd8599074e0fcc1d2810511f60172291c523026602743a2c5f512a5148e04e84d50e8904c6291813118d12ad666783948e8b02742708ab5013a04cc12d84a50e8a220c44988c7116e21c442e85b504f2376446388250fe21ed44508dd31bc20dfc3bf87830dbe19dc4f686450e162f346228a7b08aa115c05d86090c4e083c610803b1016065255ac09d0266096c46084e10e891d4655a8dde8e8b0274099825b1bb21d143a8888b17ff22044298e6310cd1d4625289f7105e1d445958529158a01544354b2b841e1f1440088791cba391c125824d0d2a1a4c58e8d110d5e34dc4a54ac58a52106439d49f790ca216c0ed85b50a5225dc2298bd08ea320bc3a888a91cc621aa417c8bf1baa21bc2da8bfe8ea3129422984f709ea1d440ba8e4717b6098c34886950d2e1a4c126871512321c2c35789f7139e39d456e8aa70bae182c1ab8ca48ea3114c43c88690b6a14a44bb837f17a11d1644288cd117216d42298dee84b717ec12d890713c104ce04e84d5013a13840998d67118a230445b84f3110616c42de87770c421cb642e849710e1156e72a88b885ff232c29488d2826702742ad872d125e0bfc099872d125e37cc2ad42ff8ab61cb4497828b1ace24bc60f82fe82670e9409985990be11cb6704855b013a359c7228dd9094a20bc15b805d05860c0c278812b0ea21ccc39687450e9a114c23480b902ea079c389482f87b619e41d2804107f2325c6fa87890be60b542938e4b105e222445e886310ee114c1318b2a905f395441784f31cb62a7c2d88ac49cab39544404e5b905e2b2c7454e4b910a217c45c88731c06114c5954c97806e01e464b4e458ab6359c72282c31ccd39166b3809d07b60ea410e8de69c2737ac43d4ac58e7a29aa2adc09d09aa2b1217fc47d05fe059c0d7831d00ee156c6ce4e0989c20272562cac51bb302741ea8b4e8e3f1c7c5534b31966216f2350c6a111152b1604e84e1158a22f46b388cb1112396c4314ac5813a13846ec8d67094a38243d0888510a6222c3ee88811242114c43381751c1e1a4c54f8aa70a4e2b142f94e0f841e1abc39e8771146e2cec4a5879119f614b412b872e9413114c5044e099ace382472a88b89c1316c46b384531bd637bc279818d18471dc43498e3108a6308a6f7c85f10e63a0c3488e469bd7225472588549bb3359c2ec86a19cc222122ecc6a10ba62e7c5dc828d0f7220a46e885d910e5359e26d809c9997374c6604cad90ae21ac4208c67170f26c47234a7388323792095c0ad046a0f7c0954905954608ba40dc6d90d091a866ea8cc08bb329d431141db9996215a098c521170d027e1f8813107ed027604e892f1bde317c04f809d119e1364711409d813a027c0ed800b0aaa154c57a88c31176114c443895304ea0fec2e2889700ea01742ec8875063e0a24482826307ee34640d480e30d3e091a2ecc587001601742a985551c1e229457a8527118620b43fc87bd094a01d443a829d0f12098c16a848914e61ca420b881a813b027c46188bb08a6317c44388c9094a233c2d884f3031a093c3b8876b15be1b7434d89a3013a11a20edc00b03b623e46cb809f00ea01dc57a41db8bb2317c0ed44e3857629a20edc4e3195a076a0e5c5b1049e063413186a0813b1fe43de887504c6090c120864502a206d4151809d0395346661188a495bf08242968ade94d7221453588529897230460cc8731c8e217a5f0c86710fa384c41e4b1990f6376c1cb475991261f8440a888d161e21a20cec07d1bd5027e04f8c5f033a138c286892f18310d56441888510a6083c68c419d813e0674497850d02ca11f20efc31907e106766b3809f033a0fc418c84e51bbd06760058d670aaa154c62f809f094a0fec48381b10a2a01740ef8e0f0b1e1d5434e819d1c8a0d5418f890507ee06a458c435580ea024c6bf87331bb21d3a0cec4a50b1e1d4c4f588ff0eb624642c28c5f0016154c2aa805d1c1e06140b18527094a0d5403a8789120a0b5417c875909120674450887104621846527884686ab161c2c28011012638cc7048d7f1aba1ccc3a787010d52122c11582bb128224720efc52711021e843ee8883110a204443d8be115d2219c2c781150eaa1d6c3ae851f12d62464385817b02fa1224625837306aa112208bc293052a077c08b86109d1b377c18c84e69acf359c04f4e459bda29b4131887110de37644354e3384c635726f6c881110621ec43e8dd988a62f726b3ccad03b6365c1f8831901ab03546ef41db92a6002c48385c50b8e01740ed807d1ace372e3c4807483b7) (ReplayFast.packedGroup 6 0x1dbc704837f04fa330443c427d903629ea0fac25b013e17e4596840d1c1e136c0fa88a710c621dc426837f04fa391a0fac435086e17e459685d3081a16c40fa8b61081638cc6ae8701004e1aa44118d7e83eb0ac414181f519fe13c42bd4cff831a1dc467f869306fe38c267fc5b119fd398604f840d1cc2226c5df877f1bb2096c73988910d2632a47094e73913609a444a840d152a117c524812f17453986730874511311c7e253871f167539867308deb984637ac733c3e1135139867078c2297db152c2fb8bec9cbb13842d04e558a1a30fc705ca2b09d127862fc853f13c2141c70585ee9a6334c45b0427184e2213a71ac0110e9d2d862fc854b0bdd04be1f0803f09c22ecc2228139025e2d82715c50d1ce52d2e11b8b4a9a63141455b4bed97da34c2707c4db07c22a6a704ccc1115137de1c482d7151904861c0812096c700645b1490389e6240a238c4ab08e137862e98de09b8708c46e14de38702378a4e4c54d1bee24344e485ed087601cc251808d03f613bc55b833701c9349e11580bd0176349a69cc4ab1a71048600c812086a716cc1a94903896a383a2eac5ad0ba911c623889028eb31e943ac4e018022380264bc031192d27be16c89ee95bf129c56f4d11894e34425a1c01b1685253e008894e952f12a454b417988b605e2684c0111a1137d62558e7a930316cc4c04de38b5e0fb24aac43112a926ee02d89ba9b2737d46cb4d4787f60e92094c5d31bc5040e0948102856317ac6c941d98562351a027c1d9009d34fe305862d11de05e43024b5d888e0a6251dc1bb038628ec223856c96b70dcc2244af7810e022414d463788361e9a0bcc52d02f2122a18bc52b11dd041636c8637076e105c18b408188a60204529409f813a04147048af71cb60f541e385a7013e32d41ad8a2f061d2bde04e89e7013a041472d8e5516ba38242c68e5d1492220c43e8ddb107a219c294841916b62bda524c5b51cda283c6f088931142374c438877f06fe27b471a4a0f8a5216d44bb877f0f021e143498a9f163a18847098d3f0f5220643f2886b141e227c7158b55050e114c125824d1492191269fc5291a7d397644288c11bba374445c85b508a62f465e88bbe9cab02740828e5b13ce395272dc50d03aa11e272acb5d109e38244668c3d113622a401ec8bf029220d43e2888b17ce21e452780b90d221a5c349896b136a1abc5e680d300420a5467c803c9a470b546914bf59bba228c4248dd117e9390e71a88709c57296c4204e13911a20fc52788689a7f25dc3c1870b0efe2a7c4f6837f0832311469f8be308960edc4ce83730292211c41d8845094e390c2b0482f905e216a704c25b0209357e17d858296bb1d1408249858cbe03ba122cb5d111904160828245130a16745a74985848a02744c24a59909e2f9c43c8865170e2962082c245171a0412528c38b14a120ae4b589870dea2984091845908b6028c3024245848a22244628899114e0dfc41588d31bae385c5df877f0d2627b41db82d705b221dc41887fd0f822c3a047c263029202e452786970d2626d435780d319f20a6401c8863040a023a415c245020a27d404e88a71132222443b882b1abe367e654884c9abf0dfc0a480b9149e1a4434b896b136a1b6453480d307760adc01c8a66848b091428487710d262284441810510e2293c6548846995b32b44ca886b0ee21a4c2828e4719d6215a656c9950ee21b7c6d08a68952714b4477436f9526392a122c105013a0dbc4ea8d5f048a222c539c87d0832376c6cf8b92848b02744f3809d020a0dbc6af89d5048a17fc2d18233192209a46568de106fe367a122c76f0a0a33ac122874714e632b26afc9e7113622344ea887b04d227343c1870b08322a1441f476f908204cc427436f86de1dba654c23519291dbe08282450e210dbe4fa8105013a0dbc3b7882b196a0dae186830f19e20dac646c19d0be50dbe08289f51952167404e882b048a323401b874d06de00c401a80770026357c1278bdb167936b6131883a999f08dc64a4c2394da308a654c1050be217b41018283191b091403a4c23911a21a441f89b194b216664d88a4e8ab70b541b88304820b16642ad8889118a232c0828233046a21dc431884d04c62c265c38cf8820b156c45e88991112166404e85a707c221340828877104f098c4628149119620c43e088a706fe244405c86910d2e1a4c4b589b50d5e2f340698b09052a008401ec03d049632a22adc599191a08cc11a8ccf0ab616646468233046a32d404e8c23104e20ac6154c239c12308c6d6883c984738242d88c231d1538267098892991b02742d38c8d07c237e43bb862111022114470886e991b02742d383e10b323234667c8831d0e211c3bb862111c221c2646cc8d013a1664667883d155a36b64338ce590fa052444284a712421f7440887a1017238247158cfb04ae36b4383845108960dcc1ba841b0c5a1cbc6728d110d2936b643e80b91bb620443d084530dba1b7c34989ed08d22c64116822b14f634f46d64e0990fa02e46ed88110f42114c3b887750dba1b7c34989ed0e1611a458c822d04562ccc53d8dad8576028c6d64ccf813a2ab42cc8c8d0b623a2c3bb86210ee2114c322837f108223844354c8d8b3221ec44a883f0b62093c27985bf0eee18845368a588d4333cc723459993ea16647048ccf0d42)) (q (ReplayFast.packedGroup 6 0x387c305444184c2341a13ec2090ad10866017802b005a29c2109cb9f113d07d6712887683df2ee444d41df89ae25a20cfc5b10b6a234a0c2c5b517a5058e4b589871ae229a206bc1750b620dfc05c882b0d2208b201ec03d110e035c45288d11c7e230c44b837f0b6a27bc5df877f0d2627b41db82d704d2230c41687bd1a4e21d2097c1650205035e01e88c3114a035c22988bb025e04c628681d51cb624bc23e412f9186114c45d8887112e233c4818995081a1dc429186df0d2629a41a282b711b6218206bc03d025e233c06b813102c62e942f3850d047a3a320b1c03d025e233c06b85231cb5040e0d381a303e6061206bc03d112e04bc4678d6d114a22ec46b80d7081a105c20d852311920dfc44388c30ff220b43de8875020621841a28bdb0d221a54126824b12d624645e68aa70c162a4a081c88710ea098c464837f11861fe441687bd02c608c44258149149e02e408186910d2a1a5c34980a3014e25ac48c86d90d5e2f341dd829905ae083469f416390ea221c0fa80a10206212c05588fb007e077c4838163034e068c1098184820705245278a431419035e01e889711762294443812f119e35b4464819f0b92235c1bf88750c3e212c0f7886104322e9411e80d7015623ec680874881af00fc11887fb0e92035c18f810307e908f61f789070b8a38ba10cc887112e0dfc30f884b0462230c291821883df21d413188c30ff220b4107834517b6146c0ba8695047a14b40f74219910e0dfc30f884b11921fe441687bd03ea00fc050821883bf077c2e8421986fe0e5c36d896b126227ac3828c29076e25046108637089202ec16a82d706e20dd469f830909ee0adc303419f807a225c09788cf114a067c206837f110e21d4342858b0e321a641a28a4f10c2212c118891703eb254c3a48d97120e171c6e0419f807a225c09788cf1ada235c45d88c911861fe441687bd114a067c43a41df83be31a20cfc37f0d0a18fc6fb8a8d0e321b64385891312320b645e68c29184202f405d891d1a7e158427b852d125a056c403412f807a225c443876f1149023e0ba80b9100500f604f840d07ca023c2c4803d0fe2224c3da88251142220c09788c103ea231c5df877f0efa1e0c3c2869313da1a743858621188a0edc6a98c21055221c405d820b116e067c42e8d7b1a2e183412586308417115c692860d0c5a198c125811f0c3507d62068435086e024c0ee8745104a1fc446285090ee21dd436f89ed0e1629846148c210c6e1124225809506e605245e1412f9142224c441809f081a157412d88c5199626542fc87710eea1ddc59688710dbe27b4385862110ba098c53083b70892082c011834916c500f6047858908a600f443e8881013e103413e8866807b023c229809f025e07d410c84411122227c45c803d105d086604f840d1bb216ac73685890b0a240c3e088310ffa234c43b8219187107d60978745013e10dc21a8453081a07d4451889f114e33d4127877710d62f6c310885711c208cc5c583e1108107d60fa85d90b12240c43b861f1b3d240e22d845908a616242c2824f0b821dc43ba86df13da1c2c534899714c233146148449012a008c5ec45d99bd622620fac453112222f441087b103ea077472741f588b616242c2824f0b821dc43ba86df13da1c2c5308c29076e18dc04a8806825f027c206812f04b637640fa85ab9c12229a0fac45303ea16242c28e6d099e32b43e088310ffa234c43b8bbf043327bc6a2877e83eb22f466088be825f027c2068435086e27842fc8b2d025e07d46988d7e83eb17e426789ff0b1234c46ae861f1aa904be22988bd10de216c734853f1c8e30ec348408f813e103404788931142220c1bf812f118e16d45e8412f9126220c450876f0e8a2312047c08f10fa21ec40887a11bb6027c206886703ea221410c888b0a5209bc2f1877f13da2a7c6228a7b076e20f416c82d7025e247442984af091508660fa888510ce376c43e809f081a10d421b8ae903ba086442985ab04fa22022d5c74510f621f440887a11bb61f7444489030dba1b7c4f689a3163230a41db8159012a39aa10cc87d1bb6086413eca89195220f210cc87b110219a44d485f507c22224672883c83eb219c43e887b10221e846ed809f081a157412d8889151220f4707888b13aa2e4c53a8881099e29ca047ce6103ea023c04f840d043222a4451886b0b6a1c6c3bf86931c8e215c0cf812f14910866730827d0432110626a8e5a8433086404f8e6103ea023c13e8b890882103441785ab13ee277427885d893bb129c5628b2a8bb3381c74642199cc207d404785d9033f08cc04f844109aa05940c2819f0432074c67545d9813e39840fa808f081a16ac01ec37f025e283c01e884e8b5723342da871b1d061df213ec1f5011e027c20685ff04fa08d409783e1192216ac26a85d91cc9023e3a2808e904f2114437861f8c3e29ea047c09f086e10d40fa840d13ba229c41887fd102e232c43b837f03ba146c04788628a3712bc1078e470d2a1a5c349899312321b6435789410ece28dc28d408f914e232c27089a907c221340478827117927762d889dd1bde1dbc4358ced99da215a4eec76f10d633d44d4877707c2188447088408edf0dfc2d886410ed626520fac09f03ea096c206827d081708d4158c4db13b909f613e88a711a637cc43b427d8b62) (q (ReplayFast.packedGroup 6 0x34c436082be86f3240c3b742fd984218dc6bb42ef90f6308c44c42758eaa1d4c4c389eb190a33d2103c8871bb621f44bd83b6838f20e430f8850837f1a4c4f68229142e32120a5c37f0b1e1d4c4f583b9017602f453d8cc5190a23bc5868649127602a416e8c8b073103561c58c0b1a4d023613180bb04521cdc0064073899a1282029c14b179e01cc29f857100ea01cc29f8053011a052c5e783fd16fe071c06a81be838f0de418e81c68297052c039827501aa23e402981bf95ea28c42c98755130e0f0206ac073037e081c1fe80d4840f052c6cb8076829710dc21a840d00a6081c5d2883702962a446aa80ad07ba043c06c420780e60bbc0298073011a081c21883ab17a604d42ac8b9885df2f3c1f789ba81ab2dfc71440c798261642046c4c518bd01ce04680c7040e0b0c16680d512fa01cc16882b700a601d446b8af512b23802063c437086a023416682c305a20adc02980c711ae03541778e2d17490bbe0468207858601da06ac3fb01a901ce6658b590a9a23e4554807283af12dc42f407380e6249c17784a2818f15343ed408d811a0bf433c808d040e332c1fd8bcf00a602744be81d7159626bc08a8bb90a4e372c46b82d5018e232444388bb119e230c2d884f308a636242de40c78b1e1d543ad8753130e246447f89eb183a31042488489005a16142de8453124222e43d88821018d310645b88c109e633fa60ec8bd13a623125dccbcf0ae201d2565c07b177201da563cacb13a126be57a8e05102d25f603e831d135d081e0468206818f2114437889f12fa048a046c435086e310404683ef158e031c5d6880f006e32bc6a240c78aaa031a563cbcf07fa2b1c60f8c1d0aaa392a046cc41011a0a2c1d58135063e0c640308d851a8b10dc21a805311ae01dc5d288170b1e1d544c38e88811b153404683ab026a0c7c03b4c4187f6310409a8319051623ec6ef4b9985662e62698c32b0891347e4ef883a9a031414705847892fb02e466f897c99ff220c0c688c489d711646fb41c789d6071c2be4ce599ca220a605c26d11e5247e529891f1815339663088c4999715342f6805307f6180a239c8cb096622f202ec47300b928c62fb8a30811b10d421b808c80a7014c01ac4c90a9a126424d82e10069166643b88a710c622242cc884c997336b441e4cad828e0a52626c1491089312e13185998b3233e25f5c5f917d517ae2f588ca988b15144924bad886a10dc00843f98dba268a0a5c0110061043e0a5810b1759014e46a8053021e0f445a7410f9b5e043a1b5ce3315d1043e1ed8053013a043c2fc804106d60d6c1f883f906fa237e0ce8cb880a7014c46ac3df1ad202b411a88d507be08d446f805d0b4d014e08785f50bf2103421885e700a6031c640405380a6222443b884d114e05245278c4d0d2d014e2f58c45189621f44418867107a02e41ed89a910a605d44ae85bd0ee2261c4f680531755312e1278c4b108e20ec5ed8daf1071312e0a48c57031931162f5892109e6211444f82c710dd17ae424887311462214163c59911c1043e5e1810f1a860b1c2f885ef197210dc2aa881701262cf40088e5315d10b1e0878d4307b6168404e84370bd60a0c06383a5058e01da5e9c78900ed2f461ef8d1e97870f6c72e494380222e222a8c4d5128506062a8818097730c7c4d74ba38aa213ba5cfc22910e52e264078037195d2d4611a87ae8ab3156403b82e109312cae4358a21076d2c861b4836d09312c664518ddd076d2c462648926961307dc0f9849a83fb07e40fe849a924f0804039892709352b1601a8037093d2a9600889168e931d24448454f85c22b22100c49f04021262048c54f01212a5617082c50f1120ae415884c952705d4294882e94e72204441888b110a0a344444a21944221aa52cc5ad05a5084e10988a09057211c424828d1089075e23d81d708ed07d643c81f510e1027e41580df0862027a506c7b10fda20843174917806e00cc1e640df813e103406f882b04b6245c5064a4991a627dc521caa31725283626d8a0c941f14244624a0d93ba39145078a0d14b2222a507c8d3141b04a45c987830e161df44c389f9950a309a4fbc88910c6391c43b49318b0615e40fb8216922f20ac06f84dd1b6924265ce80c316a11d1e36b837681bf24c406f874711162f9c46388cd10f22194584884e8e8f24c43a380df1056027c219840d122e1dfc3c286930c421d8c484852900aa16d413489e116420b541ea80c307911d1e41583d509aa1d1a19cc30d06160ce41be47478e8e1682484ce4110ba33e442347479cb617fa06fc93110560f6406f888b118e21e443282351952391c2d388bf0d22114c38a80f105121d1a06fc82b07b224c404f840d122e1dfc3498ca9046a169c06f87639896221206fc9170f0a18843bf8a9f0d261b743b180de8df71bec4488ba31529037e720885d10e2220c1078bf9053202cc09f83c905f2037a3b1c52900aa27843b18453121127864378e4710b50156429888100aa219a4eec23513f124c66db882a925f09bc1154917993a2efc71085e28ea301743a8490985aa0f2401980f10f1120be55285dc9057163401e47fb82ae11ba3a4c8bf10de375430388448e8b17e4596471986fe24220f7c1ef1125181e1bf8a888bb311f402e84788b571cbc104c26b04120a622c5c2d71621148e2678c7e8a37) (ReplayFast.packedGroup 6 0x1b3c082804888632264630887a803f163c3aa896b132e007c31681c50382297a10dc41b04350ed644c887b0b2630ec3aa41058836114c1bf83b50176123c08288f287fb105c1318adb00120bca1f7c3af0d7237b2082c2bb020906961bf858f0ea627ac662875f0c4223fc3ad8b1d0eaa25ac4128883116e21c45e68263149e2cbc115884702d602f405d82f3076e0bf41b9835719d215ac42e8205007e08c40d242fd932e0bf447743998b2e1d6c3a9891911fe162c56d438b86b636ca06ac2d705b2035448e83b885fb008411e42f3882e106c1bf85930eaa1d4c3af896b11fe27ac3108997198a00842eb88ef03fe293c13a423f84960a4c0d9823e84eb18cc32680a9153108f62eb8d4d0c16092c14941ff8b261d7c310875b163a1d544b58885110212cc5e68c470c1628ec27b8a5e8373092c305408d80a610d421b808d175a203c01b81b9195e027a0fdc4bd040106e621b8435011a10c46bf80531c6a10340dc809303f6205c1bc8ae883f702345d281b9086a10dc0498435086e2eb46ae81fb1ada004a0fdcbad086e10d40298e3511ba1c0435484311afe10343a989eb190a0b6416b88ff004e2b6c57441b9811a10d421b8bad1711052e4078cae811b07fc0468053013e06e40a5890d0bea2d840ee8437086a10c4206823d03f609d467a886b1146215c067c24f019d09d611e8053081a10c421a843703ba023404f814b16c224342fa81ff03f6014c04f81b9132a1dc43ba86df13da1c2c5348449056e0dc46438b5283f71f74408888510fa09d416a8c850dd227b44b589870e0e2d6c0fd42758992080211ec08d00a6027c0dc814b121a17d45b084311196222443b826316a216620ffc053011a027c0a5890d16c222540dc885510f617d444c824f0aaa21a45368d1718761ab20dcc4cb0301052e029809f086e10d4588408d80a610c4046814b081a00f411e83e5037207fc103c97119e907fe2ae81dd04ea33940ff802f05b20b5c2c987550ea61d744b5898711fe1c2c4cb8be3040d09d63ee88111106164c3aa875d04ea25ac38582d914d218dc22486171a621d1a0dcc88d113221ec434824f0b6229b42c98e790eaa1d4c3af89870d3a23fc4f5862103720904121822902a6314c08b423d83ba33940c6823d095a20a43fa87b9114622144398e031196240c2d88822847b163c3aa87530eba09d44b5898711fe1c2c0178cf505b20b5c4cb8be303f6081e56d81fd932a21da0fdc997110a22246108a690c6e1124698872f05fa13ec2e1418d911a063444a414b97da02340a584a51cb6235a0a5c08d03f60bcc1f285d300a6103421881dd007a16ec2c7875313d61d743858be303fa23fc0a587b9114623044398e0305b20b5c693414b87ca174c029840d0862077401e85bb0b1e1d4c4f5875d0e162f8c0fe875f0c4223fc3aa87150aaa052c45087a910d630841318e47045205ec4a98131047a227c74684f1040d052e16a802f07ca174c029840d0862077401e85bb0b1e1d4c4f5875d0e162f8c0fe88ff0eaa25ac38a8555132e052c16c82d715b6254c098823d10de3a3422984f108d20adc3c4874c8297163c3ae870b081a30842aa81dd10e2254c11e8e8d09e2052c1b9835712ad0bce1f285d300a6103421881dd007a16ec2c7875313d61d743858be303fa1d7c31088ff0eb624643aa87151632321459588a10f52098c7238229184205ec4a98131113e114c2448207047a3642103c92d10661eac698815e83fb376c3d087dd110621f443383b707720b6405d80bd100e23bc22d86bb17b907ee2188053011a00f40ee840d111a2254449818d91b221ec3f088150f4a21a453685970ea623fc4f58229045605ec05d80bd100e32fc1db852b07122b6a046c053086210340468bed031a229444b8887119e0dfc4ca81fb0ed506360fe82d517da10c4206818d03ff09d42c941fd8aaa2e820c6cbed0aaa014c44c887b049e16c43b684f109d207e430e408d80a610c421b8435081a0234301890d03fe249c55b8caf094a13c416a818d0b1e229444b8887119e0dfc1db824f16e2170a0c6c75504ea261c44c818d10f502362aa808d1192081c252818103fa2184274850d0fed081e04688c900a6225c21888a506fe221c206887503f61c0c39c86ab1842081c1798860840f221c2aa81dd040e08f44a942f3899a0602103c7f90f7a083c68b8a3704963a343978a0483f727ac47f88a510ea0edc13182d503b7284c657408d8b2602340298431081a1d4c47f89eb03b6221458c82d5195e05ac7018b9e83b71d4c4f58053086210dc21a840d03f6129425c82010302076c16a83b710ad07ee3a989eb00a610c42aa81dd081a0e2c0ff81fb195e2d1c16a80f50802321410382f316550e2e3ae870b086215540ee840d121a08f41c5887d184221ac179c4310fca1ea43af86210ea623fc3ad8b1d04c608a40b58caf0936133417988570ea2083c5fd84f10ada28dc125872e87171d4c4f58555081a321416a8caf03f213bc18f87da811b014c44a805307de21ec2aa858f0ea623fc1cc82d5071607ec5a3840101190fbe25284b9030221521ccccaf02d621a453682288717243411e8555011b1d4c47f805310f610c444687e10f4a10344348a6d045205ac5578891011a13c4746408d8ea627ac1db83890b120ef43ae870b11fe1d5438a8469011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c203400b803e002a1aac397063b0e041bf889c85fb103c17e4213842622a217ec7550ea61d744b589eb0e1629a46978449056e348a17dc3db05a21f0a070c0af046a0f7c5e580e083ef0bd423b81f705f615e217acd5f08ed0bce1c088b481a721e44278149017220d4400825b119a2f9c4458a4f0c3e1a5c3498417083626d435780d3041233e46b742ad870e1e5a13ac5e70bd204f210ecc1f08fa059c0d7833500c1046e08d81190455086e28587d70af5081e0b38478834b0044009408d898233aa029c3711295007e029801f013e02345ac8d9307c637f20c8c89910f621a444a8855049e2ddc24b418d8996298a0bbc8891c321662096c4bb0931007e096801f063a0b8c4aa412d811a007c1f18aa5025a255418f8074825b023400f83e3154a0b7c03a405d818230c2024c88511021b84444401f80a6007c01e854d00920c740c884ef073a34d2024c08d00a6007c01e83e316b204b457a401f91be007c029805d011a081c2188177013a33940c683e50091063667285930eaa1d6c4b5899314d20adc63f847b110a12b41aa417780ba007c1f1808d0a9a17b430184bb1a01007e029805d07c60f940bb801e82e714b42b0401f840e3394218801f00930dfc2c987550ea61d7c4b589870d3a23fc4f58621132e07f433c86370436098c59785d7004208ac0be817b11de02ec33084351865007e3d087dd102222244338ae91102164c08a84a908a61d543a9875d1b56261c4f5870b057a33ec31b817304d623bc31c860b003e30843c8804882ef014c02e808d16b215342f682610c060ed410384c5093605ac0b985930eaa1d4c4c388ff045207f20b9c37f0f42204444488671102164c3aa87530ebe2a644b588ff0c421aea02ec08d00ba04c62a98c8c80bb017443e886b02e6164c3a988ff165e05ac098854d155d05ce02e83e31afe014c0468b051146227c259858f0ea623fc0b9809d02ee09846858d931a9e0bac1ad83f682ef017444f808d07c635fc4358053160a228c259858f0eb605cc450845312321d5434e887d111a098c03a8d97063e241c2f983f70a2a39fc29380e30352122412382d50b0e05da0b9cb59025b364c03a405d811a2c1402983e300ba149c2a6809d025a143461f847714560adc67882c50b2613b413a87550eb604544b5891914d221a444988d916aa1ce2096c08d160a01742a688d707c6014c096859b0b1e1d6c48c809d0a4e174c1f2817310e23574437845309120b541bf807502ef2c8c3c441738b76163c3aa896b132e05cc1bf875313d6086c3af862111fe098c59785d707fa06340bb8746831b0694460417386fe163c3a989eb043623fc3ad89191022220c31b858b07de2c3a096c0530b1e1d6c48c854d0a4e1e9440a87e110f621a44498891167e122416c839880bb0f8c04684871b2604b402e809d05d63954046809d06fe0f8c1418d0b07ee04541308b0500a6235c2c7859b0eaa1d6c3a9875f12d6264c4f58621031a2034438887310ce21bc31b8bcd06b60e2c428803905fa083c0b98192831b0f942e98053011a2c1446b83e30506342c2c7875512d6265c3af86210ea627ac3ad89930b3602741fb81151b2609842dd80210bae06341fe8740831b235c1bf8883110a220431b8bcd1a9a0d6c1c58853007205d40c9405d87c606342868e5500ba36720c6c12d011a121c1f182831b2609843a685930ea623fc0c681ff9426126a0c6c5930ebe18843a989eb11fe1d6c58e808d160a12940c68b2f045605ac05d84a305aa321426682f316d605c45bd829910be076e223856a831b164c3a988ff022a076c1bf85930eaa25ac4408bcd110a12943af86210bae1d4c4f586790042265c3ad899305aa32141dd84cd082e02e405d88531a9a0bcc0ff81710c4e1f3a096c08d090e0f8c1418d0b07ee0c4408a8d9304c22c1402987a5102a1f8443d8869025a0274175889311b2165c3aa875311fe2cbc1158e7d02fa05ec05d818d100e105c1d88399123a121415682b71c560d6a096c283025a270c029886910f6164c3a988ff1c262cbc0b584a309360bd417c80d9043a35ca243c08d0be50ff62c7875313d618dc3aa896b132e23fc1f78229073205f424383fd19090fbe131826b00da0fba3a3c96b132e209444188711ca222dc4b580210d3a0dfc5e684e3045602ec30786490cca03bc11f473986221e9440a889310f6236443482630b2e1d543a988ff045239f4115817d01760634403841707621d6422c82ad056e2fcc1ad427586d635745748e3501260dfc01387010b261d543a9875f12d623fc4f586210042293c597822b0c6e086c0be80bb04e918662f986190be11926318862d0c1a192405d8cde8d7700844c3896b06fe2f3467d86150c9a08ac48880bb01511ae60128a468c6f0b6431b40239992265c2b48567004635322b0c17d0ac119e6017802b1a0a1f92324c6390c0a02ec69e4637882e32122cdc02f0056166c3f245c39cd221ba0ebc5c31192075c45c45c38fee334c43045719126294c448455994f208a21f1c08d15950d6e517835b07160f8c18244a185be2d0221bc03f025d10d608f823e86ab055c0b2835480930124254810598c22202024c58f0eaa261c6fc858f0eaa25ac53482bd14c20dfc3a989eb198a106c20b89970eba1c2c47f875b1232261c4ca8cfb1022219c56a8617014a) (ReplayFast.packedGroup 6 0x7ee01b8031192e0c1c2898afe80270044399881f002600dc01885af1a122cc45a68ce680a703c400f881f03f60e2c008810f002600dc01885271566205c2d7830d0672129426a84e10e66342459e845316be339c3b982b7163a014c183430d81e2007c00881fb1afe207c20783e107b635543a786070e9903c6008810f0026363c1f980930a5207ec6c78011021e0fcc1d380931afe106401b8031061a176c252877f06721b744f683e101e2355453d8d5c87e71324562430d83f635fc6c7841909020e9c2ed877f0dba03c454f830c81e307ec6bf810f002200dc018858906fe0e1c3a7870d07b60ce426a8733129e03c46a343a78022310a186c1fb1afe162c20c80110e021aa42ed89ef0efe27b41dc830d091624743a6430d83f635fc0878011006e00c42298e4f09aa0ce41f08c2f1aa907ee1ea80111739043e008810f0d6a110a087c011006e00c426d8d5d1afe0e2c0fd83db1a860c2c6c7830d0e1a043c1d38011006220dc1fd83a3102e35242f48d54874f0fcc67183a6861b00440fd84db006200dc1ed8d431b1e0c341b88d7f0f7235720fdcd5d1afe00443a7837f03f60f846aa86591b1e007c3cb881e83f7004401b803109b63574409830d03f60dc404f8a9b103e363c3dcc7cb12fd110e26d8011006e20dc407893307aa027c1e58a9b08851e5e2078a888f270e0454e897e8f13278c04f4759899e26e23a8c6930d5e0a623a4c5b3084614a458f85da8af30c541f441a5802212cc69d81a48987245c6bf40c984660322094c1290856027c6b181290856027c35181330ea104a6351857902521d4426187488ea317fc5584579846610fc6f341298d460f4409487510d6a15e416587c28ea323143a888bc825304a4469475190c612ac43b8175149227dc206869519ee246453747499b761a8a3a3c3df00a11a8e35188a687870f0c09c82008e83029c1cb41218b6604842ed473990f222a4427861f111518565c68cb51855166640e801f106900264c3896b0b5e0e043e385bd072a0714080832f0c2a013432686c1015200246d243518b5e002404b8de319aa0d4418a45818832103c43c801f10d915e65ce82cb043a267a243c87110f214a420985b30bb503861ef80e111aa1e8c6b4833f081107ce24385bb019208d40f9840d188a15e41d786788af307cc2068487019208cc0998681115107ce24381f30af216040a4844b0e0a261c71c458183e6007c2fc8581139222722c0c4c303e615e462785450bf22d7c278857b13ea27244868b21161204ec6bf4579890e032411a884f165221020f9c487019208d411984c30b32213c00f85f90a8a210c1c385790ee21dd44f6870b076e112416a8371093a36340f985808af3032411a8487109e007c421854509862a6c2fc8b5f09e2278c17885788b33130c0a4844b0e0a261c4ca88670e0e27b46be8baa890f032411985d30266121c11a840d08321a042cc8840890f03242d682350e7220ec0a4844b090e1c0a39cc5d30b5a130c5c9877f0d2614f424d816b097608a235dc2ad1089179e3b5848792c62e4a064c487019106e612681b8890f130c24340c996a229145f580c91bae179c20c888b132a261c34886ba8bcf29145f580c90bce375a391cc6b10811aee5f580c90832213c4458a4f10f118de46984131165032665e8beb019218dc1ea88a88c6f32f452280c90c6e1aec660887c8d770f5465e463787aa229a064cb51019107f63c986e8819304b45f58a450f7e032443b83af144221e441d85ad03f903261d78749019218dc42640c98192213c303889a819316b435d85e901920ecc36f883f0efa29a41bf84610de91a8e351884c8d771c1c3bf844b0766052441d46a38c6e21da33cc4bb10f2234c454884f1362222a32bca551085121e4f182e9090d17a62f483b28c6f234c313caef13e617a63bf86931b31166e3bf877d0f061e1436f89870e16188432b8d2b0b7a112c2288e8105320cb43918413083a107c31687e915b22162215c84d10ee234c459814904b7104c579897e8267130c0998a25090d07fe5a8884083fb0524225870312c607f445489f110d507f60a480cb08961c0c4b18705130e1c1c36f874915121f643ce880d10d221e443b842b179a33ec2ea89cc8267130c2f48b510266096c0fe8bbb097607fc43e8a8910cd07fe5ea8bbb0b3622a443589f10efe14f434981fe8b37052430f887915e633f20fecbbb097620ec427883f10822f044f9877f0a7a06fa099c12d0bd22d440fe884f107a2104099884c83fb0bbc25d859b0e9207f446988791116275447085370d5907f60948419139a1dfc3be89ed130e35ac53d81fc8b37166c45345e9897615bc18e8ddb04b637fc6358dff1bb628842b78d671bfe376c2b7837f070a20643f28cf513f633043b8841d083e1a4c32945e79082166e454859998d621f22b7cc3d003e0c722b0cd6510ed0c762b0831d111912ee5f38e6d1c4112163f9889c888b09bc436412d890e12ec261812d088a12122b0c31d16891526542884089770abc29144899cda08a2243c4c3158912162a4812c83f704b42a381fa888b2cb42b78cea887f13744b44435882621b2218c3d113510ff62e685cf0a2a2cda1f7c4f50d450f8e0b38060876b187c43c4189925a15a439b81bb0312057a027c04f1a810e6626585a2871710fc00f844486b7)) (q (ReplayFast.packedGroup 6 0x35c43f42d39132223c43d8d61107d0a2e36d86df11fe1dc450787ef13ed04c61be835f02610a264608883115a2174423820f06c107de286803d0a0a13c42ff81f7157a12ec64880df0b7a0b4c3b887770d2618843b185290e5a220a084c8d310ee229c589884c81bf23144fb8aa3102d00f6288801f007a042418680de82132a5403b403d807a01dc1628288807b0424174801f0a1a067c60f84f1157e00f4168828a82130ba400f851109e2042422188d1110e3734520444389e2007c286819f157d0ba600f850d0a0a067c28888d3119e222470b887705d2231422181091bad0ba646988cb05fe2362084c077063e04241748e6f06cb0d945d141818bfe30b2048c181012123664b285dc861b0c3403b419f833e2754444430d863e0b2c186409181220042415c3af081e20ac6e843a7839a0e9a41bc6c305b920ae00f88ae904f32243bf45639cce158a38dc45302ea17043b887770dba2a7c31086b1154e274414a829306ae051c655456396a21d8c34889870e36233400f88af0ac6221412787c68e37158c11a85d30b760f84569456396a2232c41388a31b72217c56189dd0bea221446685b50ac61034209809d115d158e46688c110e6158c5fe871a904f232c412c3af140622142fa88cd1ba22efc3bf869316a223047338c1884bb09740b4481f8bea16821f9c4c905ce271c24f852707e504ee09d89268d8f02b4363443f87a210fa2c0c58110d51d363a689c6873308dc1cc48179872231240ac82b109d204e2a985550021203e1ea82df078a0f2409c89088337203c2188113013e135c5a483d50a1a30fc23b819b06de0b3c0728052901f0b9c3a68bf08fef36c456447db921a2c2c09d819d07151e2613187da8bf721641c088548b9721ac1c3886c8b0722a41c388b48227136c08943b591160ed442741138a0e044a2a5c5ef027617b217ac0110716152c49242f3827617ba178c2f31135074666b88aa822717ec2e585cd0226168417a806103a2160c1ed82f10f12065a17ac5fb00be0cec5968930839f0bd40e784788e9b0f5426482e711ea0db43a6426784ca099c1258d7486c309a40098c0119610d6e1188d7883a7173c1ad85cc834f08cc0b2808d034e074c1b047e1815631721b0c1651a41014e02983c486730f5426a8aab05ce31c41b083388aaf0b2423e45439c8e22b20e3c85310b2103c0e3410f89ae043a0fbc4d714c5065e2e58c030b9903de0cb80f6839f07dc0e78216880f085c2be421d803e101a007c50d0dd625140078113043911ee1ea8c7105ce155c19c412f89ae04bc5c58301860211ea10ac215118d15062a085430021159e1b7847c851f129c295828f0acd1f6e6798228866f13a4277833706411f5e4d189cb03410eee1db83bb081e1fca069c0d31b5e226a069c233169222a41c9837f0fae2eec06f87af01a51f5e1198b4911520dfc73387388f9f114c1c085b30c89062625384f703111f2e2948106887710ec00847bf918e21e44328e47111509ee29a827b0bb91ee66688b5e8e9f1164606430585c20b0c182474d87920f0c1e24201964208021d3c54d074e32ba380c70111551ad619b80e50d691d2e20986228e6716f44694711917e104c455470d9782176a380c4b3115d01e609d8af080ef01d403c807700211ad62728498842b085427885070d53234c4458abb0b262342344c97116bd085629e84c70d1215ec10a84e9073a2542344c4c70a7a17f428384e709320acc01b4659884622ca30dc5b50b6e22a4308c01f113917c6441861110e1162e42284b51071130e45e84b510c501ce21c843b05ce01cc00844c1912212cc44a444392da188a1f9c16b105d0f06687893f1a250e9e1ce84ee86d71adc3b5433f846200fc26c8165025e11ec1628ac4861b2f3c63741ed8bb607b42ef41fb89b2275a0dbc8790ac212ec63a8e3c835f14342e58477067e282a0d2c805101216a441641a3913e209c440419d833a17bc1b685f08343083c25a818e8297211c46388a1112619644384125911e298444e4093993602bc47d405397660ce2009c413177d00460298d8f002200dc009814b012500c66988394804f05d4037401380221d34008871100262bd40138e1b1679009e0138e4f00262bd42c984d90ebe18840138e4f02ca00441b58031101e068c0d08231040a32c46aa40f78982127a013c0531b1e007c40f8027102e004c57a85930eaa261c5af836b00262bd401388170b26014c6c7801f103e16bc73c80110ebe18843ad8919030e00dc38086a9101e13f466c84f30c161a2465781a50126114c07b824f0e2103de149821113b2079424540278022009c07b874e804f00443a680110e22014c6c7801f103e16dc0098af5024a0e041b587010d52009c2c987550ea625ac4c386f30dea23fc1ca83c107d60f9c4a182a504520c44193809302aa114c5f48e4f036214340d7412580221d3400880531b1e007c40f838100262bd41b587010d522a642c987550ea625ac47f83950e2216dc5268229024a025437a8943054a024c20888f2821f059461f4053821e06dc3bf89ad00a506de2e98e1c821f00442068419098503c6123861b036e06aa029c0130b262bd2009c0f10026250c0494013821e004401b803100260c3419c4013861a004426a873308a6129402980f1003e043c009874b0bea07ec37580f71445) (ReplayFast.packedGroup 6 0x95c4c5443b8a461d5221cc4390875148e1c386f48a370e1c474447184220a621e2caa3142103061e483c501820802196c44908960cb4475443f8a56157c28d8ca48863276c299879a885310a413985de87fb0b54697405580aa219a1bcc5f500d727243ed405587fa01ac1bc865f00a901ae1fe883d00d621f21fecb5100a90de6089888903e601521a8c4bd02df0f6c1b1414184da050414c415d88d600ec568871c81c313243a6405581c2027c43f816f06f21c1c4f6805507aa21f42078d6a80ab038443d816f107a027c43f83790e0e1b7c382898702ba15740a483471116015426a845f0b4217d41a8437981c2027c43f815d0aba05bc41e8149068e222c02a84d50f421f742d2844b08a2168420a85f511121e9c1bc86e50dbe18843b88d2b0f8e09542d5886686f3038404f887f02de20f40a4887b0896103c43e845106e2015426a8381072a0adc30a434788262bcc3d9416f995201520aec88501c2027c43f887b120e0d1a095c4d513ad038602a80e107b61dec16884d5196a0cf2070c05505a2148a035c6271116007c1be887e80ab01546d7806a80ab01540708d4300d5038603583db02ba20f4500815d107a2214441888110a612ac02a801f10fe01ac2fa888910ce33bc0ba8771046a19dc0708a8f007204aa0aec8851106220442984ab00aa007c43f80cb02de17d4444886719de24840ba815c82df01ac4418055110a214c06588810956007c43f886702ea013c4448cef124205763eb877302ba3444365404f87fa013c375405582de220402a888b00d610fc42984311106219c0ba84ab10fa222c20c81130f4e1e844088693153e37d41bc8d7b017a02ec40389d0887f219c43e811311121d1c2f4883c8863222c02a811302de21f43d384191cbd0de6441886702ea222c25d837882df01ac440805502261e9c445888310ce10fc42984ab02ea0f4425d816f13a20b5467b83c9081a02cc1bcc905172505be39489190d321e04117892b17250156445888502de21fc441852900d6220c4338055121210c441e862710f905be44088851106222c20985b30a52176c3bf8a9f0f022c743c1870b1106222c29484a7050e1e8440887dd089611240a4814702860dcc41e8d4d1cce15a442984f71bea1cba035c87b013e21fc0b7888b178211c441e84130292112c381896300d60de248bc7cb0f9f1f3c3bf447182de222c441888108e2219c73388531cc6277426d888488e321f4433888310f6027c43f816f1116108c5e089f108e222240898e6717fe2092238c88b11021e8440888168883103c3478cee82df027c43f887b02de22243d388831102114c40887dd088211c42fc888512423a2c2538ce70ee21dcc3ba877705762a7c58e870b0c4216944d4885314d6083c296852b10ce05d451b8a09127a27422d2c3e107aa20f4580887c88e316942d183e107aa136c41e887d1d1605242078c56888305bc04f887f10f6220c44088890f4e0e0422982350c8a1c1c3b889f9120e3a2a0b7c87b013e21fc44188810702044c44284a70bea1e8440887dd0cd2280c429883d0292083c22086dd0dbe19dc5e68397072a029c05182bb101611c468e84f702de3452220c6af0e0e0a64220844a92230f7c2d3490991aa027a3d9cbc108260de23d3c889033e007c3f3430386b2079431c40e187aa16942d38885110226a442984ab10ce05d4731888b0bea222449087d70e3e057429686cb01c20c0c3d146cb803e21fc433820f0f421f7441e8cef0ee61ddc58e86211296051469b465f87aa26a402084c905ce014a1a3c393022622240f9809f10fe01ae1c08113111216bc2ae87a1102207cc441806b0db625ac36f86b70e0a1dc459c83e7089217042de8329068e0714661406b822622241c0839509b616bc2ae806b06a21dac3ba86b70e160f9c2248d3105420d1c1608b6906ed0d46440888907020e5415b85af143901ae089888907020e543d983930b5e15743d08811179a0aec3d38d2b19f618b432f86cb00d61bcc382877d13f22d8c7078427111501ae1c085af07d60f9c1a880ed00d60c523d3c87b070215743b8876b0eea1b7c35b870b0f660e5415e890707d60f9c04b80f90f4e1124076834706ee1b5433249078826103c4458b2910f91c5e73b8a970c5d19c620f8716801325ac00487b282ff19c40bf4903896a083c51b80250d7218e41f7894a91f321bc259887291bf17d42f7459b8b5a166a105c02b0415236673a8d3e8313012c0c44817851a29d2147c453051d1c7e229871e874f15341d3427b8b6a09ea099c0c9026505ce25381728fdf15342734797803e2f5a396c8dd0b2212c442f450f882a1e9a195c38106561b8a221c8b3081e229a1bec3870f2d0de664e85da86c3158c424435f90b22a4c456434d9c2e234a186c5ff0aa10bbe45084af10ad0ba60a4884c83ef1dc433b8a8e826305dc4514019803204be1198165025d006603b8c1f003202bc16583db07510066654850d007a01dc0fb850f0a0a13c40208019026213541628c2a8517098c6b041c784c6358441c419191321f9c0c840d7919622144248e031ac222ba00cc5d30ade0bbc2f5828b072e006406b817785d221aa06bc0d7038e05dc433887706f221c20bbc1770c0e20f20bbc34d02ed035e2c080d705d3229c4508ced10f9035e20781c7103a22cc45688430fd2))) (q (q (ReplayFast.packedGroup 6 0x261c37983e706222d7c27887ee810b019c022837d010a15242068b5904c2358402a40858e1e1884470805480cf132c2a68499008a019400f8841109a210c1c382d50996358c064836107761ba44c38cef108a0bdc0d3406380c6210c2d7884c80c7018c453844310ee02e44ae406589320da43d940638b0e16bc44e848510da200c1dd4047916621dc426837d114d01162a68c82802f010c00b80290c5d010e02380431062166402282c5103217a44064047808a0b140d28818808b201415a882d010a399c404404383e20ad44168043103a01144848804808b0b1440c80430b32189c4064043810e0ad441680851012010c41a85f51785010e04382b5105a044c414806300ca01140338043008e07c43b280851012022425383db03be2082044c2c51032018c032804500ce010c02381f10eca02240458748810f0b1440c8087056a20b40f8809f103a06961be880c810f0ad441681f1013e20740898085010e0d1c16581a4858b0ad44168085101208cc2f341f18b5607c4043808b0bce2064162844f0e1e18842eb826f1019179e0428809056a2d2441641f1810a202415a882d099620d40f888310bea298a0f8c835056a20b42d58beb03e116ae15a882d010a08cc40441f19052166415a882d106a16bc0428809099615344e3880d10320df40f8880509e6333c410442582ce10941d5430d89b205945148076856b0ad42c942c5881e10642cc4085858a20b40318065008a019c0218047010a1d942588591056b0ad43ae42cb8bea20d2162c2c510620b2c41a85f5003e018c032804500ce010c02380850eca044c41484af0112021c045830d0a4e2acc20685ab0e1213c40cb892309cd16ae1628831059620d42cdc5f5009d0c36162883100c6019402280670086011c0428765022620a42578cc9056a1d0a165c2c51062044c0c385d30596208418680de8597018c032804500ce010c02380850eca0b144188113105214a42578cc90e7a2a7c2298aa710190b161628af7049e2042162c6b3056b1c2c740421785960ad20f8ccb31d01021604281870271075661f81d50589064e274857b043607c410b4085810a1324416408583261d6c4c980851019064e022804700c601940338043097e33745064085894a0224042819302d616543a9896311fe01dc40882e1195e286c41a455b85860ea22a7c8b316ea229a10ac2150966233219dc9bd0895034e2e085bd04ae13f431a40c38676034c4b480c28677138406140d387b6030c1ea83e101a6153c04f833a8a9f04cc3a6451988a6227a276c7f90f7a23c209dcb2102750d3e00f87e885470a8c61b4327854a0f9c642832705560d3c1608c0905b913961fd847f8bfe2f921dac24f13150d061b9841108910c1e1e787a3193e1f0c020807700c20b7c183428d851a1aa414688cd11a613cc45f84f111a238dc25284b919d6219215ac1670e7d0a36300828d001e22fa146c601051a013c44d428d919a23444458ab917aa22d425983810dc6163c3aa896b072e0adc3a989eb11fe1bcc30086f508a6231c15a88b50f8a22a45dd8d2f0c860a3215ac2e700ee21e425d8341056a08a4634816b0b9a1394251431388ae1902146c2ab07cd07d622a80eb17d2311c18988ee83df037c06185ff076a11fc1ea8ab1158604a40f7828d03ea2054473826f0292166a23fc3b51776067c06f80c308fe13241f18e6488ff0ed45dd80df018611fc0f7821311ce07d4313877f0f06205436f89ed0e160f8417d447f876a2eec0cf80df01862d4421583e38bce3a2a1dac3b5013d07460e8884510de1f7c44f437b833e21341a68877114e17743bf8693149e01521b3ccc100a90a363888367082618dc14688ac86cf104c45741b7909221cc52788a281bf135409c82f10032030c02a81b701be13a429389fa836f015404f80c30352037c12781b70ec622bc6818690836f2af412781b710ba14a44fd41b7841e1e346d181b6861f28ac03f81d885f729a415b84490ab63212178c4d51cb60b3e26a82c5987e1434138c36f08ee076416782c500fe28ac1b340c3818613541388477058a01da138c0c305f60c3427880190a1a00f40c088d305e22af402085bd06721dc44548bbb13da09c2186c4d518f60c3217dc0c309aa13b41ed82d10ef60bec65a8519061e11fc1bd83e289db030c65480c3025a027c17888b50226234c4ea889b0aba135442784ed1b420e52276c14911a620d43e2896b0dbe1c143b8844b08a234ac2e087330822095431e8cc287f30fe467740c381860ed626481398a9e01da061c8bf10ca20d43e28801118e12ac22988790f7e12ec0ba86950d262c744c989190d5e34b42478aa706ae030c4548139109e0ed433c413987c208d456982b1104a05cc48140c385aa01dc14e83af07aa2d3c1e482db02721b24061862b019608d401d82b1151e23321dac11319f2233219dc8a91776160c1da430786760c1a1fcc3f90ee10d9e27484ed06ce0c822b5c5ab0ad51f5e24b805483fb07f464247b3956604ec46f436986d22aca039c07311e91e6e25e84768e9b17fc0c647478a7a13a210ac45f0b1a2ea42548214884b0b2c03b442188421094586471d8f962a844e7447b897a11ea0b3c405166e263c0b38077059611f2365c59310e90c5e29683168d8f080c6f84615870e36022d5cae1020d169611886c68a47) (ReplayFast.packedGroup 6 0xf741d6461798262b5a309c8d1117e147c463427d8a5a09f2307c8a51c7e103c00f88b08c1b051c0a189850259182e5aa842313a50bee38582fa8c13013403145f18be22282302c1130b76230422985008bf72db444945198a3222822f7c8ff121d140645c81131179034e0f6812c8087010c06944ed808613b20fac0430a010006000804303e910860008043084110fe0218001087d0cb6000804306590c5e0008043062d0c0e0218001060517a602180010e2d179e02180010e35002602180088313010c0c441b9808606e2133c00104cd0fbe02183ee8243000402181208a77010c000853a8baf00040218d1482bf010c0af40d5808603522eac0010086192211ec0010479172e00086b88047000401145ad80022942105c043041516ae02188d88b4300045ec459980861cc22cac001008635322c1c001168509de021800104ed15ce000804317d1156e0008d24899f010c0008822892b010c40b4493808630421a9c00100860d4a248c0430ae5120e02180010cb50e36000838c88f70004021880a8853010c0008d388247010c09144238086201a1dfc00118290ef60008c468767010c0008c3486d3010c0008bee869f000439743298002010c32942cb8002184a006c00100190b16000860e856b000430442378002010c602422d8002183210cc0010c0907de000804311dd07c60008043161907b602180010c71079e00080430c2d077e00080430c6501b6000804300d9073e0218634809b010c02641a5808618c20ccc0430c1504b6021862c81f7010c3c740f1808623ca049c3fb0126377a060c043000216b44f78423020e177c0f684290c2e1b3c0608719190a048437440c18086000422984230b5a120c16b80ff062a1ee41f384ff0dde1dd42ea40879176230c2298087118502462c18738811717240344087910e2184350887480e72e544634071899a0242034c0870f4d00be2c48a4b0bf500b602180010d3a23dc311827917f22c5414083590ca601b404c868301e100ae120824701f6047a014c3811531001603b83dd0009002e03b8005815a156a000c0010015000e26682e707ae0302000c00113d6000c3f2802b005e0ef468684190059000632a80010fe200a40158b51000900b61a78800800700043f88ab10006044c00087f10cbe00045a887f080070f543fe80010fe2000c0f987f4800700043f8855d00061f5426582e701820f2440780750bfe352c039400380061fb425a87fd09e6157401680290bfe007c3f481f716bd000e3ec8b8d00021fc40968cb5000611ec4004003971a08cc3ea80010fe204b43fa820f046a1f44016802b04de08bc34986af19610006005800300021f9403480710fda12ac24a87d480e300043f2800b0006305a034c0010fca002c0018481005a00bc03884530fda006403484910a4e022440085290fea133c3ac857b0b4616840cc81ce811317bc2f68ab7087101c673a80698e521a64016802b00d1002e3fc85930fb200b401581e70ea5000e01580030ea623fc3ec8a4d0fb9000e62c80030fda00043f2802d005e002c3fa807113a212ac6db87d480e3044c3fe8721130e26543ee400b8016200400187ed005a14a44e789190f0225dc3ee400b80061fb4016802f003e17d42fc87e90ffa1fd42538ac719dd000e00187d5005a00bc00587fd022617d43fa88010fba14a42578ae312ed002e00187d5005a00a4015800b100217e43fa84af151e19cc47f8069845a1f62005c48100161fa404f88d50fa200b401587d904de08bc34986af18ce0152005c4d5082600043f289dd0fa237943ee4003800236dc3f24001805600bc04587e9070e022400088010006103c1df89ed0e0e002c2fc87f5094e12bc3f687d5199e077a005c08b0fd20e1c015802f0006103c1df86f10cba00044008089001600a453187d5095e1fd47078005981e1f42001c7f901161fa41c3802b005e1a9a000c08b0fd20e1c015802f08460efc36c875d18b200bc04587e9070e00ac21183bf0dda24644f6877f0dd21bcc4c385b300d2001400180010f0e01c43fa81130ffa0f9c1f581a516be170427f84fd01f61f220d2c08b0fd20e1c015802f08460efc4f6877f0dda246403887f502261ff437486f3130e1e1c10c408981161fa41c38481005a00ac01780890ff206943fe840f077e1ba437686f31232274424887ed0a4e00640f84219808616bc5af85c107ce0fac0e2832901f614020f8c5af1a65069604487f9034a044c3fa808b0fd20e1c1d7802b005e17d44008bbb104e1f2a0d2c08b0fd20e1c005802d005600bc0d787ed08a629c2044c08b0fd20e1c044408b81161fe400f8801005e00ac20c897b0779022e00f88010832022c37689ed12321dfc03881a50fe9077e54287d0834b044c3fe83b30fb101c6016802f0a5201c4249408b803e200420c802b005e0ef2005c00b0ff2022c26d87f4811700bc01684a501161fb44e889190f02114c10c8587070e1fa400f8ae51001022e00584d50ff1002e240858d00161fa41c384a50113165453f8cc4810f1f9c2db88b2810b22bc08988b080cf196445340638d9e0c52022c045046e1eba022c4cb0a9a0194022801f00ce018c45388b306fa21da031c067008a007c031889d10da0b1c02a406380ce132c2a6849905aa126c0b5804500ca007c03180850b9616040a4844b0e0a)) (q (ReplayFast.packedGroup 6 0x2eec2fc8635041e00bc2d7840d026210542088cef0f522f7c2de85c109f613e412b817f025a06642c0812b05de07b418b81db0411058604e802f081e05820bfc4bd0a9a2d645f88b8101ca073456084ee82c306ec01e809d177617e431a80a7034e15341778bc50a4e00bc208841502fe117c54f867701ee083c2d781d304aa16040ba8b5504d6063c0b0866b03ed074e1078b25147e32a442041bb813a2eec0d380a7178a1a4c07b890f0b01069e180803d013a2eec2fc8635014e03dc01785af081a17cc130820f164a0a4a0bfc09d1776029c07b803d0bf218d4107802f0b5e10345ef84f3096a16f43b98777163a188459d894b0a4e17cc1308b5c825f0b441ed833c814f05fc04e80a7025e2f7a0cbc01908f1029e04e802f081e160404e802f0822105401e8bbb0bf2228c279817f0256129c22f85bb014e1dcc58e827d03e219b43bb86210ee22a7c34983f908a610340cb85270be609842ac8255037615b42238296832f122c6d48a7882ff02740228bba813b00f42dd801f0bfe07cc04e8daf013d027602a8581003e030c01e85bb0bfe03dc0f98e571ba500f602a803d081a27d406185bb013a149c6318a56813b00f404e8b2d01ed027601e840d13ea160412780c3013a065c6e987691c8e0814348817f0af5065e4a8821b02d60e7403787470d2205fe2788a3c825704c445040f78262215a06fc2cb02fd00f620680df007a2c2c5dd403d81be04c431a8055032e007c061803d1baa09a412785b116ce03fc420839910ad037e0988635013a16ec5318176807b00f43cd85d91292369c0d3801f0256027c06f82ed01ed069e20681a6832f13c404e840d0c6a13cc098889f08f211dc0cb81a7977617b41b7855303b1065e02a85bb003e04ac061809f03021c8a098c419081e030c00f802e813b04c45dd840d09920272098c40d13ea007c017840f0b761324270813082d32f545e0888a82c700fc11887e10b4905060e7868c814f229c44f88a3042633bc308402f810a058c45985f5009e050445780a710b2083c0428163116617d401781970b9a173c0e98515022205a402a886d046a098c4218cb118961abc44e86931392150a0cbc1631166065c2898c68832f09240a088af014e2164107808502c622cc2fa819712461fbc45680550ed221b20b1c5bb00d20504457802f115613cc2de87770c42029c42c87d710d9050626d8141115a044c45980850bf2029c42c89ff108621b402a8b8711c1050608981f3116503fe279820f176102160618bc101fe22bc042840b10850216061858d01fe02140d340ff90da029c061835f04de03fc44781410d5e1aac349896313e6227431680548283029c42c8cf916a2210a07fc0c31782030c2c680ff010a044c4368393014e01540b1831d02822d441c5416390da030c07f805504f2163404280a707162d441f98843113a2eec30f41458b96252a07fc0c311660e4c4ea886d005e22ac05388590f5a11140a28133115a114c25580ff0602179a0a2c393014e07ba0a0c843014e21641348cf90d56258c32f8e49115904ee36f89ed05f5040e31481f0814f029c6d7888e814f029c7338842814f08cc09d8103014e22cc1d78bbb0bea19a2081c0a711660154081877f0cd217d45df80c2820708cc081813b96922272081c9ed0fbe21b2053c393005e22ac4d483d5113a0c740818745115e04ec45680a70c0e21b2053c4a709e605243d6841b014e1c1c39e877108a209f43c88cfb04ae0d3a053c4170836129c22984f301961eb436e86df13da2a7c419892d1c4e298415d80a3014e16ac43683bb02b605cc211413b808a040e4d483d5113a00bc45580c31776040c45680c9115e043e279868f14ed040e4d483d5177616ec55e8393063a00bc45584530dea2a1a029cafb0bb900be09d858d021e030c2fc84d51952040c020802f15d60b4419e402f8276043c06185f9020632a402084d502c6167401782b7067900be3d6813b021e030c2fa88b30bf222bc654884302062164447816310da05142ce820f0082052426a8dc9072a0e6c19c80530b0e029c45682d5095e00bc39087270e52261c3858621028217020a2c20f02921b944b586210e0a301c0a28141828208242288255069d058e08780c3111e04ec2fa84d511662ab444e84d700d2058a26bc10f018632a4421813b0bea040c42c85f9115e22cc3568c070603093c02a410389aa043c061813b0bf226a40b28301020501662938058821f32a4087435f90da11141af410f821e210c0d3c8b3033731ac02a410382ca135c11981a70205043e08784451782066c44e89cd0f0a18842c6808510b233e465488428337174c0cd811301be059c640413b95f2210c436813b0186305c313889c858f33e42f786aa827704ec4368c17058d04ee25e813b16150b1e44e800f116622b42a389f5115e015412782c717b6210c5a588588a8f103444e855115f2223c3038842827704ec486438b84f20d7a03fc07f00f60e2a1e1cc490d0225342628547078518b6311892b17f10c5631683148b8f02b459b85c70c7308c46e046359056228a2b5cc7904521e54421883902d605c468b820f0936092c29385cb0ad518ce45586bb10dd1476201851d059a1afa318c1b903ed18be31784b50f9918be42f84ab118118b636681f68c572a6c094429b8b2a0a64133829a875b) (q (ReplayFast.packedGroup 6 0x2c0bb883a8083024c43c859b0081024e07d8877022621cc2e98093086a05b2049c0fb10ee01041ed8d47059a024a07dc00b033620ea064c041011713540b7403786160b7c01b4041808221a400c82f110ed0106434801910ee044c4398041013e21b41c0887110de03244358581122e21e42fa808b0301032643783d5008221c4229809110a221a400c8877022621cc257800b1076027c43683810f3a052443383470b6e21e40c085f5081a10542088d070bda29941308203138633e41e586af05aa1b7c54f8395072e123415d80a301f50106064800b0cbe04d42ae817f008221dc2fa87da830321b40488851001620ec54287050e1e1bcc310886707d633e411d8c0682db05b443c417f90f204d42c0816d81222144005883b10ce16d425d8dcf172504d60648872825f04d40b640418122002c020801910d205fc25e812e82ff006443485bb001605fc23f40c9822607cc43b40918122060406488728303002c41d8091031221dc0c0886b0b0206342fa886710f2314467e41898aba062400c88690b76002c5e1817f0bfd062600c886906a202420c0c18110e60d74048418181221574005865e812336bc434809f10da0064270800b1076052443b811312d2298c1ea85f5068e1604048400b83020f7c0054181846a27a4654886f10d2006443b811310e617d443c8b5110e2027c43687cf090d05fe437801910d220ec0bb8daf10a105de00f886d003221a46a1887319de1ddc31085bb0ac2301a0b6c31f1b2e0eac37382af06ca00420a5c23117062d941eb80b31a1a229209dc5bd0b8234ac0e2832f03e904860be826b0451042e3af86210ea623fc136811b0529035e2aa843881831d74385875312c619c2058c75311fe258c3aa806f02da00b2047c4a919b21eac00a4063879e3152028c095045500662dd80c1003e048400c856301ad00d605482c50c99006600c83d5006a10345a740358242030400f802f006a11241a0837500a216bc1c0876b0d6e0f9c3b886df072a0a8403185af0c9e042a028c99500a900d62d783810e0e1c1436f89870de60e542de8e8b07ce0adc27883110acd006601e805500a200642a48acd1329006602885bb0182007c01785af006a048401e813b0702006418681a3088228d4423401980a216ec060801f005e00d4090813b011e135400c8271032d01462dd80c1003e00bc2d78035024200f409d8381046a0f8464a80511d1605dc3b887750dbe27b438580b0811f16bc0a5808f108e110445b414b90de110441d408f946a211442d808f0c6504ee2b185ea816334341cb844b0166028409f80da80cf019c05880c5027904a6224854906e2299c6424121818217e44d989f50a7e17e40ce82f305e900d601a80c0821f2a141b0410b87021dc43b587750dbe1adc385839707d62a146108097015103e604b80f901d903de22581490011030606080c30726027c017841306cd030606085bb072607bc1c9813281830c342dd8393033e030c73380c1013e0154070803d0266042c1bf80f71736211429b877c8217228c435889f15da188a07bc18b10e6043c43740c189c216ec53185ff018600bc733830d09c216ec1c9819f026625a41ea83810726052c060897f0efe1df44f686f508a60742060c3810f3a21bc4358495018102162098af30c45020e6538cf880cf042c0a64047808e019c04181330106011c04f806709b6067c469863701ee229c042834d139903de03384db13ba03da033c083008e07bc6db80668213114c4c140678106019c04f80471bfe375c0c08108810b1e0c385877f01062264042844b07c232dc42640a78dd227b44b5877f02420e5a042c77f02761e0a033c04711a6019c042804711a6067c4f88876810b232c02380a711a61dfc3c089ed163a153c042852f069204a443184c30ef104a602388d31cce0dea042c0a7117a020c44c88a7008e02143bf86df034e067c6ff88d300ce05fc4f6854f05aa1e0c3858781163a1b7446587c10252066427b8189118a13245ab8b3b10c6112c2ff85a905d104a605388bd010622644538047010a1dfc36f81a7033e37fc469806702fe27b42a78781163a1b7436281290312138c16e41899196234c3e082ff03121c720d3c2bd14d105fe3be86f30efe1b7c1cb80f907d504a64538047010a234c3bf89ed1a261e143108067010637fc46580a7117a1f040968877069a02ec05e855b0b2a06142488292813b14c40b8882e8107027404183d1008e04a204ec083013905861e28bf881070584023808309ba17fc5e8416196a20584053804711a6136c7324161846a244207bc0470c560f4404f842a814f011c0538c170bfe029c26a83d5195218aa053cca9013b1a8c023c01f014e02746548046813b36dc0538ca9014e305c2fc88cb10c6083c43b81a70139029e05385f91c1e26cc426817f114d029e43b81d3109a029c1ea8160814f03dc4b481a7118a22f446580a710c5074e07b89e682c3058445341a7834e03dc733801f0a9a126c24c82e505c20cdc0e6c1f90305069e0d385f90cbe06ee00f8046834f2ac44538c2d109a05fe43b8161803e0df401741038e4e1ca436c867b0c421d9c51b810281ef138443184db1196132446284d5117a029e43b817500aa39646ac409d918a05d4174887700aa35641318750807b05843b8873d0d5e029c07b803d013a) (ReplayFast.packedGroup 6 0x1dc02c8231007e2d9406e813f07ae0a54104889d03722ccc09381f6813705a4006404d814200bc4588025111e167c0064025805e22c40588025015a0e7c4218a910b2610343ae89b5013602cc1e38484804b00340b4887f00fe22cc4db804d113a03243a988ff004a210c527886c804b009415b83dd0751009603f88b3136e22bc0588b37080631a431c8859041e00bc458800d01921d7c310875311fe1d5438a81670e0222ac2c2895b08d2032c4368077149a098c05d829d004a11ea026c07f116626dc064875311fe02dc42183d310da01dc0268bb6816f00bc4588a91081a0f3c5a740b18162227464c80af00fe22cc1108cba816300bc45880b1015a164c3ae89b50fe6026a058c07f11660eac15b8425170a22ac0068585005e22c427880b101921c0448a40b180fe141c45940638332362a006c00d10fd00b6016864700a202a40808cac805b19440f680bf03d608ba006c02f116202dc459800d04d2164c3aa87530eba1d7c060896311fe1c2c3108977139a018c016852704d21eb40a48a5b05321144125824d040a07941b8834f115e145c268857c80c700bc458800d00c6164c3a98963177e25dc3af86210eba1c2c0608755111e09a43d688ab0162052452d829908a2092c12681e506060d3c0968687057a18f410884b70a4902c6006802f1162164c3a9896304d227344bb88ff01821d54016c86d000f269c01680070651018e05b88b3005e22c400682690ba6164c3a980c112c62efc4e68bbb00c622ac08b8843086a370c0588858822f174c01788b10ea6258c5df8bbb081a25dc3af862104d21eb40a48a5b0532092c1268303025a078c639406382ce018a05bc02f131222c2006c00d116601fe01788b10b261d544c3899510fd003600688ab10fe00ec634852100ee087c2ab403b916a2a0c457807710da00ec02cc843029200bc458886d04c61eb42c987530eba1d7c47f870b0c42293414c8209052a02cc24280b7041a09341a7844f081a31b201dca83115e085c01d885902ca0d6c4c785d108fa0b2410e403b805e22c413187ad041e1f4c632875b0ea61d7c4568b1d11fe18845978d17146e00940b5817104960d3c6748527155d00de01788b10972165c3af86210eba1c2c3ad8b1d029200bc45887ad1356301c1308267089e0164674400d805e22c400688430b261d7c310875d0e161d4c47f814910da21fc1318b2f149a293c14c81e1016e2a14228834b03a1003643f802f116200dc006803b0b1e1d5438a869d0ea623fc3af862110da098c52682950526090c120818b028e02640d981168077003401b802f1162117c45a84a9096e1c0445688590a8a000c3b688b30bee29f44c6854b00fe0a0a006c00d111e00bc458803b095212dc23288ad10b2000c4b9889c807722d4065802f11620034447858f0eaa15fc01d40cb89e20c8c27e84f5116622bc6348a5c807700344478037005e22c42c787550ebe188401d83850d3a1eb4065829519b21834121887e819721b4025c26310fd00ee01788e9116100de006888f005e22c42c9875512d600dc06581250076012c5e682bd070a0e6c054864b0d4a09640a7831c824b093443f403b801a00bc45885930ea623fc01b80cb0f5a00ec24881a50c9604940548095149a21b2092c02f1162164c3aa896b024a053e03b83d7005e22c42c9875311fe0b7c43683c9009b02cc526403b849621fa01bc0cb005e22c444787ad0b26095412b875512d6261c2de84fd034a192c01b8395172e0e6a01bc0cb005e22c437085930eaa261c2de803b10b209543d6825709fa0694325812d12d622bc15b803f09be013400380a906aa0f5c01b404d877e14da01dc2550f5a095c27e804d0dae0694314802f1162164c3ae870b0eb6264c25b803b02b205fa01dc33b00760a440ca400d805e22c400688b3029e216425b898b001a22cc127887e82a7052419d414f801a22cc436802f1162058c42185930ebe1884470887e801b00bc458845f116a26dc380800d08a61e5c456886d009e164403b887f0ea6098c47f8229045605ac6cd8caf090a0acc15780ad11ca1fba006c00d10d9026e05080ad0cad003601788b1116a26dc457845f0e021eb40ec887f11c61d5437a875f0c421d74385875311fe1a7438a8263165e293404d800d08da0a8c0a785650531053e27a84f7028e18341f7824702a60862006c8e30ea623fc526809b165e1d7c310875d0e160e4c0a78077053a086400683ef03b6051c104400d801a0e420edc09b071216b405e83b1056a0fbc0fb83730899076601788b1116a26dc45788e30eaa1bd43ae870b0ea623fc38a845f0e020e4c3d68469054621fc1318a4d0316026c10c800d0d7a0e441d88d31057d074e19a84e683a310b40ef86fe8067128401940c9805e22c4457858f11ba032438041c388aa082a05acbf90f1602d4078419b932201da091ccc703da048a0cbc453086217a20b1c3dd02c62dba064c0c91159062e39b8228831308c426c8436830313641b1417f8f5a070c096802f1162119c2c9875512d60efc1ca417788b608b20b7c4630c8105b6455801f117d049e05e822b024e2a0209ac5790b7103ee17383cc819303241688b16819312fc09c4093884a0e8423e409187ba0f3c00f886b107621b4581800b0d9501062c089be8017024c43c804110ee0324048885110de))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc43b58693068a1904430838102c6225a04fc01f001a1a2445e88c5013e247c15b87a2813f22641c0807c811714fc02a808109e20116005801f001a011413085f3081a32e423a8d5715221ab4443808591c221d2022c045008e164c3aa87530eba1d7c4c388ff136a18845af80d1117a231443b8d59011e12a4229817b01060052022c00b0089020e37a874f121e0e3c10c87ba8103141c2fb853f0b9a1bac0e98c6880fb011c4628081117901a622a84570ba9015629f850509ce015400f84d108f20c3c63f4067932a2f1a032c13b1b91016e005801f001a22941c3860f008e0f9a02ac5051c2101160228886809b007c006804719aa2262023c04700d1012e0b9860a808f007c0cf40458016212c6b088ce807b002c146402189d6114c03f86f50d0a2ad405e87210dde0af40b9831507cd000622b80008033007c006400b8042015400c803d013e00342db800b008a044c1678047112620fc44a8a6d0bf6185444683d5135221547068e7c808f008401e809f001a006402282cf009a19a404f80450b760194006804d0702044c02a800b0b6e016c0ce8067081a104420a8d070bda299413086c700fa011c357873d010a020c0254085908a042441c4083858e05243cc885b052a0824143863080fb103458d812a80cf0154033885d1182211c72880831509019e1c08055001616dc02386f70e0e0f9c1f584490896043c1a0832501d23134229863f156a246415d81730629016e02a800d0b6e030c25d84130bbe0a24023877e809b0e0402a800b0b6e17d406184bb0826061404285df0c0a1dfc3c186df0d261c2c1cb8937072a12245fc811b0682014406682a501e2211a025c6050d42217a023c6930c8a114c4f0403d804200646d7805b011600f400c8daf00b6008402a8113009e17d406184bb0b6a01346f0403d80aa011c2d8803d003e00346a1804b0ee23a2a025c00b00aa1a4c4f685f11c8e02da01ec03d00aa16c4025405b80320f6c02cc077169e0b7c6ad89348097030c25d804a809b2a8c05f404b948602fa01dc27510250066002803b003e08d41588c951cce158c50185f5008e006444884f3032100ee6548e670076015406185b50096011c01e8c631725012e25d800b004200ec02a80c30b6a08d408980050ac6378404f877f0f06003418e8bbb0dbe1c2c0c2804b0a320f04530844b0166028409f83e101b500ee02a80c30b6a08d40108ac307b203242ff8563000a027c006841317261df4379803b11f6012c1c083e706220ccc273836d169d012e37d88928077016c055825c8043038401d858d01b2008401d804b10ae07fc08988a300aa002c13485d319f21abc355869312c6122447b816b0a4e19ba025c0210076044c45180550c361ea4119818d099617d40618daf111a2d44420800b050a05246c1840d177a107420f8e5b00e2227c03e804d0412296c02581f704920dd415e84f508a2269403387070146089c36e83bd0ff5013600580c300aa1abc355869312c6122471e8a1b02d6149c17080b080970524104863114b50116023801900aa29b4169403b96a200ec065865e80772d44023801900420154446884117ca032c2ff800b003e0a2c006402180aa0ebc0228021008e00644ca87710d262d44709402181720ebc0228b51019e0c740988055004220fc30f800a804301142648021075e0154067800d0b6e0c7409884810b1a012c01d8cb505ee168c5ab85f50186029c689870d0016267405d877d030a1e4c37983268097033c1d7804516a20c7409881a28077033c00684c9075e01145a8831d0b1a00ec02c802e8077132409883af014e013401d804b076d008608985a7103e008206cc379005d033e5a88045003e04cc0618131075e01545df80cf0efe27b45fa40cf8f061c2c3be869d0efe27b434986df075e011400f80c307ca04c402a800b1c2600644cb837f18521f7c6a98c21008e061405d81c3108a02e625e81d48043030c09883af00aa16341198235001612ec5df81610efe1e0c3c2899d048a02e405e86df0d2627b4385862106fe32141b08839004206146a98d7b1a2e0aa412585d4808b032c022801f00ee139418f8c77025d0116065835100162d441d78055008a013c2fa80c3097628443bf8693036e0034005805514221dfc4f682ad0f0a18843498b511b5e13242c5856a808b002c02a800d0b6e2d441d780470bd603640228e8b019e071a06cc00d008e01542db813107c6030a065c11303e6011a064c11307aa2b4a05fc055001635445fc8c251c6102de41c82ad10ad02c633782ea81370e943f5834303a501fe1c3881b0771019602381130c5e140445b84af10b500ee01d854880b31534032404d8b661c1c38189ed12c62dd42ed804b85aa2d5a01dc1070efe1e0c36f89ed0e1629a415b8128806f0154443402f81862342012c1571835003604d802510b221b400688af041e00bc45885930ebe18843a988ff009a21fc5978a4d04c600dc723816b01660a6442188ad027e153465787e309360be406c400d813601fc459800d0bee1722012c86d009600bc458886d0b261d7c310875311fe013411580b3004a092414a813f0292210c1188b64804b003401788b110da009444785930ea623fc11580b30ebe18843ae870b13d61d544b5809b0ba6013403f88b30b0e1eb443f803b0b9222ac2fb8bcd115e) (ReplayFast.packedGroup 6 0x1a4c01b80c9098a04e2071c0ad0322377a006c9b7017e00bc283808b009a0524006825b026500360458ddf0ba200dc12485b514b61ab4355869d12c6090c4bf80e3025200320cac439176a270c2f940938a1a109463482250126066a0c8c2cd075903564f588ff081e03520c0c3cf0301063604585e5006d062e09584e680a709fc29a817d00a5008616c8020819b02f405d80cc8307114c2948bf682a70e04519413b825204ea02fc725038a069202ec3cf05a2327c3e18167060e017c0a94033878e0174019417f828e050c06940e98482091c0dc80e903ed039e34e80e7048505e616b82bb03f905a616e80a90c9e1b220adc8e30ea627ac69782d70a5a1d7438580291472143c61086430abe0d3c18b82b502b6281a0b0c8e30eba1c2c3ad8919095200a437182bb0a1e0b6c0b086c90d8602940f383ef1a21058616d86c50d920ad40bc81e682bf238c3aa86f5071e0e043a7875f0c421d4c47f8715095208a40bd82190d7a020c496846d09ea0afa041c22902f61eac04140698b1201a2000c0e9000101661e780588093011c024415387ca1022079c3e501e5053e1f2832082970f9421e400d87ea003209dc3f1001904de200800c82670fec006413187fe0032097c433001904ae18f800c82530c6400641278b5e10ea03ec07d00c9027613f809c80b3001402c41258ae20152024c049006d046e672804481ef03dc56e40158952005200ec01d0bad006e00d815e822f00742d041138806336a087c511040d042610a802e820f23e4045410589820152080c47300c903de5d4802e81cb1d8404f40e18b92011a06ec3f70019002e005814a81b7002c0eb40d98016184a067c00b0c1d033600584ec8197002c30c40c980160d12061c00b1a3102fe005863a8173002c6f440b7801637ea059c00b1c4502c60058a2c8157002c11c40a78016218204fc00b0f79026e00586008117002c43a408580162322040c00b0bf9019600588ce80c7002c301405b8016229202ac00b112d0136005884a808b002c4614043801622ea01fc00b11ad007e00580470012233c00f802f08260034206803f0ed61a6c4438269049e01140718042808b002c1218886808725d403b403f8016233c4ca8036803f00240178cc1006d0026005855d0ba6007c00680550102011c0538045008615bc02680090f7a233c45d88c3114a183c44b805b016602c415b806514d100262e9856f003e011c006855d00c6002445e88a7118a22640dd8a5309be00fc17e4063803a1ec43da87a50f5212a46d540098012224c44685fb016e2242004c08517be103c20888a10952294c4c586e30eaa1d7412b8255057a00243858063160d0216548800912dd016e00585d30ade007c023800d0aba1ef446788bb118622943078897016202cc26f80651b920aec04287070e0a27b44c386f3127233ec304805a810b002c3de8449150a0dc44258009007e1ba41fe830880cb1b6c4b586df13d61c143b88939089233ec031404d8016013446788bb1186229444b84530ede00da026c01f001a174c609858f0eaa1d6c3a9875d0e2a25ac3798993123227ac38589e500ca22f44538443118a226402688630a1e34bc49c81a71842314c16b842880cb304c2c787550e2a27943ae870b130e25ac0238065010a2284449840f01ed01960328890810b304c023856f1515010e05380450116020402a853f0aba01dc21784e70622027c023801f001a010c45e88a7088623141c38dbf14a5010e023801f001a026c02188a1081e021204dc01f001a2f7c44f8085870e02ac1f34043808e007c00685d30952114c529898b0eaa095c12a8715130e27942de804309fa1cd40d2809b010a024204fc4e70622027a05bc43b14a502ce12b8147159d02c627e8d570f721c1462d40ab964e1bda042c4a90b221d4c47f875b12321bd4090838d00f305ec5aa895f06ae14e2022c0b300aa02040538079010a157400f800d0156164c3aa8715130e283c25489e508a61d7c310875311fe061c023853f10ee11d411486f5024205ec1c0838d11321a2c058804505d2336423840b380aa020405380850aba007c00680ab0b261d5438a8987141e12a44f2875d0e162d7c3e384ff09fa265412b81990da602cc43d8153001102ce02a8081014e02142ae801f001a02ac2c987550e2a261c50784a913ca2d7c27e87c704ae13fc0cc86d3132a1d7438580b102a620f2058c16300f102ae08288bc810b002c00f808100aa22ec03c80a7001a002c4678887132a1ddc31080470156058c042884a8157002c44389950ed6230c22988970702190203cc0ab0a7e015404080a700f217cc206800b03ba011c6fd80b118260ed406386170f422204441885310ce1d7427f81750e16257c28f8357065902c6005888710c2324c1a240ab80f2022c55b40798a7e10e42f9807905c6004409b89fd0155021e0058086815714fc03c808b003e02ac072805f0662101a055c53f0116139a03cc53f087217cc03c8282814f022c3f7853f09d2007c30e839d03f2017c07289e3098e060a04fc00b119e221c02d836b1329022e00f850b011601ac2ba86b512a20e74494408b803e003402a808109e2022c04f8689114e0e1c03e409f8016011c46788bb1186229422983871389022e00584f101020154023801f001a022c04f88cf1176221c4618b5f08a6)) (q (ReplayFast.packedGroup 6 0xe044b583950576143c1cb89370de601842598341002221f430d8263007100461568d2f1a1a004405d816880c30e044428635114616dc321832717b9016600480190f4a2254082886910f6163c3a9815f11fe27ac4498b2f0a9a05ac65782d51a5e02b4446402d854a052a011c05112c2123c01680f102921d0415c85950531004e23583bd0025005601f8381072a0aec1cb893700d227ac47f801508c2008c02c88a3068213dc0b0843f12c101664f58381081e0ab46978a390022250432180d50152147c326855f01c1008e46088a1068213dc2078d2f106e031200ac03f0a1e11ac00a851911821e7c00883410a76008a01cc09104be004e3cf81f6801f016468b824301d6037a000c061001e0004283800d011e16dc01c802f00aa010c045841300260e040c2809b0ef900e62db8e6d0132226c45f88790702164c0848a990ea61d7c37188e911fe0c4c31082bd08a6014407188c7003a0d74125803881371bcc0588d328133157420985b30b261d4c4b180e71c2a0e0424180c106a5023e01b800f09762684445400f801e018600084d103a9003e007802f006e16d4021810d008a114c04580bf001a015404f80610bbe06143bf877d0f061e141c183850d261a74385862109122fe40908c2102f608b4331867f0056047c11f81aa80c3003c0178001006e16d4021810d008a114c04580bf001a015404f8507081a107420f80991bbe04dc03081b1011e1a7c35787070efe038c13d85b508a607b40fb86470cc219f409682bd156a0e1424980ef00de091c34881b50e2a25ac23783b311fa18f2047c6930c8a124c244401b811e07b432385930eaa25ac07284a9076604b43db81e3172d003e000855d001a16ec00787c5113622fc43c81090b261d543a9875f12d623fc310810d118e12ec445808f0912391c0bd80e301362f3400d40e3828e093414a401b8036166400a409b88a60efc2c1872b002a256c15e8502801f000425d800d0aba043407185bb0216161c2da886711021e84441859318ca12a43a9875d0ebe24044b1870b0c4205f43db808f001e178c610853302fe026a007c41d083e003a085c5930ea6258c0008e3d0a0e149c08540e390d2224c092826f0eaa1d4c3af896311fe188443d8d870b6a188c7238a1104f6015c1ac800703da038a086c0010a0e14f4085c18b00ed039e4bf886881c7052434380aa81c31b541bb409d898a0b9c24e409b8922073c4cc400f80da05fc34680aa8003026c00780e7000201140068055010a00f4021809d01c216cc1c0818281c3026c071409d813600f420980e2813304c409d40018136042c04c80e70086003402a8085013e026c01e80e101c60e04209810d0efa1e0c379870b19aa0f9c542804d0222000c01b80a70e76022c0c684f7013a0002088c0550702104c3be86f307ce33543bf89ed013e016c5ba8c5305561912086c0e7007a026c07184130bc200da04cc0e7010a00f429480450a6214bc2938043001a015404d86eb01c2038c1c0841302261dfc3be878313da1bcc38583e7150a0c4402684e709de23ec088810d00160734056809900b5044e071897f0115042e25f81ae81cf25b401e809b01ce026c01e80e30026219a079c9970f51039e4bf80e38dd604dc0988c6916f903260b580ac818b308463e812c815f00dc0ea833f097e032405340ad85ce128a055c299037a0a5204cc69301161914497845708aa0332049c59507de15a2048c38111c61d7c310875512d601a40dc823d052a03f454c406987022f3202cc2651999013e165845c808305cc48d81208077112c224834106ea05fa008c147143100360088c69080602b400640398eaa1d4c3af869d12c623fc4f5862113020a4c3e288bf10f2222c4548109021616dc120838701ce23a40d98068801b0044634840301260c8c124800d007200644db811300b2170c65c803b0b2612cc3a989eb009e010202cc0590b261d4c3ae875f11fe27ac4da862101a20a4c14a820d0292050c0a38c4d1076210441e806909660e1c2db88e880b32b9c424404f84c6064201dce03110900e60088c69001a013c04d81130a3a04a425d85930ea6258c47f8981109e21e44458a4f1151004600280af009e1714202814d02ce2cdc099800d007201dc02c829d058603cc09e80c5075226dc01d8091168e139c0d481c9035a0c6c1598227002202ac08a88ed007e165c3aa87530eba1a7447f89eb136a1c2c07185f101a20d040c885b7165e098c52680f10132091a0c8c83d055a21f20afc4530b6e057a01cc0af009e1714202814d02ce100c099800d01420e7c03b8191136e2e3c0cd80f300b200fc4bc80c50b2e23fc3ae89b501a2393407185f117c200ec22985b709ce0acc3ff80391a3e057e131815e833715341708305168e128c26681cc832302bc0278077073e0e8c05081670266003404d813d07860b7c25d819d0336064401c8577061506764d088be833704242548b35108d064625d85910ea61d744b189b51302277c427414f829e13ba057ccbb015e0eac1618076829703c4114413d8266052c59b8405009e026c0c8814d018a0a14079813c832315045d38b47063606b40084083910a380c04140e3836e2212056c0ad03210036002800d009e026c00c808b009a0df402c805a801b013c04589b70a0e00bc00680e30266171c4bf80a70efe) (ReplayFast.packedGroup 6 0x1d5438a89e50ea623fc4b1875b123202bc1288253003a231c43c803d08a61574010802300ea06940e7838d0e6a01e200ec01d082601ca000c00111061e8444588810aba0042005c04d00d5000e001800a80ef114c74280770ed502c603280408027261c3ab80570025003e01a80b117210036006800e80a7003402940d5801a2702000c00114e5007e000801e819b000450740cb800211d203ec00100f9001e00680068193003407f40c5801a0c4a061c00d054500ae006802a8183003458a40bd801a088a05cc00d0a3502de00082e8816300041a640af801a262a055c0010ac102a60068e3c814b0004065404980020122051c0010235028600089f68137003441740998002040204bc001184d02560068ade8127003474540918002375a047c0010171021e00080b68107000470b40818002356203fc00d050101ee00689a680ef00343204075801a1bd2038c00d172501a60068b7880cb00344b3406380021f02030c00d0bb9016e00683e680b300040404051800221da027c00100c90136000806280970004426404780022262020c001119500ee00088c48073000446940358002229a018c00d048100b600088bc805300342de402580022222011cb7b02fa0362010c00d09fa2b5a00ac00d0029004600684a90b221d4c4b1875b123200443aa8e7708a61c544c380210ebe1884011811d04e639e40a080aa8047003425485230025008600684ff0b7e0704235401d801a12a42c8875312c61d6c48c8755003a094c4c5401d801a261c36884a908a610c473b85e906d234a200bc00d09f22b5a00ac4131671004e00681968023003429a81e8801b0004023400b80161334173812f0401002e07d807119c201d409580dc8003000400c800d002201540058381011600dc1318013008a00240ea8085094a0054053890f02ea083c348869512d6264c1ca818f056e009200ac00b09b20752009c00b00021434009400b80020064006801100aa010c00a83af0702027c0458017008a114c0048085007e00dc2db82630c7e2ad432286f50c82021c4898919057a0aec34f86af0e0e1ba436d81730a1e0d041cb81e700da07dc07480a1003a1b2434181b900160b6c0da813f13a63654496401d8116027c02680a301e21e2200bc0110116000400c800d00aa010c00a8381013e00242a68085006e16dc1318dc7014e036c10782e7015a0e9c0b581cd062213a42788dbd16b2103421c83e703ba1bdc37c86fd0cee2c743108d2d02890056008805b0002006400680550702027c04580cf1512013400a80370b6e098c004850d010a004c02284eb067e02bc05384cf0d221a5c5ed845b12d61bcc385824b006215cc66a40158022000400c800d00aa022c0678043002a029c004808501b6005c02281750702027c020801d09ee00ec38386df0cee0e5423381a0803b0114020805b02f205d4229820f07022a2438f852b020600744ae80bd019a07b40ac862502b9007602d804502f2114c1c0809f0186133c37a864100fe2ad4383826d0cea1c4c05d82bd184210a200bc011002a029c0008009010a083c0218019001a015402d80cf01160e0404f854d006e16dc13181bf0d5e1bdc3838d1701c628dc4e083e71472092c1a780eb064a04b40b8855b0f110056008804300b6000400c800d00aa0e0404580cf002a01142298009010a00dc2db802115190056000854d11da0b8403b40118002004422f80190012143400980150702005c0ea84a50b1e1d543ad87530de62c744c988ff02a61b8c15b856718360c440ab81650ec601dc14e82b3003a16dc1f383ed0dea103404b84a100f606542938ca3022e116c0aa8b2f10e1007643388831a36214a00bc001003200541c080110a1a004c22f81d5094a163c3aa87530eba1bcc47f89eb0e16054c37182b70ace306c18881651c6234bc6868a39081e286414f8119012a0cac1f383e901fa0b042db80ed0cce1b0200ac00d0002004428680130012225444988dd0ea623fc0ea887b14da136473e40138a9a023427481cd155d004600080090032003400887b11172224443785c31102164c1c085b70eaa1d4c3ae80290dea25ac47f870b00a20e54114850f068200b41518155009d0046000800d00b2000400480190702164c3aa875b0ea61d744b586f3132627ac3858069126e0e541cb82bb0022041c43385b70626004c00a8bc910e1005600c88670b6e153417383a7195e23b4188816b10a20fb46968572802716044358a911842190c01a4011800200641c080090b261d544b5839505761d74385850f072e24dc034875f0c421d4c47f875b1232264c58e86f30d3a174c2dd8011075e004c01f80150682005c229817302c200e40fb81df13a6008c2db86610d9a149c13080f90be6103409a4017857623fc1c088830b6e2cbc526826301c60c4c00780950496007200ac885118216dc545401380020064287838112d60e5c1ca893700d21c5400485d30902153400a84b30682005c01c846108c61e7c00981ed0a76029404940178a9a00642db8dc5015a13340b581cd10a608a45a38a8f1a5a09ac07a801680730e0437a4015910a032459740118b261d74385850f07021d544b58395126e1d7c310875313d623fc3ad8919163a1c5400884810952114c00a803902de057c43e840f1a1a02ec0ad804a807322142db80828023))) (q (q (ReplayFast.packedGroup 5 0x1c031803b004a010402584ad0b2e1d543ae875f12d61c2c31080b70022011c1c0850f0e820d04228832b05350046003800500020074025803b008212b42cb875313d623fc00c801100a202841568181006900460038001003a0094020803b00c60064016815f00a1001e00080190022001c2c9875512d6261c01484f1002a05940094015803a000400c80050b261d544c3802909e21f1c3a988ff002a013400d8017011202ac06b890f04c2029200bc5930eaa261c04b80671521001e0088593000e1d52008c01d0041001e0008019000a00744c386f316be1f1c27881c503f601742c987530eba23fc4f589b50e1600440688757000e13e41a08199002e0e1c2078d2f01aa049c02d8e43054e116c2b9401790d609dc6a740078c6a228c4398afd109100160038005067e021a002c007000200640028047070201f2003c01d009a00ac01180010032251c00a872d0eaa1d4c3ae896b130e1bcc47f89eb0e1600a427887630f8e12b400b8033000e38c403380d5024e017c629845902ed00ce1eb808901ae00ca015c023003a031c013c755130e024a009c47d056e26540094023803a0cfc010c03f143e012200ec009000100564b880cc8027328443d40118322219a000c011007600e404180b10022000426980868023004401e80a3002212ec0008065110a21cc50f84b110be06244858848802339c400880150962004c00dcc6110a5005600080590b221d4c4b180a90a4e1d544c3802909e213440c9801389a60002008cc611105001e07987a480030004003803b004a00e401684a90b221d4c4b18091177d000600080070076009401c802d008e12a42c787530ebe258c310827b00ae02f404180e30035001e00981870b261d544c385091bf212a44c380291bf213cc284871513ca004471b4001875e001c0008013818e304c3aa875b0ea626b438a891912c62794009801d1106219c44588531102109c3588069002a17a2009cc13018e1d5438a89e50ea623fc3ad8919130e008c00988c710f205b443280f708a600843ab86b1154e243c0cc835704ed004e60980c70eaa1c544f2875311fe258c3ad8919002622dc42d802710dd004e4c386d1002621c403980210eae015c060841d01a5004e4c386d10025008e60980c70eaa1c544f2875312c61d6c48c888310ce222c42988810d6201a405e85e904ae02ba003c0630076009401c802d00a2020c254845300a616443aa87530d3a258c47f898100c201ec02b806f17f201b40ef8007016a1a0c33280c3005606d44ad4001830e000450f8163004612a4647402390de242c422401d8b221d4c4b1801d117e1d2c437401d8b22) (ReplayFast.packedGroup 4 0x440028001008a00bc05f852914b100560068005000202cc00984d905a2236a009c00d000200140088009011e006402184f3007e022c02280371d0a093c13181cb00ee1dc43b9876b012a1b7454f8b1d0d3624b4147803102a208da008c00d00020212007cca10dbe1dc4014400d8002007a004c001013d0016027800180020014003800e800b003c00c8005004a018c0008481005a014400480410132238c3aa875b0ea61d7c34e8b1d11fe27ac3108011006a0e1c05c80c508aa02040658a4d02d6003405d8caf049a156c11682d507de1e7c2108b72802300240008011001d0026004800f800a00e40008015097e004c0288083001e0b9c638849f0a4e05ac04d4013800a000400a8039004a01444b68013002d00560028015008200b4471875311fe258c01c80250002014447b806f0a4e05ac0568017942200d200ac0050072009400085930ea6258c47f8977177e149c048809d02d60202003c019097e15340878b81155e12641ce82e505c2053a002c001000a12fc09c8001000a02342788006802712fc00187f6802301344e44005800a164a003c5930eaa261c0144005804e002400084c5000a164c3aa8987005213c43a98963000e1d7c31084bb00b2000429e857b040a2eba003c88b1c7601c2002c35d000300740008019000a)) (q (ReplayFast.packedGroup 2 0x29c134824f0191000e0028001002600dc01487710d26003c00080030a9a022c2668a1480070014000808b005e004c5138001005e0014000800f0006004c01b80cf1481004e0088005001e000427884f3011a010a007c00d0002001405980050002004c00a805509b2266c46d84f1056e005c0078018802f) (q (ReplayFast.packedGroup 1 0x140048001006e000c053802f011609e424b86af0d5a1aac349898712c601ec03f81228017004c006800b001d004e0088005000200dc01780430006) (ReplayFast.packedGroup 0 0x3c00580070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470634 : (runProg 6 (evenMask 217) (s2470634,get4 s2470634 0) p2470634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h58 h59 h64 h89 h90 h100 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2470634 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3977,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u71 Z1155 71),Z2365,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4083 u93 93),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1553,Z2594,Z3522⟩,⟨(R u6 Z650 6),(R u100 Z1840 100),(R Z2776 u53 53),Z3756⟩,⟨Z931,(R u57 Z2070 57),Z2910,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4001,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u90 (R u89 Z1301 89) 90),Z2393,Z3339⟩,⟨⟨Z421,Z4126,Z421,Z421⟩,(R u1 Z1647 1),(R Z2645 u123 123),Z3596⟩,⟨(R u7 Z700 7),(R Z1900 u69 69),Z2796,Z3786⟩,⟨Z1000,Z2158,(R (R Z3099 u122 122) u123 123),(R Z3911 u93 93)⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,(R Z1450 u25 25),(R Z2431 u112 112),Z3388⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,(R Z1716 u36 36),Z2677,Z3641⟩,⟨(R u32 Z745 32),(R u70 Z1950 70),(R u117 Z2835 117),Z3830⟩,⟨(R u6 Z1074 6),Z2203,(R (R (R Z3181 u46 46) u58 58) u64 64),Z3935⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4045,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1534,Z2547,Z3443⟩,⟨Z579,(R u100 Z1775 100),(R u100 Z2693 100),Z3712⟩,⟨(R Z870 u26 26),(R u71 Z1994 71),Z2863,Z3866⟩,⟨(R u7 Z1116 7),(R u100 Z2269 100),(R Z3235 u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3981,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1172 32),(R Z2379 u112 112),Z3319⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4088 u93 93),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1584 u93 93) u96 96),(R Z2615 u59 59),Z3546⟩,⟨(R u70 Z668 70),(R u100 Z1848 100),(R u117 Z2782 117),Z3761⟩,⟨Z952,(R u57 Z2078 57),(R u57 Z2926 57),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2398,Z3353⟩,⟨⟨(R Z442 u26 26),Z4131,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u1 Z1656 1),Z2649,Z3613⟩,⟨(R u71 Z714 71),(R u6 Z1915 6),Z2811,Z3792⟩,⟨Z1004,(R (R Z2167 u105 105) u122 122),(R Z3103 u123 123),Z3919⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4028,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1481,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3413⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z4162,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,Z1725,(R u100 Z2681 100),Z3651⟩,⟨(R u48 (R u32 Z758 32) 48),(R u7 Z1965 7),Z2839,Z3837⟩,⟨(R u70 Z1089 70),(R (R Z2220 u105 105) u123 123),Z3204,Z3939⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4066 u91 91),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u32 Z1538 32),(R Z2562 u58 58),Z3488⟩,⟨Z596,Z1786,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3718⟩,⟨(R Z894 u81 81),(R u71 Z2002 71),(R Z2881 u64 64),Z3871⟩,⟨(R u7 Z1127 7),(R Z2298 u46 46),Z3246,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3987 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1186,(R u48 Z2384 48),Z3324⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4116,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1601 32),(R Z2619 u59 59),Z3574⟩,⟨(R u70 Z677 70),Z1852,(R u117 Z2786 117),Z3773⟩,⟨(R Z975 u28 28),Z2086,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z1415 90),Z2420,Z3375⟩,⟨⟨(R Z469 u73 73),Z4137,(R Z469 u73 73),(R Z469 u73 73)⟩,(R u65 Z1673 65),Z2656,Z3617⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),Z2815,Z3817⟩,⟨Z1057,Z2183,(R u57 Z3112 57),Z3925⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4033 u91 91),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1490,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3422⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4166,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u100 Z1733 100),(R u100 Z2685 100),Z3689⟩,⟨(R u1 Z798 1),(R u7 Z1973 7),(R u117 Z2845 117),Z3854⟩,⟨(R u70 Z1097 70),Z2252,(R (R Z3209 u122 122) u125 125),Z3943⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4071 u91 91),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1543 32),(R Z2567 u58 58),Z3505⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R u100 Z1830 100),Z2753,Z3724⟩,⟨Z903,Z2011,Z2890,Z3876⟩,⟨(R u71 Z1139 71),(R (R Z2323 u105 105) u125 125),(R (R Z3260 u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3995,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1213 u96 96),(R u48 Z2388 48),Z3331⟩,⟨⟨(R u1 Z379 1),Z4121,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2641 u113 113) u123 123),Z3579⟩,⟨(R u7 Z691 7),(R u117 Z1886 117),Z2791,Z3780⟩,⟨Z988,(R (R Z2141 u44 44) u58 58),Z3095,Z3905⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R (R Z1426 u91 91) u96 96),Z2425,Z3382⟩,⟨⟨Z484,Z4149,Z484,Z484⟩,Z1698,Z2665,Z3623⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),(R Z2830 u53 53),Z3826⟩,⟨(R u6 Z1067 6),(R (R Z2193 u44 44) u59 59),(R Z3129 u53 53),Z3931⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4039,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1506 u26 26),(R u57 Z2502 57),Z3434⟩,⟨Z575,Z1763,(R u100 Z2689 100),Z3706⟩,⟨Z849,(R u7 Z1978 7),Z2850,Z3861⟩,⟨(R u70 Z1103 70),Z2259,Z3231,(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4076 u91 91),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1547,(R (R Z2589 u113 113) u122 122),Z3512⟩,⟨(R u6 Z638 6),(R u100 Z1835 100),Z2767,Z3738⟩,⟨Z911,(R u100 Z2043 100),Z2906,Z3880⟩,⟨(R u71 Z1148 71),Z2360,Z3295,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3978,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1156 71),Z2372,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z315,(R Z4084 u93 93),Z315,Z315⟩,(R (R (R Z1581 u91 91) u93 93) u96 96),Z2600,Z3524⟩,⟨(R u70 Z661 70),(R u100 Z1841 100),(R Z2777 u53 53),Z3758⟩,⟨(R (R Z945 u81 81) u91 91),(R u57 Z2072 57),Z2911,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4002,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u90 (R u89 Z1303 89) 90),Z2394,Z3341⟩,⟨⟨Z425,Z4128,Z425,Z425⟩,(R u1 Z1649 1),(R (R Z2646 u113 113) u123 123),Z3599⟩,⟨(R u7 Z701 7),Z1905,Z2797,Z3787⟩,⟨Z1001,Z2161,(R (R Z3100 u122 122) u123 123),(R Z3912 u93 93)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4023,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1451 u25 25),(R Z2432 u112 112),Z3390⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z4155,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R u100 Z1721 100),Z2678,Z3642⟩,⟨(R u48 (R u32 Z749 32) 48),(R u70 Z1951 70),(R u117 Z2836 117),Z3831⟩,⟨(R u6 Z1076 6),Z2214,(R (R (R Z3184 u46 46) u58 58) u64 64),Z3936⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4046,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1535 32),Z2551,Z3445⟩,⟨Z580,(R u100 Z1777 100),Z2695,Z3713⟩,⟨(R u90 Z882 90),(R u71 Z1997 71),Z2869,Z3867⟩,⟨(R u7 Z1118 7),(R Z2272 u112 112),(R (R Z3236 u59 59) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3982,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u32 Z1174 32),(R Z2381 u112 112),Z3320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4089 u93 93),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1586 u91 91) u93 93),(R Z2616 u59 59),Z3547⟩,⟨(R u70 Z670 70),(R u100 Z1849 100),(R u117 Z2783 117),Z3762⟩,⟨Z954,(R u57 Z2080 57),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2399,Z3359⟩,⟨⟨(R u90 Z459 90),Z4133,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u1 Z1659 1),Z2651,Z3614⟩,⟨(R u71 Z717 71),(R u6 Z1918 6),Z2812,Z3810⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2168 u105 105) u122 122),(R Z3104 u122 122),Z3920⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4029,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1483 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3415⟩,⟨⟨Z527,Z4163,Z527,Z527⟩,Z1727,Z2682,Z3661⟩,⟨(R (R Z789 u96 96) u112 112),(R u7 Z1967 7),Z2841,Z3839⟩,⟨(R u70 Z1091 70),(R Z2221 u123 123),(R (R Z3205 u122 122) u125 125),Z3940⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4067 u91 91),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1539 32),(R Z2563 u58 58),Z3489⟩,⟨Z599,Z1798,(R (R u117 Z2750 117) u125 125),Z3719⟩,⟨Z898,(R u71 Z2003 71),(R Z2884 u64 64),Z3873⟩,⟨(R u7 Z1129 7),(R Z2299 u46 46),Z3257,Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z3988 u93 93),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1190,(R u48 Z2385 48),Z3325⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4117,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2620 u59 59),Z3575⟩,⟨(R u70 Z679 70),Z1854,(R u117 Z2787 117),Z3775⟩,⟨(R Z976 u28 28),Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u90 Z1416 90),Z2421,Z3376⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,(R u65 Z1679 65),Z2658,Z3618⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),Z2823,Z3823⟩,⟨(R u6 Z1060 6),Z2185,(R u57 Z3117 57),Z3926⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4034 u93 93),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1491,(R u57 Z2490 57),Z3425⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4167,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1744,Z2686,Z3690⟩,⟨(R u1 Z804 1),(R u7 Z1974 7),(R u117 Z2846 117),Z3858⟩,⟨(R u70 Z1099 70),Z2253,Z3211,Z3944⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4073 u91 91),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1544 32),Z2579,Z3508⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),(R u100 Z1831 100),Z2764,Z3733⟩,⟨Z905,(R u48 Z2019 48),Z2894,Z3877⟩,⟨(R u71 Z1142 71),(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3996,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u90 (R u89 Z1296 89) 90),(R u48 Z2389 48),Z3333⟩,⟨⟨(R u1 Z383 1),Z4122,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2642 u113 113) u123 123),Z3589⟩,⟨(R u7 Z694 7),(R u117 Z1890 117),Z2792,Z3782⟩,⟨Z991,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3096,Z3906⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4017 u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1431,Z2427,Z3384⟩,⟨⟨Z490,Z4150,Z490,Z490⟩,Z1701,Z2674,Z3629⟩,⟨(R u71 Z732 71),(R u70 Z1946 70),(R Z2832 u53 53),Z3827⟩,⟨(R u6 Z1069 6),(R (R Z2194 u44 44) u59 59),Z3158,Z3932⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4041,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1525 90),(R u57 Z2503 57),Z3437⟩,⟨Z576,(R Z1768 u36 36),(R u100 Z2690 100),Z3707⟩,⟨Z852,(R u71 Z1988 71),Z2857,Z3862⟩,⟨Z1105,(R u100 Z2263 100),(R (R Z3232 u59 59) u64 64),(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4079 u93 93),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1549,(R (R Z2591 u113 113) u122 122),Z3515⟩,⟨(R u6 Z641 6),(R u100 Z1836 100),Z2768,Z3739⟩,⟨Z913,(R u100 Z2049 100),Z2907,Z3881⟩,⟨(R u71 Z1150 71),Z2361,Z3301,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3979,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1163,Z2374,Z3317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4086 u93 93),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1582 u91 91) u93 93) u96 96),Z2607,Z3540⟩,⟨(R u70 Z664 70),(R u100 Z1846 100),(R u117 Z2780 117),Z3759⟩,⟨(R (R Z950 u81 81) u91 91),(R u57 Z2074 57),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4003,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u90 Z1312 90),Z2395,Z3351⟩,⟨⟨Z428,Z4129,Z428,Z428⟩,(R u1 Z1650 1),Z2647,Z3601⟩,⟨(R u7 Z704 7),(R u6 Z1909 6),Z2805,Z3789⟩,⟨Z1002,(R (R Z2164 u105 105) u122 122),(R (R Z3101 u122 122) u123 123),Z3917⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4025,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1453 u25 25),(R Z2433 u112 112),Z3410⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z4156,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u100 Z1722 100),(R u100 Z2679 100),Z3644⟩,⟨(R u32 Z751 32),Z1952,Z2837,Z3833⟩,⟨(R u6 Z1077 6),(R (R Z2217 u105 105) u123 123),Z3198,Z3937⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4047,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1536 32),Z2553,Z3446⟩,⟨Z586,(R u100 Z1778 100),(R u117 Z2729 117),Z3715⟩,⟨(R u90 Z886 90),(R u71 Z1999 71),Z2875,Z3868⟩,⟨(R u7 Z1120 7),Z2276,(R Z3237 u59 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3985 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1178 32),Z2382,Z3321⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4113,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1589 32),Z2617,Z3550⟩,⟨(R u70 Z674 70),(R u100 Z1850 100),(R u117 Z2784 117),Z3763⟩,⟨Z958,(R u57 Z2081 57),Z3052,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2408,Z3372⟩,⟨⟨(R u90 Z463 90),Z4134,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1661,Z2652,Z3615⟩,⟨(R u71 Z720 71),(R u6 Z1921 6),Z2813,Z3811⟩,⟨(R u117 Z1034 117),(R Z2169 u122 122),(R u57 Z3106 57),Z3921⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4030,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1484 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3417⟩,⟨⟨Z528,Z4164,Z528,Z528⟩,(R u100 Z1730 100),(R u100 Z2683 100),Z3663⟩,⟨(R (R Z791 u96 96) u112 112),(R u7 Z1968 7),(R u117 Z2843 117),Z3840⟩,⟨(R u70 Z1093 70),(R (R Z2222 u105 105) u123 123),(R (R Z3206 u122 122) u125 125),Z3941⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4068 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1540 32),(R Z2565 u58 58),Z3491⟩,⟨(R Z601 u5 5),(R u100 Z1827 100),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3721⟩,⟨Z900,(R u71 Z2004 71),(R Z2885 u64 64),Z3874⟩,⟨(R u7 Z1130 7),(R Z2301 u46 46),(R (R Z3258 u123 123) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,Z1202,(R u48 Z2386 48),Z3327⟩,⟨⟨(R u1 Z370 1),Z4119,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2626,Z3577⟩,⟨Z686,(R (R Z1875 u5 5) u53 53),(R u117 Z2788 117),Z3776⟩,⟨(R Z977 u28 28),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4013,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z1417 90),Z2422,Z3378⟩,⟨⟨Z477,Z4139,Z477,Z477⟩,(R (R Z1687 u105 105) u113 113),Z2660,Z3619⟩,⟨(R u71 Z727 71),(R u70 Z1940 70),Z2824,Z3824⟩,⟨(R u6 Z1063 6),Z2188,(R u57 Z3118 57),Z3927⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4037,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1496 32),(R u57 Z2496 57),Z3432⟩,⟨(R (R Z553 u28 28) u44 44),Z1746,(R u100 Z2687 100),Z3692⟩,⟨(R u1 Z808 1),(R u7 Z1976 7),(R u117 Z2847 117),Z3859⟩,⟨(R u70 Z1100 70),(R u100 Z2257 100),Z3225,Z3945⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4074 u91 91),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1545,Z2583,Z3509⟩,⟨Z633,(R u100 Z1833 100),Z2765,Z3735⟩,⟨Z907,(R u48 Z2025 48),Z2896,Z3878⟩,⟨(R u71 Z1144 71),(R (R Z2327 u105 105) u125 125),Z3291,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3997,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u90 (R u89 Z1298 89) 90),(R u48 Z2390 48),Z3335⟩,⟨⟨(R u1 Z386 1),Z4123,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1640,(R Z2643 u113 113),Z3591⟩,⟨(R u7 Z695 7),(R u117 Z1892 117),Z2793,Z3783⟩,⟨Z998,Z2154,Z3097,(R Z3909 u91 91)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4018 u93 93),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1437,(R Z2429 u112 112),Z3385⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,Z1710,Z2675,Z3632⟩,⟨Z735,(R u70 Z1947 70),(R u117 Z2833 117),Z3828⟩,⟨(R u6 Z1071 6),(R (R Z2195 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3933⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4042,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u90 Z1526 90),(R Z2511 u53 53),Z3439⟩,⟨Z577,(R Z1769 u36 36),Z2691,Z3708⟩,⟨Z858,(R u71 Z1991 71),Z2859,Z3863⟩,⟨Z1110,(R u100 Z2264 100),(R (R Z3233 u59 59) u64 64),(R Z3951 u93 93)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4080 u93 93),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1550,(R (R Z2592 u113 113) u122 122),Z3519⟩,⟨(R u6 Z644 6),(R u100 Z1837 100),Z2770,Z3741⟩,⟨Z916,(R Z2061 u112 112),Z2908,Z3882⟩,⟨(R u71 Z1152 71),Z2362,(R (R Z3313 u96 96) u112 112),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1168 32),(R Z2377 u112 112),Z3318⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4087 u93 93),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R Z1583 u91 91) u93 93) u96 96),Z2613,Z3545⟩,⟨(R u70 Z667 70),(R u100 Z1847 100),(R u117 Z2781 117),Z3760⟩,⟨Z951,(R u57 Z2076 57),(R u57 Z2924 57),Z3895⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R (R u90 Z1321 90) u122 122),Z2396,Z3352⟩,⟨⟨Z434,Z4130,Z434,Z434⟩,(R u1 Z1653 1),Z2648,Z3602⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z2806,Z3791⟩,⟨Z1003,(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123),Z3918⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4026,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1454 u25 25),(R u48 Z2444 48),Z3412⟩,⟨⟨(R Z525 u91 91),Z4157,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1724,Z2680,Z3645⟩,⟨(R u48 (R u32 Z755 32) 48),(R u7 Z1962 7),Z2838,Z3835⟩,⟨(R u70 Z1086 70),(R (R Z2219 u105 105) u123 123),Z3200,Z3938⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z4063 u91 91) u93 93),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1537 32),Z2560,Z3449⟩,⟨Z590,(R u100 Z1780 100),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3716⟩,⟨(R u90 Z889 90),(R u71 Z2000 71),(R Z2880 u64 64),Z3870⟩,⟨(R u7 Z1126 7),(R Z2297 u46 46),Z3245,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3986 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1181 32),(R u48 Z2383 48),Z3323⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4114,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1595 32),(R Z2618 u59 59),Z3572⟩,⟨(R u70 Z676 70),(R u100 Z1851 100),(R u117 Z2785 117),Z3764⟩,⟨(R Z973 u28 28),(R u57 Z2083 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1347 u28 28) u59 59),Z2419,Z3373⟩,⟨⟨(R u90 Z466 90),Z4136,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u65 Z1670 65),Z2654,Z3616⟩,⟨(R u71 Z721 71),(R u6 Z1924 6),Z2814,Z3816⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2170,(R u57 Z3111 57),Z3922⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4031,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1485 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3420⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4165,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u100 Z1731 100),Z2684,Z3670⟩,⟨(R u1 Z795 1),(R u7 Z1971 7),(R u117 Z2844 117),Z3841⟩,⟨(R u70 Z1095 70),(R u100 Z2251 100),(R (R Z3207 u122 122) u125 125),Z3942⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4070 u91 91),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1541 32),(R Z2566 u58 58),Z3501⟩,⟨(R Z602 u5 5),(R u100 Z1828 100),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3722⟩,⟨Z902,Z2005,Z2887,Z3875⟩,⟨Z1132,Z2304,(R (R Z3259 u123 123) u125 125),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3994,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1210 u96 96),(R u48 Z2387 48),Z3328⟩,⟨⟨(R u1 Z373 1),Z4120,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u32 Z1611 32) u64 64),Z2627,Z3578⟩,⟨(R u7 Z688 7),(R (R Z1876 u5 5) u53 53),Z2790,Z3778⟩,⟨Z979,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4014,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1421,Z2424,Z3380⟩,⟨⟨Z480,Z4147,Z480,Z480⟩,Z1693,Z2662,Z3620⟩,⟨(R u71 Z729 71),(R u70 Z1941 70),(R Z2829 u53 53),Z3825⟩,⟨(R u6 Z1065 6),(R (R Z2191 u44 44) u59 59),(R u57 Z3124 57),Z3928⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4038,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1497 32),(R u57 Z2497 57),Z3433⟩,⟨Z574,Z1760,Z2688,Z3696⟩,⟨Z845,(R u7 Z1977 7),Z2849,Z3860⟩,⟨(R u70 Z1102 70),(R u100 Z2258 100),Z3226,Z3946⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4075 u91 91),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1546,(R (R Z2588 u113 113) u122 122),Z3510⟩,⟨(R u6 Z635 6),(R u100 Z1834 100),Z2766,Z3737⟩,⟨Z909,(R Z2034 u36 36),Z2902,Z3879⟩,⟨(R u71 Z1146 71),(R (R Z2328 u105 105) u125 125),Z3292,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3998,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u90 (R u89 Z1300 89) 90),(R u48 Z2392 48),Z3337⟩,⟨⟨(R Z391 u25 25),Z4125,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),Z3593⟩,⟨(R u7 Z697 7),(R u117 Z1895 117),Z2794,Z3784⟩,⟨Z999,Z2156,Z3098,(R Z3910 u91 91)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4021,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1449 u25 25),(R Z2430 u112 112),Z3386⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,(R Z1715 u36 36),(R u100 Z2676 100),Z3633⟩,⟨Z739,(R u70 Z1949 70),(R u117 Z2834 117),Z3829⟩,⟨(R u6 Z1073 6),(R Z2196 u59 59),(R (R Z3180 u58 58) u64 64),Z3934⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4044,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1531 u93 93) u96 96),Z2541,Z3441⟩,⟨Z578,(R u100 Z1774 100),(R u100 Z2692 100),Z3710⟩,⟨(R Z866 u26 26),(R u71 Z1993 71),Z2862,Z3864⟩,⟨(R u7 Z1113 7),Z2265,(R (R Z3234 u59 59) u64 64),(R Z3952 u93 93)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4081 u93 93),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1552,(R Z2593 u122 122),Z3521⟩,⟨(R u6 Z647 6),(R u100 Z1839 100),Z2771,Z3754⟩,⟨Z921,(R u57 Z2067 57),Z2909,Z3883⟩,⟨(R u71 Z1153 71),Z2363,(R (R Z3314 u96 96) u112 112),Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470634 ok2470634)
