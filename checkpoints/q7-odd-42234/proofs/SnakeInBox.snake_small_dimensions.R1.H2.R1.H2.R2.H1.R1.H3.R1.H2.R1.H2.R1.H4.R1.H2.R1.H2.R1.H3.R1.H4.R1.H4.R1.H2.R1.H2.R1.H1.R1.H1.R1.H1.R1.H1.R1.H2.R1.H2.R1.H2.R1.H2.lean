import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2161839 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3162491) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 927837191354318982) (lf 14630469639) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 14295916739) (lf 140203773452463)) (node (node (lf 119307817394325) (lf 102265856147496) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665325) (lf 122610245001371) (lf 141304358969569)) (node (node (lf 123708011454623) (lf 136353669906516) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 1153045214162190496) (lf 3342661))) (node (node (node (lf 1122437) (lf 1187973) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 1053955576194228418) (lf 129207851638955)) (node (node (lf 10403111059) (lf 10200743953) (lf 10403111059) (lf 10403111059)) (lf 103366241173652) (lf 118761551708308) (lf 141303419347177)) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 69825498701915) (lf 3195139)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 125908377247941) (lf 1603340847750348836) (lf 3473749))) (node (node (node (lf 110512261243017) (lf 15033171973) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 6375989319) (lf 130307900350637)) (node (node (lf 99516339626131) (lf 14630469649) (lf 99516339626131) (lf 99516339626131)) (lf 4362510377) (lf 8191327264458147414166) (lf 140754200363224)) (node (node (lf 10537361557) (lf 15704997946) (lf 10537361557) (lf 10537361557)) (lf 1144019871287689374) (lf 140202833862871) (lf 3260685)) (node (node (lf 125905424130211) (lf 16108044400) (lf 125905424130211) (lf 125905424130211)) (lf 118210990497987) (lf 131407277777123) (lf 3440993))) (node (node (node (lf 1679517) (lf 10200743943) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 5838659603) (lf 92369177608216) (lf 5838659603) (lf 5838659603)) (lf 103916399583387) (lf 123709622493337) (lf 17181802684)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 1153027620231151792) (lf 53332690051153) (lf 3227941)) (node (lf 56628003266595) (lf 12101424440460528091144) (lf 128108608659625) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3342715) (lf 1204359) (lf 1204359)) (lf 1044931881915957412) (lf 8560262142083443753096) (lf 9150634525732254580904)) (node (node (lf 401425) (lf 15301640199) (lf 401425) (lf 401425)) (lf 12148170915) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 972861642219094152) (lf 123156577386536) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685107357) (lf 122060489179290) (lf 17249018097)) (node (node (lf 7084274890716363292816) (lf 125358687682646) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55531042054213) (lf 15369789603) (lf 3342663))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 14161240211) (lf 12080021521) (lf 14161240211) (lf 14161240211)) (lf 319511) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 15704948788) (lf 120409073901723) (lf 120409073901723)) (lf 8523341883) (lf 53332690001951) (lf 3350935)) (node (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (lf 8412670172895966150788) (lf 130307766132901) (lf 3408215))) (node (node (node (lf 237585) (lf 15435874309) (lf 237585) (lf 237585)) (lf 1433647) (lf 14966989007) (lf 16175177933)) (node (node (lf 117108525703317) (lf 15301640209) (lf 117108525703317) (lf 117108525703317)) (lf 8120606761) (lf 999917328870719638) (lf 140754200363224)) (node (node (lf 12684861589) (lf 109964048269376) (lf 12684861589) (lf 12684861589)) (lf 1581121) (lf 140202699612375) (lf 3211535)) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (lf 127008023060679) (lf 131407277777063) (lf 3375461))) (node (node (node (lf 385041) (lf 12080021511) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 118208171548823) (lf 109961363914776) (lf 118208171548823) (lf 118208171548823)) (lf 102816351084699) (lf 136904298930377) (lf 141304358887647)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 1585320401457250336) (lf 3391797)) (node (lf 127004935774371) (lf 128106595147973) (lf 136904835915977) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 1044931881915941000) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 1450129) (lf 1916935) (lf 1450129) (lf 1450129)) (lf 837768498751226002) (lf 186923151433796) (lf 62129856946225)) (node (node (lf 32437539397651) (lf 131952670539816) (lf 32437539397651) (lf 32437539397651)) (lf 12953559213) (lf 53332555816989) (lf 17248952513)) (node (node (lf 8265006124671490523280) (lf 136353804124246) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 117111478853827) (lf 15772442819) (lf 3457353))) (node (node (node (lf 581639) (lf 12885991488) (lf 581639) (lf 581639)) (lf 7315234853) (lf 15906480331) (lf 62129722662957)) (node (node (lf 46732801122323) (lf 12885426193) (lf 46732801122323) (lf 46732801122323)) (lf 434201) (lf 188022327394326) (lf 9445818463007429755056)) (node (node (lf 981886983818403986) (lf 105565599039546) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 69825364418639) (lf 3514795)) (node (node (lf 55528357404707) (lf 15705342052) (lf 55528357404707) (lf 55528357404707)) (lf 47834058006599) (lf 1062977070778040484) (lf 3539287))) (node (node (node (lf 630813) (lf 16107217008) (lf 630813) (lf 630813)) (lf 4228243499) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 7822122132367603810436) (lf 1916945) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120705049) (lf 123709622509769) (lf 745531)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779502624) (lf 140202699579599) (lf 3326223)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 1071984270166999238) (lf 3506533))) (node (node (node (lf 1433745) (lf 12885426183) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 132506252353741) (lf 140203907735759)) (node (node (lf 963857191810515078) (lf 123155503644696) (lf 963857191810515078) (lf 963857191810515078)) (lf 846779546229620890) (lf 9150593986187843240136) (lf 140754603065534)) (node (node (lf 53328528793629) (lf 139651399532616) (lf 53328528793629) (lf 53328528793629)) (lf 14161584323) (lf 141302345490641) (lf 3359035)) (node (lf 1035920284480454790) (lf 119311039013061) (lf 132506789388489) (lf 3252619)))) (node (node (node (node (lf 73733) (lf 1089543) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 10134659219) (lf 16643981319) (lf 10134659219) (lf 10134659219)) (lf 103915996995733) (lf 119311307530389) (lf 1657386792527724592)) (node (node (lf 10404369013426501156891) (lf 105565196386356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7084401006900703232156) (lf 12839352759550854397980) (lf 141303956119745)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (lf 125908377182403) (lf 59930162274341) (lf 3342673))) (node (node (node (lf 1630343) (lf 14362001413) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 1062963875027697860) (lf 132507057873101)) (node (node (lf 83417800140907063963435012) (lf 14227767313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 991297) (lf 122610110881943) (lf 15168323762)) (node (node (lf 4093911069) (lf 119859250413626) (lf 4093911069) (lf 4093911069)) (lf 140200551866543) (lf 123710025195735) (lf 3227913)) (node (node (lf 55528894341157) (lf 15705358438) (lf 55528894341157) (lf 55528894341157)) (lf 56630687948871) (lf 196819964190790) (lf 3277151))) (node (node (node (lf 1417361) (lf 17046741118) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 1237015) (lf 16643981329) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 119311441666201) (lf 17181802684)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (lf 141300197728433) (lf 9371954918371161194654) (lf 3277083)) (node (lf 1368103) (lf 8486466157489704943750) (lf 1071983720075411622) (lf 3457383))) (node (node (node (lf 1695879) (lf 14227767303) (lf 1695879) (lf 1695879)) (lf 97318524526761) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 119307280507029) (lf 131951596797976) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187765) (lf 9150593986187708924056) (lf 17249067249)) (node (node (lf 53330676293657) (lf 125358553464916) (lf 53330676293657) (lf 53330676293657)) (lf 15235342531) (lf 1153045214564909264) (lf 3522881)) (node (lf 26940786663433) (lf 128106595131529) (lf 128108474212521) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 8560226109437932765320) (lf 9150666052579048063176)) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 14295916691) (lf 9372026984762366017742)) (node (node (lf 119307280490633) (lf 105564391079976) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 120410684874907) (lf 141304358969537)) (node (node (lf 106113677893785) (lf 139652204838996) (lf 106113677893785) (lf 106113677893785)) (lf 55531042021443) (lf 15504023779) (lf 3162439))) (node (node (node (lf 1220741) (lf 10201636888) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 12013723795) (lf 10201735192) (lf 12013723795) (lf 12013723795)) (lf 99517749035156) (lf 972894631594852500) (lf 132507057856721)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956063) (lf 53332690034719) (lf 3219847)) (node (node (lf 12013854883) (lf 125359358771296) (lf 12013854883) (lf 12013854883)) (lf 7822338331541218279556) (lf 128108474425541) (lf 3490133))) (node (node (node (lf 6198790635083801870468) (lf 15033475168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 7449862223) (lf 15906726093)) (node (node (lf 117108525670547) (lf 14630920282) (lf 117108525670547) (lf 117108525670547)) (lf 4362510361) (lf 999917878962176150) (lf 17181909224)) (node (node (lf 12684861595) (lf 131953878499386) (lf 12684861595) (lf 12684861595)) (lf 9371810785588751483038) (lf 140202833862863) (lf 3293453)) (node (node (lf 99517413499043) (lf 16644915320) (lf 99517413499043) (lf 99517413499043)) (lf 127007083520195) (lf 128108608643271) (lf 3473761))) (node (node (node (lf 1679533) (lf 10201653272) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 62127843418185) (lf 13503584176538181550126)) (node (node (lf 5838725143) (lf 98966247473176) (lf 5838725143) (lf 5838725143)) (lf 105015911276715) (lf 136903762026697) (lf 2089087)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (lf 1153027620231151776) (lf 53332555735073) (lf 3178801)) (node (lf 6912532515) (lf 1477220814650114056) (lf 136905372803303) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 113813212455107) (lf 9150666052579047833768)) (node (node (lf 663569) (lf 15301927012) (lf 663569) (lf 663569)) (lf 12148170899) (lf 14698569923) (lf 9372026984762097385646)) (node (node (lf 972865490711134344) (lf 125355600674856) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557138605) (lf 120410617757850) (lf 17249018081)) (node (node (lf 8264866511433774596240) (lf 126458199326806) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042086981) (lf 15772475619) (lf 3375433))) (node (node (node (lf 73735) (lf 12482723845) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 7748434236364146507923) (lf 12080783412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463366166) (lf 188022797295686) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 131953475846196) (lf 120409073868947) (lf 120409073868947)) (lf 8523341871) (lf 69825498701903) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8412670172896167501956) (lf 128108474179749) (lf 3424599))) (node (node (node (lf 368657) (lf 15436128358) (lf 368657) (lf 368657)) (lf 3288719399) (lf 16040730831) (lf 16175177901)) (node (node (lf 117110136316053) (lf 15302008932) (lf 117110136316053) (lf 117110136316053)) (lf 8120606745) (lf 119311441764553) (lf 140754200363224)) (node (node (lf 846764701413228692) (lf 116561118134336) (lf 846764701413228692) (lf 846764701413228692)) (lf 4362592305) (lf 122610245099679) (lf 3244303)) (node (node (lf 125905692598437) (lf 139654620758136) (lf 125905692598437) (lf 125905692598437)) (lf 127007486173379) (lf 128108608413863) (lf 3391845))) (node (node (node (lf 647185) (lf 12080701492) (lf 647185) (lf 647185)) (lf 1450033) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844221098) (lf 123709622395033) (lf 141304358756543)) (node (node (lf 14966841503) (lf 15705112648) (lf 14966841503) (lf 14966841503)) (lf 4765294659) (lf 1585320401323032608) (lf 3522869)) (node (lf 127005338443943) (lf 128107132035271) (lf 136904835915945) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 129206375243971) (lf 131407546245291)) (node (node (lf 1712273) (lf 1917063) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 186923151433748) (lf 1657386792662171728)) (node (node (lf 50031738724379) (lf 136350717116456) (lf 50031738724379) (lf 50031738724379)) (lf 12953559197) (lf 53332555767885) (lf 17248821441)) (node (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (lf 125907571876035) (lf 15772442787) (lf 3490121))) (node (node (node (lf 1122439) (lf 13422362629) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 14027432133) (lf 1639371844329504812)) (node (node (lf 46731190542357) (lf 12886089792) (lf 46731190542357) (lf 46731190542357)) (lf 991285) (lf 1540282755446259734) (lf 1859795)) (node (node (lf 981886983952621714) (lf 109963645616186) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117051) (lf 69825364418591) (lf 3547567)) (node (node (lf 55528894275619) (lf 131956697071716) (lf 55528894275619) (lf 55528894275619)) (lf 56630151028807) (lf 1044961022799544484) (lf 3277149))) (node (node (node (lf 630829) (lf 16643981317) (lf 630829) (lf 630829)) (lf 7449468967) (lf 14966972615) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 1917073) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8120508441) (lf 136904298930391) (lf 207816154103866)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 141300197744829) (lf 140202699579551) (lf 3391763)) (node (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 1071984270166999206) (lf 3359079))) (node (node (node (lf 1695889) (lf 12886007872) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 855786745484361882) (lf 8265118743802991411352) (lf 140754602934462)) (node (node (lf 53330676293663) (lf 117661971955796) (lf 53330676293663) (lf 53330676293663)) (lf 15235326147) (lf 141302345490593) (lf 3391803)) (node (lf 1035923583082487942) (lf 128107132035269) (lf 132506789388457) (lf 3375481)))) (node (node (node (node (lf 172037) (lf 1106053) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 129207314800843) (lf 131407411962059)) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 1826911) (lf 9482770504547611443392)) (node (node (lf 11476967587) (lf 15705260122) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 195720318328900) (lf 3375445))) (node (node (node (lf 1122313) (lf 14362386518) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 1695823) (lf 132507057873069)) (node (node (lf 86321931657363) (lf 14228267092) (lf 86321931657363) (lf 86321931657363)) (lf 335897) (lf 118211661586583) (lf 2039929)) (node (node (lf 6241394717) (lf 123157785346106) (lf 6241394717) (lf 6241394717)) (lf 140200551866527) (lf 123710025195727) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 131956831289446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 98530627489893313900199942) (lf 196819964190758) (lf 3318163))) (node (node (node (lf 1679505) (lf 1187847) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 1712209) (lf 69826572574799)) (node (node (lf 5838675991) (lf 16644186232) (lf 5838675991) (lf 5838675991)) (lf 105016045559963) (lf 136903762043033) (lf 2097340)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (lf 141300197728417) (lf 9371954918371161129118) (lf 3522847)) (node (lf 56627600613411) (lf 1646665) (lf 132506789404901) (lf 3506535))) (node (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 8855446076609906933904) (lf 140203773485263)) (node (node (lf 119307817394327) (lf 136349643374616) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187757) (lf 1794139) (lf 17249067233)) (node (node (lf 87045020344130017658339344) (lf 126458065109076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14161633475) (lf 1013431976446263456) (lf 3547567)) (node (lf 97318121824421) (lf 128107668971721) (lf 136905372803273) (lf 3473785))))) (node (node (node (node (node (lf 1335429) (lf 3195259) (lf 1335429) (lf 1335429)) (lf 128104447385737) (lf 8560262138234951729288) (lf 9150666052579048063144)) (node (node (lf 139273) (lf 15033171975) (lf 139273) (lf 139273)) (lf 8855301943827363070096) (lf 14698602707) (lf 9372026984762366017710)) (node (node (lf 720660063086346376) (lf 109962437656616) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107381) (lf 122060489244874) (lf 141304358904001)) (node (node (lf 123705863938201) (lf 119861129461846) (lf 123705863938201) (lf 123705863938201)) (lf 46734412161093) (lf 15772459235) (lf 3211591))) (node (node (node (lf 1351813) (lf 11275378728) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 6241787981) (lf 1071986469458690218)) (node (node (lf 14161207443) (lf 11274616849) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 117112082825364) (lf 141303419347153)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (lf 4228341807) (lf 53332690001999) (lf 3227907)) (node (node (lf 15235080355) (lf 126458870415456) (lf 15235080355) (lf 15235080355)) (lf 8412634141899923931268) (lf 130307497681093) (lf 3539285))) (node (node (node (lf 7379382255801213173892) (lf 15301640197) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 14027448523) (lf 15906726061)) (node (node (lf 117110136283283) (lf 15033171985) (lf 117110136283283) (lf 117110136283283)) (lf 8120705077) (lf 972895731106496662) (lf 17181909208)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 1144019871287591070) (lf 140202833862815) (lf 3326221)) (node (node (lf 125905692565667) (lf 17047568510) (lf 125905692565667) (lf 125905692565667)) (lf 118211393167559) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 918828892453732484) (lf 11274616839) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 87421443301523) (lf 102264782405656) (lf 87421443301523) (lf 87421443301523)) (lf 105015911276699) (lf 119311307448473) (lf 8523735135)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 1153027620231053472) (lf 1585320401457348688) (lf 3211569)) (node (lf 6912598055) (lf 1477224663142154248) (lf 132506789404873) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (lf 1044928033423917192) (lf 120410416455883) (lf 9150666052578913616040)) (node (node (lf 1187977) (lf 15435874311) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 14698569875) (lf 1974385)) (node (node (lf 972865490711117960) (lf 126455112319016) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138589) (lf 999919527894007962) (lf 17249018049)) (node (node (lf 8265006124671624773776) (lf 15705227350) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 97926090784102505085681668) (lf 15504007363) (lf 3408201))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 3288703013) (lf 14027432139) (lf 1941613)) (node (node (lf 1220629) (lf 12482723857) (lf 1220629) (lf 1220629)) (lf 532533) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 136351522422836) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341855) (lf 69825498701855) (lf 3449251)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 130307497435301) (lf 3473751))) (node (node (node (lf 630801) (lf 1916933) (lf 630801) (lf 630801)) (lf 4228259887) (lf 13893198023) (lf 15906676941)) (node (node (lf 117110136348821) (lf 15435874321) (lf 117110136348821) (lf 117110136348821)) (lf 4362412057) (lf 136903762043093) (lf 1040475)) (node (node (lf 2214846487) (lf 117660629778496) (lf 2214846487) (lf 2214846487)) (lf 35738356162593) (lf 140202699612367) (lf 3260687)) (node (lf 125906229469349) (lf 127008023044291) (lf 131407143526599) (lf 3424613))) (node (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 711652314142883974) (lf 117657945423896) (lf 711652314142883974) (lf 711652314142883974)) (lf 855787295844221082) (lf 136904298930329) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13356277955) (lf 141302345490649) (lf 3359031)) (node (lf 127005338427555) (lf 128107668906183) (lf 128108608430249) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 129207314784459) (lf 130307900334283)) (node (node (lf 1204243) (lf 16107044871) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 186922681532436) (lf 1657386792662171696)) (node (node (lf 32437673615379) (lf 139649252048936) (lf 32437673615379) (lf 32437673615379)) (lf 12685058221) (lf 53332555767837) (lf 141303956250849)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (lf 117111747289283) (lf 8634112179769926238370) (lf 3178833))) (node (node (node (lf 1237127) (lf 13422862408) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 15906513101) (lf 132507057873125)) (node (node (lf 46732801155093) (lf 13422362641) (lf 46732801155093) (lf 46732801155093)) (lf 532521) (lf 122610110882003) (lf 1859763)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 140200686117039) (lf 105785658228184424395685918) (lf 3383707)) (node (node (lf 55528357437477) (lf 136354743648356) (lf 55528357437477) (lf 55528357437477)) (lf 56630687899719) (lf 1062975421309026468) (lf 3342685))) (node (node (node (lf 9887797121271134814212) (lf 16644087928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 16040714439) (lf 69826572574823)) (node (node (lf 7822230220957683957892) (lf 16107044881) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 123709622509721) (lf 17248919741)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 141300197744817) (lf 9371954918371161194702) (lf 3522835)) (node (lf 8412526040113556504708) (lf 8486466154191170060422) (lf 1044962122311188646) (lf 3408231))) (node (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 18143619768329) (lf 126454038577176) (lf 18143619768329) (lf 18143619768329)) (lf 1548349) (lf 9150593986187843240088) (lf 140203706269886)) (node (node (lf 53328528777241) (lf 119860995244116) (lf 53328528777241) (lf 53328528777241)) (lf 13624729795) (lf 141302345441489) (lf 3309885)) (node (lf 1035923583015338118) (lf 128107668906181) (lf 136904835899593) (lf 3408249)))) (node (node (node (node (lf 303109) (lf 1187845) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 129207314768067) (lf 131407411962027)) (node (node (lf 12013707411) (lf 17046683655) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 118761551708356) (lf 141303419363561)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (lf 4362592315) (lf 53332690034775) (lf 3162371)) (node (node (lf 12013838499) (lf 131956025983066) (lf 12013838499) (lf 12013838499)) (lf 125907840344261) (lf 195720318328868) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 14630469637) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 5436465223) (lf 15906726117)) (node (node (lf 99516071190675) (lf 14362001425) (lf 99516071190675) (lf 99516071190675)) (lf 991273) (lf 122609976533143) (lf 3080313)) (node (node (lf 6241361941) (lf 125356808634426) (lf 6241361941) (lf 6241361941)) (lf 864796144299262110) (lf 140202833862875) (lf 3195149)) (node (node (lf 95119098552483) (lf 136354877866086) (lf 95119098552483) (lf 95119098552483)) (lf 98531217785703672605851654) (lf 196819494158374) (lf 3375457))) (node (node (node (lf 1286277) (lf 1105937) (lf 1286277) (lf 1286277)) (lf 11745452199) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 2080563219) (lf 17046683665) (lf 2080563219) (lf 2080563219)) (lf 103916399648939) (lf 123709622493385) (lf 17181802684)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (lf 141300197630113) (lf 9371954918370892693662) (lf 3277089)) (node (lf 56628003282983) (lf 1477224663142154308) (lf 136904835916005) (lf 3539303))) (node (node (node (lf 1695903) (lf 14362001415) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 14430150867) (lf 140203773485231)) (node (node (lf 119307280507017) (lf 139648178307096) (lf 119307280507017) (lf 119307280507017)) (lf 106115557187741) (lf 122610245066955) (lf 17249067201)) (node (node (lf 106113677910173) (lf 15705210964) (lf 106113677910173) (lf 106113677910173)) (lf 15235375299) (lf 1153045214564909216) (lf 3178821)) (node (lf 128104447402149) (lf 128107132035209) (lf 136905372803241) (lf 3506553))))) (node (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 8560262142083443769480) (lf 8855486620552901755048)) (node (node (lf 270353) (lf 15033491552) (lf 270353) (lf 270353)) (lf 12550840499) (lf 14430134467) (lf 8855513644349823500462)) (node (node (lf 7969714099905612644488) (lf 119858042454056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107373) (lf 122060489244826) (lf 141304358772929)) (node (node (lf 123708011454617) (lf 123159664394326) (lf 123708011454617) (lf 123708011454617)) (lf 55530505183301) (lf 15369789635) (lf 3227975))) (node (node (node (lf 1613957) (lf 12080021509) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 12013756563) (lf 11275477032) (lf 12013756563) (lf 12013756563)) (lf 103366241058964) (lf 118761551593620) (lf 141303419314385)) (node (node (lf 120407194820755) (lf 126455917625396) (lf 120407194820755) (lf 120407194820755)) (lf 4228341791) (lf 69825498701911) (lf 3326211)) (node (node (lf 12013887651) (lf 15705309280) (lf 12013887651) (lf 12013887651)) (lf 8412670170696942895236) (lf 130307766132933) (lf 3359063))) (node (node (node (lf 7379454313395251101828) (lf 15301910628) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488486564) (lf 14027448519) (lf 16175177957)) (node (node (lf 99516339658901) (lf 15033573472) (lf 99516339658901) (lf 99516339658901)) (lf 3557105689) (lf 999917878962077846) (lf 16712007896)) (node (node (lf 12684894365) (lf 139650460008506) (lf 12684894365) (lf 12684894365)) (lf 1144019321196232862) (lf 122610245099727) (lf 3162383)) (node (node (lf 125906229436579) (lf 136355548954736) (lf 125906229436579) (lf 125906229436579)) (lf 127007486189767) (lf 131407277777095) (lf 3514795))) (node (node (node (lf 253969) (lf 11275395112) (lf 253969) (lf 253969)) (lf 16040583343) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 136903762026649) (lf 1720444884026638398)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (lf 1153027620096835744) (lf 1585320401457348640) (lf 3309873)) (node (lf 96218610196643) (lf 1477224663142137864) (lf 132506789404841) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 1044931881915957384) (lf 129206509478091) (lf 131407546245347)) (node (node (lf 1319057) (lf 15436144742) (lf 1319057) (lf 1319057)) (lf 12550824083) (lf 1744981) (lf 62129856946257)) (node (node (lf 1269787) (lf 15704850472) (lf 1269787) (lf 1269787)) (lf 12953559221) (lf 53332555817045) (lf 17248952545)) (node (node (lf 8265006124671624741008) (lf 131955757547606) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 112713432342723) (lf 15504007331) (lf 3424585))) (node (node (node (lf 319495) (lf 12885426181) (lf 319495) (lf 319495)) (lf 7315267629) (lf 13758980293) (lf 62129722662989)) (node (node (lf 46731190509587) (lf 12483436602) (lf 46731190509587) (lf 46731190509587)) (lf 434217) (lf 188022797295638) (lf 9445818464106941382832)) (node (node (lf 981871590655615122) (lf 139650057355316) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405487) (lf 69825364451415) (lf 3482023)) (node (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 56629748359235) (lf 1062977070778040516) (lf 3490135))) (node (node (node (lf 368669) (lf 1917061) (lf 368669) (lf 368669)) (lf 7449485359) (lf 14966972619) (lf 15906676909)) (node (node (lf 6641530511650192507012) (lf 15436226662) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120705065) (lf 119311441764505) (lf 1040443)) (node (node (lf 6375612447) (lf 119859653066816) (lf 6375612447) (lf 6375612447)) (lf 4362477601) (lf 140202699612319) (lf 3293455)) (node (lf 125906229502117) (lf 127008023109831) (lf 131407143297191) (lf 3457381))) (node (node (node (lf 1302673) (lf 12483354682) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 963857191877664902) (lf 119856968712216) (lf 963857191877664902) (lf 963857191877664902)) (lf 855787295844155546) (lf 136903761928345) (lf 140754603065566)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (lf 13624713411) (lf 123710025179297) (lf 3473719)) (node (lf 783718705347707014) (lf 119310502125705) (lf 136905372803301) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 1105925) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 120410416439491) (lf 130307900334251)) (node (node (lf 1234000593027235859) (lf 16107233392) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103915996995749) (lf 1531274456545656852) (lf 1657386792661942320)) (node (node (lf 50031738707987) (lf 102266661453876) (lf 50031738707987) (lf 50031738707987)) (lf 12685058205) (lf 12839366271999406604316) (lf 141303956250817)) (node (node (lf 1306066984232058915) (lf 125358956118106) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 125907840311491) (lf 1876069) (lf 3244369))) (node (node (node (lf 1368199) (lf 14228168788) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 15906480325) (lf 16175177963)) (node (node (lf 46732801187861) (lf 13422960712) (lf 46732801187861) (lf 46732801187861)) (lf 532505) (lf 122610110881991) (lf 1728691)) (node (node (lf 2214830101) (lf 117660227125306) (lf 2214830101) (lf 2214830101)) (lf 140200686117023) (lf 105785658223678075989245982) (lf 3211529)) (node (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 56630687883331) (lf 1892455) (lf 3211615))) (node (node (node (lf 1286289) (lf 17046683653) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 16040845519) (lf 62129856897103)) (node (node (lf 7822230220957885309060) (lf 16107315312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11584834534455803985946) (lf 136903762043081) (lf 2097388)) (node (node (lf 86441664369572614550798358) (lf 15705047104) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197744801) (lf 8265145767599913156766) (lf 3195157)) (node (lf 8412526040113757855876) (lf 8486466157489772093574) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 88520954929301) (lf 15704719384) (lf 88520954929301) (lf 88520954929301)) (lf 11658630518499585654812) (lf 9150593986187843141784) (lf 17249067257)) (node (node (lf 53330676293661) (lf 123159530176596) (lf 53330676293661) (lf 53330676293661)) (lf 14161600707) (lf 141302345441441) (lf 3350935)) (node (lf 1384489) (lf 119310502109321) (lf 136904835899561) (lf 3424633)))) (node (node (node (node (lf 565253) (lf 1089553) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (lf 103366241173668) (lf 972894631594852500) (lf 132507192074449)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (lf 8523358271) (lf 53332690034767) (lf 3187075)) (node (node (lf 15235063971) (lf 136354072559706) (lf 15235063971) (lf 15235063971)) (lf 125908377215173) (lf 195719848296484) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 14630821978) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 6376005711) (lf 130307900350669)) (node (node (lf 117108257235091) (lf 14362484822) (lf 117108257235091) (lf 117108257235091)) (lf 991257) (lf 999917878962176198) (lf 141303956185305)) (node (node (lf 10805813403) (lf 126456320278586) (lf 10805813403) (lf 10805813403)) (lf 1144019871287689390) (lf 123710025195679) (lf 3244301)) (node (node (lf 99517145063587) (lf 139653412798566) (lf 99517145063587) (lf 99517145063587)) (lf 113812943986883) (lf 1612349146650951718) (lf 3408225))) (node (node (node (lf 1417373) (lf 1187975) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 47830836371475) (lf 17046839422) (lf 47830836371475) (lf 47830836371475)) (lf 103916399648923) (lf 136904298930389) (lf 1933500)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 869299194305052832) (lf 1843297) (lf 3522851)) (node (lf 6912548903) (lf 12101424440460528091144) (lf 128108608659657) (lf 3342701))) (node (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 14698586323) (lf 140203773452495)) (node (node (lf 88520954912905) (lf 98967321215016) (lf 88520954912905) (lf 88520954912905)) (lf 12953559227) (lf 122610245066907) (lf 141304358969585)) (node (node (lf 106113677910169) (lf 131955623329876) (lf 106113677910169) (lf 106113677910169)) (lf 8338874188302428700867) (lf 1153045214564843680) (lf 3227973)) (node (lf 128104447402121) (lf 8560262142083443769540) (lf 132506789159081) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p2161839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a572c4850a092b8e0c3810a95c30c3c1504adf878e1742537c4cf14dd2b761c985b295b7286c35e472b8e561efc2b34ad9837e2b5e0f3820c94bf12543ce872b0fea1af23c8c79114be125256ac81115132a2435e4ad38fde1e42568ca5b0fe92b3e32a8ac2959b1fe43d54acb901e1e9a564c4670f3e1cb42b24ac7947a1f22562c4db019611f42504ac3876a16e2560c47f0d712afe2c286b88ea30a1c17c829e8e5301b43948750957b119c2b44abb8fa6203c3c54a97952e125a55cc79d10161efa55bc36d07a52ad623383e69567146c2b44ab1860a1b7a557c12b05e52ab618786da955729643e44aa9803e00742cf4aa7873e16ba547c649151d2a9632a85b895470ed42de4aa18caa16ea54fc551153b19fc3774a9b87921742533c6f114ce1bca54cc26301012a5e3cf856b0e5b1cb43e04a958bc61b02549c3ad0b711da6405876894fb0c3c53e4a9190161f2a547c64b00c92a3651e87bc951717ec3604a898e5a1fda543c6010d8d2a1614382ec950710742854a81860a0bb253fc5470836143253ec6fd0db529ee327806494f317ac3614a7789a61c643604a75899a1b1a539c4cd0d8929c600f801b092929be23e84c494db152c2644a6b88fe141a3b5c7330ed529a6140820e94cf154c33980808f470c4403247318e621e8a532c70d0d89298e38586c494c312543e7c7cf14bf1fbc3d04a5d8f1a296e405879c94b3203c4064a578b72295651e87f294a71fdc3fc87ea94a315242644a4f8f221fbc3fd47718e6a1dc2526c6fd0dad292e1e48a4094931cc43c94a47877212ac22185b8948b1c5c3614a43879217523c3c7f10f0d290623e84cb098928fe1878366947b203c3e94a3b8712167a51cc701146f13b43624a3588fa13342614a338b6616c421b83a2945711545154a318d0211540404a2f844618aa516c1e90bd61752515c267010128a6218823900c9046e08d89a6944f10c436b4a258d6e0b7c2834a23842a0bba510c33b0672020250fc671143b1be43774a1b8f96202c3fa4a1581c603844f048f191e202d449149fd8fde1f62092c33b0aa61bd208dc11b060a248c17f8a148237046c09286190dbd27de176816b0a0d103e095850685c70cc417641258236088c4438843081e0b8c35b8125132a1b344d689f705da0ccc4a886cd13fa26b250bc72f0f9d27f64fe86da941f0e242484a0989de1b124fdca0f0f4d27de42188870236088c1718125132a27dc36689ad081e0b9c3788a090dfa27ea4fbc11b081e184c36f42e382360884463888710860b8c50b89ad0d9a2654094812b024602044fb89ef1433188c22b8504942f103c36d86fd0dee27ee4fd895085c7046c2078a170a1a265436689ad05c61b7c30986f485c70b8c36f86170d71285e207850b132a1b344d68a170dd61b6a50bc11b0a16265420786cd135a284417686f1050e1bf44918a15855a2542508c6130dd21b62207c40f135a231c42182ff141a28444a84a138b161ae2508c9fd0dad280e1da838914061244507c7350f35282e2da85af0bee0742502c73514071e9c25549fd8dee27ee15c89aa93e700040dc89f2881f046c1708223110e210c36689950a160496246848b0029046e08d81250d66103c4fd89ad0d9a142c4ca49fb881e046c09286b505e20bcc463888710860cec4fd8a0d0c4d103e08d81250d6a0bc417988c7110e210c4fe89ad06760ce4040840f1405049608d88c7110e210c09289ad141627ec3158a0f05e20bbc146828f140a0052507c887118e04944d68a0b13f618944218a0c941704944d6811b118e221c421833b05de0bcc146828f002a282c3148a0d861227ba505c8c71086104c501c309060e0192092c11b118e221c42186cd132a049420e89fd05e20a34147801493fb0c244fe41258c5227bc18482f1023f1adc285411b918e221c421811b0286047c094812b13ee27fc4fd89ad13fa27bc09249ff8c4a18ac122843100c9047e08d8143118e210c4f789fe8237231c421811b023e283a08dc8c7110e210c4fb811b0246283400a828d05d6280c4f786248237282c4d58843110e265436689ad0236005414682eb0666278a08dc11b141626ac421888713ee28441758a03140a18aa508c2870566248a08dc843118e046c507c9ef0dbd282e421888714160a3400a8a09141b231c421812313de27e2505c843110e27dc46382eb02c6280c312862b0862281400a8a090246106c03280810486098c0d54a09932a1b344d68a078dee1b6a502c8c7110e107420c899501021b3419c89ac9407058c46388871086099c040867b08a226b409286cd132a048c4f749ff85fe0c144a889ff1245280637b86f293ff265436689ad0dae1bdc16289aa93fb231c42186cd132a0c1c20a8064824b231c44388430c52189c2c88593002a04ac09289950d9a26b44fdc67d0cf602023a4c7490e7b0154391c7230e791c7638e800093f3164420e862893ef16442c9801493eb00044f9c0550e3a200c39d476d901e1db24f8c7d30b7127be322864300c927b620d854d0a0927ae14382f905d927a61e484be93cf0efc4f2c41706fd278e15c895093c3078c0f289df800201b439088070e9127763a4806c93b70dcc1b7862293b307a42ea49d7837e0a8a4eac0cb0945274e15b88b293a30a7c4e7c2b3057224624e6c02301360504096806f00c9) (ReplayFast.packedGroup 6 0x1fc43bf4c1b8702166a60cc2ff0db9305e30086c28d93180427786c8982b18046044c138136050406a4c1183360752607c041020930360d181a105d5302e02084ef0215302627786c6980f19d437a4b3996721af2602c60109ae1b22601c22305d53006366897497ff0f0426247ef850e0baa3f6c1cd0ea11f2e32a87ca8fb30f0425f47cb8d7a1fd43fd880b0fde1f2c3f687d90b3a1a542dd81ad17ed2fee2a486f497ef09ac0ec820697e3056409f818a94ab295435e4bef8d2a06b41358206901f17dc36147d3901e1f4a5f6c60116b92da630086c89677149c2574b3996761fca59bc2f305d6050c4ff4b2b81522da23c1c8030f052bb6030805f0ca1299e23f86db14d628ce28282450286289c032434182ce05ac51a433f868201ec19f4a2180c2018c18c46af94aa16f2356c2a3053e052406846a99466009c2d944758d5211d403a807710d61ab43578b2b0c6e224a357c30f16711ab623a86ff0de2199c449447597f62cdc37f8a670dfe2cdc5fb8bfb14421abc33982590dde150423a8bf10d5a18dc4a086ff166e2fdc5fd8aed0d5e19cc12c86ef0a8211d45f886ad0c6e2ea6368899a95e317f436146af966e1bfc5fd80810aa61bbc35786d68f271e4c3e387db0b712bb65fd8b370dfe12a42a484850de61bbc576867301022a560b185068d532a545fd86ff17ee2cdc25482930d52152424286f30dde2bb451086730102059c5d446478c8e1b5a354c6a917d92a565fd8b370dfe19b45d58a950bc61bc42a984b70bae2a6601b8a988d532fec59b86ff0c6e199c59586f10d520b645108627001a2bc25f6cbfb0dfe2cdc5f78bed0ce62ff619c86f097db224c5f64bfb8aa2287a5fcc9350da225d25f7c6ff17de1b6a5fbc4d715152fbe37f86a90ef21abe34d86c28d532cdc37f86ef0de215042a8855317de2fdc36084d7067a096423ac6a90d5e192423a4bf78dfe2cdc37886ef0aa2154c5f785fd17e20cf412c86ad0c6e2fd6157890e97e711f426684a097e31a8c36b4bef866a0c4c040881b151e1b5a59bc6ff166d2fb60408a2117d7154c3794be9913602025f3c16709912ea65d484c897cb004c5d34be38a0e14241bd842097c3050c285474790061d1a563c3b5158d2f7e1b7842097bb267c2718962958f16e4563859a97b7008c0a48a8e97b3008c01384a497af1bf43d347cf89221f3c2cf4a5d87120f7452e849097ab149c5b14bd38dee1bba5e8c2750d312dee049808d075a0ed45bd4bcf83be16fa5e6c33d0de92f2e5e588ae963b208442f8b1c8f3f1fe43cf47cd8ff21f325e5c6cf11bd2f2638186c4978f1884286478f8ff21e3a5e2c6cf115d2f0e31082f2978319545dfc8cf177b162c4694bbb80de015c5dcc0a70259293e52783dc976f00441e680ed09912ed633a86ee9767121435c4bb18ca61a4a5d7c82110be2c7435c47f7857e1fda5d6c46702f215aa5d5c6f90cda1bba5d4c3d30022004c1bc8ba785221ae25d2c8a70c02101a5d1c5dd0ba52e860ce85b4973f1fbc3f64b9d876a2e6e23383dc97330a1c35c4b97821a228a568c6bd15a212425cac51d0e692e4e14586b89723191c04980910e1217bc3584b8f88fa12fa5c6c583039a17842d94b8b8c7a234a51fc091011e28fa5c4c5e10b5d1d2e3a5806c970f0ed458947a785661e9c4554b858f821eae3fc87ab16852e0e1da8b8189561eb43f787d90b712dfe28e8b428f8b1f1c3e24b7d80de217c06580c501d92dee20088b696f3023c04684e716dd2dde0d6859c8e5f1eb439787d90b792dd606c84ae96e72b2c3de480d901a203e40787e696e31a2c3114b6f81960432517c593145d2cc61d68b3096db03141524b6b8df22cda5b4c79d0d712d9e0db859c96cb136c3624b63863e1b9a5b0c62d0b352d7e5ac872d0d792d7626b86c696b7077c2dd4b5988ce15925abc81116ab1fe43eb4b538b16188a5a8c63711a51e9e048808f057228fc4594137826e159a0f1c1e30b751cd61da846709561e9c39a87bd0ac92d3e02c8821033a07425a6c58511a51e7600780110b291cae395879c96970de41b984029693024c046807310be016c41083d90752100a59bcb3711a51fde08588a28e5b1cb43fb4b4781b605e425787a70e6a1ef42b34b4595961fca5a1c0db095d2d0602b8821013e035259fc79b167b036c59dc7350f4e12ba59cc30506792cde04980910cce2cd631b86ac966709d434a4b318ca616e2597c48d02592aae555859c965b2b6c2ce4b2b8df21b623bcc6f90dad1cce39987789653231c593c4670d252c96233869896471c3c36b4b218c5a1b7a58fc1df0b792c76144828b00292c6e2f187090d852c6637b86d6962f135c26688b7071222ea390c8070e412c560bb87498e9201b2589c0db09612aee55d83dc96230ed423386930fce27c640789f0961f02d424a4b0d8c5a167239dc73b00a92c2e0db8a3a9607146c2908b029613004c2104b07816a124a582c3890b352c0e28288c28e3f29842cd471d8e3e1c72580c3b509552bfe3fe873109252bf61c4859b0f9e124253fc48514fd2bee1b7842f0751192e388864a95f3028c07647a386261e8a57bc435086616ba57ac1ed0ba52bce32686d695e3289c20f4aef8dde1bcc19b8a2a95db00d401c84c910fd2ba636b864d0c9e2ba2575c5830b65192e36b864b0c922ba60328ae78626)) (q (ReplayFast.packedGroup 6 0x255264fcb8b1195327631e8956993720c44f789569933164c10c8624992f00340048036992b161432085b4992700f41f34c8f8c5e11943494be1836e16825ecc3130f46289c21b850b191e1292519c6db0dae28cc2834a678db61b5c122847f17b2299c5f0863d0c9a01940a181490a161294648c44f17bd2f8636d86d7048a11fc5ec8a6717c205240328a270a16323e04d888e97c3091423f8bd9094212942718437074a01941b78be0991b19942e84c8b8c7a27123efc5150a261cf2230c51308c118ce31980550fbd322626686c0990f233444687488efb1d1c3be446188c21592642c5b30b5e090c0e84c838f061df2640c9c108ce25aa63fcab9092127d631e86d6918702d42878492907f230c41f89f498fb11541e84c7b8b0617742e84c798b0616ba4facc691335045e08b89f498ef139c3624c7588ce0f92639c5e90d8131c604580870ad131be461800d0012002c3b94c6d8d9e31ae36889a098d31b5c36d831313dd319e513837f086e1b5a632c17b0e4e1d72631c62d0dad3186289838b0921317e62f82cf058a23fa62fc9030592246262ec2bd056623fa62dc6cf0d9a24e262ccc5918b62654297898698b71484293898498b326b44c9851d1341315e10b862698ab11242298406966f088c59b4c5388ca117c3a44c51895e036c47b4c4f819a0c3415048e1857e0af44704c4d82ca04ba0c5c15f0315312e1d085b4985f098413281aa982307b42ec463b844618ec3124bb78c76188a577c07f089e2736315881f0449227e229844f06fd226e01c8035098903be0b480ee912f11241ec489388a60f5a447c1650259222e2aa84570ab601ec0b4868b0b8e1312443c4570d16220e03d855c90ff009401182a290f7164c2acc2890d7115562ac807d0aa921de03c80750ab921ce34e86a10c4521be24085910d7121ae0b480f090cf16342e8486385121ae40cf829e90bf0a84153828903a5011e046804690bb0ad415b88e090a311fc2c28399083a1294311881f0a1618fc4e6484b800600141484837801e0a2c41b484780c204b2421c02500460a9a41dc039006e176240dc19b103520de062883585460a8412081d2904b17a43634823883a0dfa410c5f50d8d207e31182390c55206e11a81d09033121c577401590a2005240bc83b10b9202e41b8816901320c4405480790862022402c855100d200e42c88049003213c40147f1906a20023f0c8290fe11f1e41187e08f77212c3e347af908e1eea3bdc8250f5d1dde416877a8ee720fc3bb4081904202023b0c8210ee51d7e40f8760806700840194029903200a200bc0170ebd09560128c108467095411940478042011a021c021008501160108044807f0214015803e8103206c040400d801a0202005c00b010100260048080802b225c00a485d90fe005240bc87b0029202e43980149013221c00a480791360052402c89f0029200e4498014900321dc00a47f190d600523f0c86300291f1e44780148f77222c00a47af90ce00523bdc86f00291dde44180148ee7217c00a476190ba005203bc077002901d603a8014807300e400a4037806e0052019c033002900a601480148ebf205c00a407980f2005201ac035002901563bb805480031ddc000406d8f7601b23a0c7e10e811c9e3f087268e4b1fc4392475b8fe21d8239cc7f10e711b4e40386d28eaf201c3ab474f90061d3a04bc80b012d1d564058772832f1dec0cb41578ef6055a3a2c77b0e891d4e3e387ae8da72014369474f90021b4a3a6c8090da5065e3af819682af1d6c0ab40978ea6025a3a2c755012d01b63a7806c8e831d3403640558e8a015239fc73f00a91c9e3a0805480031c9c00047258e4a000250ac02d1429278601789e09657029c5954aef801a2eda540c03915dd28c62c28c2e945b0a1c54043bd807228c20bdc08702f509de0448276837700740dd43bb80620eea1c6c0310779007e00f838c88d3022c23440b98b1e28b201fc019007d006e00d80b8989317d45ae4c11846a304257cc70d183108ce0488232947f1c3451f4ab780722ada23dc03515f10f66049847a87af00e41ec43d180720f421eac03907a90f4e01c83d6874f00e41e94027804e0e9a023c033008d11e6049847888ef024c23b40cf8046033a069c02301a5034601180d081ab008c06a428581220a120c4c08f0311063e047818e808700cc0214191811e0642022c0330089062e047818a945700e451540ed806a03b2077c03501dd07ce01b81f283df00dc0f740f1806a03c21d1c0270745035e01180d68507024414141d7804a075a0c6c08f031907c601b81f083eb00dc0fa43a9804e0ea21d2c02707490eae01383aa83ab00940ea41d3804a074a0e8c02503a12fc60478bf09827008c6094bdf885e2f7a57dc02715f5311e2fb86c6988b06fc0e48226846708cc1414c438e223072620c04102152dde5bb8750987f106c2c586770c4530f62a38c3b8836141261cc63d0dbd30de24284be986b0f2426883fe986701040864c318c32142a617c63f0c4610bc2d74c2d82ca0bb231dc6390c760192615c21b05d51b764f786dc8e8f1d1c0364c298472089a613c5410de5309622d85689847149c5a1474380aa1eec3a147f995121faa3ebc3b50ff21f5c2dc4c218e1a307260fc4d30d89307617f86da8e431c84000472384ee015439187648eff) (ReplayFast.packedGroup 6 0x212c4048a6f0d6e1d846da86f7100a36e42528ceb052234ec18b842f19b933ae00186b7060e0b7c1848cea9b730a646dbc2c50fc136d600186b700ea01e438d855d1b67133444d4a6f800601d401a803900f21d843258b2310121b5c36f87790e1220146a98daf0aba29bc6d8c2d10f8d36be35b8507144a36b60a1812c9aa7354c4014dab8d9a200a6d3c235044936861878b778dbe200402ec0031b4218f45bb88050ec227bc18b862d0db601746d388089b53162c33a85d89b4f0b4415080c70f8d017637e805c9b43000c5bb88050ec227bc18b82870eee1b6c6d086cf1005368637e82b910112dde001876113de0c5c50380030ec227bc18b863d0c5a01d403b880300ba0d145bb82a1028228b46d04b7790060a1c6d0405d862e200c5bb805d10093696143834696ef1af43fa8a911b422ddc3d74d9b8006366a6d1c63d1001368636787768a6727bc40043238a660c8c3734d9f8a4e15926cec6fb0dad27ce1c5838313e5366e3898c6894c302d45304b0b8b1619e46b14a61871229845854d99876a365e28e84aa9b2b152c2614d93874e1322612cc250801364629784ae9b1f137c6c6c7010d89362e37c86f29b131c0c3614d878e1a1b0a6c2c67b0a9a1bd26c1c6f50d3a1bca6c0c7d30d2d35fe27e841e98331bf460c4ccd8b0a333243fc3050549000e001887e9afb10ac2484d7b84ea337a6bcc33905d5331e0588744987b12142834b45899e331a59fc4bd08012a2e67c803e90b3088419c82f28a6314c41d884aa90ab2d1458048318df61b6a416c15b01e120a62f586c68007000c4184023960e14bc59f400380060bfc011885500bb1c3436d40258e2e2a2a011c00300ba008c01282b310520be4152408183de1762010cb450961001e23f84a4800b121461e400390b235ec01080050006001c37e86f106660cd419b882d010215346bc4d7b80421bf43774d75877216e2427c0e3095d00864278007000a000c0108d75100921fe43f88289af31b443b94d498dfa1bca383c3370e0e15143794021866e001c00280030e061bcc0b4815f00421f1c0038005000621fc15887e08043008c010810490ff017443f484f909e35226bbc2ff05d535d602e82b310fe20a26b9c62910012a0637e8a809ae3196c29886e69adf1bec3774425884610942484d6d89b2130a421c2dd0449017600380050006017442188049ad714f43794d698a3a2d6269fc7130db5210e15c82b3101220a469f88429acf18641774d6584a608c43a44d63844218926b0c1750ad5357e0b5816505dd35762a18a1e9ab7059c0824d478e321b1242ccd4710b135663c783e69aaf318c2cd4d558afe1afc2bd4b1f876a2c7a6a9c6cd0ee535461c48c7f16b1353e0bc872b160d1f3e0db87ce9a9b19d4378484f8cfa213a6a5c5e907a13526040867b109d017602e870d1a7e1b6a02ec05d10b2001c00280031a9220c43f04d49850e351e367882c90630ab44184a398cee27322b7c44f0a15017637b86db000e00140018d3f1062017414382ad0fc1017669f805d000e00140018a390ade1f1a6a2c163067934fe002800310970c3c17f82908adf212c421830f056e20c20c8c191031215bc0ae86f294731bdc36280230042000c51c8d3f09b621ac6a1c1051a83057c0c64d3f97a61bcc133833d02ce057408246418c8218fc0324d3d81960a82397c72f0961277e1db83b913bd34ee18a831700c934e653386db0dae0c1c184843700c934de091850a88e711cc2034d3586da0f5a699c4730b0134c6176823705e534be0ac857a9a5b2a14178825f185134ae0e685b09a532a443f44d2782361b4449d4d25823624ea691c8c70016002440349f3836627ca646c58b191934863818b649a3f05840764d1d8b1a163c4004d1b8bf2010420249cd8d6a273268cc00b001a00d268bc4c508a62ada68ac455156d330604580851981344e31b89c29a230fa41b683a49a1f0dd422683d08f2b1e542344d0d973e1a4a685c08b01121a5a53dc64d14f5342604780930b01341e018802d0961341629c857c8f3311a402a87989a070e2c3178be09a030b24160895a995732ac65c4cff8c621a520edc1db0b7533f61b78cfb885e0e9267ac507199e1292655c6cf122a32ac67a870d195133e639c873e99ef119c1da84ab19cb33941ee4cf58d9e245416489ca88531194214869299e711f4265849c99e311fc2504cef98722712410c4ef104133b6215869299d70194674c42f0a15339e5ac896298a7022c6294ce595961e2a671c4db0d8d338623386550d252096277882499bf119c34b49e989ae27a266ec88f0a151d763ae85048c6b18d42d74cdb8b6a336640d862899af145466ac0b70925334e2338b59027615a2668c5930d711d760b2850a82f705ec3a0875c999f050404d80ce98eb00c40158c7510e9333631e85b483f307e42df4ccb807e0f92664c8ab0012003400587e0998f11f42514cc580161dea661c00b1009117622e856899830f9c45a4cbf873e127265ec399093932ee0588294995732ac65cc6cf125d2f6636b86db08fe2f645194cb787161d2265ac92b0caa249a659c38907c532c636789ac995f16142d84cad83420892655c6cf138a245446f885918d232a6160895c994f0e2424a4ca58e8e277439d87df0716125a651c7bf16b116861c485a098e7135c6394ca18caa))) (q (q (ReplayFast.packedGroup 6 0x37cc45184db09da22fc463846707ba0ed45df4df380b62dec2cb8ba5194e22ec1c487d10e622c3a5dbc1f5176d329e35984e31bca12925d2c7d114921cc43e48a3d0526165c5bd805900ae234c2c58593119e07545d288b7194e133427384df117e228c46383b508ce16f41f281d9007a2edc4534ca780ae0a4c5d288b7015a329c45d4ba589de138c06b4b7b977a016c3598b7b117612741b98b4d074a232c6f988d709420e043628093011a01c40378073119e234c2c98761018a332437b88df160622bc40887cd16aa167c55281b7075a2e926f9c7090d8937c62ad84c296f71b145bd870911ad37be6f7870b118d37be69486551bdb1bdc46f4dd386e60ea2457cbc111a61b3c6f588ae96071acc049808f00e201bc039805b0a36374c2bd88bf118e12fc261852116060de463784210a0e164c050876096f72d3424786c50d6601c4037807300b6234c386870b0dee162c2c985911166231c46f88cf0ec20ea45e08b7b154a27f440986cf115e37ac28d8521081e31ba6f5c5930b221d8435a86b300e201bc03986e70d9a0c6c637812b1786142a5bdc6b3075a2dec45f84c501ce37a615b88a296071acc5814de78256142a694c46707121a4c694859a9bcb0dcc1d24de391a616144654de186e634326efcb510dad029605280f09bbb023c046806f1ba9376e15e88a686570cac32e86e68a632b2c2984dd79bae03643fb4dd985c21b7a3fbc08f011a1fda6ebc6bd0fe62b2c6e984ae9bab042c086809901e1374e29388c7011e146c049857a9ba31b346374dcf819612826e6c4071a6a10226e5c3130ae11fbe18287ee99f7276c67d4dc9802203426e3c2230c51370e151829f0292370a181c287053e0c06180830300c93716144858905460a7c2d885b3029210dc6e1c24500c9370611082eb04ce18926dfc2fd1b7b048c0a54db188fa36c26ddc48d0a96049c2834db1899a12726d5c2871a79368e09f812e9b1f1b6c36b8309141535fe2b883170db5179e2f38d7383d6174a6a9c6fd1a771a0419a86f09a7305a40764d19818a0334097456f88fe15bc5354ab99572124a675c8a30016003400487c688cb11942898d9e992f05dc28a856698d305240674c1b91fe0ad448c4b2983b217dc46585eb119e180445b85fd11ae2ca42fe805900b617dc32885eb00e201cc5e981f50026068c2c981a10c5635fc35c4bd987121c7a594c62d0ca616ec3ea8b5515221fac2cd83891176363c5944bb7812202341034bb184e61d2259bc36b0955000e0018d3895d3000c69d4a8f8006346253dc00314f5190600186408dbb000c36e4a33800628ca546c003192d29060018bd89453000c634463b800618ea50bc003166d01de001807690ef000c43b4a0d80062eda03ac00300e900d6001803480f3000c03c4037800600da44dc003113500e600180389077000c41d46ad80061ab2505c003151d27fe0018ae88f47000c3d1464b8006192a4f7c0031451212e0018a0a80cb000c03246a5800627fa2b8c00313dd14ce0018a0c8417000c35b803900661d84425862d1aa61ebc50b8a410a66138c402820b002a1af43fa8a91183612942018bdb0d4a1b6a105c0031aa61ebc01c8a41142e14cc2718805109618b4019820b0d7a1fd45488c1b080610d42b84533800600dc01c86b5148217543dd8a170fe22ec436d8533100a29bc27384df0e121c3437b88170f8e201c00a880910060ed423381790a4e2a9454685688a67000c35b884b1aa63434252803714821ebc31680330d7a1fd4548859d035a14cc06687e116ce08343bd45338006212c3b085329763000c35b884b1aa634342528761029214ca520ca171aa6212c35b8a4109c6139c35f8d0d1ae61b6a520c003142e354c42586b70ec2290436d8bb107ea12945ed814913de36aa5d8ca410db6285c6a9884b0c5a1adc3b08ceb1762201c2708d0d1ae712940a48d729a1b10dc1d24ceb8d6e19245ed83a509492ec600187f1100a1ad401b8039002a180c23385d90d7a194c68687fa9483000c4028a171aa61ebc425862d0d6a00dc01a80390d421af400a87fb19d62e7c2b688071b46205c52087f10c06119c5d885d89b47000c50b88051aa61ebc42586a119d615b435a84a910ee1ba437e883b1012180c2728db0942f000c42587610a66000c42586b7093a10dc6a983a5070212843d7862d007200cc06481490f8e1b6c2b884070b36285c3fd86bd100a1c343008809059a1dea2b8c0031aa61ebc42580790d4a11e4385857119d620126a9cda3109533ae00185970d6e212c3b08ceb100227bc32183a5094a127400180350d6e00e426486bb029203240a086db09ee141c37d8d529b7310c42104ceb99d620026d9c4e5019d33ae00186b710961d8402e89ef0fc236cc25080c919d536d6548859a9b67212c02e87e109ca33ae16587c68417000c2cb868d10961adc01b807700661d8436d82451b56017463489ef0fc207544048daf029233ac25282c907ea082c3bd4dab848a1adc3288aed0736127425284e51ae70a640674a6f80061adc6d9484b8dae29bc3b9884b0dee36aa425c00300ee1b7c4218a6f1096202435b86b500f220146dc84a51ae610bc20f4843846e210a6d7c23d050533ae35b8db9094129be00186d70dbe212c40480751b5e29bc385856d100a36e46784a6f800601d436f8daf0dae) (ReplayFast.packedGroup 6 0x1b5c37e88b30e8206bc30788db0d5622ec39988df0f0a18b43bc88d711a6164c2c8876109aa231c0aa88ab0b6e01c4037807309b22edc45b854906a22d7a3c2cb4d1196183c46d86ab117606bc35e87f5152222ac58288b709b2228c6f7873311be183c5eb88da8e67183c46d86bd0fe629640aa88af11ae1ccc45987111bbd1cce30788db0d5622ec0d786bd0fe629640aa88af09aa231c3fe87c51156325c39988b709b21d0616888a28e6713544638b4d1196183c46d86ab11761af43fe87c50fea2a440aa8083103a28ec58284610c6708c431944d5969a232c30788db0d5622ec0d786bd0fe629643fa8a9102aa22ac26888b7160a18b436b8d9d0e1e2f2a0d7cb4d1196183c46d86ab117601c403780730d7a1fd454881af116e2c1431686df09aa1a461598cc88a6b1de446f44d58c1e236c1878441857222ca0d7c60f11b61aac5a681af1156016c6e98093011a100425e87f6835f06bc45586b3097e0de426180e7156506be0d788a286a3143c63741af8c1e0afc46d41558a3622ac5a688cb0c1e236c2db86ab11761acc03986bd0fea2a440aa88b7160a18b436b8253097e06bc26a87131bde228a129c379074d06be45585b70d56183c03988d309f2164c2c88bb70ec105565a688cb0c1e236c35588bb0d7a1fec4fe87f51522024404683db0a6a06b40aa859b070611041a88253035e229c5a4820686a3110c32986ab11762d3446583830a36016c6e98093011e0234041807100de20740398401160615ec5de83ad11be231c2de86ef0dea1bf44698593067a1d845d2809518de148c4f042538ff627f41ed84410886146c45584a90d66216c041807100de207403984d909a2234c45188c70b2616443b080950e421c943c283bb0b7a094c3a5852306a231bc29bc6150a09110645584a910b620742dc85bb08820eec0ca878511a61c842c98591012a1d820aac60f11b61af43fd89fd0a3622ac35981550b720eb425f84d9057e228a0aacb4d0a6a232c2cc860f11b61aac45d86bd0fea296c6be84430a6a2d3446585990c5a183c46d86ab11761af43ff87330ffa1f143fd89fd0fea296c28d88ab09521acc42d808302aa16f41d684bf09b213446b088a3118e1edc1a889dd0cc2124428785368a6b0f6c5a688cb0c1e236c35588bb0d7a1ff43e287fb13fa146c45584a90d66286c596838b070614d42de85bb075a11041dd84bf1ac21e1229acb4d0c1e236c4658b2d0c5a1aac45d8a1b07060e2c1ed86bd0ffe1ccc3fe87c50ff627f43fa8a5b0a3622ac25486b310b6020c0aa85b9075a11041dd84bf0f0e136426888a3118e0d440f2874a86a31b5c30788db0a5a37cc46f415584a614d40aa814f06a2237c581852d09a2231a1a8c62d0dbe0bd436b87790dfa235c459869106a114d6221862d09521aac45d885b011e023404189dd0e821ee46b08b0311be14d429b87790a1e235c2498b77015a2e5a6b0c62d0dae183c46d84d909a2228c4638b7711ae1c446f74b778d5622ec5a688cb0106207434786310fbe358439e48ab80e6183c46d88bf0d7a1fcc56586b300e201bc45580d9095e146c469859316ee16443b08c6f0142141a5bbc4af0a36024c047851d1b22231c46f86fb0afd22ae30788db011e023415f82b90566228c45988ab11a6041418785930b2202f45bb4b498b6e01c40d281f48d57183c46d86b300e201bc0398deb06e61aac25088d30b261d8405f80c51bc6228a355c6ab11a5286e35e8a1b0b3d1aae30788db00b62d346f58de5099622fc26e88c707ea0e0446586b301260244038806f00e61af43fa87f3152229642cd862d1bea237c2ae8527115e1b3446b8c6f16921aaa6facb4d1196183c46d8deb07021af43fa8a910b3618b436b805b1bca13944518df38dfa37be16888b2964718dc5914deb8d66129446985930b221d8405f88a30c1e236c039807100de03146f1c2cb19912f2e5e588d6994f076c38e4bcb915e237a5e0c12b05e12ef61c08093011a161c1bc88cb08020e2445b4bb78d6613640738d92974b1acc2074b7b83ea081a42ac8550d792cd605f84f695671d842c988d28d632b6c2cd460f9bc6234c55988d70c1e2dec35f809301222cd455988d70c1e2dec35f869b0dad183e55988d701260244469860f0c6e1aaa307cab311ae024c048860f0e121ac25a4c61b0a092ace5a488ab0d1a165c038806f00b2016c51f8ab30dae1b6c328860f060a2e9446f833d0de12e965a488ab15661b6c58bc30517892ace55988bf177a233c2cb8b7b0126023402d86bf0e161bdc46388df1782149c457881116aa2a9456183ad116e138c6e9840295672efc5bd84d7116e134c4638467099a22ec26d88a3169222ac58b87d10f8a2e946f78d290ca6195455688df11661bbc0bc8ab2962f2dec58b8b491156166c5d2c62d0dae1b7c37b830517952d262cb8b7b0122023402c8293174a234c2c585931692075458b859b0b3e18b40db88a70dae1afc1084b49917e233c5d282930b222d2445b83b5176e016402b86d70dbe1c2c37b870d118e237c18c8bc1154a149c5ab8dea976f164c02c82930b2e0754038862d16ce2edc4534b498b2e2dec2718b490c021afc4538c6316cd2e962cb8b7b00b62e946538df3116e135c27788a311a6162c2c88b490c020b1c4534df380b62dec2cb8ba5194e22ec3e88a490712)) (q (ReplayFast.packedGroup 6 0x16ba01ec0831196055451f88bf06f6236c2f785f70bba235c45388cf076a023c6f285b5038e1e1401e84aa83f30a6c35c403d8106232c3c283b50126231c233807100de016403987ad159a2b2c56989fd0f820f940fc8b59007a234c11288a3050e2afc5bc8b7b06a11e1604988c700e201bc039851b0a3a31bc5bd8784811f0dec46d8a3f117e020c46581551bd2020c46585f7114e177446783b502aa16a440d808f147a234c3128653179d023e04988c70106232c2ee88cf076a17bc46b85f7114e01cc038806f169e16a402c81d1001e206c2338155011e023402b878b07ca00f445181f90fb61d4c25584b10a3a036463786b908fe035408241f98126231c1da84670f160f943f3815511a6189432981f90d2d0dee0498a3f117e0f6c04188cb0d762dac2f08ded0b52234c1bd88df1bae13c427b8df5169e2eda6fac0831196071c06584a5090612043b0437b8106232c0aa807100b201cc02d86750c4a188c40d819b044a0a1c1bd8abe9bdb020c46581551bd137966f288d296d7020c465815516d637a646985b51bcb020c31e88ca96d72dac04188cb0d760f6c30581cd00e601c4037869096d7020c46585f31bb528fe04188cb147e235c2f785f31bb6236a5a0c00f019d28fe04188cb00e201bc0398b6b11b617dc4538de50fd628fc1578cc8947f229c04988c708ce28fc15d88a2947f020c4658155011e023426d810d147e22cc5e8862d0b6a071c14d8b409bcb2dac46d80831196177446785f7114e2d540ef82b5057622cc4518d211542237a6c8ca3f11652dae5448b6a99f31c6c36b4b6b96d618b404188cb02aa01c403780730dbe16d467c8de5038e1a4267cc15500e201bc03986b9052e1a425b5c7eb0126231c23386930ca62dac46980831196055403880590c7a189461c85b503360bfc1124b6b8106232c329815500b2015c469863d0c4a30e42da8de903360c6416e8b419bca1ae2590c083119617dc048808d16412ca606582a29643073410849d3839a0a7a40ec4e70d8d1e6e14786b889ab068c0f7449983de0a660d186b8814b1774363408389aa237c3cd86f709aa237c5b5879b0532055435c88d70106029424c86c4814b1e6c14c81550d72274c451808f011a01bc362810509b60292041c29909aa237c3cd8b2113a6228c04988c7010620745bc86c514fa22ec27788b3116e0e242338b29054606b42d087d115221cc452487e909220f9c5e88b250a26145401f827319f12ca604988c70f36274c45184d511be1b1427788b708ce2de445d838914fa22cc36b86db164202b414e849516521e844538b9f17a12c8631686d70f3613546f642999682364414c8b2109aa237c3cd8df51bef1bdc3624df59682364405689d311461e6c5bc88bb09de2f6445b4d9193a6228c3cd8b410516023c046806f020a043426d80f09683135446f879b0b2e01c4037805900e6332437b86d7055e229c6c88b28893312645a047a78336074a3cdc4d511be1e9c37e879b11652c3635e87f515220c1458686de95272a4c2004df389ca12826f7c0ad054d29462428a508f4f1e9c46d4deb94b612425ebc4e5019630ca4e9cbd713a6236a594c091011a1b0c594820693a7135446f86f70db6274c038806f00e634261878d0897af135446f82d117ae22ca6f4c15500e20164039805b0dbe18943118305044a004c43d8485083d379624484870ec1378e37e833c9bbf1bdc360435186a222ea6eec1950b39369617f86de978b0acc46d44d5978a236c039807100de13543484d91833a07526bec30f0dbd35860d68b2c89ab1354459830f0dc60244047835f1ac20a7c0d68b21178a2cb446d4d6180e201bc6d24d098562332264fc011019d2f2e5ab86e6978b1354459870d0122023c1b38bbf85fe2f125dec38b15a11176295845c9777075c0d54bb782aa01c403780730d9a1ae423f8c6e976306640e944d589aa2e9615a88a6972f18c439d4b8b860a2df631b86de96f71234245876096ef0844107819903a92d261ba83a6967b122435c44d58f36135446b88d315671c243dec6370dad135626a879b8572236a26ac68d0126231c371859702aa0244047808d00e201640398b3d1176135415b88a309b6043455986c7150e17ac45b88cf0d161954694862d11a6189436f829d060a32b410344d59bd2165c59e88bb0126231c45f852703ee0c7c041881d01e6377427788b708ce0e245a4879b0f7a1f9c3c584910ad20f9c26a803f0c622d363ef87369693024c463852702aa296456586e7160212ac32988cf075a17ac2e84b3d96062cf415b88a309ce377259ec091011a01c402c805b1b6211f42668bf3074a004c1b684c516fa1b1c0ea85eb16f52c0e2718a869567023c0468057140b0434085809901a922be1378bb091571774361485b876a1fde502878a8f730d140d082f28f6f122c35c440f891a103a3c2c1550a0e1ae41438bba8e830a343b0443f887e110c3494441858a3322049c0930e16110446d4733883a1412049cd090dae024c46d82bf114613ac27088b711761af431687f515222c1464f40939a12137c45d84d3117e13b445184e9116e1b5c3168093011e15fc28d8b8b11961aae1c4859b167a1f221bdc37b083e12343b044418e261102307c305164105560aa8bbe89ab0d3c59241af8712286a0aac60f11b61ccc46f87850c5a) (ReplayFast.packedGroup 6 0x11c08481050aee13c2390c53f0e4106a6313862303520892010c0210d7938c606382a086170c3418580649c5b38b42834e2f88fe29ac716c505024610540324e2b891612343dd4e298d861b142778606971f13345c74c2b860e30aa713c2bf0572239a712c8f705a2255a63fc50f071231fc56f4e238bd2361a710c1bf053d387e36d86d70c9319245744c7d8ba631f42ea4e1d8cfa263210fc21f0015386e36789369c330684114807f185e385e2ec85d30bbe0f4270ac6810de123b623e88ed126e11fc368898498971b3c4c942fd85fa0c5418b8c4a85fb0bf453d86de9c270bc40b1812e85fb1adc06682a485f70bf417d80649c23177c0414e0f8dbe38361848e0b860e0192704c6db0dae0c2453d4c4b8d66019453d8c4a9c0f1b344c94e058df2363a701c70f1b1d3806359867f0dea114c2ec48ed88fa0acc48f82b9057e25344768dff85f236aa054c4e5093a0e6c25086850152032448b8131025a223c519807d0a0a2f7c2b886df0622246415c892d0dee32e2054c0a91bf52ebe1738bae9bfb19a433580089bf702fc6f94dcb9356143c4cf403d807a372a6e1c03d1b850c0e01e83029b1f00f46c74dc5807a3712540c03d1501366e01e8d9a800700f40014ae9807a2ba253dc03d14f5190601e86408dbb00f436e4a33807a28ca64dc03d1935299e01e8a66948300f45204a29807a28a231dc03d0c75285e01e8a16941b00f4506400b807a002a004c03d0011003601e800c97b700f45ed4a0b807a282a4ffc03d13fd1e8e01e87a28c9700f432543bd807a0ef24f7c03d13dd011601e8044945700f45154065807a0192352c03d0d4915c601e85708a6700f42994df9807a01bc004800d001600e42eb4df58196051c69e86b7094137b612182a4998700f40068cc297d300f42a6854f17d137a601e81cd1a5616cc21b8dc29bcb00f42a08c270dde0cec51584bf098e12240764301807a0c026f0c24504860a9a6edc0c710bd010e01e85e908060ffc27780429baf00f42b886249b8f12fc26484d901d9369e01e848b00ca10442824d91807a0c2418382db00ca10542844cc5807a00346624d7f88a22b9268fc09901d930b60b58c2c9a3b1ad42ea886719ff09940f74ce599ca12c2656c4a1094a13741d24b578dce2d5c2dd4bcb8caa2f2c5504c87933e1b344e54c11807a0024006805c979f18a4311826104492f161398cfe977f00f40058009001a1dda5dbc6230c4e164c5d7c25f04492e964a186d113392e6e01e8d7f0dad2e4601e870d14512dee3ed87530a4e2c023a2c44d06ea107a390c03d082a019408e8506822317ac2e940af8e7a1c8405781110e89290e2f68a4296f31a0437a4a8d82c22a325b5c16b1529118e09182f0870f118c1c383dc96a3010427a4b4f8ce21bba5a4c337066a3322590c16b0afd0aae19482aa963b07a41064b178cfa24a258ac41d07a12bbe1c48ac695bf14742b24a99927a06dc4804a8f82ce0cf2546c0a1025922ee01e86f311761bba527c389173527ce01e8009151d277e222842d08f1276e0c6818f028a010408448df8aa2236e33d86ee91af19f437848d3876a0e242338ce51601233e133868691970f5c463c405080e10cc1d448bf84b2083a45dc167145522de020821091670994037c03d00dd229e33e89b88d0b00f40a080648d071a0c03f8684914700744f948438062277a0bdc08702f51e4e4248c868cdf115c57745e78cde179a3b0c58f182116962c98dc68a6b09746564441889a2d221bdc5a51bc10d460d38842869f066c6d341558142347a049c58b1a39024601e800b001200343dd408d807a002c004800d1011020e56f8073807a0024006800b107501c601e8a9880df002c546403d80e601c4037808d199200f415888a2807b020c465803d116e024441088da812301cc038806f011a1a42047c5250955023604788db1bb600f445b80831196024404681cd0bf20842047cd9116422e9202cc00f038e1ab201ec03d16a214d401e8b5100b22c5c36f405980e201bc03980591991016e1b8847d0745016604188cb007a2e445e24057869e15a201ec083119600f402d839906f637941a883db0126055402c80570dbe1b5c38d84410bba16c404786b9175e067418c828f0ec1023e23e808e8883016c1bd88df0126231c46b8467007a0e044678655088211f43a088be8883235c1bd88df119e195403983db007a2adc04983510106232c6f2805b0dae1c6c36f8399118e119c1c08741117e13342208bf28e830ed43c983dc8883055402c8057098a1ae45d780990e820c6208fc28d0d71016e469806f00e201cc04988c7007a0e0446b846706f6237c45d8de500b60f6c1d1836f088231bc1b8801302aa016431482250d720ba408f44418a42143c63f856486f737941bd8b1911b50dee1bd8de511a6110401e83db02aa01c402d83a300260dc41b7862910861ae2220cde50dbd0dee6f288d3114e233c46b8093118e119c01e83810106232c0aa839908820dec45f83b5149e1af2220c07306a222cc038806f163a1102453c03d07b60554038805900e6016c33a89db0c4618941d1841f08fe229c5094a3f82e62c52453c1a70ec20a3c11247858e1a1b5a1bdc47d0d710d461a88de511be2efc36f43519bca2932047c15500e6120c24083d10ec206642ea403d807a020c46581551bca)))) (q (q (q (ReplayFast.packedGroup 6 0x2eda6d2c1f31b4a3a5436f82db060e0c247358065073a0e5c77c4efd881e3b9c2824efb8012113c6f34ef99de23b4e4008de7891a379a74ace951da53b6e76d89ca9def26e432a89c096db0a2c5b64ef5899212fc26d81549de71a240394ef1885e0dbc1d14eef928a3bb636789ca9da70cfc75c8ed29dd724dc5a188e49dd332ac4a34ed383e63b4c245848d1d6e01d419e4ed38a0e14140b18bdf1d5301fc19e4da59b4a3aa47694ee797be0dbc03c4ed39b4a3b3c23f86df1cd61b5c757835319e20fd467e8ed30a093b9672484c495332a6448b4edb856624ba76bc3e91d093a2e49e86cf136d3a161b683d09b4b2bec75a8ed71d163a1436b86eb1b4a1c341a24da59dae2bec74581f31dca369474286d70dd63ad438d853b1db53b9676b8afb1d0a1b5c3758e8b1d6a1c441a24e9992d63a644dc40818bd60202745ced715f607cc75b8e8a9dbb273c156895a9daf07cc76b8afb1d6a0d1c57d8ee3108e3b72771c54d1dc3141476fc48b091a01e276ecbcb1db5211e0068009108e0ea276dc00d1db300244004ed79d2a2bec0f98eb70a0a3ae419f4ed59d622712757c09b1d5d3b4e375833e9d6f122c24680769d6713142ae467187e610cc1d545f187d20db401341f38ce207cc767800b1d6e17c40f98ea99d0639aa2f8c67103e63b3c005825f04ce17c42c485ab0c4a2f7c7358ea91d653b4625b83d09d9f05ac0b18a6a8be317c475bc5931d7d17c603d81f308fe004c0078e6b025a3abc0308ea7074907ce338801303e63adc2c485ab1d963b3c005812902d614245ef841504460e8c31285df0be21a2a767c28d04c63b3610e81aa9d970ce419d800a9d6f07cc146867100260ea457d802700c2018c1fa83f91d0a05ac0058071043a3adc3008ab119ba2eea75bc16b00160ce4197821d00e20a340078ab101aa33740d581d70bfe3adc07881091d93389c75ec95b1d770adc47d4eb7890a14e4285871b05b61b8266ec6b31d1507ce009800f03e61acc2d183a915f6018466e850483e719c475b83f907ea0e0475d85ab0bbe17e41ce85f51d7a2f7c75f800b02d63afc00581630a0e07cc763cea1067d3b166558c5d128907ce35b8ebf001605740b3833703e606ac10c80650dbe2ba40a48b0f9836041c73d8a5b18be260458788fa9d872514760c2cb11c93afe133825f0c493af67598ebd02d6002c038825f03561adc754850a9d7b142408e800b00e2097c0d586b70a093aee3388eb707ea004c1c083a915f63ad40308eb3001e002c09682670a12188c75d850b090a157450d8d47067d286e0d68a1a9d77003c09685091d731bac36b4eb78026009c1d185890b5601842178eb39d663ad60b581630a113ace007800b00e204b412f850b0d6e06aa758c6cf12813abe0a0812c9d5b06fc0d54aa3932626fc55189709d5704b4754c1430dbd3a9e1fa84a085330a642ec46718ce201fc03e8347149a0cf2752c1090216051406a4ea3858624b2478c8f109293a863d186de9d332c044c64e958dbe0d4c36b4bcb8a9a1422338ce950ce1286e4d88a1b138519c65e5807f00fa3a84338864b068939fe62f89c28ce317c42a686711d3239fa750cbcb00260ea457d802700c617942ff8e8b0d663a8455881d69d4301fc36f828d05b23a7a74dc1b714352f2e74a8bca9d1b3a344c44e89934a149c4c54e879392263c29389a897973a1c744828d00260c6c5e585890bea16ac2ee83a31d3610bc28d85470b4a1b7c16c81ab03b227044dc89c50caa1b9c4088b550b7e25ac74ec3b5131932a61da896a97973a1c744828d00260c6c1d48afb004e018c21985a507d217a43008e9d0a363a2c3598af915621b7c0eb82d90356076465489c1179626e2654c915195224ba74fc1f303553a762d2868308b13a6e74c85ab0b123a241468013074639fc21785a50a121a0c17385c903553a662c4828d17653a5e4c8852713553a56741856e9d27163c35c4e879d123a1c748c53b1d1f1b7c36b82ff0e353a3629389a29d173a0c2854e898a9a3a1e742840d1c1d3a162848e8385b61b7a740c0130c06009c2c78ac09cff16ac2c4828d00260e8c21784330a12116417383d51cfb172c0d54e7b8fea1af415888fa9cf32a442cd89b09cef0c2403243f187e210cc1d14e75850e333a739c065082a2832231c30108c539c613183448e67058405080f0864f122c3994325864a0c9c4ee4e6f839a0a9a736c6b30b061314261845304a5390e0058e4290ff0a1c43f4e6b88fe15bc5ef850a9cd311fc36d86d70c7a29ec0a181490ade142c5ef84a4885b0e3c201842d06fd38c6032830b1c612c760df8b1c9ccf1ae4144828b0071399635a82a29cc7160c2e885d90bc207ba075c48901d61322730c5830bc2397e0e086a89cbb07241534a8b82ee05e45454e5b8e6e00fa72cc4cf1b9d2d160658b44822f160c2f085d28227044c08b4e5795f6100a729c5531ca5395637c8e1e9ca715440374e118b063842728c1290121393e2b6849c9c9b09ec1034e4b8a1e353a724c3cd0071391e00688009c8b1e8c3704e43801200344014e418cf219dc4f9475b8eb61cfa71fc41d179d38f633a88009c770034004800b102d38e66fc80730b861acc264423b841e083411d82829c6f01941d0849c9c6b163c2c680348d5b1ab4068805f03a5111e22383d09c67011c27881088aef) (ReplayFast.packedGroup 6 0x16ac2d18bdf0a0a1adc23f8485091a1bd403a86870bbe17241d181ab00c63862628c00902423d240324a578d7a0ed452b4c2f97721ae250dc97b12e62c044af46658d6e30bc75b45c5816a297a115cc71118908a67788bb71e5a002a0b2c66502ca1acc23f848d0dae1b7c1d480270ce22bec03083f507f208ac03e807b1e7e08a431185c50e361a2c187835b0bda03540868cab0eb73b0c48b45c5845601ec0b286b308fe2bec1148629069e123403a81a1004e0fe436f85f10cca07cc7a18a4d0c0a36bc10341bb8eb606ea1f9ca5f027a2b42114c165091a11fc1d4822b00ea1adc35986651daa01ec031822900fa07cc1c0854f0dea1a1c2e48a1b035508ae0b2847f0752018c0308afb091a1acc11586230c523d6c5e7422b82ca11fc57d848d075201840968509045614f476a422b9daa059423f8afb091a0ea4030812d0a12146c01383f907ea1214526818d138608ac6ea80d084571af43f98acb131a12bc06c810718a1085e039876110750596332816500fa1d745ef841519fa1b7c3d183f507e61b5c10b871b0a7e34bc283421782ca1d7457d8cfd07ea33c403e8bdf082a1b7c1fc8ae90a9e141c0ac81610216333a0b2c665045617147ab8eff0dbe1b5c7538d9b0ada14ec6788b530292105467e806515d20fe411e824102ca181410b8f311d023bba10bc8b3040d059677f86df0456171475386d70ada33c45a9841515d214ec0b2821700123c8e6648cc30592331277fc22b0b8a0ea40138afb00c20fd41fc85050a162d4c54686d71b3615cc0838ec8908f2d0c47e45c5845619942e2860307ea0fe41f488470dbe0e6c67886d71d4e3a845748eaf0e3615bc3748f311d023bae76e892c9d0336dc6fd8e269b6f36dc4044a4b813200d2423c3a915f60184282850b16a604b4546851b1e9e043c007854d0a923bfc33e86270dbe293410982f5031a041c75e86bd0fe62b2c3fa87551dd60b5c18e894d1686239a2e2c22b0cca07cc61f8f4102ca183475383f507d2292c7a1855c84573c8c332822b0c060fd479383a915f601842858b2b025908ae76a8f230cca07cc2a6854917be142c5a985c50dbe33c436b8a4d02860fd43748bb91e3a0e943068e810d7207ac0318a21045609a41018e648b8b3b5c1d48027108e018403185ed1aa61a045dc82850ec2171279fc53f1e7d3d6e096821f08ae1422796c62304c218a210bc58b0cf23cc431282171e5a12827acc6cf12793d5e29e8f210a0a141c1fa83f315f615ec0ac8ea69eab3d4432a8f538d9e250a7a8c6cf127d3d3610b8f4d00ed3d3e1d48afb00c2018c285875d151a223c00784c5110e1574112c62700fe08927a6c1e703553d2e03d868b1e553d2633e82170c493d1e093807482cb17b461f858b19fa0e9479086230a16018433c81651e393d0e7a18c069e8b32640324f438b1630fc6a6854f0dd236a4312825d00e5292e2c58c3f097e292c2a589f31c8218942ec82170a693d062c58c3f07522bec03186290eba087c5e74f3f8a1215ec0ac812c9e7b1a040f585d89e77072414f4f259dba24a278dcf1b1cd63c942504f2988a22f7a332cf290ef23acc3328f0b0bfe0184031842f004e3c842858b530eba1b7c325810f111e33c43de82f51bfa15b40d4862700fe084c2ae84cf1e721b3c71389449e73251c4e5895d0d7a0c743fa875505ad3ace359847f0f7a2bec43946659e5219941f483f50ef21ef436f869d0e1e3acc1cd8ec595d23b1279bc31f12613ace1d48afb00c2018c282850b0eba06a444780a100fe3aca79ac6cf12893cce262809911353cc62c9821f0c493cbe2c982190c513cae08e81271e560192796c065044a030c03b4b538a0a3c94285466599fa18243328b529e57326403a4f298ef23b52793ce6b19e23c960b28eae905b043441b882d02113c8e2828f1b15f507c60f8822b04d13c8667e85049e3f153c3374f1d801204b278dc5051d4e3c6603e8bde8b8b08ac13485c50d713c5e29d84589e2b002c4004f13851e3c4614688009e1f0ce42a6800c9e1b086c3144f0b8be617fc1d24f098d720a3c146889a9cf339e43fa4c378a9230da783cebf043618943148f0588361a2a781c16713e53c0622b868a89ab168c61f85e1142619d476b84d50bb13be635c887b051601d24ffc70d13fd3b1e0b5854700e2003413385d89d570a24145889a85b301f416c4da584ce1bba674c6cf1305337637e89fe9877317c42e895a8cdf00341a9c00b1db10b6603f834683e736940f983530b4630e4183830905b20194217862886a707cc1a9847f0dbe0c1c18482db19d201921a9c1f31b4a2bec66e862905b21b7a1a1c5fb0bd21a2a173c6230c4e1acc173850a83e736941a985a31d7e07cc76783a106863afc5358c3b1d5507ce6d283530b463afc0f98ec702d619bc0068bb7073a0d0e36b8ea106853b1e6d283530b463afc0f98327176e17e41ce85f519f630ec4028c391d423ae65748c5e9877123461d800899f7058c03a848d0a0d2ede7788ef907450d4e6d281f3176e3b3c67d86df0dae3a9c1a983438dd60d0a753c47f0a0a141c67e8eaf1d4d33ee0f98da5176e3b3c23f82671d2a33ec20a83f509423abc5358eb91d8d374e15f88f2976f2bec75a8e951dfe3b7c282866f08ae374c0318bb69dff2bec423800d0a160ea43598ef980c62f3a74ac26718ae)) (q (ReplayFast.packedGroup 6 0x9c57d8601042616943f082af0ef5084e0ff847f1ed206ac013860117ea24a20ffc47f035607fc24684850d66043c0f983810bde17dc2fa8ef10c3e16943118b0f0fe238ac40b80150ef6194c10983b5100e119c0ef8aba8c3f06ac23f848503fe17d42f783810dae1bdc385896b137226344e289a719023bdc3a041ff8bba17a401341ab9ed207fc0d58eb30b573d044e141ab821e1b7c36b81ab08fe07fc57d848d0d6615dc3118629161e1ba447845779ed2043c36f82ff1e4913f640287e10f5e3a6c3bd41ab88fe07fc1d480630be22bec3388027091a043c7b485e50bda075c36f84fd1d1e3d940d58c3f16163c8a0d5cf65091a1acc1f88f5b0a7606aa27ec47f0752018c7b480270bda075c2f88afb091a043c0f98f4309fa20021f8c07700f201d477941ff8aee043c2d581ff07ea11fc1f88ef1090a13c424283d51eca12343598e031b3a187a0ffc57703fd06ae0d586b70d66142422c82e11cf906ae35b86b30b92115c0d588f185c2142227ec6b70d6613f44788c0d1c023b322bbc47f1ed212342ef83a300c203542f0848507021b5c697880510161f8401a8a5f016a15dc3e34d2f821e1b7c23f85df074610cc77885db0b56123435b86b303e616944788e8f1eca3d8c29d850905c206ac2e585c91e2d23c635b86b31ad60bcc0d584ff0b921bd20ffc47f1eea0e8c219848507aa3bc42d5848d0d66043c0ff8e031b3a3d9430fc60b161e1a0c78b88010d6e1acc7b341ff821e1b7c17f847f1ed212347ba83a300c203541c081ff100a00cc40587e1006a01d452f80b5031a041c3e341ff88fe043c36f82ff1ed23dd477885ab0b4a07fc2f98e7e83ff11fc778810f0b4a121436f82ff1ed212341d1806101aa1adc35981f30702182c74784fd1ad6063417981ab09fe07640ff86f5021a194c69786bd0fea1fec52d8ad30c3e23c27bac10f1ee70e747074f7184460bca7b7c15509893db618f89569ed7168c35c4f699562043a7b3c00b03ce3b3227ec1290a9e13f27b2c1290a7e14226b5c2e1043a13f45e58d6a9ec712142d585a31dae3d6a766cecd00153d6e10b86651de535ae2a7800a961f169403c82378c463cb4345410f821e35ac58786d70dbe1c3411b8a21074a180460d4237821e1b5c35f86df15d210bc7b08b0f021e1b7c18b8ae9085e08a418a8d6b004e18047ad86b916a608dc7324f5b8d663d6c76a488380fe220a112c5050a161d74443888f0aba003c1128b2a9ec311fc5a984a09eb717a42fd8f2d16e2188c5e78629091a0d0c03e8f5a961f35ac08785f7161e1b7c1d0878515d2306e60d8f390d9e3d7615689309e732454762c2b512b93b0e5ad88fe9d7311fc5a98e6b17be01f47574e9f92ae38ce15a890e96e33cb450c8b70961f043c2fa85dd0bde168c6b58b0f1da935ae58c810e846f067c41a42298d6e142c3ae8bb884271c046b54165874e131a087c2371daa08dc7778f5d187e05942f085db046e1b5c36f8ec50b46043c38d8ea1061e0c44189842f07422f3c31482291956003c0d38e9f122e03545d98e331d85043e36f82f50dae1c4c08783a11d71043e61f8ef1045218a429f82130a12043c79c86cf12020b3c4984f5d82ca08dc36f8ec50b463d742f98b0f07423bbc36f87a315d232847afc6cf122e0b144984f5d8dae1b7c76285a30c16192c439842f15d23d72762c5f9073a3b127aecc5f1ddd3d5e15e890e9e9f13846e74f4b890a14e42824f41856624a279fca8d0a0d3c76655893a94db12145364e9f82d23a7a77fc16109913a7e0b085089d3b1b3c49a4e818a7e14240ac857e9c3304fc5dc4cf78192128250cc41b1431328649782c512b931c66508958985f2efc5dbc6cf1c852c3e77883a3176e188c3148f2d00c2003c7ad807d0d152ad60a18bb88ee30b5c29f8f4b0a0d0b5e20d853b0a0908de0b285a303e61b7c3bc82d7046e31c418e8143185d1d5635e89a70ff62b4c30fc9b912d6320474e83dc863b141c285854d17bd08de16b81650dbe1b5c6ce877919ba168c0f9838113da0c7428d854f0a921ba476b86b91e62188c3128f43085e08dc1a88ae900ca01dc0a481470146187c3aa89cf138d1d564e7896f135626f467b89908c3f0e041fa83f9073e17e4587431d85ae27b40b286df1b3a1de466e85a303e60e042838c070a0a050c2178a8d00ca2ba47a482371e3a375c0ac8653063a0e9c52889cf12de26ac4de8991138e119c3a0431d87020fd41fc839f0bf2304c58742d782ca1b5c36f8cdd0b56168c0f983810d6e11fc242848d05ae0c746d684fd0a3615343748ed7042e187c1d18a2113861af43f98acb1436297c05682a28c3f17e41ce8ae91cfd13f637a8f290a110c7623f816519ba16ac2d181f31b0a08a42fc831d0c4613f437a431d891a199404682b519890b5e0b28d9d090a11fc24686b70dbe0bd43bc8cdd0b56168c0f9838100f6153c63880751b5e1bd4603861f0746182c7788a210c52142410981a1021e1d544a2896f135626f44c889c712b6119c1da831d07ba0b5c3b8878a8eab1af43fa87fb0eaa2b4c70c82a3015a081c52f803b12be2ad44bf4e199276254418e82d68c3f01ec35b85ab0b46187a117c697045e1a4a478c8f112ed187e2fc839d1d3e187c10c8509023a0192697c96f135626f44c889c708ce0ed455dcabb0b7d31c62a7807b00fa) (ReplayFast.packedGroup 6 0x16ea71fc47f093937be03c8420848f164c78b824700152cc60d68dee941b004c2c88e3e848f19ac79842198b2210741bf8b31141906f60de8219048d3ed60c383669f5f35ac75580bd0545358e0a3857e9a2710542d24d0188c610543144c5f8b22107478b8d631cf9118e143846300c918261238bc1035a06f40d787f088df317c6898c5f1386192c62f85f30c12043c2378dc1125a34044894d758a9608840044a178b260a3450b465f8cbe35d27d3c32f0662330a7b3c591083a3d9a73bc6cf1275317e2f98fa718be18225bece0d16f933160048cc498bf18dc087846f0c6e317a722c43d0b71317e6e08e4518bd11be31b841508de10e2722c7111c8939464fc8c2b1ced370657486de93f30bb417581231f5d1eee31b8e2d04360c1c4fc8bc10f76164c1468f171b8239441784fad8d9e2402692c6cf1a4918e631c810f1f59208e2c888229f67077433085ba9f6310ac2cd4faf843601927d6c6391f513eae018802f0b79300e31b8e2d04360c1c4fc8bc10f5e164c1468c031e2e358c178816300153ea620a84389f4f3d0470f86a10d9e2ac44a04fa588fe137424e4fa387022d8408747a7846a1e9a7d0c7df02ee15aa7cfc437021d3e7609f81889f37001c2728cce9f0f1e0400f45f39f0e169c7ce8f9b0b0a18f42f985b51f1a3ba40e581c1179e10547504f9d9f0e272c2d3895d1f36161431e85f30b6a3e34162892e9f373e1c4e24f97818a001a7c6cf9718713e1e7c38f350b4e3e3431e85850b6a3e1c7cd81cd0382072c5e784151d423d7a7cdc5a71f1a18f42c285b51f0e3e647cd830f18713e6e31e85851036189432986bd0ff632ac4fe893f16b624027ccc63d0dbe317c7cbc2410c7a16140e38ae9082a2f3a7cacb9f1f2727044d38c810d253e4636789169f1f3e144704f8d9f0e3ac27c5c2bf11c53e1e2f9864d0b520c0c7c34f8980fa14fc5f14f878be618f42d544c1890a14e426884c093ab13944ea4f85818e0a9a4eac47f13a93e0e26483ed0985332e39c8cca9f030acc48d4f7f88fe03342524f7d8242141a7a7c47f1e9d3dee15e89008b4f169c0874f799c5a142435b861905e13dc62a7854d00ee391a5a7cefb081d105e20b8ee2961f15345a745f3821e3dc42c285b515621b5c2f98f6b1ef230e41848065082a379c5874f79848230e22f9c5850be61a7440d86249ee33dc474786d715621c4c7924f77851e3dd624686b8859f0b3c4874f719ee2270a5e0c28f17813dc63258e9a9ed7122c20e837f0c46115411b4f6984ca1a2a7b3c3c106fd3d8e24585070a0a048c20880649b6711fc2528db30939279e4f380789eb7043c2da457d8afe0fec2be4cc38012330a7a1c6b705e5358e3358d629e4711042644d93801a27cc6c94f17883619a43114f11893a129406584f69d332b2c4c689a70a4e3a6220bc41700f13c2e20b800c9d9b3a442644eb3950a0bc412f82269d370ae44ab4e918b0e162401a4e7d89160034094850c9c17011c0824e019dee27121eac68307aa116478a4d6b807200d426343ab8bba17a41d54d2f85f60bba482c905056a2522654c26104ba176261fc54d0a9e38540064a23860e288a087c10f0022122c1b7837317eb1b7c285875d0d720b7c6d64a198a8e152c006457788ae1a221fccca917010d0e4d8896b121e24a44be8a6111ed0a1636f83951c1507fe79e860c83e70ae415e89028357122c3ae8a191e5a0032087c1ab021e1b7c0f9830709a907ce36f857703fe06ac0878f6903e6146c6488de70a161d7409182df05c22be418386d70dee1afc384870b0d723dac1a18e93034a1a0c1fc8547001609a413582850c02046c406c9c5190227044ab8ef70d2e20345b143f9860e01940788bf5004e03541fc81090bb52fd61cd89b9138a25ac4c689a71dee17965bd8ac28bb724a415888f68aef176c36f81ff0356043c0f98c3f06120c1c36b80650dee1afc385842f1bce0d0e44d887685931a2c1a185dd19f907fe2bb81ff0356043c0f985e5187e0b2436f8bf51786379c285807700f20b84313868b0dd21b5a164c10f0aee06ac36f82c91e1610bc28582e10c4e1a7436b42c98dbe07cc08785770bca30fc0d58f69059130fe2d28501100d0b265fa8bc31bce20143f082c90ef52f0e35a85011785300e1468c0297eb2fd42178e0c97eb142c55dc2e10c5123c61ce8e0c900f0a347b845e58bb615da2efc2cb11ed13562828507085e048c03241ff821e07cc0ff8c3f161613541468223001613f609482f289ab07fc26a858b0356043c7b4879b09fa17b4013820b0d7113f61c0879b09f9176e0d5810f1c5a168e18386de89ab07fc0d5810f09aa0a3455f44d5835607fc0878b0b09aa177c2f080470bb630fc7b48c390dae3a3c1838e2d0ada15cc29c853f1df633246ea82b10f8d13560f9867517f613520ffc1ab021e168c0ff85e519fa379c40341ff8356043c0ff8e6b0256201e2f888008ce3270c4b589c1134e1af45298b248c3f114c22b85d88be3163c08f41ff8b4606ac0878f690752009c57d85f100c617b46f3850b0eba14140eb81ff10023a44146858f1d9a07b400541ff8a9a187c35a81fe8c3f20042c78ecd0b92085a2d1c1ab021e168c30f8e6b02563c4435c461f8bbe043c0d585a31de207fc2854213851a0fc20ffc6b905be1b7a0d5c10f1ed211fc24681ab03fe))) (q (q (ReplayFast.packedGroup 6 0x1f2e2f981bd0c0a180c0208d05152618b43e54a9395262fbc0c24f05876e28525f7c6df05fe3b52549cd050be606f43028603030a010454983fb07ea1af43fd8b9f13fa2a840ec8bef0c5a3aae36f8fa90f452fbe32a8bef16592a4e2f981bd0c0a180c0c28bf715260bfc3d18311062600f420a810f08720fac23582370d6608942858a8d09892a4e68285f3037a181430180410dbe18b45494b3f88f2142c2838afb167d39ce09580789a0b06f41148d0493e31fec3f98b3913e20edc1dc89fd142a16ea682c2b312552fde0208713030e13ac2be8d051ce506160c28bf7138537f6272849c97ef08a410c81858be606f43018bf7030a37f438d8f350a661b5a6fecdfd0a663cd26fec10f18be383479a4185837a2fdc7a686df0ae2191479a818502463de40a5853b0a7e02ec661822105e21adc146850b1be7107403b4bf79d5637f4782862d0a662fdc7a84d6188fe37ca5fbc5f3037a180c3028d610d7a195402087fb173e27f434a8bf715413c160de8cf91bfa3aac7cf862d0a663c127cfc5f3037a180c7558229021e317c70686cf0566245a6fec229037a37f27afc4151c193d3e7068f529d5706f47558f4d8e361b6a755c2290be606f430186051bfa358c36f862d1d563c167a885f3037a180c275860500822a4e54986bc9df703246784a938caa1fd43fd8a91173e27f4349845b15253aae0c2805f09d601040918f790a7239ce29f8dd4952719547d18a929bfb2564162892a9ac715c436f42798c8a08cc13c8dd70c52114434542298be606f430282291ac6270c1878dfd037e39cc245848d1b4139ce18786df0c8a15c4321879d1e69358e11489c3045206f42f9860317361c6c64c88931e6934065cd871b1a023262114c229061e39cc36f8d630ea23ac2739c2291c9b0c3c36f862d165a06b46fec29f0d6e2cbe187829f054e0a245974d638c5a3582597c30f0dbe190c2b886450f3a03045a9841d1b411e760918c3108c508a60de8b2f0be61e740de86050c0608a47644d23862e0a7a449c0611b820c5c02f8287024639442318f7904be088c29d853f182108a66808c991a462ba47cf8ae908da0c14680804109d610046b184390c5a1b546b0879b1126122c1148b530545358e206841107ad348e36f862d1ac20a7c1438eb0993315c40878c990dbd340627580c7030a30ca64ccb9b15d21b5462fc46d1f512f6e5ed86de98070a1c1828ab117b70a8406385708f3b17cc0de86030c0a1e740de8b2f8e362e6c76a8b23860a1b6a3cec4850a72141c3ce8f4f1f4a0fa4260c15509811e767a58afb1c4e121426885390f76141c7a5879d1daa0c145588123053e10c40e480648f3b121426885390f76141c7a5841515d21e7434282a095a30a3c0958bc105da097c1988b4e9437207c7174a1983ce39323ecc0550f6a145a3ddc7d91d551e760e484851ece3aac7d78dc3001e164c7978c991e9a3c123cdc46d0af11b9638886e106ce060c50541bd8c9606f2123c4e51b9d067e0e9819f033634020dec1bd139632840de824713891a9e36d86a10dbd1a8e14682f08d3f1a8c6b18a0a8d3b048c285844f1f4e0bb2319c25f05d911c62828b2f0a1111be36d87bd0dae282c5ed81431cd6001a215c00d1a450b9e00780d084ff072410341bd837a09fc4e142dd8f3a1e6a13fc1bd1daa192c6c786a1156208664ab82c5125106f60de82191e69091e31b810f1b822e6c3538fa8843318dc087869d16f906f6215846f0be606f410c8f590c6e043c5be806100c610547d48de70b4a1a7c3d785911ce5086610c8f510c6e2ac4493864b058a255210cc637021e086432586df0dae001c35381491f52370403283071ebd08662ff868d04321b3c41588ad126624d435e8389035e1fd41f98ad1152209fc58242198c6e043c23886bd0fea1fec3f987fd1522296c4fe8acb0f8a08ac3198a1b090a152c123821905ba19ac6fe8a191015086603084150432379c40542dd85ba3944173841d10163bec1108e0d178118ce2388d2515521a3463086330c6e2ac47c04633941e2c1451d85150c651a7620a84390d4e1b5a16ec6b50c4a0b7436f44718c6e1c3c2388e0d0dc11186183821b1e1a1ad417841bd885611bc2ff85f3037a26bc4b386bd0fe62b2c5808c03131106f60de8f510c6e1eec3598e2b0dae088c34e8624837b17fc372868d16461af43fa87f30ffa2a4456587c5155208ac3678d25037a24cc49a8389160a06bc2308c5e837b17fc37286370dae1b7c34e8d91064e06f42078a17090a205c58087f0885710ac7db8b231d2d3ede215851b0c6e11bc2ff8485064e141c282841508821ef434e8f2b048e201405084c8885717cc237842b1f6e2c8c7464fb78a36300e2428c031eb110ae28d842b0dcb18dc087847f14d6141436f83270dae001c20a869d0d0a3cac1838eae885717fc31b810f08561b945918e888dcb1af43fd89fd15a61fd452d8a910bfe1a345548b230c1227e43728d25158625cc1c481af160a318462fc3f30c6518264b0852712c910ae28d8637090a10ac5358505093a001c20a84cf1b82333a215c51b0d7a1fd452d8a91090a1a3455481bd0d9e24cc49a88ad071206bc5078b0507e609fe2158632837b18dc62f8e2d060e09fc10d81bd0c122f0440549f98116021445e83b507c918e617d89f888e311c431c4f1783ca) (ReplayFast.packedGroup 6 0x79e02a81e70b4e18f42c28a1b19ba16d450681cd038230e418c81430a0e12346db4ad58c2236720f3c055167e015456a867d0cf6086430181e70d661adc245848d139e304403a81bf1a4615c414f810f1b820c546d784151f5218a41fe8535040d30460058c110dbe370418b8bf7882a11c25f7cdc1139d2f1e7cd8e3e95ab015456a8b3f8dfa28a256ac1e70d661adc245848d139e2b442b8805d037e348a568cdc1082a188a449c4271f61079e02a89cf0a0e0c9c4f68505082a37042b886150c320474090805d0016079c4494aa988aa11441bf8078952701f403d8686951b01f475447218e42141250dc1cb192928161e28c368f0316143c049f99e62314403b481f8836207a057c0af13b925ee0ae8167021502be0578631165a08b434a48f5837e0a9a449c2891d59208e13e835e8f9701f475486f48f330184238478994d6001c0b18eae8f0318941a785b48ef3106c50d42198432015437c87bd138517ce37c85f28433192c10c4765919a27e445a46a7801600343d746498a921de43b244298d4e259a10cc0550852192410c4779890a08a47c18b0f1b0619cc78146a7935e2c044c446498ef21924353477192f625cc561895e8d371bbc34d87788ecb12142a48229161e360c3398d930a92059c0b1850d1f063c8a214c63708511d3619c8a1700ed1a76753866788fe141c75784a48be7199c37741ab8b2210740d545df8d6604ac5e38bc088531de402a43fb821a081415342298a921bba0dec48b1045025e3758baf0a19015604b89c504520d2404b8429135a17cc4db89bf037a27244e5889d10ae2374301860503ee13ec34e892f07f618b42b8813500aa260c38f84d18192358202ac6bd0fea1fec3ff8b2d15222e7c0dc859b09a20e2c39e80550eca1d3412582770d32314c08a80dd198d092e4fe8b9f0cb216ec125869487f708a421481bd021e177c04b869d125e272c1fd871f859623f21fdc69d045217cc0de86030c0a28a4020810f1d421b7c0308fa906b60fec502469d8452025c2f989b71c9a272a260c9cb0e3627145cd8ca0816302c445144298be6025c0de89cb0c0618141148bf70e262ab447e82cb125d08a604b89c5012e272c65085f3037a180c04b89cb12ba181468082d111f9089623f86db0dae0c145748437086206165a98006812f17cc04b89b1012e17cc0de86050c0626d40c289af13661954112822915aa15c4322864308521b9c367831b127a394409186b7186234ba214c51b1d1a12147168f58845317cc0de86050c06025c4da81850d9e3a3c49e42258e361b3c49e85331d1d06164d88185124a089416588f2844b06144928bf7058a254a0c2cc9911263d6204bc429138610a44de81bd138e061447d8229125a13044d582250ae219143b8803d012e260479a847f1c5e048c568869d0a160a3420e820a812f195479a80b5026a18b446c889910a613ec0918f790a361e044c8871f1686025c3d44781890a29fc2858fa71acd1dc638d8f350a6714cc36d45df88fe001c7478ea10af710545a944d18b3a228c2cd44c1885208a4496818511f60b0c6cd895a885308a42148927030a0b2c47a4429845206142148312887b128471f8ccf1cd510a62f981bd0c0a180c1ed8229030a130431681f709f615c409a84d10af61af432a87f50ff610f45488b9f13fa2aa42ce859b1a161a5434984291f562a9455081b30372092c22f80550e7e0dac62987810f121c94296801f077602c404b457b837a17cc30281f704520614260862d0ae204d42bd84d0887b19543fa87fb15222e7c4fe8aa90b3a166c6858693154a06e4211843c8af70b2c47c44d1925632d4454882711c6134449186bd165a1fd43fd8a91173e27f434a8c8f154208b46ee81ba89a3366c1688918887b10f43cc44c1830a08a411283138bbe24a2112c10f0be606f430184c106260184031841518be3ea423582370d663a3c11243138be606f43018229030a043c750831318be33e2189c6df1c1a0c4a260c10f030a17cc0de8603090a130475084151f52142c1f583fb1edd13062f981bd0c06061467c810f090a3d9c62f853909a21dc42838f9d0af60fac260475b9d82245a3acc21b17810c4e367875a830b1f2c4e187cb137a06f44e38655045224b446c889910a617cc3028603030a2fdc4d584fb06263a5c4c88a8d0c5a15c409a8183152613944c08b810d9e0edc1dc89451b7e02b438f80970f521f542578119942a2a8204bc38b0d9e2a442ce81b911461c9c07080970eb22cec08c8acd02a220443734a93830a1f2c4de8313151a15c40c18645007a18b44c885f3037a18143018bf71d2e271c32a8041021a042c05680c902821b3c4c08b81128a1c7c1d68f790702100422481690ab92a362f981bd0c0a180c5fb8e8f1e690c4e2f981bd0c0a180c0c28bf70082121426c8a930be606f430184d9090a181418981848f9717cc0de86050c06061411487cb124e26e45fb8a8d07f613941fa84d90d7a25ec744898b0fea1fcc56584af01b23aac3168571026a060c60780ad14be2a4444688cd0b3a03844514a8d97ee26940208a8d1d12262c35e87f50fe61ff45488acb0f8a3e8c25780d90956042c1d6816f18492a365fb8041090a2a34549c6430ae2060c086810b0192050453f8b3e951b1214189c0410dbe0bfc3d18313082a142c5a98a8d0211)) (q (ReplayFast.packedGroup 6 0x7842dd466184963292190c3210cc21b9a2f2c1e71ece3d343a085e516ba3772474c94912360b0c474479982aa141a3a0cb910e161e6436d86d7144215c40a181470d8214242bf84e9083611da2f2cf671e9a3c8c2f2896509f6079c51e8dbf1ea21d047ac4a3d8b0a18f42d78db90b6125960f38c090bca3d345c886cf1e8d17967918f4d1ece079c4c98983137e215c44e88dd135a27242f28f99136e3e0c4b289710a2a144c1da88d30712293c29285290f1a1e2c5488a3d1476166c5518d6515853e0e0f38c091f053e662c2863d1f1a16c27c1cf2311fa3d345c88bcf856e25722f2cf231e9a2e440f38ee90d3630242f285850c7a2f3a2f2cf231ece079c7a68b910d3630242f289be9ef31acc24586a89847248c61188e291d7252c15b88ea9edf3dac36f814306313dae21886509e0b3c142dd496593063dac4e444458f321b6c36b824512ca288422283189ed726dc4c989bf135a1e044b84f6795663d32323c7090c8d3d367918ed49e8f24c479fc2b711c93c8e0f38b0f8dee1b0a52ec6ef0de62c3c3398a5c9e0737140e68211041a09ec0fa4ec1886216ba6e2c1c71b893ab62d785b11de23362745cb57056e238a740c62d0d252f3e2d785b11de2072c0e08bce97a32f441398a8a9b733bc46c9cf2d069e18a26c0c4ed0d952d6e06d81df0e5d16662cc829496af0ab4579c2b111cd297624284d71b26058c0b38f230a1925de120806492e7026c0a080d08d37257447e82c3125d079e0f3857d08fe299c35f84a114d612740a0810f0ae23ae22bec1e70afa1a6c2f786f715e61b6c3798bd314661b5c245863d14f63254467814317951e061da846714b91a6e0f3857d17a61bdc37982670d361e046c0833d02c61bdc5e986d70c2214223c0c69b0afa079c37b86f317a628a446784510f011a6e0f3857d0dee1a6a3cdc6c5020a13ca3c0c6f70de61b5c5768b5a8afb079c2be87810e161b6c57986d70c7a29ec222c143028e2f8c28484450afd1e060f3857d0bea16fc2428ca10d7e28ca2dfc9ff0bde17dc2fa87811b7e3ab47748655195616fa3c0c5ef0b4e3b543b8c63d0f011a7e36d8af315d115f60f3879b0ee21c2c36d86d70d3e09144b28a21063219440a181470a1215fc20d857d08ed259636d8ae70f46289c21a8e8108e11dc60f387711d821dc424281e70f363a2c26b8505097e0dd42268c1b0f0a1c345148db8908324bc48a82c711f91dc60f387710c0217f469785e58bca36fa3b8c79b03ce3a2c2fd8ead1daa2e445ab47418caa1dc44208d230712119c3a08e1a92bf1c345148ed49083210446289650432261a3b8c95f12e625dc5bd87709d5b32ac49f4e8b83ce181c384879b19561ef44a0479b83ce1e64756879b0c023c0c69782a99d160aa23cdc79b1a5d3cae36789be9d5b3ab40f347998e161b6c36b8ae9086210d4740879885530aa44d84e8b9d5a2e6c38585e59d160aa62f2899312e2260c4d68389076a119c5278ce50f1628f41548aa28bcb195436789371266179449d4ead9c3e3ab44a14f0383ce3b063008ddc9d5b387c7464eab9f523702754c655129225342f2895096b73ad4238479b83ce387c3038b5b1c9a1e6c5ab84851f06135c28284bf06ea1134753c42100c23cfa3cdc70b09d21b6c3cd8ae89c9b1c345564de184863784726829e96b7079c70f8b5b17362e443858b5796ae3a5e48082b512612d5e194890992120ad44a8432986520ad43678914865325744a6890318e20ca429381df16ad3a3636789c89c3f1c2470f4e4d813a03426eec4850a0e14142208ef49b7f3d4c4e44d8384c607d22acc5890ab1360637986ef151a233a5c9c47f09be12722dfc937127624044998931076a077c23382751b0216fa02cc28900b11e062c285b51ed6073c0e38bcf08361e0475b8b9300ed1e0634587809acf0e244b84b5b8c0e12140f384d7097e0f043dd8f8310f6292c41a421987122b0c56387d50c6218bc10c472180c2018c20a872108e11f4e59987d316b51a9e00486a69a5f3d444df482d8196139c4164d238d9e24ca682c199006d32862428ca08433296c24882190929328625f84410a09286e19b866e8c2b11fc51943fd8dde0ff43794219827a1f620f3c1e70432270a1fecd7f119d086610c85a703ce015466e895b07fa181615a891287fb161431e85b5143607045068805179e123420a8c108433079c4e18219167e015210cc1e71386079c30a82190c06181402a867d19421acc35b848b091a201477581bf1a4615c414f810f1b8236bc20a8fa90c520ff40d082069943079c30a80550cfa19ec6618ca110f634061938f470a0d18560f386151385326624980b1816e02c230ac2190c0a079c02a8b3f0c2a1acc35b848b091a201464c8ad1037e348c2b84c99967e3baa30ac0550a0a105428389ed064e086430281e71466185464c85710daa04844028ca1028223d2650c1e71dd5326679589f9198518560f384150c2a37047754c9588a2108262fc959056a24420f8c01303e23c2a628ca7b0dbe16d41208318986f269c0bc88f695271bec6b78a9318a2123436d86f31b5a30dc4674c518df628ca0f3c21903ce015474d86fd15ce1bbc3798a93119e11442384c3788a21422618c2471c4d309657686de982330e42838241028601920f3c21903ce181402a8cdd0b0a18f42d38f990b69) (q (ReplayFast.packedGroup 6 0x9bc1a6852d0a5627747d088ae869b20443f587c1069a15a24afc4151a26379c40b493f82e615a21a6c6e7069a1a5a469c3b5149d21ae35d80190dee1b5c29989290d76006437b86d70a66216615689568fcf00c4016802f0e5d1d363a6828f025621623dbc339067602323c8c41d1cf91d3633e82210e9a16443a0c41d0c550c865c083b90f821fac408846506420c8c3a38bc50e751a7e35d80190c6b1c246c745bf8b221eda194c3290b7e245a194c3290b7f179429e870b17363b52194c5e50a7a32e200cc019128a3bb419480191e2d0ca600c894506523bb22c0c1cd1b8a08322bec63d1f1a3d6c7cc43298032160449683290d3e15f437489c30b0a18f4568457d8032160449683290afa3e644e1420d8422083412b81f4865300642c0892d130239544d58991136a270c31a851b0afa256c30289c712b626f419480ad056e23ec06385710b7e01044b783b507121e445274635803226044da89910b0224b472a89c7135626f4469896f13862e6c4ad82b711f60ad448986350a9a153c5f486e90e8202f406385711e6206ac402474180821d045ed82a3062e2ba40df8d41082a3adc60787330a151d0635b828b051221ac4028105083a05642854635930226f42be895b056e23ec4e388d312de0ca402080c70ae216fe36f829d0b7e084403d8dae86530ca41458289064e20122dfc31717ee2ba2194c2a3054206fc18b8ae91e362fda18fc5850c6900662c080191c9a245c65c85e50a9a153c3818b4919922c5c37842a9856e23da00cc581003224fc79589270dee2e6c4dc40198b02006448b8937127624c4456882b0bca146c70f89430552251c32a831f0dce20445668b55167612ac1dc8f0485531bdc5cd8940847f1bdc60b40198b021d0400c8cb1047e16043a087e700320ca211fc5810e821f9c00c8cb90552179444185bf039a37140fa82091b5e0a0c14f823f0d6a34aa154c5810bca1d043f3801919723a341548b570d9e235e5e788fc80331f9c2f2851b0dee006448f8b9b1319006600c89231736269a00cc8d717361a7c00c8e2910bb21744ab40198d86180400c89591292234c4a940199aae00644b548d7923224ac15a88ff056e238c364880f1236234c49247e78fce387c65c47e78dfe387c3de89288e83160448e8ce90dee2e6c4be4581828e251455185808cbf3d6c4b24581828e30220c3c18709da375223bcc8b136d062e090814a828f1d040c5853d1a5e1d040c5853d0a7614fc28d8477126e2efc1fc8249128e24d414989310e161b5c36d8245063204d40a3858112662c043d689fd0cbe2b3c4a1465f8c6e25022c0c62d0e16251c456882b10da13a446b85811286116c32a8ed50c7a24f434987eb0fce1f345aa8a590b363c3c32f8323196d11de3a0818b0a7a14ec4af870b0dae1b6c122829314420c640a38c551a6611dc2c084ed141134ce38584e90d9e25741608b691229315638586d715cf18dc76a48d789d234ca453c63d12ca0d3c312418b8e82062c49f8f2b0a9a153c04883e50e060cd445386f087cb0ab44aa418b8e82062c1f243f9972225020c5c95f0c9615342a78c550e06146c0c583f91c760cd470e43f98e0627fc5e484ef1aae0fe446b842a87f32f242778b910e060cd4378865307f1235e004800d00161fc446987ae86cb0cd446b418b8e06153c2a68ae70316327438183350de2096c1b24cab8a162cac6d64c9d856233aa62ac70318960cd4378867d12f900962778024960f2c1c47e4c4b801200347cd43e587ca3d72369c6d313b90f963a08f831f1e146c14983e5195628245ab8c4b0d9e26b44e48971138a234c4db85bf14792d5e27780410c0231542ae816902be302a504c2930d9e1a6a1f2c7411f063e3c28d8b5707ca0ab44a643e5855a25444ac86f707ca327436b43e592a6234c504894880332c0456687c10f5a2b4c5cf83b511a6119c39a88c90a261b5c1f285690c5a006459247f18012003400587f09aaf26cc4b683891602355c3d44e1d9c3a1bc27cdc00b10153e3e156894a9aaf2a446ab4f839f062acc76a4f839e9a1bfc3de8e9e9ecf0b044874f4d8e122bc2793c43508f13c8e16188fa9e370c9c402848d1a011d062f2894515461d0266acc611e1e1cf43ef8cd49e2f2cfc4e14f0f8c6206e42ce4edd8cb23c5a3a0c2930e813a2e23f8edc84270a3c1094a8b810e2a2a6edc30d1bb5118632284609c030f3474547458d1a3802114c6750452162c6a68a9f0dde154c3a24bd18cea1c04377853d0b16150c378816b0e8b01c42ec807304be18ac75f84310e89006600c8bd09dbb3c6c24e479d8f3a0192768c47f1e2102a612380a884271ad410942c988a20b22759c2871d653b367938e3e9517006454542998b1e0a6271cc9f31c71376e02f8dda9a5b0a1c69649e79dbe279a763cf8f18b93a2e2c68ec699f705ac67d4e618026398272cc47d1cb134760098d1c95bf143c56f4e218a922b923ddc6b70f7538662708efa8e9b19f43a6427f84fa09fa700c5b71c0137ee3598ecc9b7305ac7874da3851238826b7c4831bf535961ab8aac8c77164c31d4caf86923a2a652c53d1add30261498edc8ccb1acc3324ab588a63b4216fc2df156905660ac8e1896bb05646d14aa393861b3c59f89ca83c31cf439d89dd03c21c72427c529109d259631e8cae8e83179477541e18cb2) (ReplayFast.packedGroup 6 0x12143cc84c28fbb10141b988c681af067c06b8e9e8fa716e44dc40d7833e02dc2428ce30c0227143e98287060a218c150829f1136031c0e48da71562146c06b47d3833e1a7a3d8c6df0872383234fc95709730ab44944119868a0baa06bc62d1dee11dc7ca881281a71a7c06985890b0e1ad408c819f016e136c400812b090a103c6f3854709721084055806101ad1a7e069819f016e311c34f885c8f3b24bc398c2ad12b91a7e2c384850b12226c0738c491cd911de7b683e481a702dc24286b9051e04640cf847709b6034c2df854b031e3c4c34f87748b7f135c6ee44778b7e02dc24286b9051e0a340cf87310a36121435c828f051a226c08c85970eea18b423b8ef712ae27045b18813173e2ccc15688fe8eeb2fd436f874388223832398c485113612fc392c3750a0916fe05b84850d720a3c08c85f7188e136c26b80d30b7e37742a5818f0bbe1a7e53d83091b79177e2d786df072e38322dfc0450bee0a3c146803700ee08ea232c1550a19067e05b8485033e0a1c43d85bf0be910a612181d684ab096c107419f816e067c21486b504aa04ac13c8a7f05e235d42ef42558b26164412a4429890a1ae4214828f051a09563bd82b51011067e05b8465033e075629986d6833f02dc0cf848503aa1ad42c8859304aa135c44d812b04f22f042ef82ed0442152c1a242799c1a10546f34255816e067c0ea8591008a009c2c985910d6a121413c812b14fe0f6434f8bc10bbe0bb412a82330a9639c4103469f9c1a1b547d44279913600dc03b86bf0475075624286b9051a118c35f84d7008a083412a81d500be191478682791bae106c7b4820e8c8f0e242338d290c5e18c4295879f0f1e0f9c01f8b4d0921119626d84850d8e18042318bb30b7e164c44d80e70256131453f83a688c71214146828f113610a620e81ab1a6e15c20cfc19f07ab18f470742f78e2e2bc211bc703183902de05b86bb184200620cfc19f0b0a18fc20a82f71dbe08da0cfc63f1a2502de05b83d5033e1c944c6419f87aa26341ea80b70d76006470f8251033e11942c88428833f094470f8593033d10a640b848d0be90f5605b8e1f0d76006405b83d5060a281a1eac3d50d3e1aec00c80b7060a368c55884290c5a26fc4ae89c9122a1d143e9442988c60f5405b86bb00320c146d189090d3e26c41438ab10c5a0a7c0d6819b0fde0c6c555842887ab118c35d8019016e0a1c18283d50c8d10a629383e487ab1a7c23183d50b2a1aec00c80b7060a0a1c14f82a1035a07247598ab11ec625cc316851b11062d5c62289c50fde3bdc18d86e71d3220443e48acd0b3a10a21eac6bb003202dc1438f750d76006405b83050d3e118c14383d50c8f0a7c0e9824315610f9677b86e687ab1aec00c8305050e0a7c15081c907ca3acc5588437086204a44b9843507aa1414323887687ab1aec00c812909163adc27f8c1507a91a7e05b8e1f016e1a7c392c6f717351a7e35d8019016e1a7c35985910b2617d614383050e4a1d6461580770be91c9655886430f391a7e23186bb003202dc34f819f84460a1c18287ef1b460bc40918571053e3c1c0cf469f8d76006423280b68c8f227c2ae4465850e0c14232829e8beb01d41a24465850e11940e982431e0e30aa232c305050e07241508c03156225cc321879d145a122c75b8cfb0689118e35d8019023202da1f2c30100ca048c75943219bce200a17bc5850c7e10545b842af850e0c0418182a1039e031c0324119823209441828ab114f61934327812308c628b4696821d068a05ac03e8be284a318f455841538b6a043c2d840b782a602dc35d8019131a18f461c81ab12be38320a9c15307ca249a0a9c6bb003202dc1288152852b2b4c665874a84a3194c3238119052a272477b85850c7a094214ac1190ca6165c32a874508ee1614128c2510c461894778821b0446212a0a9c0b70d7600640a98294812f18ac76f8096852b254408c895d0a4e255c1288b831291094631e85850bea076e7b985ae82a7054c0ed424d9a62089a0a9c0b70d76006408c82ad02a620445ea892e83bb119c457869682a702dc35d8019159a054c4a88919023225742938b3b160212ac1d681dd055e240a0eec9490bea036406d88e70c8e07720a9c0b702a621ac156892f0d1a2d547618acd1246149c580891b0bea12ac1d68b3b01b2308c0eec04109de302c68d840713b60e7403e847883b71aec08d8018832f0edc2dc4153816e0ab4323892a82a3153c19d86f2827306640fa41198dee382205bc69f10d602dc4548869104e249c48f891d12462464492892b125e32d42938b8102321f0464b832082330edc1dc88271152046205bc0b7055a254a05bcf8f0d3e21ac35d801905aa0ab44aa894d12ba254441788711162256463885271412240c0db81db0f821fac40884650dce09343188151016e145466b85670f4a04e414a4151836e149c5c083b707721cf43a1873b0eea0bdc0a889dd1f66077412887d50fba065c3b48cbb0e3905460a9815116761eb43d889fd198e329a126cb670d261a543e487d1049a09c456587311676335c0a98c5283b7149c5c083b707721f343cf8acd16aa3c3c6818cd519ae2cec7d981db0e7e277406f872494130ab44aa869f12b221ac4ae8ea9182a2bca3b5c1750acd0a563b5829482332b345aa8119167514ae3e087eb0d2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122c7858504842702dc0eb84fd081e076c1098079004e1164223844d0f62142428183051b461f1a281c07d15da063460985030bd6172c02386650db61afc08683428a07094460686d50d85116620781d700f2076c05b80b91026075c03e840f016e13f4109807901e2140c05c804703b611642e484510a12048c609818d0cca041c36d4665860e0b845dd445983ae01f420780b709fa01e407885030172011c0ed85d9181a3834184840d031a035422c8435020e1b5a2f2c98312e224bc48a88fd14c226da281c0b7081e075c03c80b9008e076c013807d04a220242e88c0d0a12112c078830506121ec4609818d0daa1e6a27ec40f0cee0c9c50b8078885317542e882650d110fee2f581eb0ba9075e0eb8329902a02da083c6bf020e0d0a0ebc3fb03b602dc2078821065217a42f286b709160fc40f68689042a199417583070fde075a0f6c5d303da068427e8df8865302dc410840f07f6076c1ec88450d6e122c1e8802707e2212c3448329042a199428187b10fde10a2425c5d9042e068427e4845808e103c05b86b91466141c2f282870d7e048c39980d502120d0a1fdc0b70bd60fec42286b30b1a163c2c5840f0a0a3bf401c803313be100a422c0b707f617ac20788210bca122c1f880b903d2174c344825b0d8e0fbe1f7820e8bcb1ae428285070bca084a410c8210d6e394432184150dbe2aec28448218d7238b451286450dbd0fee05b83fb102b103c04943fb87f602da401ca4f12d50fee2f5840f07f6122c28285070bcb0dd409485df8baa22cc2e843fb8bd60f4405c85e483b702dc2c185dd03b6121408f86b9051e191c72485d50ba20fec68e81eb08a21074344439d8916004c1938efc83b702dc2ee858303b601f403f82511012177c1e38e1108962054021840f073a200c7068c0c902b07a4770480988a211342e845df881e14142458d051ef109462e984550ba9076e05b85dd0b0609442ef85dd0b06205c0918a7b03b5177e31e8c3911e216ba128c0b70bba160c40485df04a220522efc583081e205c0918a7b0b6216bc2ef8e851a0a175240bc50917c610bc76048158c7a3ab2404c0b70bba160c730840f0bca3d8c32785de8bcb0f4401b85d4828f143409582e510121ae205bc0b7028e14e40c485e490270c143e348118b0e162403b480d8fc201da404c5870b1201e2401c9e7072601e23f0c28f155d1f1e14382eb0f4e0a7a2edcceb198a1a9c3f88c4b14c23322194c2151e86141a10ac40f043a08547b18076828f02dc35d85db028e0ca22edc7c7016e1c2c36d8305146e176a3e3c0b70f3b1c2c0ea47858afe16bc21880648c93018c218884a8aff16cc12185ae8af301ec03e879083131c2c36d86d7183a0c247068435144e15fc2bc8f6509da062217bc6f7117502de05b80570a920bdc37f864914ba1b0223cc3330de50bde05b80570a9217942a486f717a607543798151119e28ac22883fa80af1e7405b805708f21c5c17b8b6511ee0aec48744798f3a02dc23c85e50a96015c24287c70e1a1e1436d83111ed632aa3e3c9ff00ad1e765c880568ee3099431546e7909a224446887488d07211444488c90e91191e01c8035099118ce3bd87c7058e1f8223ccc2100ad0df60fa820e80af015c70f80b708f217942a380570e1218cc24286db0dae288450581430a161084008801306fa0a445d946339566015a08fc589023d156631982f088f318d402b4465913603b45ff43fb890a3bd428641f1851a3342069c485097e130c220846480af015c0f880d312ba245416688fc81a7015c06986cf1d2d0cfe2038405086611e20f8c0571e7202dc26d805701a6179428d81f118361b1c62f83fb10222d543e685591d3e121443d833e8ab3255415a890c867f121419f879d15490cfe4a982b512150c5615a890083e3208405b84db00ae034c0f88ee9138a1b1c30385850af907c602b80b703e2181c67141f181a6015c2f2851b07f624144098b9f008e225c05b84db067e152c24286470d8e169c2ac877113821a0c77b89a708ce1a4c34b862d04d61b7c6e08317062a10e40c681f1021a292c085464781a6015c2f2851b07f6241440a87c5008e02dc2a38dbf1e3a136c23384850ad205bc086810b16a6039c74880d5176601840a4829118722c2202bc0b717da015a1fdcf550d9e3cdc373405781a60fec02b8ed48b7f16742cf862d07023aaa23bc5f70b010fee658893a80af034c1fd80570bca07dc28d864711ad0fee2fb8a3c80af034c2f288970a3602dc26d8ce30d8a311c1fd89c5134e255c23b88150f8a320402b880c87f703cc0fb84850b7e21ec4048983135a27244b889b707f61f043e6878f1f46293c1d684c5037a039c40143fb88ce15a40b788170ae21b5406383fa902f043c75548099cee191e3cc8f511d3a3d4c36786468f3b0eb426280e7006a3e8c0de46478caa24cc49e838908ce2d8c1a68d29102a1e3c31786310f8a191c1f345bf8b7e1e723e9c2ad125d16fe69285bf0f331b3c49845bf9d3a3d447a986cf0b7d191e54585688b7f1954415886d115a24cc323893c833f24cc6bd890081af01bc11d40d3833e02dc24280d305ba035c4e280b709ae136c2df851b08ee20543e28957134e30dc64085688b7f16fc05b40d7833e02dc24280d70f32146c2a580ed098a0eb44e2847710222d5477b87d28f33) (ReplayFast.packedGroup 6 0x160c2bf85b30d5a177c76881d111ce0ef40f5811684a30944167c6fd183909461288e3e8533239c76c4251810214f427b854d0a9e07b4040847f094a02fc14c82510dda172214cc6e91bf201dc2c685d303d6255c16789c284eb09d414c87eb164a3e044b742f7936a259c5af89a285331f342ce8c5d036e24b2040c08109c6200c2f48dde810302042a48a3505ee2e3a088cea70a09020640187b908fe04442c586750f2202042a6854f117e01cc7428ca918f6205431240818cea162c603891b064e0f446d485d10532098c04048bf82221e44401847f142619d42c5854d0a9e1d8403984a516a602746f9479190061bfe23f8a130cea162c0f8874d051e22fc41d88e70f211ab62a6854f0d59172661f880084a32ff46fc4111900611fc2e481110b0617741cc86b91cd6029c22c81a304a23a142ea4111921211fc2e48cfd100637dc3ae84e7008a1ee42f88efd1dc60444742847f100617c467e87b91bce1bfc340833900ee30fc35f8866923f2a5437a491b8cfe1f2a485c58d07a117262e489098dee299a2e4c90912161ee440180450a9a153c08885c8921b1bdc37845c990061ee42e486ff8a9e1534675808d059a3312088c5eb10521b0c37f86e901ae07ac08885d70b1a2ad2485c6f71006054625b87c702a21bcc765840f1c8d24262738e3e920b34d419f48f188fe33d2473c54d0a9e0032401c6f7100522fe23f854d0cf6106c3bc850d0b2239ca45dc2b5198921be0088013052221ba12ac0d71166095244fca8d067a01c445f4877817e128a435c4e708fe373a42ecb730ad1200e401884b83aa299a422ccfd0c4e205667e837b0c55200e401854d0c29200e401846f0d0e3c7c3774813856e23ca406c37b021d200e40186f10672299a401c80309ce000e0018e3e900709841338803044b11fc11286db000631a425248038fc2299a3fbc4e316d10c7623f831d000d1f1e2a68a9c8f731c0c11b8a408687178c1a1479b876a2d6a3bac6791ae51ab61e885de87471aa464281d100c60e8a222c70b088919b640483750bbd0eae05b83ab021d18d6356883489ff19e43154037807200dc03b84590bae162c34441898086062437b8150868719b46fc4189808602dc1a185490a9a13fc2f487610c6a06223b0c01300160f4434087608313010c1a1854901e202dc27f85e90bd6011c2ee854d0eea0ce43a68eb700ee38542c686bf173206223bac00d0d8301bc01c86659b52200227fc0430686153405b81ed09fe18d600485c986721bdc70a41ed8b1e0a340058ecb0d0207b227fc0430686153405b86f709fe140e19c8e1489ff0034049845888c71a0403b83c310cd0d0e02180b7096e118c1a1800a88c702dc27f809309fe02dc02184b708c6003471e807289ff02dc02184b70686002225bc33916f1118e05b8043068719fc5e942df95a6084a0c4cea50685010e05b8043031216342c7858b08c604a40b582de88c718d461080b708c6062425b80930256162c2c786b5008613fc4418559016e062404985c30bd6162c3598e0d1bce289c35f84c501ce217225bc0430a7602dc0c486b5012604ac00485590e16383424cca271bcd118e021849908c6114c2ae84b70d8d118e05b81890b16163c2c686b50086118c03f8079025613fe1a2824c893302dc0c4858b0b1e163402185390a760bcc1e8846388c601c42e485d688c7118c6fc85d700ee09743f044638aee098440642f389d20bbe38586c085bf01ec03a828f04990626610818883df07bc30f41898c6a062212dc45308ae17420c4c043016e06247bb825b00260a347498bb309fe0bcc03d816b100e1a240f68d4b1095096e05b8f770086096c245848507e21e7443b425b816e3ddc0c480430a36096c03d853f0a9604a403a8a830d120bbc04085dd0bd20eb416f42ef8312096c05b8f7700ea10a41ba875c85bf26343fb8213842625f212dc0b70d723ddc021825b05be1e740ea855d0d7e118a16fc0b700863ddc35c825b07e23bcc16f855d1c923804654850305de12647064503816e3ddc280877506fe0eae21b83aa85bf1c2c36d8e0d05be1266208850a84b7116412d85df0e160dd436d82df0a150bce005821d05e6041c13385e907a21d8212dc55d1c92177a126c24d05e5095e12d82570ba5062602180b700fe187c22984570ba217ac24c807f00fa1adc76f84ff0f71010e0c4804289fb0ac44794329960e260a021c6350085035620d8677145d010e610804301aa01fc03e834485cb122c2468458820f177c0388a2b0ba503561948043016e3ddc1728013051a2ecc27e85c90a0617ac2ee85e9008e0f4410b85d90252059c0ae81a105e20c241828e0d01aa14240838a268a07010c05b82e509fa17242e98071066204a428145c984ce1a22281c0b700860b9414684fd03420bc4182869e89fb0a346c882230dbe0bc4091857085cb3ddc172848b1d6e0fc403a8b9106890b9635c82e50a0d010e31a804288b300dc01c85d48753141428381290bbe0dd401c40439842010a109c9a71382200c4d841db87962792041c00d0016191a021c0b70086121420785070106075e2c6858f0c8d020e35c828d1c923bd2021c0b703ae010c2c6858f081e01e2021c1d7016e01fc03e82130bd2020c2258677078e076c207844700f202e402183a9086e2ac434f421383ae084c223c07f00fa)) (q (ReplayFast.packedGroup 6 0x4a478585c905c20ea416d86b90dbe0dec53d8f11000e38fc3018595199e1af40d281030ff608ec0ff43a99e160bac706840d1e290b8617089ef0dbd033e05380cf06e71bf430a42e9994213242678154819f033c23f80a70a0a01fc5ef807b0cce19cc0f6c3390de9033e03f83d908fe029c2828bdf00f6141c04e8081000e38fc333814101360ce410a87ef019e133c08181ed05d229ec40880770b6a16bc0e0860a83db0ce403d807f0c061af43fd89fd0dea09540f6435382e622ba148c0cb054d087623f8f11000e12745a984f7019202fc3c285870b1236da0ffc9fd03d9029e18e80a683db26e44c6896b163e243a0ebc28d0016087476582ea814f02042a4853d013a270c05383810ea9029e0eb847f014e001c5a9854d03da004c2c484210d7210c45d041ed814e001c2a480810a7a11fc24e84f7017e075c400858705221ae20ebc0a70a7a225c2a4808108fe39a4375811f03ae32441cc8ed283af11fc003849d09ee032405f8a7b05d21ec42e480770a020932053c0a70a9e02740eb8e6b1656076e6d68c25111d075e053853d0a92020423f8185033907461228f6a830b1bf452040a7810202740c280a703a2075c1b98595043a0dec3f78a4d1e49075e04e8081030a14f42a4854f0a9a11fc003849d09ee040c788860303ae1bc460e82551cfd075e37e819d833a270a0e8c54f0a9a239c0058594833b3c444e740a7814e06162a7854d1b720ce47658ed8814f029c73581231922379c1c0808108fe1ae42e482850c5a270c73c86bc824b239c1a940a7813a15242a683d30a7a020423f86b9000e38fc16e84f70b920324473837f0a0210445118064813b027405381250a920614603858b08fe27b4283878902c6169c0834185814e02742a4812508fe11ba092c6750b16152425b8779024a38e2053c1d1013a15240eb81850b0611fc35c85050a0e3ca40ce80a70cce392477f41858b0611fc35c8549023e0a3c3238399030a15fa0ebc1d1013a075c5fd858308fe1ae42a485050a0e1bfc3c48163014e38e42d386ec83af06140ed41d183a202742a4847f0a0a141c67e86671b7605840eb8a6d09860f3401c84cf08fe1ae414488f083a302740e8854908fe076c33f840f03ae141c1d4812903d9076e2a484b708fe04943c88df883a302742a4847f0a0a141c67e818503a2171c77f869c83a315242e0418588fe15242838505096e103c0948f0b0ce1027623f8185013a14f453589ed064e301c0b183d100e236a204ec1ff030a076c04e8c07064e19d42c5847f13da1e241e885a70ba102760c2847f142619d42c581db0a9a153c0e8885107a2085c2d3809d000d07fe0c281db08fe07fc237cf210f12301a134c33700e507fe0c286750b16076c040854d0a9e09440ff85e704d211bc35642698cea162c134841d07a236a4038825d1a9a1a8431242698b1613fc439825f1a9907fe2a6854f030a162c33a825103b6020413481ff0bbd09a61e8836d04d238fa0c2c1850bae200c2c1849f030a076c040847f19ba14143dc880917bd200e0c285d7010206140ed847f0a0a33f4788847f0a0a33f42838bab0c2a1bf400386671ede026c03e80630842004c2c68ba6893f127c2d3847f0b061ae40c281db0102141428380a70f12199c37a819d00ea175c148419d8026067464a84310b691ee623f85071e22199c08e8c508dff11fc282807f00f62f7c333449f863a061424f85d78df618522e0c7890de9127e040847f030a141467e8f110a0e076c30a80070dfa1a743c4809b1ede01f437a80630b822f942104185863a0612237c04708fe00442c6866d10ce2d4c285836d093e04b439984f7027e041218ec6f908dd0a6634081eb0ba6242c2eb41d18a9a153c3b0858303a20e6435641858a9a153c3b081850b1a0a642a7854d1db10a66040853d03b63b3427b854d030a16341e882990a9e1d8434080771aa6175c05f81eb063a011c39981211a85061614c854f0a9a076c23f86ad0bbe19b41b68184853315342a787610dfe0a623a1c4310dbd1bfe2a6854f0ec214f40ed80810dfe16342c1880d1d1601dc59a80068dff15342a787610a7a076c040847f1d9a1ae41348f3d0c1a0a44105809d014e0c72148c01107323c44148426988fe2ad41b683750309076e37f81da84a315342a7807283b73814128847f04d2076c2c1811f08fe1ae414784b70a0a141c20b8129001a19c20edc26908fe3c840ed826904a211fc2828507081e19c62e486b90b1e17046f786f508623a0a2e4c28d0415076e13484b708fe16340ed800d0252141a134c47f0a9a153c3b082690b061ae414785c911ce20022e4c2690b0611fc35c828f010214f42a7854d0ec2225c03b8399000e127427b80c905d329ec36f87430f6109a62a68251010218341348ed7021e20346868f3d11cd09a62a7854d0ec20a64040854f0a9a1d8429e847f04d201dc095831d166a1272134c0810a7a11fc19c82510c1a07ac34088970b1a3cf41ba850b0d721ec4174862d04d209ac338425188fe09442e487b91e4117262c18399023e172435c47b984a215342a78c9103da3a142ef858d1bce3dc23c8c505081e1bb22bfc47f0b06047c2bf86b91ec61726147845884a3094425b847f0a0e141420781291e161724376c8090b1e105a2e4c1ed100116ce0bf835e83a314f42a7854d0102) (ReplayFast.packedGroup 6 0x2040c581430031062e090818b03631be43de418b8316271c090895b135602044c085490b1619f428d81b10f160ad44898f3d075a162c3ba81eb022e17b44da8a4f12dd06c656589910b1612ac1d68f3d0c09062e35e87f3159604842a4851b0316098c6d483ad034712ac0c7418b824215246a6818b031f0ae44a6418b82421fcc565858b0cfa146c25583ad1b523cf412e8dd70c4a017c31e86d517623b1a0c2c08102870ae44a54121810204840a180b70e0634ea0a1c9c30a922634090864b138204840a1851b0492049466e86bd0fe62b2c25787fd0f8a08ac2558d070fea296c53887fb13fa269c4dc89b1148e04de63080ef0a2a04dc24941439aa60482096cf671251048604080a9016e255c0908825055104862a48081016e15340908e32824b02044be41218bd60a6200dc6bd0fe62b2c25780e101c62d0c68384ab13ba1d2c3ab878700360e3459b8a5e81df0edc07180e103c2210c31881b11659033e23383b1164a0d4c2b440ab85be1fea054ce9b1385029e03d807f180e162c0834081863a020204ec33b0de9020609280a7013a033c1cd8081015602a4007847f1a0204b2055c081013a033c1cd80a708fe15242a6854f01520a2c06280090cfa35bc07780ab0a0204840328c57048a090c5b6412d818a027459f8dc115d235bc0c7818b0ae102a6040809d019e0e6c1c880a708fe370443d805c8103029c054809d01022cfc6b7821c8153020404e80cf030a07fc1cd8391014e11fc2838373025a04a408e807503ce01942b885930dbe08f412086b9034602a41048c3a815311fc2838c09015104b623f81850a0e033c04e839b073e0e040538081025a13440a186df0c5a06f44968251136906f635e87f51522166c27e8924825b01940de812c83ff02741cd8391073e029c23f8c070b1619d44f68ecf020e344410b41858102027405380cf073e153c2a6838108fe2cfc0c2824703fe12841fb84210cfa0954206c8bb011907fe634840d0dbe18b40ff442187220e7c1c089cf125a26d44028f310c5a09466da8e7a848f02040678185014e2cfc04e839f0702043c316840d03ff1ac475e4185813a029c1c881850a9e15342a484e509a215c436b810f0dd224147988032830b153c2a6858b0cea085c128883b07d20612067c0cf014e027423f89ed064e141428384150842091c7bf8f9700ca118c0ff866700ea0a240e18dc31b8107fe040812903fe330a231c07b0e9a04b2210c0cf0602027217acc09139e24b2174c2b31f15033e053809d010211fc71f800709ca033c5a9841505d23dfc2b88dc085d32cfc10ec9cf1d79033e06781d4824b14f42eb40a78102270c04e82e9073e029c17a821d07360492208c28b0541049675c847f0a0e141478c8124881b204c4a9430188fe37f447842f58102270c10e809d05d20e6c1808287014e11fc1b98ab109aa090c4e84215842a35e2174c0a7043a02744ea83731c4d087604089c3043a029e04080a7138507fe15f8cea814f02740538cdd08fe32fc2728e24814f020405389c2824b37045768651177204920c2c10315e904966e08ae91bd9029e23f809d024a029c0c28c3083b7109c211856483af17b40f584630b1e174a0d2c3c306fd0496053809d024a35bc0c28e26833b288436f4125814e153c09281db1cd5049604e80071b66052461240a78a9e15340538124820716342c78076814f029c04e8a4d15621b7c7068309073636cc6b78e26814f027423f8aed014e091c53e8e26814f153c2a6809d014e040c2108e0d1bce075c03b410388fe0e6c2188bc70a15029e00883911b650276053819d0be6103404082e903fe02740ce81e7014e11fc0d282f5064e14142838415023a049c03286410206201217ac09d01020ba44de89b5034a01f44b789c71356119c0ce80a708fe14141d98f2113223c441da892d0822194c3088b1115861f543ed87691492001c36f83dd015a0bd42cc4411833a11fc48f41a5813a07fc0ce81e7034a029a206c19d0bad0ba60ce80a7013a11fc17481ff03ce21ec23f8d0103490f4e093850c87670c9c28383a702c229421d4cac3130d0ba60ce821d86e6273a0ffc0a7033a071671781bd8c8a168a0d2c47f0cce3c841d08c1112c906760538b3f063a02042a4853d013a15341e9851b014e06744b78be9135626f44c889c70e9a19f41da846710b60f741c0847f000e38fc0de8b5309ee105405f80c900ee15c47a2419d814e11fc0ce8e690dae1b6c2b881430292142c67e8006833b14f444b80810a9202742a7854d0a36029c23f848f0dc613ec37480cf139e3c441c081a519fa06745a986bd0fea2a440e289670b3616fc31681ad1cca188a0e2c6bd0ff62b4c3b287fd0f8a1fd45488855107221f44c3894d1c76263c4c48b590492119c2cd85bf11260f742b48231076628fa0cec88d119a25544b4898b134a26ec0488249033906962d38f98833b119c5af86bd0ff61ff45cf8ad30f8a0f746698569076205cc39487b50fca14643318cec819f1ba4375854f08fe1d345a781f111ce082c35c8e511786190c3138dd90a15029e05385d70102270c18e80ce820716240e285b0819f027423f80a70a0a110428382e9014e0dcc04080cf08fe029c282809d0206079c0ce821d1e522f7c03e8bcc833b33f40ce4103814e0204067847f0a0e141404e840f0246))) (q (q (ReplayFast.packedGroup 6 0x840948c3c804327cc1de8a508033005c0ff8073011e07fc03980170102008400c80a70b1602bc4ad8c071986058c0ae86751d6a10547758ae915a215c40a580c71d7502be603867504d1008600b81ff00e60084047c67b167e1f2a010c02103fe2cfc0c7402183fe01cc0108cdd0b0a15f44e7402183fe2cfc0ff80170be6038c33a807301aa008432986bd0fea296c53887f315961fec4fe8b9f0ffe278c42781e1057222c44ac895512a6023c0f181970b76079450a8c61015d038e03981ff014e005c0de8327030a08740f383d701c6161445340e3810207fc00b85f30d7a1fec569807303ce2cfc053833d1d6a278c15c895912aa254c4698949057a038c481421d83fe005c0de8b3f014e01cc19e8eb5082a0c9c2c58b3f139e389c5748ef90d6e2f6a0c2c1ff01ab2cfc0c2407383fe029c00b8073013b025c66185790676035404e407383fe029c00b809700e638ec19d821c812f19ec04b421d9b0a1bd471d857901ab04a4403882100ea18743f0407383fe087433d8653002e029c03982d50dc613ec35e80210ff61fcc4fe8acb01aa0cec123809081ab005c053807305aa1b8c27d824501aa091e2158009001a002c047884f0ebe16ec0f286d2848b02442bc8129100e38ac03a8e2d04f21d6210ec017013a07fc0538215012e085e15c808c81ab15e40948807081e01d204bc41b145e3b8a039cc070cea162c19d86ef00e6106c06a881f012d04e609c88b683ff02040ff80170152085400c82b314fa24a210ac6fd08f1084e11a8226811f0ee404741ff814e005c05486fd0de62a7450d41ed98a61a5a0ebc031005a12c443e4021806200b4010887c82b30ab44954121851a111c03c4117875a084a07ec38914bd03be1c2874881c3111c7498078815725bc1c489b4814f005c04080a7016e1a045e940a7802e087405380ab132203bc33e8bfb01c2161431e8ebe81c3029c055899101de005c4ad848500f603f40708ae5097e371c20a84d9024223ec29b82c31b8224b2070c0fd002e049405589ab014e26444e380e112b603bc08b81e7090a02040ac850513be2bec20482b51226010475d415981fa038400b80ab1356029c4c88125138e256c077811703ce19f45fd825904c60fbc30240fd815626d400b89ab014e264409289c701c2256c077811703ce020433e8bfb064e1bbc03d807f19420e9c27c8a5101fa039c07c8035113e3cc4489862d0c8a1b5442f8274822f26d4040867d17f6098c4c0858b1b523afc1d683c90c5a25bc1c48a4f1b6a1e32077c0ab1385038607080ab802e075c09280ab167e19f40ac8bfb090a03bc08b81210a6e3a5420a8bee81df121459f80ee83c30ae44984159802e04940558b3f014e063a071cafb13be038c5a883fe824319f437a825f0241045e193807681df21ec4e740ab83c2005c05583fd0dfa3a6a055c1e1090a075c03d807f002e02045bc868104c603bc088850714a2130c75783ad079213e408b80ab0d79045e2c181170d72056470541e1814e26320ebc01703da08544e740e18e9a270a053c017014e075c10b81e701c233740f0895681c3005c09281d701c2256459f89c081c3020425480a701c2085c00c80170d7a1fec56981e703ae01ec122867d167e25544a8895311a6252437a82bd120607fc7134245802e255c10ec3351a91085e00b81d70e9a255c10ac3391a91078603d807f0cfa161431e8a311e623d2450689f91d6e141a0ebc0810952029c0eb81e083ff010444f41ed850e0c1410a41d78672005c0f682610fde1d3425c41bd802e1bd2092c6731439038e4ef8e5681c30204070894b167e0492070c08113020d240a140a78952092403f80170dc616dc5bc86811756354c131825f01c603bc07081bd12a625444588871105e256c4ac86bd0fea1fec3f98a5b173e2b2c63081d7075a0f4425585290a4a01b44ee87e30cc6255c2c580a70c4a375c2f6862d026a240c34a82710e79075e6d48956837b1a0400b8b7904c603bc12f82b9037a270c0c5c48d031506f603f84a90d0201ec03b876103ae1812077c58d01de17620c5c58b02433df46eb40ef89161c92071cd530102050c4c040e18b06385a00bc0810a9a153c09088e700de00240058039002e199405b40298bba160c2ef4017824215342a7818b01222fa4215854d0a9e002c4738009002e005472a8690802f02042a6854f1896152471d800b11ce00243af80170052146c35e87f50fe6296c56584af09560ae40468cdd1b421a9c6648cd701c20ee41db80e313c21af43fd89fd0fea296c63080ef0cb216ea0c5c121031506c66d4866e8317239c2a7854d026f002400586c08243048409b8081016e062c37b8d4c8347162c2f587748317020405b858b0cfa153c2a6854904c6097c0838da90c5617a458a413782422cfc09081b10242062c0de81a30b0a020428d81210e9a152400c86bd0ffa1f1411587f315961fec4fe87f514b609240ff8951129a21c4417895912aa254c25584af077204da0d1c1bd0316068a104c63d0cbd068e040851b02421d342a480190d7a1ff43e2822b0fe62b2c3fd89fd0fea296c33e8249034600c40ff8951129a20bc4ac8955095e0ee44e7857d12a62b446308571026a03ba0ffc0810a9204843a681e1857200620d1c0810a361524090874d00321af43f98acb034506f6090874d0a92) (ReplayFast.packedGroup 6 0x9ec45b820f037e047c07383c1097612f4323414781ca03ec02080cb017a031c07b818f1496051c20283c101e1063e00981bf1b8a2b5c00580f1078a231a0a3ca4b071e0c2c032827d028d039607d80410bda2c7409080e513e60f1c0938407080a032c05e8a4b08960e4c3ee8a9b01e103962f68041163a03ec072816702fe01d461983c3018e101c2028433030b0c2c411806481f7061403e830f01f5061607c84d902bb0464078412183d609ec10740fb81f204842f68041163a03ec153807113e603940b380751c6a0d7c1e181fb0ba9054623584028243048407c84d901f60c3c37e8363066e1044078412181f2048418782a6824303e40ae812102a1057635a8ae0824306fc0ae803509b203e4020830f15c21adc07881670b66080c090842c82bb03e408c415189b21ccc0e480f901f60c2c0a58064828f0df4038c07f00f609ec107807106bd049e0208c33080e10140c18433024b0c2c72e80648243010409080e7078a0f04074803515b227ca090c0410242083c45b8199023f07d403f807b023d0486140827b02420d6447a8ae105160a1c01c8375077e1a2c4e68ed482430104570828b05120834078829702ce05fc1b1411f87ae0044078411985162b8208bc0cd00c22ba4150410d819a139c6fa810c8223157c4c98c590e69040e3d08a5b15a61efc1f38a8b0ad503fe187870d0db1038e38586d681ab20a405b40d38d361c3453380b714f22102057c28705420c0c066824300c902a62878b46814f161431e8a3d014e11542e3868b08823cb2053c5850c4618941ba84411de217842da819b103639242448e66811f126c0a08ccf0ae23aaa040c01b01021854535847f0a0a023c00b871b014e33f471f84e11c4d029e00b84dd1f4a33c45ef842f07223ae40a0809b00fa01fc70685c905c2046200dc9c30152006c7a080811d621fb47ab401b938602a4053801b138226c4069801700aa0d2428d80811dee25f4426889111a2269c76a89b90d7a0bfc15e80af0fea1fec3f9890f131a2a4452d8b9f13fa29642a585471dba16ec1f2866f03b20c6c196827b01aa24a41438a2d06be083c57080ff17e103566478f0f19ae1c8c0f640d39362020477b851b109a23444dc80af131a3d0418786bd0dbe1fd43fd862d15222e7c7c9859b070233ca057c9f10d79029e05480810e263074758401b815202bc4e080170b6e006c2a3854b1e823b54337832f050e28b40538bb28037146c35e87f50fe61ff452d8a590f8a08ac4e28eb105fe25f44d389b1131a0cac1598929050e30b4570855d015a10ec52f84930712145400d40af8152023c04040a78256040a047c2bf05663ac447b8dff1251020600b89c48043005c76a40199306359c4db4017802e006429e8081016e06245e884448033008400b853d0032236c0108019002e14f404786f3015e029c6cd808c814f0d2400b853d011e1bcc053833d015f005c6528ad51d69029e2998d910dc10276582893c812f178469540219386006404e8021002e14f404b80a71526357433740a7802e14f43798215014e0ae43db40a7802e14f43798ca508a22f2c16d86da812f027400b80210a7a1f1c04b80090db636b42848a2717c5027600b853d0de6058c75a8a271f11025e00b853d02a1023e00b853d194a099c37940739b4a309a010c02100e5020e34086ee80e7005c29e8ca5024a1a0454940218032005c29e83390de5006637d80178102006405b80170dee2f4c3798a9d0cea01cc0b180210bba160c40b402180e6020400c80b7002e2f4c33a86f700421bca039c081003202dc00b8bd30cea1bdc54e80a70cdd00865d586d70db6074475a401980e6005c04b808f012e01cc01089ab0032029c00b8cc30106294471080e902ce107447d8bfb167e038c751895a8107020c0f38cc301021214540895b013a3e6451e892d01aa3c8a04eca8112b60eb404189bd198617cc4e38081130212144da809d0ca616e43ed8a49149e25bc06a83c111f6038c751409d998612145b58bfa8107330c2428082812f00844e140738042029c00b809d138500860398cdd0042006400b80971afe2a345fd409780e6008400c801700fa12140578097081e371a04bc019002e12140108073015e2944053811f012e034c0738416815f121422a844d028e2fea04bc3cf0cfe398a039c0210032029c0398a7f1b0a025c59f8d4480e701cc0108019002e287c03e80a7015e35fc1fe8de317f502be039802100fa00642428017015e034c1e282dd1b8d034e04084f901a502be0108019015e136450240af802e008400c84850d7a1fec56980af14a212fc07c82b3125203861828287054102be0408017143e045a039c019002e00841e78a510f8e1bf403e891b00e6103c0764073890a0f3c52880e702420382010c021002e006459f80a7090a01cc05780d51c4d038e2428ef910f6186c1e9864681ab03a46b640af815e008400c8017014e12141d98072815f005c053801900421214039808396d6301a010c0170032029c24280730042121454a4021814e00645fd80171b161a1c37986fd0042121403980830222141c52881270b9a39244e782891765020e053801917f6005c6c586870de61bf42428073079a29b40748e2680e700240414021803212140538017081e008419d8ecb001a191a010c017014e00645fd8d8b0d0e)) (q (ReplayFast.packedGroup 6 0xa43d7846701ae38ec2478c7f0ee6005c021827081af002c004800d007201bc13281df09b6035c13480290bd618cc31a866f050e36a4138cbb70eed09a60ef80d70d7e134c215800b00120034011801509ae1fc423384db19d6099440580b718de143c134877b0bee1ebc1c48afd092218b4318862f02061b64684808c84d3077c26d82bb19d5035e0ef84db19d6035c15d8cc481af002c0068009004600cc6c380d684c71f043cf88c283bf37dc0058009001a390c44d84851ba1061e28780258a3a2d1a011cf4d081a2914037800d001600240198025198a008c1a1809103be005c63785fb0fe2098c71d83b50b7a1cbc3ed80db0ea633ac6cc81870855098e23a802380de00340058009006600940118da1199100962fe8a6880470a4c721800b001a30bc13a804318de008c0128e3b0a5e098c35385ef0cde16141d142639c761fc4005800d0012202c14980390066165c2ed81870856143c5018270804b008c3f8800b001a002413a880b185e010c6628293006627cc01287af14c233ac26d8ea4804b002c0068009007217bc1d18a7704d1008e6178e4304ea010c637800b001a002440580390066098c012842b0ab633ac28780231c76135c6b542758e2e31dc64e42718122178c646866e84cb133413242698ab637ea131c4e904c5099623e889a84c717ec239405f80be086c6eb42619b3619ba12fce410e8109661da8b7b1549094625e81690bbd067653c819d0d9a26da124c0b3092506762878b6504920e240ce849111fa296c2908ca2849331cc3668970833b143c1c4846709221e8452d8ad30f7e324c0ce891483530a2423d8e490351091e67f85d4848b02b40658493130508764d089ad1326316442e8d98842b06ac190420d9182005c46e4207986e255a0ffc6b30916123422c81e918f907e636688ee83cf34944d641a982d212fa0cec52116b1061653a81850bee06a472c870d099a11f40f38db117e6032405f8065086e0e5444d869f03e206720f3c6f70e161c34266847d03f2131425f80e701d21a7c02f857103ce043c71f41e780be15c4626855b089e11840f341f980c634446d841ed938a1b344cd41e598b607920f3c47d10de3cbc44d41e598d6251a0d4cdb10bd618040d481d083c33cec03241d1899a11f40e84185899a11f43fb8c8918ee17ac0c281a903a3345c51a41a9899a11f40d4807d02d22adc5c741a99a3e12820c2c47d093905fe273848310ed05b63178b9682a336644d0414786d60eea098cb9b0dbe0c3c38d41259b96260208fcd27132904664bc89970a1e268a080c6b7090e341414f40fb924a265c72589a281ef14d43b840559302372c2494035823e01540328035008217b458e8121028e046405e8da107860e3c2014055806a17b407d4035823e015426c84eb09de00d402081d101ee0fd41f68131024a0194080827f024e360c0c24131861e04c457088f5051636843a181bc82630c3c05e8101024e3684098827b06be099c12f832f066a3b542c88dd6826302f40938da10202063c18781f502a205fc2aa81a90ea20a7c10381310d6a1adc0b6835518cd06a60bf807d0d16018c101835f06623b542b884130351054605e81271b420404031830f001a04bc20581bd053e080c0a8835e837b1ad435b837e82a30c3c101829b06ce1bf41a38bdb1d6503de08f804101ee09f413d8065023202f40938da1028e0e3c5a5840306ee054435c417f8dfa0cdc1b141518536083208cc30f006a01045708c0f11ea0a2c0bf81511b4103de08f80350082083c0f08ae1181e046435a828702fe06f407b41e1916e06fc020820f061e0154080807103e9076605e8da083a30c3c14086e482a30e3c00683bf02a106f602a84d909d6046403f826504c6015c37a41398d5e1af208fc035018e060c6074119808204e410740fb839209f445b40e5890e131202ac035188205fc0208109017a0464571830f024e368402a80fb01ca01940e4827d116e17b430081bd031e29f42ad40fb87820efc02bc557002e157202ac041006a042405e80cb0232049c6d08ae301f60f0c08f801700ae369c02a81c90419047e01a8041021202f408c81271b4231040bf83bf001a0c3c08f833506ae0cbc36e8ed4823f00d40208109017a049c6d0837906ee07e40208035021202f40938da1188205fc1df800d04f60c3c1b086fd16ba28b41bc8375040e099412e862b1da903ee0208035021202f408c81271b420c3c57180e500ca072413f829f0ea21ad413e88b70bda07d413282630dea07d407bc26504ba375c76a40e5871e101420085ff08d63c9c36f403581ee039c0748127006a0f042438dc701f6039408f8601031e03dc08c80e7024e00d41e08a7d061e03a402081bd13e6156c13d87131f6906f603f844903ea100413f838f00c9057607480e7090e00d40df8a190ea20d1a08cc0c7030630ca07bc0fb008205746ea80f101ee04620c7c01700a9057608f80e501f6010403e817f1866031c0ae83e907d60f5c1ba8167030a1ccc21c8a7d145a15c476a415d82ce06140938a4b071e10040a3c4351af9049e0df8289061e0a7a08fc0e501f6010408f807d01d205fc7818bd7024e004c465412781f6047c0bf8c33018e03a4072804100fa373410681c9053a019421a86de823f03ec0a38127023e27cc1e2815c823f03ec09380e50082) (q (ReplayFast.packedGroup 6 0x96c40c4125861e218c37e807900ee2b844b98d2d030104762ce8dd281a31acc35b84891bd22b8457680d081830c3c2c58571023a0304092829f0d7206fc243805c824b15c408e8145018202b42c587750e261c4437e8079061e01dc31686b705120a1c14d805d1c922cbc0ef85d10ca618441bf838102820d7c13581250fd605f434a8f5282fb1a544e441258f3e2a240928497130105060b58be6823b162c3ba8571061e0a9c15088f5050e0a2c02e8e4903be17540be81fb0389018e37e8079061e018c2c585710eea050415088f5050e0a2c02e81df02fa052c08e809e828301e403186fd02821adc143829b165e027a0efc58b001219b451c414180c615c406081410b1601e437e830f053e1ae40df82e500ba0ddc2e8861305e2027e7778c5b027d018e03187110dfa01e41878077013e077c2c18de883bf0a1c0c0ceef1d6204fe15f88fc813f2bb46f0865080c701dc03c864d0c8610d4218843700c6018438984f50dfa1c44187862d013e0ffc1e1812115c20a7c4b981bf1a5a3b52090c6b505120a2c1f8409f80f2011458e8121044e027c08cc2871da9027e1878ae1053e25cc06881ad05e2027c5a98c591dde2cb44d9811905ed01e62f58d8680ef01e40578437086210d403b830f053e34f40df80750b1a12040d2837f093a01141e58e49027e048400481811b0e3c420c0c71303022c841b1413f861e34f42f58d3f09ed01de0628483094901d603a8076815f313c18581e080f30a1c0578a7d1da901de03c8077001102be0ef858b027e1dd409f858b0c7a15c401e864315c20a9c47a80af0d6e0a2c105834f094a0e441b688150baa19dc0fd88b302fa07160a5816306bd04fe0e2813f167e15c401e8643054e052c057820306be058c1a341c58bc219e40f5858b0c862b8435b85d91a22129209fc1c5001219dc2b8803d1aca2b8409f88f5150a0a2c1058419139907160be85708363129c252847d09ed04de3168af8822f264c19489fb108d03ae5a98e750a15038636786d112ba005c4a740db808217e40e68de91b8a1604575828b0726116206bc5530aa20022054c5f9154d0286383870106ca026e004854311b5026645088a511b21b2445a408d89a60bba037ca8d0de2115c3794039860a0a1c03780db011a2c8c01c80a10b6e026c03786f70e1a1c2c08b8287060a03844b9809f0132156435c81b1068a01f461680eb0986135c12940a1813601bc59186f7050e02a424486b90142160c4df86cd13310286054828700de003c08b8305014203844b980c105e204dc06b8eb2826f08e455840a1811a01bc244809b16461bdc386870b050e0c145b684cd030a0d043d3834505e201fc0508df08153026c59186f7038a2c8c38586f7013631640378117050e0c1401c8137135a268447e80db0152260a06dc0c50541026e0378011001e2c8c37b870d008611fc2078de71f2e17d4648408d80de0a1c1828a2d01360a82037cb230e121bdc3858117050e0c14558806f011a00e415080d112e62bb417886170446036c0c486b9090e06c60d881c59c0e26120d8cc59023e04dc4c189a1015223f209bc2b703f10236558863d00de062459186f703d901be558830500de1934057406f826e2ac41438305036207140378065019a0a82037c4371c7e01bc04641df819a15c20e2cb230e121c341198117050e0c1435f84e3053e02bc022819b0f4e190c113825d041d06c65918ab10dee1c343858287060a1fbc1788163054202bc68c8431086e11fc2828db111060d1209bcab1060a018c0574117860a1b6c14383050542031c6d58189017a01cc14f819b046a1c3437b811700f6035c1134117850e04bc2ac83451509036e03c807700ea008a039c287060a01ca06bc571156102462338c7e811b0a1c182829f054220dc3d380cd00e7384c3f7406f850e0c146d18f3b054202bc06280cd0c8634b4097807b02c6089c3f740398e1a1bdc4ae803915620a1c08b8c9a80730624366894e806f143c6a8403391de1b4447240298e060d9446f8023066e2faa012c54100e5003617f8c38801718f42c28cda80130024011821719850026004800d0016368401186911985008e0118e43004a10ac0058009001a391c367879d0eed008e014808d004a10ac01b84ed19d60b0c012842b006e13a43f884ed19d6002c006800909be202c06b8e3b0e0200e40378cc9004633143cd81b10121008e06b8e3b01b6002c004800d004600540198a7908ee02443d783b507122c4c67287a90f5a2a444fe859b0d1e2b0a01bc0251b1a10aa014c02504c210aa012c037004a04dc0484025806e00a43f8855f0046002c0068009007200cc0e2833f004a36240464025806e005c637800b001a002401487f109c6202c28784ef19d6035c0128e3a838b00a43f88601198a16dc01b80d70abe015c01186f717a61a1c5cd8a2919920b0404640378012002c006802300521fc401b81c5012100de2f48036838b035c721855f00ae16dc006800b00121b3436787730cde1ddc0e280b68053035c71d800b001200340118015005202440ef82591c85077e0058009001a008c00a80290122119c06b855f00ae38ec00b8c6f1b321eb45cf86f717a61b5c3298e80805304dc0148e42826f003409b40298016003400480291016024c366820b15821dca014c00b0012003401180150072) (ReplayFast.packedGroup 6 0x12d46fb40b983d6087c0f740a38dee08a40a280a2814f029c25a8bc8814f1c0c3798337066a002446f84790147121412b405b801612140f6405982ee260a005c08d04aa161431e80b90bba028c05b805913ea1bdc38686bf0e1603b405381eb090e12240058ef1199a206c0fc8625083e1a2c030807b04ce04bc4038c50801707ac31e800b0b4a016c5108c3881db18f42c284410016345431140a7897e13140b4888b0ab6113c3114059814602e412a803917361bdc35f80a700b207ac55f84bf098a0a2c69c40a3817218f412a847d13ea2afc37b8db10bba16141cc81d1014629bc0d380ed0c52189403d82c88173023453a85850c7a16bc4b28a3d1de200e466c408d8bee338c07c85870172023431e89650b5e0e5c1b782228173121c009801109ae0f0425f84c502d21192046c18512fa06142fb808d19c6089c05c80b7008a11dc08c41c58b12397a07cc5f719c6089c05c81c501f207a40c280b7011a2fb451e8118838b17dc67181c508ed07a62fb8ce3030a089c47540f9830a02e411385f719c6023407c858512fa061405b8039023309544ab8207134e23dc4cd89290a1e230c6a78a5b0a421efc4e2856b0dee301464040f9830a17dc0ec807503822fb435440b9830a160c05c81d901f201d473081e9148503e605c823b007206142fb858319c609540098487079a219c07c85d507f6087408c423b8dee051210ec583043a18f41cb8af70c9210e208cc2610d1201f440c40b98b06089c2fb8ce3030a095408c8c7b017207ac07c8045147a045c6578956823309542fb8ce30792160c11d83cf1746011408c423b879206142c185f7079a398403a85cf14f208ec37b81d91da909867298576848f0a2c724824684bb35345da816b00de015a12ac2550e12363c57387091b1e095431b801704ad096e378816b0ddd095e5d4894084ab1c2436b40f989ae17a41e489e908ae03e2129c6bd0e5a2af2123c2470ba1094618b8c38847728c410e42398e16360208bc583022d025e2c181cd012e29ec36a8f84846b0a2414580748417150c105423388ae015a113c70d101d088e2c283d51b2508762ee83d51479085e2f58ce2841715140044205851e01d2061c06500ea030c25042038cd219ac00441fd8cae391434941fb850e0bc20fcc6b30c4a114431441ef8d66121c24286250c5610c420f41eb8912121c03a419189ce032c0844117812e0734327821104ae0a0a088c9c9135a034c4b889bf022e260c05b811102ef143c4d041179326034c4b889bf076a27244d6846711ba227442b84e70d8e311c4db81171c7e268462c821d1b3205cc0bb8b810f521eb432c865715222b4c4ee8f0f070e1cf208bc9bf076a0e041ee878d0f162a445658fa31b2e2682069c60101a6260c27186c681a7123c0c88117016e010c41280d2822f123c5f68601032224bc17989ad1342316428787d312ba1c3436481168323180401c8947032229e436584e303d506460c88b03130506463868039128e064424781eb816e31b20f0c4ef008218047528c0b0022276c03e83d7067d064641288d6806717ac2fe85f70d7e2e6c4d884df016e13b435f803903c23b546ce8a7d0db618b45768ae90066064421a8d550a361aac4be41e192c600e4368893283b30a3c59e41c597da01120d4c65508ce0e2469486310c5e040c248418b8c5e040a0c0c127124105f64ce81678d9a27220b0c2f105d6058c1a240fb93ea266a01bc0fb006e23a207dc8f301f6254a01bc161125600dc49041618712059c0b0894f006e25620b3cd5111f1058605a81790e56125a0aeca111abd051654f814506760ce40044145953e1bcc70a8553001105064d6895d175a2722093c6cd125d049626f8e37094232f406180748243088c351411d866e0cd40044119847601ec12a40f9898a094425f40e583de002204fc24303a501ce12d85de80bb0cc417540558662002200dc30f0036017402a86430ae219140c180c71c620a9c47a8287051601d403986fd0296027c1af8baf02c60d1c099841d09fd027e13d82030402077c0b0810480e70d9c1b1827b040608046ad81de80ab006c02e830f155a1bf402a82a10d6e027a02acaad0dfa006c02e8035018e02f4093807500aa027c24381ff06ee17540f58c2900e63b5204fc1190d71018e2e88aa90851015603b830f00f2006c02e8aad0dfa1c4c05e812700aa01d403186b709160a7c101835f16ba0bb476a40638036017435c8aad0dfa046202ac0bd00ea0d5c02a87511da9015601a82050536018c085805509e1018e07c81671baa057435c405d8d6a16342c781d915c1006e556807900ee1c4c03185ed09f2006c02e800f00220a2c2448ae10d72170c799405d861e017404f829f037e01d472480e4813f1adc1448ee480bb0c3c076816702b60d7c101829f0d6e06a202ac4870d71006e37e807900ee018c2f08713061e18b400d805d00aa06b43a8809e80bb0a84143809e80ab02b402a401b80c61c4c38886fd00f20c3c03b805d054e0a7c4b986b70a0e2cbc00d405d8bc2090c0df81fd00ba0346246848b00e9017606885051ed6107430c861103160172068c8830036162c35c861f0516002403a841d0eb9015606089ab11f6264402a899f13f62dfa060cadb0239018e38886fd061e01dc03180c101a2218c09286b505160484724842900fa))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c519853f177d027649e89171266038c2d081b9105622b4289809c81c724f441588ad0c5a18bc31880e3127602763ef8737025d01f6499893d07120fcc2cd893d0c5e18c4096402792722504499893d0712123c346882b115a2e6c04e862d0c5e18c40d5802700fa157c38587d907e6251204ec09d126504be499893d07122d840848933128224f41c486df0b3e245c24780b70b1624c44998467002e251c49e8389105622b44368a99036e17ac0d1810d0d720d4431282c30ca600fc6ac852a825b24cc456882b0fb2119c49c855f0e7a1cdc4a0893d0712123c34686bd0ff62b4c1f38a3b0b3618b40d5802700fa245c0db85c5007d01f66e08eab00c2105403e412b846a0a92092c2fd038e031208fc01303bd046e00b821482330314092410d890a07fa084cb9100c50316240810880eb031403a40bb817601d205fc0bf00e902f605e8074821704ac03a4109890601d204ac09500e900460088132801f003c09741018ff22c9a07ac9a1133a266407a89948017002c47c40f599c2258a078c70306ca1bbc379867b066e008a070c0e11261026e38080e706760ce404d40e78e021bcc378867d041503963fc8d0a81730a3410240378b06178400d8d2a802b25b400589c71376157c25486bd0fe62b2c6cc899d002e3a1c580400b802a00dc4b680b909da136c00580b7133a26ec36689c90dee25fc4d4898f133a143c28e8a03136627d403140b98016005405b899d1bee059a00ac0b912b200540ac40b98e1a28a44e0401589ce00dc06580470172039425186b70902275c00a40e5806e011c05c84e701ca1adc6e740e58196139c59489d7039201d41b8839519ee019205cc4e70906373a023c0cb09ce011c0868b6f0322056c05c8ac501e220b414583a11a7a25dc15140b98322139c5b7815b02fe2d140784037806e02e44ce8017001602dc26889c90d9e018c4a1857115f102e601b84ef1792059a021c07b02c100de021800b006e02dc4ce86f702cd00060008f86806f00dc021c6c918bd00de27786f713921b344ce8e3f01260e6c7a7400b8086002c01b870d0171002e49588250016139c08980a5008e20b205cc2ad12b1024e273806319e203246b14043812627247a9804302f900de01b8093802e024c6108ba48127002c37b8a791382162c33a8d4d17a22ed412e825b0672039402b844f145d002e00586f7017101fe0738e348017136c4e4800b042e1b1c362870b1ea617c404981d91e12392425f84c502d2039403f8ca900c6097c2ad40938126170c07384c4806f27247a980f5006d02e611489c08017085c0f584890d6e1acc26d8825014a26cc05c80e9097604242ec81990342002c08082a302921a944e0400b92da11f44bf8389122212144ce800b1256143c3e741099c82270205cc82508fa136c10b80470d8a1b1c242899d09123a94084810b018e046408d84c7079e171c05c897b0dea059a05cc0b91381046e24286b30ae6057c6a0861f1a42156a08cc4890b960404263835b0ae63502088c30d06bd041e0b58106800b02dc0888063000a068c004411389ce20a2088c48509b603a46ca40f98d6a03ae144824680fb0f6444b807d08e1028e0a48241053a0c62031c0a3002e3b5412a8189184203d4385811b12ae03ac26684e709c6018c4e089c5131a26e44b58c811dee149c3eb834c81d7028c00b8ed51842255c01c892901ea1c2c08d818908fe095424e8cf11cd6048c0958129199e06340968185105204444e0898d137209644b580f11815018e05180171daa062423f8039087a028c00b8ed5031211fc2f880f50e16095426686bf01f201d42c686b900c60db4773839d0eba01ca031c0750b1a11fc00b800700c60dd407540f988fe005c095828f081e15bc441855d16d6093207ac18900061b6c2738e0d09320892041c6f3153a020c19d800881df2e142b440a789a62612051c257007224a40f6823710b1016e1568920804b1c2c51b400b8016009201bc6cd1339002e00584db14c50096242811e8017028c053802508fa03e44c181eb090e121412a8181134223f44618a5b0f7e25c44e4846700b200dc2b2856b0a3e148c005805b023226fa02dc1751306230c3d08ad3173e1e944b889c908ce237444e88570326337c349822f01de245402d89b7003204dc6478a4f02da0f9c4a383af0e3a03d40898cc681df09b40778c928017009407c88fd090a11f402c898304aa06044d088c314b61efc4b889c908ce15ac0ba85650a46147c46e889d10ae05044df87450cb21d1c0a2800b136d05160b68afc8283009407c8119938a03e401b802508fa1c340058a790bc903e624280370d9a03b6386883e80b717dc0e2403784aa028c012847d090a016c48c88e31242248c48e892f006e023416688fe80b70954051802508fa121407688e901f2016c6008037129e0b0c47740f99306268447e805904c6050201bc50f0a4200da02dc02500b503b605180a7804a079a051c4d314c5009624380a7014603b437b80f909a600942a08de5151e2a340b240f9814e12140f580ed0dee03e476588df028a046412a80a30dee03e43618e090c0d051623e897c81f311f4053848501da1bdc54686d70c5a05145fc80f901c21b444778177858624820a2c255014603b437b800b0d8a233c25a86ee81f324e449d893d1266143c57e40ed9402) (ReplayFast.packedGroup 6 0xb8a000c9cb13921af43fe87c50fea296c5488597098226b42ce859b035a014c09a804f08ce117c4b88001003e24bc187806d11fa05d42b3851b012a01440408c5880a3132c028409593961af426087f514b60c3c03688fd0492260a028c7bb053d007e4e586bd0fea296c46e889d19320a4c4b883810d7a1ff43e289ad1306025467984fb00a21af43fe87c50fe62b2c3fd89ad11ba22744c98c591b2e2cdc2b3816f003e05c4125877c812b268471f830109ca146c3b588fc800327242338971026a01441c089cb0d7a1fcc565859710ae22742b085110a2a26844c180071c7e020467984e5125e327c4c98b4103662cdc04a8000809f04d402789cb13921af43fa8a910b360e042ce87fd0f8a1fec5cf85970692237444e817f0d26093c058813b0a2214542b489a11306146c71f8081125e23c40db84cf04ee264c3b18529013902061878d63010102c635e87f5152216740d687fd0f8a296c2b5817511fa0acc497830f00db091415340539392272c35e87f51522166c3fe87c50ff62e7c2608349135a237444e80b100a6109c2118c8f03b615ac0bf843f029e093c0bd806d0ece0b4c13b40b19396272435e87f51522166c1c0859d0fe62b2c3fd8b9f14b61ffc2608349135a237442b889d026606dc0dc891501d21cec39e845b08ce117c3c18971027e260c1c180b11146124c28785610ac6037c4c980dd137e17b41e4840300821c7a06ec24b0e8e1d3c08a832501ba055a06fc4ab095e037c330838c827f119c4b8885711ba1cfc3bf83810d7a1fcc565848f003e0dac16588fd09ca38fc4d0849d1b2e23b2099c9c913961af43fa8a910b3a06b42cd84c1135a24bc187813f02660da411a829e82671af43fd8b9f035a0c3c247834911ba215c15380cb026623f439f877f003e119c16980e882670c3c0d6822d036a1a5448a86df00ee04cc15380cd1ac504fe26089cb0d7a1fd4548859b0b2e0064497859d0322245401a813e83230c3c36f81ad0b2e07dc16988fd0ea2376c2b88020831b0cbc79684150c7106063ae80570a0905fe35e8a530d3105f60668a7a82df0e34641801e82db0344085850b1ebe03c20b5c31f00c505a624084a1093a03240b3c5710509059648a81091d8905464df80b702a105864d68abd1391057e5c889c482b70e042cb8971044221143298679158e26fa0accc6d000905264e2807f18da1e74071410797a6041c486414588a62f4a03ac075054104de26f8d4682671d144df411d8bba31e2075c58b176608d4075841d079a0eac0de40f181e21564283850b089e0022078c12913ed03a63498699045a093c39140e7873216d206cc6cf000902865cd806280ff1c0403f86c4813703c4031407f80fe0014276801704ae1b4405088ef01070adc4a7407f8136020c26984e909da01fc3ed8753131a03644dc407f89a6026c4c6808301ce0ce4380820b0dde026c329807f09d2026c4b540e781ce018a06cc96b170e23da041c7010106140c10540cf80c6270a03fcac3137101ce06784c5097e03a403f8072819f1acc4ec81ea808f00144a282b9008e24c2048c11d01ae1bca023c005128a0acc15f8f7b122e00d447240278e162e6a002c3f91262024400285eb062900166c38f4704aa250c0138935000a024467186c3104a24dc363893309da24ec23386f7128e367c75887c1147a1e7c507893c804f042449880d90122009c0898825008d009e4728091004e29e415d8900804f033c48080270e1a24c2067c2bb11c9009e04881131e7d001609b8f3f0122001449a811306290016048882b115a21b424781330a1e144c28a893904aa005c03181091286251c49881451266119c0a4893d004e1f243e88a910f9a1f143f480cf126e056c0ac845d0cb605e40cf800511c9056e296893e82b3119c45781dd0d3219740ac40cf9596119c293853109560d342b480cf0cba05cc0acc74702d905262ee8a3c828b024441281091e8d05062878b94812302440848e96812309540484137821224c2087cb731b310246087893101223cfa099c0e31275043e0878b3f1281043e0988939021224c474b810f1e7d04c636689468123038c49d810f1272250c09886f7182a2d9463b880f126624dc49a8091127904c64a38c5b021f02dc09783f90147139c77d8063012638fc6788f610ae2028c18c810f047a2594108804119f904be43580b681c7038c010c02104ad038e6cd812f01c62512097c70b12622e6c06cc2ad122d023e4498bbc80771b3c3718ed518b611fc01d893b1b36036436f86d7011e04bc2c2820907423044051856d094104be36b81ab1b3624c423f813116a61054162812e826311fc65684a10ada1c82097cdc1122d023e23f80071c7e393c2708575011e141a06ccd9b126215c470c82d111c900ee62d847f0d9e1b8c76a86bb0abe00ec06c800716a6105409685711efe1d6a06cced50d760e0406c81310eb50366316863d0d6224f201dc55f18b611fc4a186e31daa1aec09784a51ac212841c08933099e1af423389370ff61fcc3fe852715a62b2c3e28abd07ce12bc0b7803b01b20412097c47f01922d4c2b88415025b3a8467c40e38572366c498409d8886093c3a3407d871218c41398deb0fd22c92013c939128224cc49e8389091e009c48b807d128a02dc0718be1120217ac0d1810d025a027449d412d8e16)) (q (ReplayFast.packedGroup 6 0x149c034400380a222740358861009e139c38580030d9a2202035c051113a016443e807d0a4e01ac442407d80b221f404083db005a00c425987ad15a601ac63a888480d7013c026888d026e137c438882900d5014604083db00b221f40168031002e01fc440888500a201a625680690f59013e02c887d005600c443c807d009e020612a8894809f0134446808110c2177402782391109013e026888d00b221f443c802b0062119c02783df0702047431e8890809f00b43c58ad315961f0c59d8adf009e2272040c3db00b2013444680f3008a02042ee80a5115613cc38a871910e20b341618865022e21a2040c081111101f603e88888103016443e8879005600c403ec38907c61e2c5658d0680d70b344324059809a22340358a7900fa2184026888d00d60164432808109a613344428879058e21a458d8895112208a4075819d1101020603586c480fb2d94035c04d111a1c34438806b042e0ad4432406b8e1a21c415b886080b3013444685dd005e00b462480a514ea134c44280591102005c0c4889d10da2c6c44a82ab0ede01a65698c7480b3013444685dd14ea21e405284d3110a143c6718861189201643c68a5b118612444348381171a01a202cc885009a223443a85dd005600c41f18c75070205ac44a404d9f5601ac44487db14921f9c43e804d00b200ac018807d180a21d45398cb310f101f643280590fce21f40268b6505762182035c0590fce21f40268b6510c2203c034c2bb10c9016602c804c80cf1af444c405980b21c34156887080b321a437b889d00721b3c43640518a5e1474005807f1109013644c802f006204e2025c99d04aa267a024c5eb0cea162c2e88145020d009e03e805111b2016445280270092230408480631096012c450812f0126139c0518e0d0daa33c40b48d13017d012e02888d902120adc4584049804e023445e806700d2012c0358049009a01f43c9805111b2016445286cd11ba01fc37b88c50fee22d4087809c804f014446c825511aa023445e806700d2012c0358049009a01f43c98059117202dc460802711621c34042809902820204462408580a2236403e80b71182023445e80870116021406a88c4810b014406988d8804f014446c806700d2012c0358049009a02244548085004e2312042c8b9011a22f4042805111b201f405b81871181021602888d9011222a401c807d016e230445c825511aa023445e806700d2012c0358049009a1e4c02c80dd118a050462d8085013102261a4805111b201f405b88c11172095446a806700d2012c0358049009a1e4c04688bd00b22294045829301be02d445080dd118a022456f81410f8222d45668b7503c1037e02888d900fa02dc460808d117222f404580dd118a143c55c8ade81bb014446c807d016e2304069c07f01a5023602888d900b222940c280e5118a0374458807d00a2236402c88a5117202dc46080e9116a037c04688c881d3014446c805917da2292072c0e500a21c2c46c40e581ba22c402888d900ce01a4025806b0092013403e8059114a30144078a73116a1a0c45c80b71182037c60f88c481bf0e24025804d00b2022c2878103141d0376028810911b101f606e805111b2037c454803900f9037e02888d900b222942f58d87055a22c206ec059114a014446c85eb161e237206ac08901dd034e36688dc818712941d0839915d204aa058c5f9039a0a7c35a8add04690276462851d0455022628e85270419014602882b91161014602c88a500a2235404486fd11ba0acc454830f01ca1954466809780361b7a044c089061e025a044c05111aa022404586d90c5a05fa028c051012f0acc454405180a21c14556405180a20afc450405191ba01f402c88a5006a22d4035806900ce0134024804b0fda37fc34188b90d7a0e2402840958072316a042c6f711b9009e01386e68103019c034804b00d601240268793076a0214045807f11ba195468586cd0fd623043c780b717260e041f0407d8d9e22b202cc2bd11b2042415a88b080471b3c005401f846a02ba00cc01f003216442c9810b0d6a188420a82fb05e1007e011818d0032105420d82fb003e0022011c0b9051a107408d400b82ca034c0b280230bd6002c029c70b0d85008e01180b70292002a011c00b0292008c4db8c8b02ca002c02c8053138901660e081cb0231008e0058b9308fe137c2cb806319fa0b5c7b0875d1e96008c4c9815b0c5a00662d2811a80170594005882900322714005816500b226dc2fb863d0b0a16c42d781c103960e641d080c50185016602c89bf003209544e2800b02ca07dc2cb80d3172225c403e847f1c7e33f4282850b1ec2221c0918a2f02ce042a03ec993076a27244d6846712ba227446e89a118b202046cc8b8102e605e43d686590cae0a5202cc019030a059200cc2551392002c4d6816503ee260c06a8059188e26dc0698a6512e200644ae8467141e2bf403e818a8017057c0054081935a268462c8d9916e60582005c00b09ce235a005c16501a6057c46b873100161f04566879f02ca24bc4b88983135a136c4c9808102a201642488a79012e0062005c92f12e226b446b80f309b6264c04089a100b235a412a800a8103059405b81890bd62714086858b0eea1ae411a841d0eba047a036c41d0171014e2c2815280a31fec5698cc0809f005c440401f8252) (ReplayFast.packedGroup 6 0x941ae820f01ee07d2012c14b00e205544e68f010991008e06682a6803335f4003400d967e366c5c8864b1d1e0a1c6278570800f2cfc5c8800d05fe0054643864b1b36001c00682ff0d7a1fec5cf8015167e2e44747862d0d9a03d200ac47f1ac6048c69b806d00ed00360038b910c9600ec79a4007800e011459f8d9b1722192c006802f002a18b431e8000802b2e4459f864b1b363a3a006cb91167e28a46cd864b031e008c000862d0dbe0064188835916ee3ba2003cb3f1b362e443258029002a00344e589ad12e226fc4c986bd0ff61fcc5698acb173a36641c089a1000e11fc0648571003215ec0964015931e00544d4400d805203cc5c88025006200344b386cd0046063c4b1400d972200344da86cd0046063c4cf400d8caa192c52b803b001a2622018cb3f1b362e4432589bd135e18f47478032804b2e446cd8349006221244d289bd12d23a244c584670d7a2d7c12987f302762b2c29880250cba01440a684ae804b1af43fd8b9f167208bc64780248063366c5c88655006a25bc304896110661af459c87fb0fe627f45658a471542065c01840358caa366c5c88035075229544d540358caa2cfc5c88d9b0c9609644c886bd0ff62e7c593862d1d1e386a019cb910c96161431e80231872182c3d183a1199a364c0e08413018a129405f82e8805f2cfc0f24029899e11f4043847d00521b7c24e84a10f460e5421780bf0c52069c35c40298b22164c05f84a0804f0c3c04b40238b0a18f42d783a10111000e4cd80230dee1b6c001890701da253c013864315d20232013cb19004500960a680268007000c0248023801603b401180951241008e156894e80071aec025802912ea016c4cc80350006157c03f82ef09d2134c005803312c5000e4ca800312c6305401288ee800703b44a786bb009600a44ba80230a26145401a805b132e26640fb883d08ce00bc37b800b04b219544c28d2919c618c447780030f9a2d5451d8aa1032a014a01ac6bb0096016c4cb899901da253c0148975004607dc41e860112c60e2401c899508ce1454289802f0dee002c32a8d290c62000c01a87cd0f1e2d5439c8a3b07ce2a840ca803f00a70b0c035403994c61afc0174033930a1954034402f81da015a014c02511de31dc014870b132900a601288ef103a17f44ce8113133200a4017800b04b206144c2402f804a23bc37b8c76804b009405082b11241009615b8092804700bc011883f129d008e0118975005e31dc477802502ed00be12a802312ea267438581850dee1c344ca89850016253c15b88ef022600a412c899880531aec4b18bdd150d009601280390dee00ba012cb9b1335008e0128995004623bc02d899703ee1aec0258c1512c60e2401486f70e1a002c4a780331332085c2488c59159100ce02d81a9132d00a601188ef182a258c35d804b004a265402d899714f22d944cc878113090096011802511dd008e0148921004626543858053182e1b1401980a68047008c03c8082804700a44908039000a008c0148099130a2fb44b1806f0a361aec02581f717a6194c04d846700b6265c1c48999107a253c0bc8bad152e34a43e080b30c5e1f345aa81e300d5026603789990abe1aec025805b132e12a43c08c59047e258a037c9990052248401c80050d76012c02d899700de26143c08963182e1bdc011406f80de1f0435d804b17da339a037c05b132e00a449087cd0f5626145f689630712166c31680ff01050126024899a8053026404e899b01e6123c35d8a651b3613cc0378029005d02763008d8701330b0c4a7405b81f6016c049c70d129d016e07d805b0dee002a02dc09500b50236160892080af1aec02b406f9842267a02bc99f00ae018c03f81d502b1015e4cf806303aa267c4a78c5b001601bc631899f00c62e6c49089f5132e0b044838049133202344ba82c311de2d94364898500ae258c12d865315dd02364cf8063009226644ca804b030a1fdc4c2805712c6096c3298b1081171bf45cd40898f4630e2043ccf70ae1015e02b80091b4a1bca042c58d0349013e0278794810303240a5407d8b0e162405e407788fe03c2039c6cd001501ae1c48a3b0b3608c40354069907a01a44cb4027804e3192035c0270375000e01380030a5501a6013821880cf009c3ec4059804e1f7a028c00302f5013e01380030e8d01360138726806b009c39f4031804e2852017c0d90015000600089b6805b0c3c6b18c391bb500ae15e803500560a1c480802d122a005c3688906805b00d41438fac805700d4187802b1bb6358c487402b806a0c3c14f82a1038e073c06380bd1c6200b47bd802b0b522ac2015c3930b0e00ac2d7402d85aa243c2c3863f0826364a015c641121d000e001889900d2000c44c8059005600b4438804d111a0c3c03b86de805b000c15c88988057000c44c802b057e2182015c02f0006226401582b910e100ae43c87fb15a60134446806b10ca1fcc56581d700a221d401588890eda00b2015c02b006232ca017c00300cd00b60358865009e22740018899005e00b415582b310da1fb4434406b80060af444c4069857a219202cc2b310d101462f683c909b201ca027c00311320ae4159887114fa21a2001c04f10e2013444680031c4621d2027c00310ea013444682b7104a2182001c05910fa014444e808107b600b40188003110a))) (q (q (ReplayFast.packedGroup 6 0x2245be80088007023400185a50115003e051807d011200245c580b2801302240048069173601f2006c087104d0026004870f0f7a02ec004c009003a001400b801300d5002600480a300450026052807d001a1b341828ab10012358c309809d03f5002618282871562358c322809d0022156461680970011003601089c500fa183c00e8015001a3bdc4e080cf09520f6c2af803912fa26c44dc86bd0fea1fec5488b9f13fa166c3498aa503fa0e2c0a384690f0e1e5a006c305050e0a7c5588aed060a0a1c0068243008601947b5846d086e020c61a800f0bda074a00ac07d019e2ac44e28015003a00e44ab83db1382263477b862d00521af43fd8b9f06961a52014cef70abe25f435e87f50ff61fcc52d8b9f14b21a4c34a83231ae21094137804e802b2ac406789c5003a07cc5768305050e00e400a80c510fe01c400681bf00ca3dac366809f086e022c04240158bda0a1c1508041053e2c740068243017a1a141e1838f002900760538029003a01340114029807a007401180a70d9a1b3c014804900ba020c0478095014201d404883070436026c004809f01720bac1338f3080931914366808e807b00e400e805700b60164024807900c6008c036855f007a014432a86cd15862bbc3ea86310c5e296c2488067092900f600e8023014e0294366858b018e020404c809700be00f40048309013a08842ac862b012202e200ec01d01470ae44ae401d814e0ae44a4804d12a6157c01c894b12b21af43fa8a5b15221b3400e408f812a017404180a1011a027403240818cf219dc04080990011013605180a4803b023c1c48a0f160a06bc1f985170c62007402640c78b16020402f8010810319e433b80090136020404686111c1d029636780e2807b15c401e4011814a02340488e0d00ca0044055c09d0241029651780a481471b342c2863d01461b7c055808d1c19029e05380208107025402e8082814f01f44e280a70d9a0a1c1828ab114f60274006829e814f033c053807c818b0b9c4b98d2c814f00e435e89b1060a1b7c31687f5152216740d6887f015a25ac5ec897c8023022c0534003811a000c008809b040502ee7018020807300e40024071854a070c15281c9106900d60be80348073031400b8071005202ec01c8022818b005c03880bf8572038205dc01700e202cc00b807100fd02ce15c879880e30c146d5406b80e207cc03540af81760e84750404d809a1eca03ac093010501be35a85930b2201d2029c2f900a62c2c00c800901362a12008c09d002218ec04f400580fa192c002401181221644311400580220014057806e800b02cc03b80110abe0014039807e8167001403e8c19016502ee2c18b888167002c00880c281573cb42d280090116026404140a38126169405940538b1619dc055403d8c4602340324011856600f40518011125e1b3c48b800505660044039403d856601f4008892f18863e42002c00500a500b601680ce800b001405d807d017e002c37e8571007a060c1b1833301871b4401440bf80fa02ec03b86cf0d9a033c0148571007a02d60c180b481770014159807d0ae200f40c180bb017e02d448b40bf802232e205dc011024d02de35e850f15fd02d604e81210296022c05d80910005028e15980a300f902ce0458093012e020a057c07d1b360012055c0930c45015604e800280a70ba402a82b100a5029e04f80a080cf04f403340a58116020a03dc973001b07ec2ac800c808701ec0068042802301f401c891706661bf437986f1014624a400880308147366c494407185720ad40384035824a00d2007c4fb001d000e28580028143141c001409f8216000a04ec1230005026e0948002813314fc00140978a76000a04ac5390005024e20d800281231074001408d882a000a045c0d10005017624280028087017402140899d36033a043c2b300d9020e282800281031424001407f8d9e00a2002c0050b5501f600282f4800300140004079800a02aa03bc0051db501ce0028e8e80e30014489406f800a26aa036c00510a501ae002895a80d3001438d4063800a271a02dc00512dd0166002899080af00144c04055800a24b2029c00511f5014600289bc809700143014049800a26d201fc0050c19005e0028ec8802b11b4201400b802e000a002c00b000a1aec3678015004500e600b86d10005005600b800300161b44002400d8336084a005c06303aa002c0c4800d0005002e00586f703a9002e00a800b0d9a000a00ac47f03e20052014c0051289008e00589ca8007000c4cf8029004500d625280c3074216b46e040338b0e039a018c2ff0dfa0ccc23c86f102ba08ca017c3890d7a119c0d787f50ff606dc0dc8ad31bd60f9c16580591cb500b637e88df06ca0242014c003133e00a415989208053000c4cf8029005a268401789970fda316a017c02d1342000c4cf8c5b0ea206b4586402d8116266a014c2bd120d0096182883080470ae44a7401f92e621fa00cc32f00a9004e0e6801301b500560ea8015017205b200ac0150daa06aa009c07d1cc9004633e80d6801b1bdc03940078c962e445148d9b167e001c187800d003218f42b886430c8a0334009802d1a7a3e1472c81830102007c35b8733094a04141b7820102220b640b181810021004e0668603008a008c0d8837b074a0db41b780130902027c25080af09ee) (ReplayFast.packedGroup 4 0xc3c737800704a23722003c5850c7a000c05480af000d003600680111eb10036008802100220014001830f001a00ac00d8003061e34f4065829100de001c00b823510be1e9c01f8d1d0c8a18a407c8d0e80371b3c49a8933035e2cc407e40178006009c0034011802226c4008800d0006001401587511bfe06b44b581af12f90046004800d0d9a00442b880728023000c17f80b4801b238400680110d9e011a008c005002e006c3668018801b005c00680111d62006e001830f050e1d4403d8ae080230c4c006c0110006003418780170d7a1fd454886df0c5a1b3c49e8935160a24ca008c003001a005c022828700222b844b98aad13d60d5400e801b0d9a014a00ec04b1b06083a006c009002e1b3400c800d1cee1b3c49e8943122e24d401789328033000c17f80191ac602ac045401980060bfc36f8d6300aa02440498619017200646bb40178076002400180050ea206b4039862d01810056001830f13a5004e01b8002801f366c001400980061c4c60e8d9b1da9000e03e800300160024061800f1806005a008c305024206fc00f400f819e002605f8003060a0a1c004800b001e0ae44a880b7015a0a82007c0390285002600186fb1736000c01280208007001400186d1000604c40048b8b0111000e007802300fe002404486370006)) (q (ReplayFast.packedGroup 2 0x60028003000e0c3c00486df0c5a0002003c077000b003400380050012004475882af0c9a01ca008c00300220012003c007057e23e2008c30f18720032003c8e1001a00240018005061e004c00a81cd1cde1fb40588235000e3bdc0088dc900c2370473b8d230c5a0402008c0350065001e00a82350006) (q (ReplayFast.packedGroup 1 0x40024007800e00263258002800f0004001802d0002033c0008023000b1b3400c807e800300040018b3f059e0082000c0010006001c187800519dd) (ReplayFast.packedGroup 0 0x1200040678001000e000c00280230016003c01880c2800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2161839 : (runProg 6 (evenMask 217) (s2161839,get4 s2161839 0) p2161839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2161839 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3865,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1847,Z2693⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3961,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1207,(R u121 Z2098 121),Z2850⟩,⟨⟨Z566,Z4034,Z566,Z566⟩,Z1512,Z2317,Z3296⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,Z1693,(R Z2487 u110 110),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,(R Z1901 u69 69),Z2745⟩,⟨⟨(R u65 Z405 65),Z3979,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1318 u92 92) u122 122),(R (R Z2166 u110 110) u122 122),Z2896⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,Z1543,Z2385,Z3319⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1736,(R (R Z2567 u52 52) u58 58),Z3712⟩⟩,⟨⟨⟨Z187,Z3923,Z187,Z187⟩,(R u70 Z1100 70),(R u7 Z1976 7),Z2786⟩,⟨⟨Z453,Z3997,Z453,Z453⟩,(R u28 Z1386 28),Z2218,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),(R Z4085 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1583 u91 91),Z2414,Z3376⟩,⟨⟨Z875,(R Z4158 u53 53),Z875,Z875⟩,Z1774,Z2621,Z3760⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3943,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2022,Z2824⟩,⟨⟨(R u27 Z490 27),Z4015,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1462,Z2262,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u71 Z723 71),Z4103,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1635 u92 92),Z2437,Z3491⟩,⟨Z911,(R Z1822 u52 52),Z2677,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3872,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z999 u92 92),Z1851,Z2697⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3965,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1251 121),(R u121 Z2106 121),Z2856⟩,⟨⟨(R Z577 u92 92),Z4040,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u126 Z1517 126),(R (R Z2326 u110 110) u125 125),(R u126 Z3301 126)⟩,⟨⟨Z786,Z4125,Z786,Z786⟩,Z1707,(R u121 Z2523 121),Z3651⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R Z1054 u69 69),(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3983,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 (R u27 Z1330 27) 28),Z2170,Z2907⟩,⟨⟨Z622,(R Z4058 u53 53),Z622,Z622⟩,(R u27 Z1547 27),Z2389,Z3328⟩,⟨⟨(R u65 Z837 65),Z4143,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1744,Z2580,Z3718⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3927,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1110,(R u71 Z1993 71),(R u126 Z2793 126)⟩,⟨⟨Z460,Z4001,Z460,Z460⟩,(R u28 Z1390 28),(R Z2222 u123 123),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4090,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1587,Z2420,Z3384⟩,⟨⟨Z882,Z4164,Z882,Z882⟩,Z1780,Z2627,Z3775⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3947,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,Z2033,Z2835⟩,⟨⟨Z507,Z4020,Z507,Z507⟩,Z1471,Z2266,Z3245⟩,⟨⟨(R u71 Z730 71),Z4107,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1640,(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨Z928,Z1828,Z2681,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1003 u92 92),Z1883,Z2729⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3969 u53 53),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1263 u91 91),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2863⟩,⟨⟨Z586,Z4044,Z586,Z586⟩,(R u126 Z1522 126),Z2333,(R u126 Z3305 126)⟩,⟨⟨Z791,Z4129,Z791,Z791⟩,Z1721,(R u121 Z2531 121),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),(R u70 Z1941 70),Z2766⟩,⟨⟨Z431,Z3989,Z431,Z431⟩,(R u28 (R u27 Z1378 27) 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2911⟩,⟨⟨(R Z631 u69 69),Z4077,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1563,Z2399,Z3337⟩,⟨⟨Z852,(R Z4148 u53 53),Z852,Z852⟩,Z1751,(R Z2589 u122 122),Z3724⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3932,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1124 7),(R u71 Z2000 71),Z2802⟩,⟨⟨Z469,(R Z4005 u53 53),Z469,Z469⟩,(R u28 Z1394 28),Z2254,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z700 7),Z4094,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1611 u64 64),Z2425,Z3390⟩,⟨Z892,Z1794,(R Z2641 u123 123),Z3782⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3953,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1176,Z2051,Z2840⟩,⟨⟨(R Z526 u91 91),Z4024,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1479 u125 125),Z2270,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z743,Z4112,Z743,Z743⟩,(R u65 Z1675 65),Z2469,Z3589⟩,⟨(R Z948 u91 91),Z1836,Z2685,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1890,Z2736⟩,⟨⟨(R u65 Z396 65),Z3973,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1301,Z2147,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z604 u5 5),Z4050,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1528,(R Z2354 u62 62),Z3309⟩,⟨⟨(R u65 Z821 65),Z4134,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1727,Z2560,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),(R Z1952 u110 110),Z2782⟩,⟨⟨Z442,Z3993,Z442,Z442⟩,(R u28 (R u27 Z1382 27) 28),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4081,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1575,Z2409,Z3353⟩,⟨⟨Z863,(R Z4153 u53 53),Z863,Z863⟩,Z1763,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3754⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3938,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),Z2005,Z2813⟩,⟨⟨Z474,Z4009,Z474,Z474⟩,Z1456,Z2258,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z714 71),Z4098,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1628,Z2431,Z3446⟩,⟨Z898,Z1798,(R Z2646 u123 123),Z3789⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3957,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1190,Z2061,Z2845⟩,⟨⟨Z557,Z4028,Z557,Z557⟩,Z1508,Z2275,(R u126 Z3292 126)⟩,⟨⟨Z758,Z4116,Z758,Z758⟩,(R u65 Z1682 65),(R Z2482 u110 110),Z3619⟩,⟨Z957,Z1841,Z2689,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1848,Z2694⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,Z1213,(R u121 Z2100 121),Z2853⟩,⟨⟨Z568,Z4035,Z568,Z568⟩,Z1513,Z2320,Z3297⟩,⟨⟨Z777,Z4122,Z777,Z777⟩,Z1701,(R u121 Z2516 121),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3904,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3980,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1319 u92 92) u122 122),(R Z2167 u122 122),Z2897⟩,⟨⟨Z616,Z4055,Z616,Z616⟩,Z1544,Z2386,Z3320⟩,⟨⟨(R u65 Z832 65),Z4140,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1741,Z2570,Z3713⟩⟩,⟨⟨⟨Z188,Z3924,Z188,Z188⟩,(R u70 Z1102 70),(R u7 Z1978 7),(R u126 Z2787 126)⟩,⟨⟨Z454,Z3998,Z454,Z454⟩,(R u28 Z1387 28),(R Z2219 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4086,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1584,Z2416,Z3378⟩,⟨⟨Z876,(R Z4159 u53 53),Z876,Z876⟩,Z1775,Z2623,Z3761⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3944,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2023,(R Z2832 u53 53)⟩,⟨⟨(R u27 Z493 27),Z4016,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1465,Z2263,Z3211⟩,⟨⟨(R u71 Z726 71),Z4104,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1636 u92 92),Z2450,Z3545⟩,⟨(R u27 Z913 27),(R (R Z1823 u44 44) u52 52),Z2678,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1879,Z2698⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3966,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1252 121),(R u121 Z2107 121),Z2857⟩,⟨⟨(R Z578 u92 92),Z4041,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1518,(R (R Z2327 u110 110) u125 125),(R u126 Z3302 126)⟩,⟨⟨Z787,Z4126,Z787,Z787⟩,Z1710,(R u121 Z2525 121),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨Z417,Z3984,Z417,Z417⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2908⟩,⟨⟨Z625,Z4059,Z625,Z625⟩,(R u27 Z1552 27),Z2390,Z3331⟩,⟨⟨Z840,Z4144,Z840,Z840⟩,Z1745,Z2583,Z3719⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3928,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R u71 Z1994 71),(R u126 Z2794 126)⟩,⟨⟨Z463,Z4002,Z463,Z463⟩,(R u28 Z1391 28),Z2251,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z682 u110 110),Z4091,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u28 Z1592 28),Z2421,Z3385⟩,⟨⟨Z884,Z4166,Z884,Z884⟩,Z1784,Z2630,Z3776⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3948,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,Z2038,Z2836⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,(R Z1476 u125 125),Z2267,Z3247⟩,⟨⟨(R u71 Z732 71),(R Z4108 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1644 1),(R (R Z2461 u44 44) u64 64),Z3570⟩,⟨Z931,Z1831,Z2682,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1884,Z2730⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3970 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z590,Z4045,Z590,Z590⟩,(R u126 Z1523 126),Z2340,(R u126 Z3306 126)⟩,⟨⟨Z792,Z4131,Z792,Z792⟩,Z1722,(R u121 Z2532 121),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1944 70),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z434,Z3990,Z434,Z434⟩,(R u28 (R u27 Z1379 27) 28),(R (R Z2195 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R Z632 u69 69),Z4078,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1564,Z2401,Z3339⟩,⟨⟨Z854,Z4149,Z854,Z854⟩,Z1752,(R Z2591 u122 122),Z3746⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3933,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z2806⟩,⟨⟨Z471,(R Z4006 u53 53),Z471,Z471⟩,(R u28 Z1395 28),Z2255,(R (R u61 (R Z3129 u53 53) 61) u62 62)⟩,⟨⟨(R u7 Z703 7),Z4095,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1617,Z2427,Z3403⟩,⟨Z894,Z1795,(R Z2642 u123 123),Z3784⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3954,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1178,Z2054,Z2841⟩,⟨⟨Z527,Z4025,Z527,Z527⟩,(R Z1480 u125 125),Z2271,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z749,Z4113,Z749,Z749⟩,(R u65 Z1676 65),Z2471,Z3591⟩,⟨(R Z949 u91 91),Z1837,Z2686,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,Z1892,Z2738⟩,⟨⟨(R u65 Z399 65),Z3974,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1303,Z2158,Z2886⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,Z1534,Z2382,Z3315⟩,⟨⟨(R u65 Z824 65),(R Z4135 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1730,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3707⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u70 Z1095 70),Z1958,Z2783⟩,⟨⟨Z448,Z3994,Z448,Z448⟩,(R u28 (R u27 Z1383 27) 28),Z2211,Z3052⟩,⟨⟨(R u6 Z648 6),Z4082,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1576,Z2410,Z3372⟩,⟨⟨Z866,Z4154,Z866,Z866⟩,Z1768,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3940,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),Z2011,Z2814⟩,⟨⟨(R u27 Z484 27),Z4010,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1457,Z2259,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z717 71),Z4099,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1629,Z2432,Z3467⟩,⟨Z902,Z1799,Z2674,Z3791⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3958,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,Z2062,Z2846⟩,⟨⟨Z560,Z4029,Z560,Z560⟩,Z1509,Z2276,(R u126 Z3293 126)⟩,⟨⟨Z760,Z4117,Z760,Z760⟩,(R u65 Z1684 65),(R Z2483 u110 110),Z3620⟩,⟨Z978,Z1842,Z2690,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3867,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,Z1849,Z2695⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3963,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1215,(R u121 Z2102 121),Z2854⟩,⟨⟨(R Z574 u92 92),Z4036,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u126 Z1514 126),(R (R Z2323 u110 110) u125 125),Z3299⟩,⟨⟨Z778,Z4123,Z778,Z778⟩,Z1704,(R u121 Z2519 121),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3906,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),(R u6 Z1920 6),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3981,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1320 u122 122),(R (R Z2168 u110 110) u122 122),Z2899⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,(R u27 Z1545 27),Z2387,Z3321⟩,⟨⟨(R u65 Z834 65),Z4141,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1742,Z2573,Z3715⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R u126 Z2788 126)⟩,⟨⟨Z457,Z3999,Z457,Z457⟩,(R u28 Z1388 28),(R Z2220 u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1585 u91 91),Z2418,Z3380⟩,⟨⟨Z878,(R Z4161 u53 53),Z878,Z878⟩,Z1777,Z2624,Z3762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3945,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),Z2025,Z2833⟩,⟨⟨Z501,Z4018,Z501,Z501⟩,Z1466,Z2264,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z727 71),Z4105,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1638 u92 92),(R (R Z2456 u44 44) u64 64),Z3546⟩,⟨(R u27 Z916 27),(R (R Z1824 u44 44) u52 52),Z2679,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1001 u92 92),Z1880,Z2699⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3967,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1260 121),(R u121 Z2109 121),Z2859⟩,⟨⟨(R Z579 u92 92),Z4042,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1519,(R Z2328 u125 125),(R u126 Z3303 126)⟩,⟨⟨Z789,(R Z4127 u53 53),Z789,Z789⟩,Z1715,(R u121 Z2528 121),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R u70 Z1935 70),Z2753⟩,⟨⟨Z421,Z3987,Z421,Z421⟩,(R u28 (R u27 Z1376 27) 28),(R (R Z2192 u41 41) u44 44),Z2909⟩,⟨⟨(R Z627 u69 69),Z4060,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1553 27),Z2392,Z3333⟩,⟨⟨Z845,Z4146,Z845,Z845⟩,Z1746,Z2586,Z3721⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3929 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),(R u71 Z1997 71),(R u126 Z2796 126)⟩,⟨⟨Z466,Z4003,Z466,Z466⟩,(R u28 Z1392 28),Z2252,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4092,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1595,Z2422,Z3386⟩,⟨Z886,Z1786,Z2632,Z3778⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3951,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1170,Z2048,Z2837⟩,⟨⟨(R Z521 u91 91),Z4022,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1477 u125 125),Z2268,Z3257⟩,⟨⟨Z735,Z4109,Z735,Z735⟩,(R u65 Z1670 65),Z2467,Z3572⟩,⟨Z937,Z1833,Z2683,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,Z1886,Z2732⟩,⟨⟨Z368,Z3971,Z368,Z368⟩,(R (R Z1294 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z592,Z4047,Z592,Z592⟩,(R u126 Z1525 126),Z2342,Z3307⟩,⟨⟨(R u1 Z795 1),Z4132,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1724,Z2537,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1947 70),Z2780⟩,⟨⟨Z437,Z3991,Z437,Z437⟩,(R u28 (R u27 Z1380 27) 28),Z2197,(R u121 Z2943 121)⟩,⟨⟨Z633,Z4079,Z633,Z633⟩,Z1569,Z2407,Z3341⟩,⟨⟨Z858,Z4150,Z858,Z858⟩,Z1754,(R Z2592 u122 122),Z3749⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3934,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z2811⟩,⟨⟨Z472,Z4007,Z472,Z472⟩,Z1428,Z2256,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z706 7),Z4096,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1622,Z2429,Z3410⟩,⟨Z896,Z1796,(R Z2644 u123 123),Z3786⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3955,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,Z2059,Z2843⟩,⟨⟨Z532,Z4026,Z532,Z532⟩,Z1481,Z2272,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z752,Z4114,Z752,Z752⟩,(R u65 Z1679 65),Z2478,Z3603⟩,⟨(R Z950 u91 91),Z1839,Z2687,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,Z1895,Z2739⟩,⟨⟨(R u65 Z402 65),Z3977,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1312,(R (R Z2164 u110 110) u122 122),Z2890⟩,⟨⟨Z610,Z4052,Z610,Z610⟩,(R u27 Z1535 27),Z2383,Z3317⟩,⟨⟨(R u65 Z826 65),Z4136,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1731,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3708⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R u70 Z1097 70),(R u7 Z1965 7),(R u126 Z2784 126)⟩,⟨⟨Z450,Z3995,Z450,Z450⟩,(R u28 (R u27 Z1384 27) 28),Z2214,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4083,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1581 u91 91),Z2411,Z3373⟩,⟨⟨Z872,Z4155,Z872,Z872⟩,Z1769,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3941,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1148 71),Z2016,Z2815⟩,⟨⟨(R u27 Z486 27),Z4013,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1459,Z2260,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z720 71),Z4101,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1633,Z2433,Z3472⟩,⟨Z905,(R (R Z1820 u44 44) u52 52),Z2675,Z3792⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3959,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u121 Z2093 121),Z2847⟩,⟨⟨Z562,Z4031,Z562,Z562⟩,Z1510,Z2313,(R u126 Z3294 126)⟩,⟨⟨Z768,(R Z4118 u53 53),Z768,Z768⟩,(R u65 Z1685 65),(R Z2484 u110 110),Z3632⟩,⟨Z981,Z1844,Z2691,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z998 u92 92),Z1850,Z2696⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3964,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1249 121),(R u121 Z2104 121),Z2855⟩,⟨⟨Z575,Z4039,Z575,Z575⟩,(R u126 Z1516 126),(R (R Z2325 u110 110) u125 125),Z3300⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,Z1705,(R u121 Z2522 121),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3907,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3982,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2169 u110 110) u122 122),Z2902⟩,⟨⟨Z619,Z4057,Z619,Z619⟩,(R u27 Z1546 27),Z2388,Z3327⟩,⟨⟨(R u65 Z835 65),(R Z4142 u53 53),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1743,Z2579,Z3716⟩⟩,⟨⟨⟨Z190,Z3926,Z190,Z190⟩,Z1105,(R u71 Z1991 71),(R u126 Z2790 126)⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,(R u28 Z1389 28),(R Z2221 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4089,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1586 u91 91),Z2419,Z3382⟩,⟨⟨Z880,Z4162,Z880,Z880⟩,Z1778,Z2626,Z3763⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3946,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),Z2028,Z2834⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,Z1468,Z2265,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4106,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1639 u92 92),(R (R Z2458 u44 44) u64 64),Z3550⟩,⟨Z925,(R (R Z1825 u44 44) u52 52),Z2680,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1002 u92 92),Z1881,Z2727⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3968,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1261 121),Z2117,Z2862⟩,⟨⟨Z580,(R Z4043 u53 53),Z580,Z580⟩,(R u126 Z1520 126),Z2330,(R u126 Z3304 126)⟩,⟨⟨Z790,Z4128,Z790,Z790⟩,Z1720,(R u121 Z2529 121),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u70 Z1938 70),Z2765⟩,⟨⟨Z428,Z3988,Z428,Z428⟩,(R u28 (R u27 Z1377 27) 28),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2910⟩,⟨⟨(R Z628 u69 69),Z4062,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1562,Z2394,Z3335⟩,⟨⟨Z849,Z4147,Z849,Z849⟩,Z1749,(R Z2588 u122 122),Z3722⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3930 u53 53),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R u71 Z1999 71),(R u126 Z2797 126)⟩,⟨⟨Z468,Z4004,Z468,Z468⟩,(R u28 Z1393 28),Z2253,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4093,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u28 Z1604 28),Z2424,Z3388⟩,⟨Z889,Z1789,Z2639,Z3780⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3952,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1172,Z2049,Z2839⟩,⟨⟨(R Z525 u91 91),Z4023,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1478 u125 125),Z2269,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z739,Z4110,Z739,Z739⟩,(R u65 Z1673 65),Z2468,Z3577⟩,⟨(R Z945 u91 91),Z1834,Z2684,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z1034,Z1889,Z2733⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3972,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1300,(R (R Z2143 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,(R u126 Z1526 126),(R Z2353 u62 62),Z3308⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4133,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1725,Z2541,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1950 70),(R u126 Z2781 126)⟩,⟨⟨Z440,Z3992,Z440,Z440⟩,(R u28 (R u27 Z1381 27) 28),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z644 6),Z4080,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1570,Z2408,Z3352⟩,⟨⟨Z860,Z4152,Z860,Z860⟩,Z1760,Z2594,Z3752⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3937,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),(R u71 Z2004 71),Z2812⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,(R Z1449 u25 25),Z2257,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z709,(R Z4097 u53 53),Z709,Z709⟩,Z1623,Z2430,Z3413⟩,⟨Z897,Z1797,(R Z2645 u123 123),Z3787⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3956,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1184,Z2060,Z2844⟩,⟨⟨Z554,(R Z4027 u53 53),Z554,Z554⟩,(R Z1505 u62 62),Z2274,(R u126 Z3291 126)⟩,⟨⟨Z755,Z4115,Z755,Z755⟩,(R u65 Z1681 65),Z2480,Z3613⟩,⟨Z951,Z1840,Z2688,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3901,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R Z1900 u69 69),Z2742⟩,⟨⟨(R u65 Z403 65),Z3978,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1317 u92 92) u122 122),(R Z2165 u110 110),Z2891⟩,⟨⟨Z612,Z4053,Z612,Z612⟩,(R u27 Z1541 27),Z2384,Z3318⟩,⟨⟨(R u65 Z828 65),Z4137,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1733,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3710⟩⟩,⟨⟨⟨Z162,Z3922,Z162,Z162⟩,(R u70 Z1099 70),(R u7 Z1967 7),Z2785⟩,⟨⟨Z451,Z3996,Z451,Z451⟩,(R u28 (R u27 Z1385 27) 28),(R Z2217 u123 123),Z3095⟩,⟨⟨(R u70 Z661 70),Z4084,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1582 u91 91),Z2412,Z3375⟩,⟨⟨Z873,Z4157,Z873,Z873⟩,Z1773,(R (R Z2619 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3942,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z2019,Z2823⟩,⟨⟨Z487,Z4014,Z487,Z487⟩,Z1460,Z2261,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1634 u92 92),Z2435,Z3486⟩,⟨(R u27 Z907 27),(R Z1821 u44 44),Z2676,Z3817⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3960,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u121 Z2096 121),Z2849⟩,⟨⟨Z564,Z4032,Z564,Z564⟩,(R u126 Z1511 126),Z2315,Z3295⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,Z1687,(R Z2485 u110 110),Z3635⟩,⟨Z987,Z1846,Z2692,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2161839 ok2161839)
