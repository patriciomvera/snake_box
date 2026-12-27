import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (lf 1342104577880981547) (lf 1477220814650114056) (lf 132507057873101)) (node (node (lf 1712273) (lf 11275395112) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 10404224882845128286226) (lf 125354526933016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 15101239501) (lf 9482770504547611443392)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 141300197744817) (lf 128108474179749) (lf 3359035))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (lf 4094042157) (lf 8560262142083443769480) (lf 8855504637150434525356)) (node (node (lf 46732801187861) (lf 1917063) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 8855446076609906966672) (lf 16712016089)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 53332690034719) (lf 3227913)) (node (node (lf 125905692565667) (lf 138552693194836) (lf 125905692565667) (lf 125905692565667)) (lf 1450199766641705027) (lf 15503777959) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 12080021509) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 5167996997) (lf 132507192058063)) (node (node (lf 5838675991) (lf 13422362641) (lf 5838675991) (lf 5838675991)) (lf 3825541145) (lf 14430036119) (lf 17249050861)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (lf 4362592287) (lf 140202699612319) (lf 3522841)) (node (node (lf 3154436131) (lf 16644784218) (lf 3154436131) (lf 3154436131)) (lf 117111478853827) (lf 128108474212521) (lf 3490133))) (node (node (node (lf 1433745) (lf 15301640197) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 5302214727) (lf 1657386792662171728)) (node (node (lf 10330428900450345582600) (lf 16107044881) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1116998273120764072) (lf 9150593986187708924056) (lf 141304358969569)) (node (node (lf 87045020344130017658339344) (lf 139650460008506) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1144019871287689374) (lf 123710025113761) (lf 3457327)) (node (node (lf 101716168335525) (lf 15705358438) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 1071986469458493610) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 119311039013063) (lf 130307900350637)) (node (node (lf 1234000593027235859) (lf 12885426183) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7084346957107568115856) (lf 62128917192777) (lf 9445818464106941382832)) (node (node (lf 120409073885339) (lf 16644243480) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311917) (lf 16980385949) (lf 3219847)) (node (node (lf 29139809902627) (lf 131954818023496) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728433) (lf 127558718357668) (lf 3350935))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 113813212455107) (lf 1957999)) (node (node (lf 99516339626131) (lf 16912449543) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 22817710100) (lf 141303956185273)) (node (node (lf 1319069) (lf 138549740404776) (lf 1319069) (lf 1319069)) (lf 139101174472885) (lf 69825498701903) (lf 3260685)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 111063963566275) (lf 128108608659657) (lf 3424585))) (node (node (node (lf 7379382255801213173892) (lf 12885426181) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 14027432139) (lf 131407411994831)) (node (node (lf 84023517438318590189256710) (lf 14362001425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 119311441666201) (lf 2089087)) (node (node (lf 14966579355) (lf 105565599039546) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 9371954918371161129118) (lf 3178785)) (node (node (lf 96218610196643) (lf 126458870415456) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 1695879) (lf 1916933) (lf 1695879) (lf 1695879)) (lf 62126769446959) (lf 7449862223) (lf 132507192107241)) (node (node (lf 101715094462601) (lf 16912449553) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559979) (lf 14967070875) (lf 141304224751841)) (node (node (lf 106113677893785) (lf 119859653066816) (lf 106113677893785) (lf 106113677893785)) (lf 35738356260913) (lf 17248821457) (lf 3375413)) (node (node (lf 101716705222793) (lf 139653412798566) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 68727060930661) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 128107132035269) (lf 132507057823949)) (node (node (lf 84672462880915) (lf 14228185172) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 132505178595529) (lf 2040023)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714830349899919622172) (lf 1008926177527169180) (lf 3416479)) (node (node (lf 29140078370853) (lf 117661971955796) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545776) (lf 61029808136231) (lf 3506497))) (node (node (node (lf 581639) (lf 1089543) (lf 581639) (lf 581639)) (lf 11879686309) (lf 120410416439491) (lf 69826572574799)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 170428060712982) (lf 14295802005) (lf 1024091)) (node (node (lf 2214846487) (lf 109963242962996) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 69825364418639) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 16644751446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412128323) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 1679505) (lf 14227767301) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 14027432133) (lf 9372026984762366017742)) (node (node (lf 963853893275631750) (lf 15033171985) (lf 963853893275631750) (lf 963853893275631750)) (lf 101716973658265) (lf 136903762026649) (lf 17114718399)) (node (node (lf 8191210140627843104918) (lf 119859250413626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 53332689952801) (lf 3375401)) (node (node (lf 1035923583082487942) (lf 138553498501216) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7822338331541218279556) (lf 9150634525732254580904) (lf 3359067))) (node (node (node (lf 927837191354318982) (lf 2031621) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 16040730831) (lf 141303419363537)) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844155546) (lf 15101288653) (lf 141304224555201)) (node (node (lf 7084274890716363292816) (lf 15705047104) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238779568176) (lf 9445746397715736690848) (lf 3506485)) (node (node (lf 6789194545579406164104) (lf 17047568510) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 68727060930605) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 119311039013001) (lf 139104127590605)) (node (node (lf 46732801122323) (lf 15033491552) (lf 46732801122323) (lf 46732801122323)) (lf 1387139475112755220) (lf 132506252353741) (lf 139654621610198)) (node (node (lf 2214830101) (lf 117659019165736) (lf 2214830101) (lf 2214830101)) (lf 139101174472891) (lf 1826911) (lf 3547567)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (lf 9445602263833815416992) (lf 1612349146650951718) (lf 3457347))) (node (node (node (lf 1630343) (lf 10200743941) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 981897982156300482) (lf 132507192090855)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825639465) (lf 188022797295638) (lf 745531)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 4362592315) (lf 123710025195679) (lf 3227927)) (node (node (lf 56627600613411) (lf 125358956118106) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 132506789388489) (lf 3375445))) (node (node (node (lf 1679533) (lf 14630469637) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184553) (lf 136903761928345) (lf 141304359002361)) (node (node (lf 35736342732825) (lf 15704997946) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866543) (lf 1585320401457250336) (lf 3506473)) (node (node (lf 10920724715757726105608) (lf 131956697071716) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1630279) (lf 130307900137643) (lf 3408225))) (node (node (node (lf 663569) (lf 17046683653) (lf 663569) (lf 663569)) (lf 106114751783085) (lf 14966972615) (lf 141303419314385)) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026805) (lf 16980336853) (lf 141303419248833)) (node (node (lf 2617548835) (lf 139650862661696) (lf 2617548835) (lf 2617548835)) (lf 106115691421881) (lf 195720318328868) (lf 3424567)) (node (node (lf 8560118009301034123400) (lf 16913465468) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489704943750) (lf 13429788193594314162220) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 1477224663142154248) (lf 132507057873069)) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977645) (lf 16980386005) (lf 3162371)) (node (node (lf 11476983971) (lf 125357748158536) (lf 11476983971) (lf 11476983971)) (lf 141300197744801) (lf 130307497435301) (lf 3178813))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 8560262142083443753096) (lf 9298240007368015970476)) (node (node (lf 86321931657363) (lf 16107233392) (lf 86321931657363) (lf 86321931657363)) (lf 103366442524836) (lf 8855446076609772716176) (lf 16712016057)) (node (node (lf 1286299) (lf 15704850472) (lf 1286299) (lf 1286299)) (lf 139100906021021) (lf 53332690001999) (lf 3178765)) (node (node (lf 125906229436579) (lf 139652204838996) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 12080685108) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 5436448837) (lf 140203907735759)) (node (node (lf 47830836371475) (lf 13422960712) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542185) (lf 999917878962077846) (lf 17249050813)) (node (node (lf 14966595743) (lf 16644472884) (lf 14966595743) (lf 14966595743)) (lf 8523358271) (lf 9371954918371161194702) (lf 3162395)) (node (node (lf 56628003266595) (lf 138553095848026) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 136905372803273) (lf 3539285))) (node (node (node (lf 1695889) (lf 15301910628) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 6375989323) (lf 1657386792662171696)) (node (node (lf 88520954929301) (lf 16107315312) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 1794139) (lf 141304358969537)) (node (node (lf 87046200935750735069642768) (lf 109964048269376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019871287591070) (lf 141302345490593) (lf 3178801)) (node (node (lf 128104447402149) (lf 131956831289446) (lf 128104447402149) (lf 128104447402149)) (lf 56630687899719) (lf 129758144315562) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 128107132035271) (lf 139104127639757)) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 9445818463007429755056)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311901) (lf 16980287693) (lf 3227907)) (node (node (lf 55528088969251) (lf 16644636744) (lf 55528088969251) (lf 55528088969251)) (lf 141300197728417) (lf 129757741613220) (lf 3375425))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 11611234469) (lf 129206509478091) (lf 69826572574823)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 186922681532436) (lf 136904835801273)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 69825498701855) (lf 3293453)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 128108608659625) (lf 3457353))) (node (node (node (lf 7379454313395251101828) (lf 12885991488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 13758980293) (lf 140203773485263)) (node (node (lf 87421443301523) (lf 14362484822) (lf 87421443301523) (lf 87421443301523)) (lf 106115288703145) (lf 136904298930389) (lf 1720444884026638398)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 8523341871) (lf 9371954918370892693662) (lf 3277089)) (node (node (lf 127004935774371) (lf 15705309280) (lf 127004935774371) (lf 127004935774371)) (lf 125907840344261) (lf 9150666052579048063176) (lf 3473751))) (node (node (node (lf 1433759) (lf 1917061) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 14027448523) (lf 132507192107185)) (node (node (lf 101715631349909) (lf 16912621692) (lf 101715631349909) (lf 101715631349909)) (lf 105015911211163) (lf 14698504347) (lf 141304224751809)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (lf 35738356260897) (lf 15101206689) (lf 3391797)) (node (node (lf 128105521225897) (lf 16108044400) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 62129722662989) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3195259) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 128107668906181) (lf 132507057823917)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 132506252353743) (lf 2089191)) (node (node (lf 981871590655615122) (lf 105564391079976) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187765) (lf 1135030266031145116) (lf 3449251)) (node (node (lf 55528357437477) (lf 119860995244116) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595545760) (lf 196819964190790) (lf 3522881))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 129206509461699) (lf 69826572574767)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973103722518) (lf 118761551593620) (lf 1024059)) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 136904835915977) (lf 3342667))) (node (node (node (lf 1286277) (lf 14228168788) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 1712333) (lf 9372026984762366017710)) (node (node (lf 963857191877664902) (lf 15033573472) (lf 963857191877664902) (lf 963857191877664902)) (lf 136901614280873) (lf 136904298930377) (lf 17114587327)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 193520556818512) (lf 3408169)) (node (node (lf 1035923583015338118) (lf 139653010145376) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412634141899923931268) (lf 9150666052579047833768) (lf 3391835))) (node (node (node (lf 139273) (lf 2031749) (lf 139273) (lf 139273)) (lf 91880723694654925561987088) (lf 13893198023) (lf 141303419347177)) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (lf 103366643761306) (lf 16980386011) (lf 141303956250849)) (node (node (lf 8264866511433774596240) (lf 131954281152576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238779568160) (lf 1876069) (lf 3522869)) (node (node (lf 8560118009301034123428) (lf 16644964464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 68726792429645) (lf 3424615)))) (node (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (lf 1417261) (lf 7969930299079227113608) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 132506252353737) (lf 17249018089)) (node (node (lf 4093911069) (lf 119858042454056) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 53332690034775) (lf 3383707)) (node (node (lf 99517145063587) (lf 15705210964) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 16040927463) (lf 3490115))) (node (node (node (lf 1122313) (lf 10201636888) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 1053955576194228418) (lf 140203907735787)) (node (node (lf 1237015) (lf 12483436602) (lf 1237015) (lf 1237015)) (lf 3825639449) (lf 188022327394326) (lf 1702429936700833850)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 140202699612375) (lf 3375385)) (node (node (lf 3154452519) (lf 126458467762266) (lf 3154452519) (lf 3154452519)) (lf 97926090784102505085681668) (lf 132506789388457) (lf 3391829))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 1941709) (lf 1974385)) (node (node (lf 10330428900450345598996) (lf 15436226662) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184537) (lf 9150593986187843240136) (lf 141304359002353)) (node (node (lf 53328528777241) (lf 131953878499386) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 193520556703776) (lf 3522857)) (node (node (lf 10920724719606218145800) (lf 16644866148) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 47833655337027) (lf 131407411765419) (lf 3440993))) (node (node (node (lf 1187977) (lf 17046741118) (lf 1187977) (lf 1187977)) (lf 132503030849709) (lf 16040714439) (lf 141303419314353)) (node (node (lf 7969822190145161576584) (lf 117657945423896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026797) (lf 14698586269) (lf 9482770506747171700960)) (node (node (lf 2885984291) (lf 116561655005256) (lf 2885984291) (lf 2885984291)) (lf 106115691421857) (lf 195719848296484) (lf 3473719)) (node (node (lf 8560118009301034107016) (lf 17047683198) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 13429788191944442740780) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 1477224663142137864) (lf 139104127639781)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 102815008792731) (lf 15704719384) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 15101239453) (lf 3187075)) (node (node (lf 93469629776035) (lf 126457259802696) (lf 93469629776035) (lf 93469629776035)) (lf 141300197728441) (lf 129757943210180) (lf 3309885))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 1486230763086635074) (lf 9298226494919463764140)) (node (node (lf 99516071190675) (lf 2031623) (lf 99516071190675) (lf 99516071190675)) (lf 103366442524820) (lf 1744981) (lf 16711884985)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 69825498701911) (lf 3195149)) (node (node (lf 99517413531813) (lf 119861129461846) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 132506789404901) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 12482723845) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 7315529805) (lf 140203907735727)) (node (node (lf 5838659603) (lf 14227767313) (lf 5838659603) (lf 5838659603)) (lf 35737953542169) (lf 136903762043093) (lf 16980484285)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3195163)) (node (node (lf 6912532515) (lf 139652607492186) (lf 6912532515) (lf 6912532515)) (lf 125907840311491) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 1302663) (lf 15435874309) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 7449731147) (lf 1657386792661942320)) (node (node (lf 119307280507029) (lf 2031633) (lf 119307280507029) (lf 119307280507029)) (lf 4094124075) (lf 1558297154224209946) (lf 141304358772929)) (node (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (lf 1144019321196232862) (lf 15101272273) (lf 3211569)) (node (node (lf 101716705222821) (lf 16644882534) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 130857655943338) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 128107668906183) (lf 139104127639725)) (node (node (lf 10403094675) (lf 13422362631) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 114912858317001) (lf 2089209)) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 16980287645) (lf 3293443)) (node (node (lf 29140078338083) (lf 138551887888456) (lf 29140078338083) (lf 29140078338083)) (lf 141300197630113) (lf 1062977070777794724) (lf 3408193))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (lf 12684992683) (lf 129206375243971) (lf 62129856897103)) (node (node (lf 99516339658901) (lf 17046683655) (lf 99516339658901) (lf 99516339658901)) (lf 170428463513638) (lf 186922681532436) (lf 1153058409375531192)) (node (node (lf 1286293) (lf 102266661453876) (lf 1286293) (lf 1286293)) (lf 139101174472861) (lf 52232909938767) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 15705227350) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 136905372803303) (lf 3490121))) (node (node (node (lf 630829) (lf 13422362629) (lf 630829) (lf 630829)) (lf 91277957943850287122169894) (lf 1679563) (lf 140203773485231)) (node (node (lf 118207768879251) (lf 14630469649) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703129) (lf 136903762026697) (lf 17249067247)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 96114251527134608856825886) (lf 9371950412022486253726) (lf 3391779)) (node (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (lf 125908377215173) (lf 9150666052579048063144) (lf 3490135))) (node (node (node (lf 1695903) (lf 16107044869) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 14027448519) (lf 141303419363561)) (node (node (lf 119307817394325) (lf 17046683665) (lf 119307817394325) (lf 119307817394325)) (lf 104466222637226) (lf 122060489179290) (lf 141304224686305)) (node (node (lf 123708011454621) (lf 125357211287616) (lf 123708011454621) (lf 123708011454621)) (lf 35738356162593) (lf 123709622460577) (lf 3424565)) (node (node (lf 128104984289417) (lf 2031850) (lf 128104984289417) (lf 128104984289417)) (lf 118210990497987) (lf 62129722662957) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 128106595131529) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476644) (lf 123709085556937) (lf 2089175)) (node (node (lf 981886983952629915) (lf 109962437656616) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187757) (lf 1135026967093543068) (lf 3482023)) (node (node (lf 55528894308389) (lf 123159530176596) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595480224) (lf 196819964190758) (lf 3547567))) (node (node (node (lf 1237127) (lf 1089553) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 129207314800843) (lf 69826438291535)) (node (node (lf 6641530511650192507012) (lf 11275477032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1515577) (lf 1761367) (lf 1040475)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (lf 9298023808193998979228) (lf 123710025195727) (lf 3260687)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 128108608430249) (lf 3178833))) (node (node (node (lf 1417373) (lf 14362001413) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 963857191810515078) (lf 15301640209) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280857) (lf 123709622395033) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 125356808634426) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 193520556818464) (lf 3424553)) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (lf 8412670172895966150788) (lf 131407546245323) (lf 3318163))) (node (node (node (lf 270353) (lf 16912449541) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 14966972619) (lf 132507057856689)) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466155389082) (lf 15101288605) (lf 141303956250817)) (node (node (lf 8265006124671624773776) (lf 16644571200) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208975238511067168) (lf 59930162274341) (lf 3359031)) (node (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486430125394151096454) (lf 68726792429613) (lf 3457383)))) (node (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (lf 3020251173) (lf 8560226109437932765320) (lf 9298240007368016167116)) (node (node (lf 46731190542357) (lf 15435874311) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 8265082710607389065360) (lf 17249018073)) (node (node (lf 4093878293) (lf 123156577386536) (lf 4093878293) (lf 4093878293)) (lf 103916399665309) (lf 53332690034767) (lf 3178761)) (node (node (lf 125905424130211) (lf 131955623329876) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 16040911015) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 11274616837) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 1053962173398221003) (lf 132507192090831)) (node (node (lf 47830433718291) (lf 12885426193) (lf 47830433718291) (lf 47830433718291)) (lf 4362543145) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 122610245099679) (lf 3408153)) (node (node (lf 56628003282983) (lf 15705260122) (lf 56628003282983) (lf 56628003282983)) (lf 97926681079912863791333380) (lf 136904835899593) (lf 3424597))) (node (node (node (lf 385055) (lf 15033171973) (lf 385055) (lf 385055)) (lf 12819226791) (lf 5436465223) (lf 62129856946257)) (node (node (lf 10330428896601853558792) (lf 1916945) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614182553) (lf 8265118743802991411352) (lf 141304359002337)) (node (node (lf 53330676293661) (lf 16644522042) (lf 53330676293661) (lf 53330676293661)) (lf 864796144299262110) (lf 15101321425) (lf 3162411)) (node (node (lf 10920724719606218129416) (lf 138553766936676) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56629748359235) (lf 130857723322570) (lf 3473761))) (node (node (node (lf 1319057) (lf 1187975) (lf 1319057) (lf 1319057)) (lf 106114751783081) (lf 16040845519) (lf 132506789224625)) (node (node (lf 7969822190145161560200) (lf 119856968712216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026781) (lf 16980336845) (lf 9482770506747171569856)) (node (node (lf 1306066984232058915) (lf 117661166649416) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691389089) (lf 1603340847750348836) (lf 3506487)) (node (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 40136939708425) (lf 132507057873125) (lf 3342701))))) (node (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 128106595147973) (lf 130307900350669)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 62128917192781) (lf 9445818464107209818288)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 16980385997) (lf 3195139)) (node (node (lf 1351717) (lf 15705112648) (lf 1351717) (lf 1351717)) (lf 106115557105825) (lf 129757943210148) (lf 3277119))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 1486237360290627659) (lf 9298240007367613317292)) (node (node (lf 117108257235091) (lf 2031751) (lf 117108257235091) (lf 117108257235091)) (lf 101167217803412) (lf 22817710148) (lf 141303956185305)) (node (node (lf 12684894365) (lf 16644374568) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 53332690001951) (lf 3244301)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (lf 13624729795) (lf 136904835916005) (lf 3408201))) (node (node (node (lf 6198790635083801870468) (lf 12483338298) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 7315497029) (lf 140203773485287)) (node (node (lf 5838725143) (lf 14228267092) (lf 5838725143) (lf 5838725143)) (lf 31339638497305) (lf 119311441764505) (lf 140754468831420)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 69823350956063) (lf 9371954918371161194654) (lf 3277083)) (node (node (lf 6912598055) (lf 125359358771296) (lf 6912598055) (lf 6912598055)) (lf 125908377182403) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 1433735) (lf 15436128358) (lf 1433735) (lf 1433735)) (lf 35737416622121) (lf 7449731143) (lf 1657386792527724592)) (node (node (lf 119307817394327) (lf 2031761) (lf 119307817394327) (lf 119307817394327)) (lf 11584834534455803985946) (lf 14967070923) (lf 141304224751857)) (node (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 17248821465) (lf 3244337)) (node (node (lf 128104984289445) (lf 138553901154406) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 1941613) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 119311039013061) (lf 139104396091621)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 123709085573321) (lf 2040039)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 1135030266031145164) (lf 3326211)) (node (node (lf 55528894275619) (lf 139651399532616) (lf 55528894275619) (lf 55528894275619)) (lf 7121298999747529801888) (lf 1892455) (lf 3440961))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (lf 15906218155) (lf 129207314784459) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (lf 170428463513622) (lf 14564368581) (lf 1040509)) (node (node (lf 1548445) (lf 105565196386356) (lf 1548445) (lf 1548445)) (lf 139100905971885) (lf 69825364451415) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715075) (lf 132506789404873) (lf 3162443))) (node (node (node (lf 9887797121271134814212) (lf 13422862408) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 15906480331) (lf 140203773452495)) (node (node (lf 118208171548823) (lf 14630920282) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184565) (lf 119311307448473) (lf 17249067199)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 1843297) (lf 3522851)) (node (node (lf 1035920284480454790) (lf 16644833376) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377247941) (lf 8855486620552901755048) (lf 3539287))) (node (node (node (lf 1695919) (lf 16107217008) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 14966989007) (lf 132507192074417)) (node (node (lf 101715094446217) (lf 17046839422) (lf 101715094446217) (lf 101715094446217)) (lf 104466222637210) (lf 15101288661) (lf 141304224686273)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 96716463925156082222497824) (lf 141302345375905) (lf 3473717)) (node (node (lf 128105521160329) (lf 16913350780) (lf 128105521160329) (lf 128105521160329)) (lf 127007083520195) (lf 68727060930637) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3309947) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 128107668971721) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 14630838362) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337476628) (lf 132505178579145) (lf 1892567)) (node (node (lf 2214830107) (lf 116559507521576) (lf 2214830107) (lf 2214830107)) (lf 106115557187741) (lf 1135030265628426396) (lf 3514795)) (node (node (lf 55528894341157) (lf 125358553464916) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933327044768) (lf 196819494158374) (lf 3424579))) (node (node (node (lf 1368199) (lf 1187973) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 129207314768067) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 12080021521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362543157) (lf 188022797295686) (lf 1040443)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 140202833862875) (lf 3522835)) (node (node (lf 2751782947) (lf 123159932829786) (lf 2751782947) (lf 2751782947)) (lf 55531042054213) (lf 136905372803301) (lf 3342673))) (node (node (node (lf 1679517) (lf 14362386518) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 1679557) (lf 9372026984762097385646)) (node (node (lf 1253401) (lf 15302008932) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 136904298930329) (lf 1153061708313116862)) (node (node (lf 53330676293663) (lf 126456320278586) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 1585320401457250336) (lf 3457321)) (node (node (lf 10920724719606218145828) (lf 15705342052) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412670172896167501956) (lf 131407546245291) (lf 3375457))) (node (node (node (lf 401425) (lf 16912523388) (lf 401425) (lf 401425)) (lf 97318524526761) (lf 16040714443) (lf 141303419347153)) (node (node (lf 7969714099905612644488) (lf 105563317338136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 14698586317) (lf 141303956119745)) (node (node (lf 8265006124671624741008) (lf 138551351017536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11806208974138999439392) (lf 195720318328900) (lf 3408183)) (node (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466157489772093574) (lf 13429734148748914294828) (lf 3506535)))) (node (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (lf 3288703013) (lf 8560262138234951729288) (lf 9298240007368016167084)) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 8855378520966094717072) (lf 17249018041)) (node (node (lf 10537361557) (lf 125355600674856) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 69825498701915) (lf 3211529)) (node (node (lf 99517413499043) (lf 16644735060) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 79790579942186610048679940) (lf 11275378728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 1679437) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 12886089792) (lf 47830836387863) (lf 47830836387863)) (lf 4362543129) (lf 1540282755446259734) (lf 208915598770236)) (node (node (lf 10805829783) (lf 15704948788) (lf 10805829783) (lf 10805829783)) (lf 4362592303) (lf 140202699612367) (lf 3490073)) (node (node (lf 6912548903) (lf 131956025983066) (lf 6912548903) (lf 6912548903)) (lf 112713432342723) (lf 136904835899561) (lf 3473749))) (node (node (node (lf 9961593105864873607174) (lf 15033475168) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 7449747535) (lf 62129722499121)) (node (node (lf 10330428900450345598984) (lf 1917073) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 864792845361676440) (lf 9150593986187843240088) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 138550948364346) (lf 53330676293657) (lf 53330676293657)) (lf 1144019871287689390) (lf 123710025179345) (lf 3309867)) (node (node (lf 97318121824421) (lf 139653278580836) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 130857723322538) (lf 3490145))) (node (node (node (lf 1450129) (lf 10201653272) (lf 1450129) (lf 1450129)) (lf 132503030849705) (lf 8781650092566125297862) (lf 141303419117745)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (lf 68723839311931) (lf 16980336797) (lf 9482770506746634698944)) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (lf 141300197744825) (lf 130307766132933) (lf 3522871)) (node (lf 1342097980676988962) (lf 1477224663142154308) (lf 139104396091627) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be60df859695ef0ee42bb4af581be1cee3ba88250e751c1e40a87068e631cc402f4af3818212ea505c3e309121984400882514152bc60ab834106e92bbe04f84aa95db0be41b947238e46013a575c19514a12ba626c88b115cf027c2544ae5876e15da382ca750aed1c0e382870295c70f8c25b4ae194ee12a256fc41d11852b761db857714e6129a3d7c8110f5d2b6e1d2844b07a92b663778ad70a1629e256bc6c70a1a2a32550c499154129e61968a7895ab1154228858495a7113421c4ad188ae0f42567c45707a92b2e5418abb8c3628e254dca830c2e28e2541c6c7065628e253ec2d702de03ea532c4d50ae1295619482a48ed72b2c3b54a1f82522a32422c68b107b095434047118e221f642aa4833839207da3d5c8090f551fa612183748e2f08dc02d46e1956220e4419801910e21b8438b868d10f21adc35786b5108a21d442c886914aa210415b884906321b1c27f860a8e2f1b8415a8871156220e4419801914ca21243468879056e0af435b86af0d6a210441e884510ea216418f82a5054602b40d28a1e8dc321c45588839003e007437086910d1e1a3442a886510f21adc357884510ea21a452a884105321da43b787710e361c5438b87ef0fd21f0454d8a7d0d5a2aec557886d109a18ac55c4a7d85b60b744248a7d10792956419801905aa0c7c42ec6c7054a04b430546e190e22ac441c8021003e007453288490dc22174348868f0d1a1a7434f885510ca21e435783430a4a21d4373886d0c561b2c411871b0ed21ee414c884114aa2a0a566ca6d09592abe2de8aae94fb06fc1a18a7c9537134454d4acb90361d4a564c8250fc5297652e84b6958f203c3e44ac5944212da561c8250f8929564198019016229541528ac1846e0a9a55fc27103b92af652b87e2957716dc55747878e6a1ffc3c34ab987c6164a558cab110e12ade25882a8956b0c4c1514ab181822ac2559c4890ab12ac63488854955f2a944304aad8f76206c3ec4aab821e0bd2554c61100b51d6e38c875a8eab203c3aa4aa794ea2942552c021003e15ea551c3cd0b092a86308868a951b185454647138e261db254fc62b0b252a761f18596953729fc4284a998c56165254bc7e50ea52a5653387d6952709740384a91951e1e323c1c78306212a3e40d876a8fcb206c3f24a8d8c2e016a3a8c2ad141a1d4239fc7e10e7d2a2e3ba88250f151d0e40887428e8b20543a24a898bd215e2543c31f05dd2a1650b8594950712ac42847578e2a1d5a540c61b00b5206640d881894ff008400e84aa94f71dd438d8a7a94fb007c00e8299055a28343b44a7b8ea207623b9c7190ee529e6195805a94ef1c5c3e04a75895629ce3f488090f7d299637186eb14c929c63f0877094df1e9c536c81b0f7529ae2bd8a6994861dba533c82510451b8637086e914cb21e435788748f031c6c3c04a638e2e1eb2530c6050d8d297e1f384b708d2164a52ec7c9101e20a23d1c80d0f4514b629683e7096d296e194839894b30ae40df82990b2e1da452bc8250fdd295625982a5025e294e22b805a94a30edc2bd4a4f8b12161c22c861300b5293610985e4942b28544e54a4b856e09c40df8195149316540eb87ef104a1d4251bc0c7018a281250cc77b142f20243fa4a15943229244e88a15142e082c469885f0d6a26dc2178a369493285450b82110426082c469889910be1abc35889d3136e10dc21a842f002e01c402d810f06b6291e09782ee948b0d441774a438e2a1fa2520c0c1055d28fe1db84a6946b06fc15648ff91fe28b6060809f097212a4510ca2d0f89285650b820b11a6217c51a8a1513a61abc35a89d1136e042450f4a15946a285c10588d31132217c51089d10d6226dc0868109142a016c51dc45b0bb9288651a8a2111a6217c091860b147628f636686c69477234c42f81230c16177251aca3509da287251aca21142e08441058a35136e1ad44e986d305dd28d6469889910be28d44e986af13a228e627e8a3789fe016a51ac5410a7e01c2510ca21143128ce388876b052d28c604c84a8945f0f8c1db8a27944e129c516c71b0f7128ae2c585850b7e06b2513c7c5096d283e0018197141d288650b820b11a6217c35786b513a226dc1918a1f89fa016a50bca1f05e622644698a1713a6289c50a85e50bbe287c42f8a2113a21ac44db843500e228a61ac82f4944f285c4e98a1f06b60bd2510c3230c15285e50f88d310be1abc4e88a2105e61abc4e88323142d28862f1860b06460bca50fc8d31132217c50f8121143a04342278a1513a61abc50b89d10c16178a227c5df0bca08ec227805a943f234c42f8a21021e041c4db82ed0d62287c4e8860b0bbd288642f889911a60bb40a38a1f0bbe17942278a21002e288c084843500b601c411c8a2584ba0612511c123022528864698899086e10cc4db80710d6a0d644e94a1f828e234c44c885f04c201c4325847713a6178c35786b513a226dc084860a943b26dc50dc6b51433274c34689ce942f234c42f86af0d6a27444db8321085e016a50ac64d0c9601c2398c7310e4b013c384c7090e491c0e3818002942710dc2f14a118006283e027870310221c8a506c8250ee9282e3f785928c171834305805a94130c4c1774a0787d610c41d44a05838a071c501c00300be1c1c40a873094031cc402f47138e2620724ffc3a50bb9) (q (ReplayFast.packedGroup 6 0xb641b082870dea2ed45b943618dc60d4c4d18361176226521b0c85d133a2dec371835313460cdc34789990c561a444c885250d96208c41287d71052203c3bc82d9118e214c1b08933165625ec5c78baa90bb1b8c1a9878686c30c645ba885d0d8e2ad41b0845b034a016a5d8c6af17612ede2ff86c6976b0c6450f839897671a0c238868a9763268435a84f313252ebe21a86490bb92eb621a847e96f71b8c1a98b7a975723e45d4c2bb14812e9e02280fc8edb203c3b64ba58406098a5d1c6070bba112c2c24ba182460bba0a4c14905dd287e50f86c6973f1804301805a973b182c3634b9b84160bb2397c72f00bd2e6611782168497092c12482ac972f1494586472b809e1f5439546e38dc6267a3f9c82907c6203c3f94b958ada1a2a403c68308aa1a22371c68d1346214c46382d90dc62e523f9c7f30b251f7640388090fb912f606082bb05622c5c25e4b9596e60c643638391072608d422d812900b505b60b683948e0f1c1c001470984e6013c38487649727090411f82ac8f3f20543cf4b9186321b1a5c7c5c9171b13643564b8b811a047c05c4b89830206ca5c3c04501e92e160c182ec9707011426c80fa9703030447c4b7f8562061c0da81f28dc71b8c5bdcb7b13452df611582ec96f71bac5b9478796e6268a1a6c62d0c5e017c3c3834c96f3084c1764b778d6a264a5bac1a915692dce35789a096e31abc4d14b6d8d2226425b3c3d90902106a59ec6610fdf2cf43f747f5901218a43fa85989697149425c4b3f87961612588c2f505da04842274aa980be1cbc38e461f8c262aa230ec61d00b2187a1b0c05700aa18821afc36100d60d7a585c50d0a16016a574c5070a12016a56fc05700b20cca55ec2a7054604ac05b4a9388aa1272537c2bd06720ab2475c6b91379239e0ce85868f5b1eb43f087f70b25238e01b8a9291bf253446dc6b91325235e01280290965233e3e084a691970ae445dc19511762b22461c8a700e122fe346869513611cbe408872e917729a414a47bd87c61ef245ac3a508751ef62c98abd0aed018e0c883030529014602888e680c3129c539857a80a32c2c471868f11b61ef446b80511196233c47584f9118e13cc469806100c61a3447786570a4a18ac5178b4f11860f6445a88de8f932d9c25b47bd80a22c2c46588cf11d613cc469868f11b612d4040807b10fa018c5b888c307c61a344778b6d0a4a2d72028c68d00a11a9e59f859881b30edc1ff8a6f094d0146465868f11d6233c27988d309f2231c58588df11c6018441b806300a223bc32b852511761b0437586a7117e2ba4414882315be203c41283ab13fe0f443de87c90fae12b426c84b90aaa03644584ae98d1e236c58588e30c56233c47584f311a6232c52dc525166522ee34788db1616238c477862b119e23ac27988d31196149427c88c7162222fc52d88bb15d222e2588c8cb11d6233c27c88c709e6234c5858b1111722d2c574c8291046203c41287bd0fae2ba45b688c29697232c34788db11d6233c27988d3161623bc29288e3163f18ac5994b1191961a3c46d88eb119e13e446388ef161613cc469852511c618ac599807d00f620a4411880f104a1ef43e487d7095212e42aa8b110126036405d80f511612c2e47586e71616233c47584f9118e2d2c46b86e7119613cc469868f11b623bc58f85250b8628bc4614b3184e2199a475c8eb0d5e2cc25b8c5bd084610841e183f895bf020403d88291046203c41287c90fae12dc59583d915bd2dbe40787bc96db238c477852516551f9e40787e68f771eec3d648cb91ce1a4446547a9901e1ea23bfc7950efd2b962f48ae496d70b5c1c74b69832a0a625b3ca170f952cc634688ee963f020403f806100c62cc458f868a96cb20244034b6389120ffa5b0c69b0d8d2d7e28d8b1896bb2d0425b4b4b8c1e020403f86e70b6e1a2a538c1a90b5616223e0c7c114e20a5a58ec0c1057e2c341a18b17055d233e4678b1d1695296e03f807d059e296a5adca0d0f712d6617b86c696af16ac2c24b55855e28dc15647338e66017a5a9c3e315e52d461f18b4f896e1f2c40487f50b252d36307879296971ad44774b498c521a1a54aca950aa92d1e2ad87df8fc21f7a581c013021e2c0a5a2c5e90aed1c563e587150fea165a5a1c5e70b0d2d0656187d6967f1fd438a877b05592cf64128800967702c407e4b398eb6077259bc8190fb12c1e1ec8b06966b024c1d584b2959306542bc477595921dd245dc07f00fa22ec365471b8e36208c599c3430d952cc6040807f0d121b0434248b5810201ec0288837083610841d588b50b7a1fbc46b83d50e3627fc3f185e70aed2c4616a82cf162222c2597c09f053122d62e488b5165b06fc2ca4b2b8912154a594c829164f203c3bc4b2590522c8e40787f29643065414a8a6914a12c7e2ff8658963b1a344734b1b838a165258cc3e30f8b122425b87c50e361f5c2a94b178f9a1eee3f0877c8e231c443dd4b0b9616237a570c29915c21dc2562cac509512c56060815f09722c4e3e2871b0fae1552588c8bf161f057c2aa4b0d818212e2582c0c1013e12e458282969617020403f863b0bfe1a1a584c2710cc52c1e3148592960b2b0c3b44b03887613b23c9c6db0d8d1c6638c8792960312243304aff8912199a45dc33706920e5418c88ba95fb030457dc339055d) (ReplayFast.packedGroup 6 0x87600687fe82f705ec10e81fe8037007400d8ab101b92b7e56f8c1785c6225260ac09905352b7e56f8c138d6e251a608c9410c5624f255dcabb0d8d2b7e56f86b713f9303e0c18214981b03143814bed8ea6075a56fcbed177e1adc49589f115be2434163809f181a1dc453b8ae6981b0a5c14c82f7032a29844ef4adf8d6e27c449588ef10f627ec5e08979058621ec4778bc112f20be406b88ed115a21e41718adf07f61a3c4f48c0713be065442d876f0ee2290c3ab8a770af628e41dc83b3043612a4605c0a101321c8c393870318131c840dc802b03b1301e53086050b7a161c11b8a3895bf21ec4778bc1094a263c59089df14c2181456f8a39045a08dc50983d10b15301617c8b72980716dc2d389f70f4227a2600c7c109512ffe039807703b92ff6121824903ad12b63978723077212b21d8c3b1094d2fee3ec8b2a97f318ac4b74bf78d22215a5fac691135121ae431860510d52dce04f8b7315220a5a5f9c2090bbd2fc617c815706e52fbe050829697db2efc35b89fd09f2268a5f5c00f001600da5f4c6090b152f9e2f584870cc12f960ca857c978313f427f8bc097c729844f84be18c0a27c25efc2c715c117e62fc804f0ff92f7646c889d0e612f6e0ca8b358fca2a3c2bd8b3505311216242855297b316242c2823903592f5e56a849c95a72c2c30d86c7046e08b42c585df0bc60f1c23b8ad297ab2ab42534bd38c0a1b1c2c28457025e14425e8c9f10c0a161c363823716152f3e2db8586979b09c4161837097970b6c3564bc9857228d25e3c33912f12f1603c80750ab12f0e286850b1783182c53c86c68f4309c440b4003877a000c3d04bbf8d6e2ef635c89c497770ee42534a85837e2a12570c09f15c1216e17c885a97731adc35a895088f311e45dc89b70a5e269a5dcc51f0a4a269223cc9d3136a146c4e2446f88de11e42104bb584262c425d8c48709061cc25c4c4b90182241251bc40f08261a12478c0b3064e0a92457c25b04be0612455c213173e177a453cb9f0bb911d603784750bca209410a48a38d662562450c14d01a5221e44389ea913f24ac57c89e8913711f432b889980d6152a2a3c027004a0a9a2a1c54700da150a44bc66d0ce6177244ac6b311231abc4b0488f897201ee58b82b0809301ec024488b857a0afc47848878bd2275a442c12d0965220635886b312a121f6008887c90ff177441286269037060440d487d815621de15382a5046e06ba42dc2c3032a0a5241fc339057a0dc241bc437075120962ee822f0bc9206e11581ac902f0ce415e81bf055a2a2c1b84815857a06fc0ed8b0d0055005e43780169027215c40a481190a6204a407c84b1021203643b880e9013217c40647ff90e620223f0c87b0ffd1f5643587e08fa7213c3ea47d190861f4a3e6c83b0fa11ec643387cc8f37218c3d84799907e1e6a3cbc8470f311e2642d879680ff20dc3c44033804600ca038c0271711012e127807e8093008c02540478046011a021c023009100ae039802a807f01cc01f404180e6010a015c02b008100fe015803e808700ac021400f801e01c2006c00d00e1002e0058070802f228c00b4815912a005a409c891002d20464458016901f22ac00b480d9132005a404c8a7002d1ffe45780168fc3228400b47d5911e005a3e9c885002d1f4643f80168f9b227c00b47b19136005a3cdc881002d1e6644380168f2f225c00b478990fa005a033c067002d01960328016807300e400b4037806e005a019c033002d01a60348016806b00d400b404f8f12013a001c78900051c363ea870c80bf1ffc02f470f8ffe1c3a385c80d0e151ce640687388e43203439046bb902a1aea3cac8150f611d76408875c8e6b203c39a417d903605f23b0c81b0fa51d3e41287d08e531e5439440898f2a02223a0c7950e811cb63f0872c8e9b1f843e643a190120e82126c80904991aee40986ba8e6f205c35d43a18f320e8239ac79707411cb63cd83a0849b1d84126417d8e9a05f2394c74f02f9022639b808880bf1cd402f404f8e5a013a393c727009d1c3e394804e80071c3c001470d8e1a000a385c70b00050d36315834c943f00b451b4a05805e281203ec07d143d2a6e3778a9a971f0b745c74b8385ba2e0a064c02d019109d603b827482c301d40b0416380ea058a139c07704e50fa601883e8877b00841de43bb80420eea020c01b008100fe00d803e891701e424540438036010a5c4c22b17112dee3758b9095270b3c55a407f80fe2dea040c08115252b460148ad0959f00a456743f980720fe21fbc03907ed0fd601c83f4809700cc02544a38102128a24ec0810939128604084a0893f020424f40b5804a02d205bc025016d02e601280b8851701fc145428980fe0a22147c07f051d05c603e817082ef01f40bb40478066011a024c033009105ce03e817281a700d406940d1806a03420e8c03703a1035601a80d487a300a41e8428d80fe0a320bac07d02e9073e01b81ce83a700dc0e943d580520f521e9c02907a50f5e01483d68367009c0d941af804e06ba0d8c027036106b601381ac971700945c548b5889622d256dc02915b52eae0cd81a5042d2dee114828c96eb181c2c34b7382be0b141b948c7825e145c02c833490bb1bbc5da4823808a03ea1b0c361133d1de621a85e28dc7123420d43618dc60d4c4d188c710a6))) (q (ReplayFast.packedGroup 6 0xe6c05187e094d720843bb809513be27f45e383ab0d1e27a434889b5056a243406082b1037e24ac16c8979060e29ac13a898f079a268a410c09513be27f45e383ab14da2d4c486882112f21eec4c783cd15de268a5a9c81913fa0b6c62e89788ecf02544ef89fd05221a3c4f48691136a1a8c3b3898f07c61eec4bc8a6b05ba24ac0df8b5310421fc2601c4a713452d4e2cc862913e217f46014a6b87c6243406088210f8e12ea410c30710321afa3ddc691136a1a3c4f483e3178e0eac15a82db05b2243449580c1037e00f415887bb08011d9e04a89df178e0eac34789e90d2226d415a83cd13461d9c4bc82db05b2243449580c1013e06fc1588b5b09551d9e5e3809513be0f344d189fd07561a8c15a83070ece061c3d9c46505291d9e2c385fd13e111963b88a77094d09d604f88ce812b27f45e383ab0d1e27a434889b5056a2f8c16c82dd12f224341838a6b012a0a5c3b78a4304ea15da1d0c49b084109d64fe8465056a1a3c34889b5178e0eac5f182d912f20b7448680c1060e27a45358095052e1da45068c51151e1e34561819703aa23b443c85f304ea0e8425fcb53131d0e8615a868f0d2226d45e383ab17c607541fd8041074111962f48c5a88c70e8c1fc43a1856a1a3c34889b5178e0eac5f182d912f20b7448680c1060e0a5c3b8873f0ecd02560cb818f01820c1c47688ad10f2026c04a846310421df43fb86bf18a20abc2f983410e4e1c943858a0107ca164c232846907421f2c25f4463818223b4456887908c61afc40e87e70aed118e3a685f3009e1c9c3d9870b07ca12fc39684630d62109a535c9fd12f20c1c1d582b514d60a523b3c2b501b909d6183871f0e421c943b3815904ea0dda5f1c9e911da22b449581bf032a15ec3f187ed14ae28343ad889f0b2a0ac40ec83e307ce092c06380c118752f1e148868f13d21a8c34f82b5178e27f463482dd05b624ac4bc81bf18ce0c1c14a876f0ed21d5c50b8a0d055a0cdc19c896117c6277c45d85e70bd2075c2ca89f704ca18a43414be38b122f640d0881b05da0bd4090c12106692f1e34789e90d2226d4351869f0d4a0ad462f892b037e319c605896118c6179c5e38be313be22ec56482f90fc625e450682db056203044864bc78bce06fc477887b05ee0a5445d876913be283430c82ad065a2f1a631c92b18ce27a40df86c705ee0a543b78757142e0764632889e98171a8c62f892b18ce1a3c4f481bf05221a444da869f056a23bc47688ad10f621e463186c716f6161417b8321064625e416f89df052a28e45748b0b00b6035c3b7877108f2268c21f875714ee129c51781d709520ecc1358c0a98c7317c49582b511de21ec2f38c6305ee0c8c45d861913bd318e62f86a50d461a3c34f82b511de21ec63189a3110a2e744f84c5f8d1e27a434889b50d461a7c35282b505b20b7462f897898c7179c14889e911de21ec49581bf18ce31cc4ef8ac90fc61fac3f68a5714ee1d6c44f8a3f03b20f646314c738b12186440d8c6f82460bca633c187032a31ba62fc90d0182317c639896118ea1cf43bb82af18ce036c1b5829698eb243462f829111de21ec5368a8f052e0bdc3638c7518ef2b9c4d14c7589662c2c05a822f05e531ce19c82f918e30abc519ca330eed31be2c489de98d31a944868c5f0d2226d4060868f13d21a8c15a89fd18ce31a2636c97906722582635c2ef05ea08b419a4c698d460ad414c8297030e0c1c2c4897913be0b640ca892a98cf1da43b88ac30e7e12ec06e8c6587b20f8c631c03b083e263a630c2ef045a0bd262dc68f13d21a9415a88ed115a1acc1a6892b05b20b744bc890d060e316c2bb83ab18be0a5c3b6881d18b9317e049809f0966268a62ec3070d7d316e521881f0d7d0d3656488bb037e1f8c1838a57141a165415882ad02720d3217fc97912560bfc3d04b9985de0bcc12c8b9898b306a42c34c57961231563f2880286170c2c0ac837698a71acc469ca1512a52026469800d00162022507c18f141d314615782470561313e2e08045083d3136006800f0069312e2ff89ec98930a143434b43830e2d0a3a1c7410f9d17de39585f6810f1d0c0434c4784d20dc2622c40707460f4a195c5090655310e0ca81d8950301e403b86648c3318645404bff97fe065446a4c41876a0ffa61fc50310a50cae5ce832b15d130f6018802d097530ee397871d00551ede02787b697cb0ee42f58be498730eac253483f907e304a60fc2c902be0dd260bc5ed0cc506e60dc85949807307c2ef4adf874a112c1e9483f982e1adc4958adf13fa30d437586e712f227dc17c8271187224ac37589790dce27dc13882f9107e24ac375897905860be414a818713e2181460185869873277c41f885a986f1c84393483f951e1e3441f4c2b98560ffa61ac6b713f530ce2a981330ab530c624384470cc130be4ff83d0985b0f6c25b40c982ba1552042c08501912ec62c3858b0b7a0f42389c713052d1fee03c8bb08bef1fec2fb4c2b95861e92602c2c5180930a62448664984f1b042ee4bcd85f22f32612c5fd0b09308e2c58c219036178a60fc81b0b0d1d2e05084a882c3121c2a9405f82c2017c3a540b5823e023405a4c1d8c0a162a60dc03f08053066224849c91730bfc0af8372826b22e4005800f001a1f42081c98f165627da043c135010e040a558c00d0f31) (q (ReplayFast.packedGroup 6 0xa601480270b6e16221cdc2ad10e6014e0118843004a00240038005004e0a9c16988670f31008e3f4839b1076008c0128c8710ae1f4442582b717e221ec1a18053055e02ec07b8153108e217c2928c890f221f7c2aa40538fd232346438857108e217c5f8887b0a4a1f444258343073620ec029802500461df4593874d0f1e12e405d8c3f01ed1fa66438857108e217c5f8887b0a4a1f444258343073620ec15b8835106200940118019190a21cc26884d910a6213c57687770efa2c9c5368a8f0e9a1f7c3c78829023212e41ef8485043e1b2c05d80c70e4a03d450081530fd12bb6423839b10761f444258c8517e221ec6468343056e014c0128023055e02ec07a815302ea04f4648882f0e322bb2648c7d1108e014c6428025073620ec0118c8710ae212c15b8bf110f60d0c15780bb01ea05d409e8153018a0ab4641885f10e613644278c8d0a4a20d44188009000e006400286b70d961e5c12582ef15da0bdc3c7876d158e0a541ef84b702f20f6a61fc153187e05d2647c7e70af532366478141073620ec011802502963232647c7d1108e321c1cd883b00a60094011800502ea0354646c0f701ea32163528c84991709c461448d791ae2042644c847073620ec3e8884b056e014c0128023055e02ec64480f6843f0c0c14a821f06e1022604c80889913054c0ba8141187f04f4576c7d110960adc0048007000a0dcc57682f7187d131e26384b2990f1a446424c63986e00fa605c26106c5211e6428847181528a61088a28908f0024003800518c600240038005108d219e0df868f10cd32160048007000a1ffa641c2b70682031c1574bef860a2fba298c3b5094d0f7e29883df096d2bb615b833915d930fe177879697ef04fc06a439b800a001c00487ff0fa2212c1cd8bc78686302a262c3070f810e6e3e8884b000a001c0048bc7101a0c1c1cd885f02be0adc5b9837310221e3c2628b271482215a5e3c009000e00145e387d110960e6c42f8009000e00145fb881109f21e2428d8b1d18171a3443d4bf781821f44425815f056e027c06d8b538e7a21ae5368ae687371f4442582b710d630fc3e0869110ae21ac61f809f01821f4442582b7073612a2435c7d1109600140038009101a0c1c15b87c1102213bc63247c1813e1f0457347d18012001c0028bf110f62d4c40687d1108f13cc60547d1908e0014003800916a62034439802715261f445f8887b005200944358c830f9a12cc42f8009000e00144298c85178f1a44409486b90be2fdc18c86eb000e0014004802715261f445e3883b09a21364429886b109d2f1e0048007000a32145e340dd81ba1cec15844bd87c612f2642c525145930be50687d697f71bd42e186ac96a72fc45a94bc7985e20421edc3db140517d629785f4898b131446b486b8a4a00a40048007000a009c363886b0d1e16245e387b090d714945fd886a99070094011800505b61a4407e80f902ce0352423cbf1108d0de61538379055132063bf82b098ff0f9c2c94c7d818e12e263dca0d05612fc60048007000a1a343ff433d867a2fc263cc443094d046663c8373023212a263cc11d095131de31486ca98eb09a4125866298e7146c5954c698422177a633c80d18cb1ac43c44b4986860ab2423c84710f5076e0df82ad0eee1dec3f287570f56285c2bb81db080a16542f3826509022d22631c6af1019317e13881d687eb01b41fa4c5b96de12a2628c3e315f109d616282f904e930ee07e80f9027e05d2617c4f918171ad43c44c0782be1c445734bfb8012001c0028a2f076e219c25385ad14da2fec00b4be3876e2f460ca8060978f28bc4314b37860e156c59b86be94230ee41d98a1096a71abc43d48478d6e211a2fac77d0e9a2c32184c5f506121afa566c6090c0e016a535c2d514a702c415248ef80ae015431247158e2a12ea410c1bf01820f8c01e8af30f961f3c3ab87410efe076c06f836d0565205e2e184228f770f941f38a0283130cbc198805a82431b1c197833114a5025634789e90d2226d4351869f056a23bc43d8bc707560254090890d05ba24ac0df818917c6277c3dd898f102e27c238bc6c70b0e04bc38b4817980e18145308bd30b0e08dc57447bb93460eac1fd83e30ece166431489f11746181461747678fe212fe53684a683130eac477887b17c62f444ef4121812a2f1c34889b50d3e0ad4090897901820eac0c489a3013e09d4255839b8f721f0c5068741055e0dac06d418991de21ec27c8bbf12c206243638b0b0c1a27c20c4c3211615048634889b501822f1c1d5868f13d20ad416c87bb1256263c0df82b10eee29b45f189df079a31da04acbc707561a3c4f48691136a1a8c15a89fd012a277c0c485e70b0e048448680c107360b643dd892b131e06fc1e682b113461ddc04f8acc873724340c383ab056a25e41838275052a268c3b483cd158612fa090c09513be1a8c0c485e70b0e061c4fe82910d1e27a415a82dd05b624ac40d8979037e0c1c14a8769141a0ab419b833912c20bd417682370241062604a89df13fa1a3c4f48691136a1a8c35282b511de23b4456887b10f21d9c4fb88210ea61ddc3c6880314d60b7416d892b12f206fc183827105620ab44f8881703ae198c0ed8377017603140638337067e25840c381890c5218b401d81531622161c5ba8bb5140203dc117870700b6) (ReplayFast.packedGroup 6 0xbcc15482b50426061c0d787d105a22904684c9c10d6a27ea520c3370c0a179c34a8a410af2276a520c7e3141a26c452089089a07340c6844d0d8bc6177412d82149a17340c363831f1a1334045dc8d0792c21a344ae4c1784de305a3cbc051001a002c00787969a0b1b442ee4d038d7234045df868d1381340602884fd09fe062455e4cff80a20c7c2998abc99fb01443758a8c99f30b6434689470d1e24f4348893519fa24c42e48cf90d59221602883cd0b0a1624442845b0472016a67ec68d128e151c4a083e30c56164c028868d128e1abc4a28cfb12720cac49f4cfb8fee1d342928ae299f31bac679454785b21bd42a34433802a10cc10b4cf780a210bc27a805a915f06744574cd9828a336267ac10905e529e62e38a7899e71abc4a24b5594be2d5263ac72318ea1cba678c16f0ae133be1ab8355026932a60a5809083d332a402881e9008d33b616e8ba6983311ac60c4ceb8d0608a41444ce9839607da2eac051086e10bc084810f00b617540334ce780a2170c24d84d317f60b6c16c8047102e1084672c3a3159d1ef61db87bc99c7146c2a94ce1856e2bea66fc14b06b9337627681230221336e02a851699b3023c0884cab857e32aa5b1c3b716c52b36028800b1599335e66984ed02463356229851699a711ac22484a099a32b6c276812308ae145a0aac09f058a05520bbc17502ee049402280f8999f0f8c1db8489185730ac57140db856e030404f815f14821cec06d4ccd813e0aec520877714da12a2519ca331481332e028800d001e002c4064cc987f2331e20f842108a20f52662c19515c1330e18385e9058622ea64cc04503f529e602281f88d4b097c329c05114f1111e14984468ca30afc64c45138ca201bc329450f8a1e015c2894447803a111a00fc01f0d49208615e88208f7700c43dd4bf188522fc2582c2bb1609017e03a805e97bb21945ee40638586018a23ac47d08e902563468094981f095c6074831830220c23d8c051001a002c00787b0901f0144006800b001e203a471c05111c529e60068a78998327f45a589b2997f036c3a087c288cb061c1d58465197532f61838cbb856e0a5265cc343037e2baa3d6c3e30f5a0ffa65bc81b05d9166e2cd85de990332043fc4cb58dea2f2a659c181035d32c610985de995f02c415447378e561cda656c2d1099e02c45d3434d8bd20d32655c33911710b361668a5294f729ec1584ca9902e118c2104ca78446089c1bb4ca58e3e00aa651c5ed0e45328615e8c9f837e16543fc877f169109261248a0095a709a45694c9d826a2afe15f809f060e28cc64c42c9807a0b2455f4c9b84e20dda64cc3431481325e5068a40992b088c1b84c9383721c0a648c10f05e532360e981f099130c1c14b47b78f6e122a62ac489076e198462a8576990f1f943e34c85869618cc3654c4d81f603f404580d4987f1084231842297fb0fe41d385dc97e3181c1e285dd08f60ea2196c32d0c15206618f82ec888f206453684a71462028422386be97d704b45688bc7802602da5e1c2130bc5289615382a3025628925e0c2a3063b0c6c18e805a976b0a9c15185870b1204ac22c8a258476016a2eac5d5047228945074b9f84220bb413085de973b0bbc17a812f045a016a5c8c2d305aa011a588c45b025e016a585c509145621bc576c3210d8d17de37782870d1515f6010801f0af9111e11286a5088e17da556c0ab0166044a458c0a101922ab425447cd91620034007800b0f992bae15b82ac95d3121c3c84ad9946a26aa56bc41315a12b4e137873082430e7425b4005800a04820c4c00503112b360028c4c8c33001430c4acb800a2b3255ec00517392aee0028bc28e2f001438b4a9b800a2aea546c00517812a0e0028a8294f300145f54a75800a2b4a455c0051155293e0028bb480cf001403348a7800a229a032c00500c900d6002803480d300140344037800a00da01cc005007101f6002807c90bb001442e4a39800a2c2a30fc0050c3d28ae0028ae8941f001458848d7800a2e7a43dc005157921ce0028ad690df00145464867800a2b62431c0051595217e0028a7890af001454d4853800a28e2427c005149d212e0028a2a80b7001402d444f800a113a305c0050c15211e097812305e10d3615c834c9087133c07b483b84660a3241ac219047920c6115821480ff01fc37587fe80ff0ca403f86c682e704a40b9407f8faa1ffc002807f0c160cc4302860d0fd304b43e8c2a505520b4c0d747998a4a2c72299c12d05490cae002832a868f14cc1a386ca8f2314942a946a587720ecc5074133837a2ff42ca40bf817e12e409980da86571bc4195465f8182036a1d7c09f075d151e2e286ac875f0edc53a8aea87370c0c0cb829c84d70f8c133c51b096d091e135819303ad05661d7857a82ab057c06d40538a3612e2014c47d0bb9009e1b887190f8500663f7866480131b7c5c84007848e08fc1b840058012001c00280190ffd00962ad80238cbe0dda00cc0190046210c01280270d4a0a9a00cc009000e001400c87ff0fa22f1c42540198032008c42182b50a8d006601188430fa2212c0128009000e0014013839b0eee1dec5938a6d142e1e3c43982a705520b4c16a82f70f321f341b9837104ce09c4135815502b221bc029868f0f6200a443188d7106a20c400c85970b2a119c5008bbb0e49)))) (q (q (ReplayFast.packedGroup 6 0x1b4c368858108ae2b4456b84150b5217042dc8ddb1b3e115c1bf835719e2145c09184ed086a1e5a1bfc33705c20d7466f814101f637946f0878f06fe253448b899d12ca2f34499437f9bca37843c78c0512ba0dfc4934ddb8d9e375468085169ba3004c21b8dd090c71bac4314dd993a6268c4a38979180e2432369c6d31b51373e27a805a8da71b4c6e780131bb1233e4ae89430602267c49389091286027c16388ce9bab04b409782a89ab734b46ad4dcf9bb61b442c08dce86ff25d45e6894286fb0df41bf85709b9f115c5d889ec99e31b7c43146e58dca33c26dec47d001d1b466e786d109ce36f40a78dd506ca13e40a7853f0f2d3756567801508ea003a368cdd50da2374e27c8dc08ef308243bc800c8da3373c6e98dd5078213e4258841108ae3114368835706aa379c32587968da3346c3688de89bd7378c4fc4de997e634146cf84eb06ba337c04880649bcf2eb43cbc7971995379644589749bc71acc4ae4de1964e249c51a89e49ba7115c6e94ddf9a5a0a926a4c2611a91374e56f8dd307a5312637a8c489bbb130c66c84ec9b9f373c6edc4f9114536ae007800d1b5537661d28dd0916b01b40a388b509d9373e56d8acf0026373c27686d31b51375e3f58a77094e267a6eacacf15b6374e0098dd19b9e13b26b6cd6d1039373e09181470221373618e82a89b971abc6e4c34d13ed371e10586d10bbd1e5e35987969b8b27ec6e1c6af13f137066d08dbf92c21acc4fe4dbd84c217726ddc9e10c5627aa225c44b074a0f426dccc3512b92b6656c89189b6f20fc4b04db592aa36ce35b89de9b630b441524daf8822114424e41b1836208f26d6c2b712e936ae00587d49b5336744f84da7882211441eb4da38b02368a6d2c5df1145368e12e820d0309221e44389ee9b43225435b895e9b3f098412c85de9b3b1adc4ac4d9b9b3620fc4484d9b907e257a54ec9b513d22a744c748a3914627ba6ccc0f901f6049405c4c0592b625cc4a089cd180a241a6cbc83f12b1360e6c189b49b2b15ec6c9c93f032a248a6c8c6af13dd363e35789e69a5f0b4c6974d8d85a60a8a6c5c9dd115223a44f38929023a25126c4c9fd136614944e84d878d5e0d326bccd7913510d3647688ad1256277c4f4834d128d36164fb89af0a4a27326c1c9d3131e2c644f44d8193c60f8c4c44d6d8fce35b26bfc1d1030935f64d88525139d35ee140823c9af314944e34d778d5e27ea6bac2a305520b4405b4d7393de35c635789f09adf307c38c87ec9adb15dc4eb4d6b940a0ab26b4c6af1a8d28ee2178a3a9acf351c6b2c6af1995358e02d842f114d35862ef860111ae357e18e8cf4828b052c0a282f49abb09741b1408f828a023c06a41d9832a0b0c0ec4d5b83520b2c1554d47801a351a2d8c2870b6207e2197c32f0c2e1b1a6acc3bf083a11241d44ce9833633a26abc4571a59299624d8a649aab06941554d53880600ec0f84d518ec609ca263c0b1098d1ff656d841c8bf71b6c439404f809e1ff42fd4d4f84fa07c26a6c4370bb9352e18383728f471e8c3934d4984a61a1a6a3c00b001e1f826a2c6890d0208d41444d43801600e2409c00f001600344094d418e5e1c74020428d83f207dc118828c9a7f08c41454d3d87e2130a5d0c45b0dd62e841ca812900b634ee11782ec9743116c11a8ba100b534e616c839107260a04094805a988331e46204d378d8a0a94056886e8cf719ec339823c9a5b0c9c192805a95230dc4548829497370c845cd487390e634b469ac6c70a1606225eac3b717aa338a310c32905461b1c11c845b0c4134ce57887fa9a631bac55d4c1f84e2307a697c19b054534b630a8188841f083c0064d2b8d6e253a694c2f3028e044a693c317062a016a692c3230642016a691c6b51349348635a89b49a3f1b6c68ec873192b0c8451c4b0b8dda2c2a196c3e30a5e25fa113c22719290146028832c962301445884b9180a22e425cec05117392f060288bc0961701445854bb580a22ed2195c051065500160288004831301440c4461980a21862565c05115952af60288abc9577014455d471780a21c5a54dc05115352a360288a8c950701445414a7580a229d2455c0511155293e0288a4e914f0144453400d80a20032005c0510015003e028800e90bb014442e4a3980a228e230fc0510c3d28ae0288a2a941f014450748d780a2235a439c05110e521be028886e90cf0144433486380a2218a42fc05110bd215e0288856909f0144427404780a2011a021c0510085016e028805a889f0144227460b80a2182a511c2f305da051c5114d1b80a213ec27b805a824f049c5294d19846e06ca68bc05103121b1c11c82a8843b0144007821c9187014429f854111853456031872498b3014451c8622944b01440d48c590b1211645124ab193ee0d0c4b9449f8ae2114c24f431d80a20c723dbc55301921eda429c0510c16177a3c1c05110a50da6028832110a50526028800f156104ce0a78148823b0ae40df81950af61f8c3f68a57141a1d6c3b985950b2e0ab4158813303ae0a5414c8467027208841b4811d0e5e1e0a689c01300220f5402c81b28a0b0144280850500b52c963658b250b29344640686af0fc1340e6818d0f93fa342e35889c49a071abc35a89c299ff27d435789f6948301446808d0b0c0a1b14305860d024604b46818cff05de) (q (ReplayFast.packedGroup 6 0x1bac5414897950e275c4cd8d9300c119be17581db1c32169c2de84f311322b5c70342eb83b6386422b82eb0cde226444b83d70b662b5c6b948979c321a3c3378d1b095e0f040ed889b112e381a257c4e9002e12ba44bc4e713fe17841058de68cdf0bac273835d1c1e3852175c1db1c32139c2d382eb113617746b944af98c2379a175ce190b4e076c2738535055737cc6b941db9c321a343488e190b6e115c2e183d709f235cc70c85b708ae170c1eb84ef09f2346c25884af0b8a012417585ad09ce005c1d589ff142600a444b866f041608b4115854b029a050c07b83951b360aac15a8de113be263c4f4892b18da243401e81da9c37055c5004e1993da38642738a130052368c00785411c3636e264bcc970f71387644b86c69c37150410587831b8938662748457002e2e746f34207840e0bd270bc0b710ed385629a8539001d384e18982cf130d38463578df0930f0bb412783909247275c4c38923127e266c1d789049bb7349c6ed805a9c1f368c6b94e0d9266065448b4e0b862a376e1018dda9c130d0c4ba41e38406078c11e4e0793c227c44c389ad139636ec702ccfb1571380e08682f49c030ae401e80c114f537fe10381849bfb23b445689df125604744a3426393d224ac4c789b512f2208448641e383c6098a3bcc779125132fe0608cbe9b9b084c17a4b7d863a2df46e64dfb86260b326fcc6931ae537de1a1897081e30aa407882a29beb2f0c0348df38bba368c32b4de79bce12fc29f489980de22626f8c9e713ea24a44bb8def8c56328217fc2ff13f912fe6f384f9097d37b64b089e913ee24ac3d089789bd32cb44874de79bce370217fc96113d20bfc4fb44bf897e16f45684de78d1a12fa6f2c769141a29ba5fbc2a905460b5405b44bf9b722fdc6f584f915a217042d483ab19e225744f28927133e25d453784bf0eed29be0df8a6e8cfb19f41cb4d7d9afa27ea6f0c6b70d5e257a6edc279047900a621a802897f32fe44b94dd3894e25926e8ca5715712e265c489ac844719941118660993725bc64d89209b8f285c57c42e185c203d26dec99913222b8c4bd48d1978a23426d7cb0d1219022e04580349b47177412d85e29adf1adc4aa4d6d99de18ac682c6b712b533be35b895699bf193410285de980b06941514bf78a7e37aa5e6c333175f08b44294bad868625225b0c6b712b9083e10785de968b08242f148cf8d6627e245ac94b129e2b8c4ab487d9366279c571898c90870f9425b480981fa21f45fb80f88ef306544a2453f89f22b3a1aec4ef159d06c616782a4802f0d7400b814f03621a3429f85a51ae51bf629a847e8b4b0c845b0453f8f0635ca00bc1b106ba115c17585a5002e16042d38bb11a361a3436940178b4a115c0d882eb06ba0eac62283d507a613bc27d84b109f2346c20a84110b9216cc369833706b20d4c1ad853f02ea1de40058809159a332c4078149002e1e6c42185e90aee35bc3e645a588ae06c42d28581176213e43468d728b4b115c0d882eb06ba0b8c1d583d507a612c427c85c90b66221c2d28d7306a6362c6b6893f18ba25c22d2c31d0d460a92175c5b70b860f4a0d8c35d036227b40a7c3a50bc6367c4ff82eb09da053c6de447593da0fd610585e286d311fc00741b186ba115c1b484f91a3611d40d883f50dfa16ac2d246fd86d211d422b81b107ea0d741e985b509f2346c2d2c6d31ae5166e4ef89f7168a27f21fac5bb0b8e0f4a0d8c36909f211d41ae81b107ea0d3c1a8859b079a174c6b98baf1acd0fd60d8847506d2346c277835d08ae166c1e685d30d2e0fd42d285af86c6053c45a45a580de01ac6d1854b1606019a2cdc35d06d2346c23a84f9036217346b983f58416166a0d8c3691a360d740d8858107ea0c54142823d041627b21fac36909f206c42d283cd09de11d446786fd0b5e1a645e683f506c516be0378daf1a9106c61b48d1b09620d7422b85af069e0d4418a8285175a27b41058779036116be22b83d30b5e1044622847506d213e427788cf0dfa352434c8bcd86c6052c0a784c2975b3734115819f125b0bcc08787fe8dab26cc4a28ba9121511d61b4835d08ea346a29fc53f0c962eb223ac35b06b227b410587790bbe192c00587fe86d3233c1ae8acf15a2101c2d485b906d211d2369cd9f0416177c2f184350cad1b46034865688eb27b46cf8ad708ea10d42f182eb09d911d66cf86990986052c566437f8f060c8454d4369959e2b442dc85c10b020d7422b89ed06d213d46e3805a86d30d641a9828f06fe11d43c18369041608f223ac35b06b2145c08484ed086a0de6005821c86bb115c36885810da6367c1ae8475119e1b542d385bf0b7a2ec402484ef09620d7c1b2814b02821a441bc80f7097b20fc4a9891112c224b44a58957129e23d40df8525097911d600a8dd108ea053c00746d586ba1b4c6cf86d5029e0d9256bc4e70bba11f432b48cf895e2b5a36ac35d0da61b446cf8dd315a22b5c20385a906ca052c261869886bb1b4c1bf868d06b90dfe27386d50bb90d7636986d10b02115c1d586951ba20dfc27a84ef09e62b4456b84150822170402d8d9f179a0d740a5814106ae0b8407d88cf13f10d766cf833706ba1de43728d05086a33bc409800b0f9a33344084bcd979a0d74696837d05452f360a086cf0ae10dfe3698dd106fe1e5e27c8dea86ff) (ReplayFast.packedGroup 6 0x18c3db492d83121b1c3c1866d04162fcc509892c940f215c2798d7d002e281c5b087830642082c64887ff16f22fcc179810d18152e965278d4d0ffd2b7e5e18b79085e349a541c63518fd291e1a7835106f1155e0ab8556940f10dc25f407780ea01dc1ba48d3907e25520a4c00b0291226635788e8912f0c7441ac2ef05da042433d47218d6e234a350c1bd0c6e165233dc20b00b519e6018802f0b2d19be301828e8cab08ac659464582ba156a14ec0a1060a0a72321c3ed00710b864fd8b611b8a0b8427f86188ba71c8460d40058afe00122ddccff0d5e279c58f89768b730c5469d45a59c1227ea170c01705c227b42c5840706fe16942d9c7830da6383a2d2c5bb0cda160640d85de8a7b069c3c1440783561e0a170c017080e35cc2c0853d05c116065e1821309b610bc21a85df0342016c32b81091b3e3732170c4e105c21ffa29ec02909ce37ca170c10f093e13b43698d9f085e10d402d82e10015138621b83a90bba11ec6f944db9786084c0c284350bbe097c32b44bf87da0ea224fc10f18c20bbc2768d1b051e04bc226851688eb281c0344431802e162a209c315170a37fa203c9fb082635cc203853d0d31104e6b982ab043a16ec00b8379021a104c2c581ab034613b467b8d1b085e10dc5ce85170ffe0b860a582e08827087415583790b16043440d85e3085e206c209805b025e0bca209c23705e5101e155821d1ac90b860968090855718fc634428f89e2373a13ac6af1319087621a863d0bb9086611b8d1a83c710c400741db80b2336a0e7c2ef05e6096410b413d846e0cd200bc0050d1e001434980168223003c08684ec802f36e400b84f90f06044456d84748223005c3c184f9000a16a4225847481b7263c4e98c2913ed005e10e8dc0800b001434681cf000a226c0ed82ab08ae036c1eb83d50b9216cc56d84ed09fe1e0c00a80130756005c088806d00d637cc14782191505005e00281cf0b4a1e0a002c2ab01b62b6c22b83d503b6073c276878309fe005400983d7082a104c1d580170d2a11d466c811100d604f400285cd13da284c116822904561b1c36f81e303a607c415a82d1133e25d44d8890912ba0ce464b84a683c702e407b899f12ea250c484827512b900161eb83d50756387c36d85c7000a101a00bc2ab01b62b6c22b83d503b6073c27684ff0026005c088806d03c637cc4f641e38556036c56d845707aa073c3c189ed142608b470e40178556036c56d845707aa076c0e784ed0f06369c622801706420fd408682e10b9a144c23f800f04ee078a170c2ab01b62b6c22b83d503b6073c276810d0f060c846d38c45002e0b843634369914a23944f28927023a276a170c66d06d20bb20e7c49f0d1a073c155845701b6127c2d983d500262b6c0ed8cd109da13d4170449f8c8637aa203cdd71b2a276a0e7c4570556036c56d81db19a213d444b40db81b61a3422b81db0556073c25f83a501b616cc00984ed02460b86088806d0b71081e350869b093d07b609184ec81b70b841038783039e12fc06d89ff142608b451e40db85c2073c25f83c3002e076c155820709fe13cc1d284ed19b2004c088813d0d2a33c420385d309b601ac0368783002a160410c86550dae1b0c6ba823d017207b407b899f117e25744ba89091286273c19c80da880f387c4f642e18d32115c2c081cf097e00541d283c3040e1e0c00984ff03b613b4088806d00d6191409e8cd909e60e8c1558ddd09c2101c05c82e08c8b215c42f85d31be60a0441a42e185c216ec2dccdf31b5110461a48c6c85c301241704407831203c2103cdeb039f073c34680170c861e0c5cd80170c861e0c63084eb039e16e43218411080e1e0c19081db08ae005c51e82ed08fe080c10346438556115c00b89ed0c86145c0848b9c8c8713d4707805a8b730aac0ed8457089613b4091847500b5073e15581db08ae073c2de844b09da048c02d83f51ae60c8434d8a9a894736ec4f8427b863a2fda0e7c1cf0b020aac0ed8457002e08743c184ff09e60c8454d87011bb6128c20384111c1e144c13d820787862c0c10344a388960f4425183f50746144c276847f021a003a10ec457002e087402d8109148d09ee337847e843b005c7078d7113f1081e10e810d040e01920e7c2ab03b6115c00b85bb0b7219e422583d1002a0e8c5ce8643039e048c086800f00b6191413d8ba48cf3160415581db08ae16e422583d1074613b4091810d00b622641908a9b0cf219b41b4867a91330aac22b85b90896076c2768123112f381c02d43c7837e245a155c3c70d1a076c44c84f909f6225c6f38013074a13b4088806d0555225e27c8017112d226627c8d73078e16dc2e18adf09f2364c68d43c788ae005c1e388990b960f0470a48999b2e13e444c8e191146387e31d89fe9c3322641d284751a35190e32186d70cf211fa70acde713da346c1fa84eb17390f1e1e38898912f225c6b94e0f8cde0fd2703c3f51ae50da610183689b3700e401a84c29b2f13e468d88991ae60e946c9c3f51b81226600b8de713da225e68d820b1a36178c337c4eb18c116ce2db85c307ad12be11685e283b7386434881da85d7349c17841db9c321a340ed8e1909d2115c00b83ab05d61e0c27984f9095e226400a866f07ae17242d98ad7112e086444d828f1507365c0c4823d030e275c030899a9137))) (q (ReplayFast.packedGroup 6 0x274a4adc62b0d6e253c4a58e0512a5247671d895b1c7638f233cc62b12c6259c702896a8b9f00140f78e3b0b9e27ac31084f30d2201da310ce3b0dd60b3c31045cf800a07bc71d8dbf1a0233f43748d0500ef01dc4b089111bde252203bc07708cf274c48e8def12d501de2e78e3f08ce01dc6f7827110f222b46f68a6f057a0bec17e877b164e2d9411f878f1a662cc2233c6b7125501de6d985ed0bd606fc53787a1057a0ce43bb877b0efa2c9c17e87e5142e1f7c3c78aaf153219e444f8b2d00ee1c942338c329c7f25e44b3891317f20d2429281bf164938f635b89f69c771b9c7134b3d967a2ae271cc68d1b81341668289f69c6727744c689b3191a1d9a712c25d03a532364fa862b13f908164ec862b13bd012e038820500963232711ce251215380622d862694b3065404f8a58860317a418047c193461f044864dc38d6625823bcc9dd13fa1de46e14019929e254c488894b12920f8c0df848904e200642cc40d381a602426f5cb23157226426ebc3b7131d36fe34880048ecf0edc3b38ab89b432c243f78b2c99e327444d989f5131a03661f1848901b11e6e005879a98e31a344b04c278d5e27a25f9ccef13d107be002868d03de36fa404c0b105aa13444044baf8d6e252a5aacb350fe12a9e48c8967126a0b0c5904a8d922e0f1c4998e0d1c0223e233ec6f30b86171402482db02de135c07d8571189a052c33e47ff82de135c07d8c4d02960e4a366c3b7054a0a8c0498187154d07f60bf803683df00143468da083db1494517408786922532041c2b91285001600289ec804f069c11e4005804e00144ae81ed13e6279403c8deb0c0a33c42c58975080e250c17c8a8d0f42249a013c9ed004e01e426f8dea804f27b46f5808300f21b340138deb13ca388c4d8895d12ea250c17c89db11ca229443884f9133e36b419c81ee804f37ac04180790d9a37ac4f281ed13e6388c4d8895d12ea250c17c89db0bd617b447288a510e2138c27c899f1b5a0ce40fe8b55010e15d41348027094d020e04189ec8b9b12a42e5c0a102c5020e03c8deb09be020a0fec0c5013231c20f7cc01013217320bdcdd705c1021e19c8c0116aa028400f8723010e1d740bd40839bd61e0c3068bf3043613fc4ba807909f2267c4f289db12ba07b44f988e5114a21c42718baf184e214c21b81fd0ffe1a5404181ef13620ce44a18dad05f2300405085cb010f0be419c8dd7094e15dc3dc85eb141a1e043918ce1010e0b9a2e6cc0101420b846eb85cb803e2d520f7c07909f213cc2e581ef0b992d5665d80610ede2d543b44bfd8f061b045fe4cdf92e629bc4924bfd8356162a546ce330f051b363668d0089bf1b7c54641ef8d2a340403c878309fa13fc36086c3034a005c5f98cdf00da12845fe883700ca0aa415180a503de137a66fc1a519be38c40058d74975f1e0c27f8baf157938de23d8477075201a271ac4f5159538ce0d38be89c6310d44124e2f886a21fa716c141029603ea6efc2cb1bbd38a6140838e9c4b268457389449b9f29bc4f24ba587c62bb65378a1915f119ce1ad849f00c907b603c8dcf1c4a07b2336c7830c2e2bb20f6cdcf00f207b446189ed0556235c0848a2883db01e46e781ed093e38a4339866d174a27b20f6c0791b9e0d641ad837913da10d40f68e2a9a9f10d46a74dcf9bd601e44f688cb8bfe373a180c301119538ae46b821c9c531b5c31d89ec80e7236403988c09c4f0cbc3c1479b801a003c3cd4e258f06185c19087929c4338844c14e238d2a01e2710c9d515c626a270fc99913222ae44bd4e1d85ae0e5a707c359149e019a6e7c78300aa18ec429822d0f252d5650b8a0d15860ecc5aa44df89be106a11fca1716ca18bc2ca823f0cc530ce317865d186628026cbc20b1c2a32a650987e080f301e44fd41638132007a098c13102c52d866e78e0e80f327b46e28dcf00f10b862bc801f0aed01e600b80791b8a0b842e68ca91b2e01e46e287011c1e2d8270cccd3094211c42ee4e1584163242707c4fd1a4a1b1a0c1c2570306074a704ca1f1531381e41486ca99531adc4ae83190f060a042708ca89bcf0f9450f4ddd821e01a26edc9cb135a14943c8834701921b2c1a287fa9b9f13fc3054dc38c5615e43f187e514ae200c2c98b670cc109de306804b04ee214c2f184770cad365e2798dc49aaf069402d4d4f904a346a166c4c71aae0b320e4c1c91a9d365603881f09b2706941474d658d5e26ca300c6011785357e0d78181125901e603c89fa841f083c6a387e1042232426a6c57b14d232ea67bc25905dd336e10182ec8807349c1a7839486d30b2c0d281f080f327b46e1807908062d8203cc36900f2370a201c5ff0f06139c1fa40798f062d8414185ff18360c84654407380f201cc46483e30805336669388349967071c2ca45a58c061692654c20b192208243ff4c9786363012107c21d001a18fc10742098332082411e4c7f85ae05bc1cc4c69886e20925e1c42f1785312e096805a988b127c654800a925b24b42e84c1b886e08741558110940f14cc02d492d885e178a2e8cd5f00b5169618d82830416069411e436986d2312c6e1436993da370c27c8dc310ae2d846e182e10ba213f4496894305c6281c35e83fb0cb613cc4e7892713b625d44cf89e511ca21c42d28369037e328457583b90c6a1ddc3be8a8f0fbe) (q (ReplayFast.packedGroup 6 0x5340a18b828fa7002c007800d0fa52ff60068810954f25f417c8aa697d71b9c2db8e4a85c328c41704be38b8a1a0a074c281034e0ef2003c00709e603a2368c42119ca108a003c03312ba001c35986d113f12f4e5dd8ba10e961c9226fc4df13d92e862f681970af129d63178cb2800f00cc4ae8291000d1ede00e87b68bb317645bd44a38cb6128a376c4f914e90cbe376832f14552e5e283885e972b0abc06380c51ad515f62be8c74852f01d414b47b7978a1eda40acae310292dce3478d7e8df31be45ca4987821e31122b3c2c516e50e8e2b383a28cfb19f45e546c5869e261a2ecc6c5174117562ec85d496fb016468b4b1197fa234a56dc34f1c25254e02c8b7c919729d45e947c18c9a383a1b4c28106d1128e2c784a28f67116c62c441185c610423d6c3671a5510ce03784328e6b12c45f5472d84762c42368c9ed0d6e137c4fd41638e4a1c8c50081630e05173e2938c7c877b0b5c64c437398620ef213bc6050b0d001e1b980e9006600644cf89cf128625d417c8277084e001c2cbc0a11801109e6d68942852f055c2a88be28387149c0bdc1570aa9058e31781c30b29001e17c899f09c6001c30285870b0a061c1d587b2800f27cc17c899f1362279447288a510e2276c0b18099052e1dbc3b48771151e290c50b8ac314ee1e3452f84ab067a05ec2bc85ed000e12b20bdc1970aea08fc256416385f2058c3b787690ee22a3c5218a17158629dc3c682e114be2eec19e85ed0e461cbc003c62f000e16520b1c2f9052e0a540cb818f02c6109c2f5817a884f0be439187250f5e1c0c1f285cf0f1e0cf421387f70b2e164c00386378c5a2802213c74d0e5a12dc29184268b9f0f945638b230e6a297c213437380660dcc4ae453d868a18dc3654373806603a413b88cb186909de01989ec81d300cc4ae8033119d037e2fe821c806738e42798691006638e4728868d01be03a400c81ed1a0a33bc3d68d6e83db18142c28dbf0b0d03a672880330d1a38e40f68d0101d20b543c186c30d820a9415180a50456067c50985df00ce1b420f6c0df0d1a38e47288cfd00660064074804b0b9d03a606f868d1c72394467e86b712a5037e3468e51006638e400c80e90232036400c8e391ca203a408c8d010d1a0fec06f82d50f061b0c36082a505460294115819f1951046630284070b0d037e346890d1c72394401989f713a6268c4da8cfd13be25e40af88ed10f225846368afd057e03043bb877d164e29b439f878f1776037c08c8373183e30da074c68d1c72394467e8033003236dc074804b03da181470f41ed8d1a00cc00c8e391ca233f46db80e9009607b44f4404b8096181429e858680970b7426c8045171e33f427e84ff0f061b0c360827704123864025842315b6178a29fc939172e23ca20cc9031bce1652074c9a301d2258206cc9a301b227da074c90d128e38f44bc40d993be26d44f489d301b2263a019c68d1c7200643738e511c9617fc37386c70f0608b450984f31c9e1a441198bb307f21a0c31f82370a7e10645c784d903a21ab420f80e901de178c0c284eb012200ca20cc6e70bfe1b1c3c18e3b09e6393c3488233046e0bdc42b8953107e1a2c20c82b518261adc3e044198d5a10640fd4e518d1a36a2727c4fd09fe1e0c43786c7046639363458bb30939254e4a9894f129225843cc88f49c9713f4307871697032e044c84e49976a06a40fd81f704fa074a5dac1a3176937ae3158dea9c8f0e040fc4a33813e0aec5194ced89b233b2207c6f50a8e0a1c207868a9c83135c7204e4589ae0b543564e438bfa16142c3844b1841390616e86ac9c7f13b4147844b0c261612695cd2b057e23ca0b5c6f309a6126c356857103d205ac147884f0c3e08c43454e3d85f2027c1628c009c3f16142c3844b034e06746864def8c5e280202fc62f00bd36fe22588319b4620c42f148b9917236d65458afc94cb1bcc26986ad14ca07a25e5c6f709ae2f2a1d1c5690746108a57ec2bf15f92996379849b14ca03cc40b83a388420e8c1ae41e98de6126c2b88129051e05c4036806b03d236ce34586890c06196268cc0c1037e1c5267dc1b50fca33ec0fb4b95850e07e40fd817f1a3206cc1cc8239172915b614381f903f605fc0e9825f04ba1a242b683969a570adc15d88f699f7061c5284c3780820bec61b4c2793a21abc4e94bf3846e016a08fc08d023e02da5f1c7bb096d2ebe4ad8baf0a2d256e22d895a975f04bc557c12907312a6e46b851712b7114c3454533864e14ca43ecc2713cd07be62989d080ef362443e401983de13e4002c0050d1a07bc27981ef000a01dc34888630b6e16fc2de8a9b1a0a256c6db862b107e006254dc69b11a72a6c27e818880ef07bc27980050d2201da2e7c83f122225244ad8def1a0901de00280770b9217145f981ed955e341203bc5cf03de00140f685c311a6256c6d48cfd00ed234e46989e283db07b45f947ad8c562f8c67d8baf076e12243d68d2a99f726043b389a697c725ec4c8899519f6387a4adc83f12ad234e00281ed0b8634120f6c1ef09e6173c0f688d2923b251c4c78be3125501861db806083db36dc41f894f129a252c0f689528b9f07bc00284f3123a173c2e48dbf17e636cc4ad45cf8b9e2fca48ec005123a07ba4adc95b13ad36ce48e8d010dd22abe6da895b92b626d44c789a301b2) (ReplayFast.packedGroup 6 0x89c1fd8248883329fc5398aa488031f9c3aa8aa5080222cc1618bfe88032c9c292862b0a7a2d3a124c02f0d7a0b8c271887911da24ac161827104921e3c40284010832148c29384850c5e1aea2c8c6450e49121613882c30b3619942f3855106ee0dd417b833716f2365c3c14419858609c412487db032a00bc45884190c5e18b42428ac917ca2e8432e87251c361562242c7e30fda2b0c3ad84b70b22075a20cc8b1058609c412488050b362f9c2f68736849306543f38b6f0eaa1db45b48bd303ba027c65240258a820894017868d004a10643ed82270a4a18ac4588ccf11a2213417d4227805e21e4476898f199e089c29185270f4e1e943f28a6d14ae2f4c54e8249157110663f387a9158e2c8c552807314be089c4c78b4b153e379c54c422787c62d8a012c541044a00bc000868d05ca0fec113878f0fb62014200804b004a149431588b111a20bec3708419107100960ea802f10f223b4486809f058a057c24285230a4e00943178a010e5e1c7402080e10e7a1f945368bd2804b148c0af82c5005e2f9c09d85ed0be60c1401245f382be0b1404f87250e3e01045a980e082770b143318269027512164868445818210660aa874309711006402802f09462a044f88525116221a417d42278fce2b1c5528227009610042928b4b0c562b1c5918a5f0b2610645e287dd15011066591848b08311006245890c844f128c4f8852511ba2b1c25c8b230b260f942ca8a5f0fce2a9450f42258a821a34172800113c636141128925032a089c5718c8714a1089e16189cd1b0a22c4470886d13ee278c35e84010f1e1f6c4148ab10d96121411385f9088a1e42242c19505862b2445d87e30fd61fb41818ac314ee1d6c3b984b717762cbc2c88725194a0762200c19511c221b43f38b27164615ec54183b309bd0896000868d0a8227346c288b113c6238443689f703aa17cc3ed89eb0c6a36044c484b7076e12143e387cb0fca29b43d5857714a22bbc200822518c518d6000868d1b0a2734172804b161e241a025c5c9009517ce470886d0b9b2c9c56385cb896e14f61f3853c8a8300043468991133226542a089a28b37315c5644541933a18ac2928965118a21445998829164e2c8c54f8a830a7b0f9426fc343056e2e5204ec15f03861fec04e8cbf095104ee0af809f10d6155439e815501c204ec6a0448b96de2b9a017c031005a00bc38a42e585ca2514357845f8d1a251a172c0010d1a309c17289b313ce26844bb8875115223a464689dd13ea27f46c488b1169e0bec1f383e5158e2c8c7048cc088770d6c21d42fd85fa043c514443b821a373403585410ce60c2621b811085fb193410887c1086e179217dcb4f07ce1f6c402882915d214f41a3872f182e1c8a172c6af134622b4476897913be27dc18385e90d7e20743f38b6f0b3617345444001800a0004373866c80031a340008295928a1abc4a340018d1a0a544d989fd13a2279c4d0897713ba362447488a910ea196c15b8343145e0b943ed88290aa6070c29e86cb0c6a1cbc3da848b18f21ee45068cef00022e52172cb6f164e2b1c5188c8315d612dc0e38ce4852b1a34357865b13d225e44ef89a313a60c1c47688ad10f226d415b8c010b2e0b943ed881d03861afc18482fb0be61c8c291872f038e0cfc5758777151e111c14a42fb945e154c22287b708be11745a742e59346300447688ad16de1db460182518b960a52126c06b021a13b422688c703b6145c179812d130e093421d8015042d093621b821300c9046626985bd0d59025e37984d309361ab45c88c3e800b00cc4ae8c35000a00cc26f895c800b00cc4ae80051869001e0d48bb502c5001601980071286345c4fc8097000a04644f6416383f607dc12881d2812f00cc0038943133e345c4fc8d2b139e26c44ed89ed14820934291852712ea27cc4ae89e5114a23944388097124e373c3d087770ef60bf417d8a6d142e2eec59687251bdd025e4ba895d067227cc4f288a511ca21c432f82b505a224240af8afd01820b943bb877b0efa2c9c04b809d14da285c3a6878f177612ec1ba83e504de058a32fc7830d863012172c15f057e2bf439d865e849b00cc4ed89b1000e250c4ae8d1713f234ac4f989cf13da25d4126892712ba267c4ba8aa912120b444f280051ad5093619c89e5114a23941388dcf0f4220540df877b05ca18bc1264d6b92ba25d4554890913e6333c4c588a511ca21c46b58045012612a43dc8a6d14ae2b0c3ec84b9096e297c06481c30aa603141ec83e50902121c0b1841d0bda0eac3824d6b9a021b0c1524d2b8db6389a68bc0331bc501ee495890d1b5e06fc16080c100f534166c189f68c43218c67e8620962f0bfc3598df095532c3458b8afc902b09c453782bd0ef61df45938757142e1d343c78a5f102a2bc455448cf8bce1a0a26fc4df119d33be5068ac319062bac25b8ce5838a1eea659c2d90b921ab2654cb0512192f860b784d71899211626985bd18e907965f089de835b134c37985c30d5a126c422868b0b0e003411881e503590b7e16f86ac9933134c24d854718fb011c61f46f985b21be42a34c75812a1ab2422c6f30b86126c4224be384fe2f8a040c68901021a0a62cc2db09b22fea622cae712192ff6005800f17f930de3e583e31b8d1aee35d8a009827379442d414389b201142e4846f0a96))))) (q (q (q (ReplayFast.packedGroup 6 0x3814332827112550276011800310522074000809d0082296c62e898f0bce16f405e409d8036000c4148023000202244148a5b125609c44568879131e0adc40287db0f1e2c243328137121a057c0708ca7013904de40282710cca2c242f3878f056e2bc42de80d70b0a0eac3c18137043615440708377060a1fea09bc80504e219942438a81037e0adc45884a70f721efc52b8a0d0eae04ec58d82b1181a01d200dc68d0035038619f826906e9006e00d80031052036e52d8946817b0c1c2c384650b0902265f589f71b0a2ac4365401b8002008c0018829100a006c34680891ba21ee2044c74b1c0a23b445683e307f60adc55c87f10fee1fe45478a630e9a1dfc6208ae31906148c025865b17d601041838c01088e32ea025c8ed115a21e44fb8ad301b5006e01180010b7e000c414881d00361a3404487c30ee6296c4c7804b00820c1c62e8b431975012e5f5804b13e102260008023000620a400d868d14b616fc4c784d9011227f45f5819081131af425383ab011101064fe8d891665006e0ea868d026e027c162815f03721ee43e18a5715861d043b9813b187a006c0aa80e1017a010438e87030b2a05e459741b995ce04de52d890c800700045b78b27158e2c8c001896b117a2124497868d12f214945a58ae3096e0f6409b891303720ae406381bf018a0ab41a587ba826f258c06088f709b2313c1d58dd28007000409b868d0006251c32d8b231bd22b1c49c852515c624c42de84b707b22d2c05d853f05ba011426c8b83189e10840bb83cb00da12820c8cc39008a313c211846d15aa1282001c0030273285400240758e3a1c8c015819103b9000e5918ab90002008c09b8b2316362b1c61e8b6f14fe15cc2538a310276000c03a813880071c0c3ce800306e6121c5a3880a82770f942c9413996462b1c5938c830b26165452f83e5140904de000868d0276008c3468ac7164e2dbc0008a7f037a04e45638b27026d06f65b786bd094e0eac6b88cff02ff16dc612415b82120bd209dc941128e2fac679413997d623844fb8d850b9504de47489fd1b12172a044c5bf09b22e3c02286ff084619dc2c24023800226640118089105204e44b2899514b604da044c001004602244cc81398c5604de34689a2818705fc0e9408993321a344d18b2712ca24cc044891705860f1c5a4408980022664011868d134637ac4bd87870cb60224025899a81132654292896511f2057c2aa871b0fad009636c837e804726745f589a10d1a2dc2000c0010d1a008c45b8883108224f449a8939125e24ec4a08947182214945a780250fb6032417d402587ca0f9c42088b70049008e000868d0046277c4ea896d1af208140448829166502264d488d510c217344ea40238a82000434682e50d7a0014171802312de259c4bc896b1092222445e897317f2149409d8913032a030c3ed880510522ba4365815b0bda0224050874b0aaa1f0c08d8224811306542928b4f07ca0f9c392872b0e461e14188808914021a840de82450fe21fe43948a8f182a1c0a044c139026e2d2c3e587cf142e0224649415b9592198433187e30fd609041368ac314ee2d2c3a581390ff5030e2928b4f07ca0f9c3f38b6f158e2c8c5d08be517a61d2c5a586a103721c9c50080c30e1504ee011896712de00044b9854112d61a344bc8bf90a4a2d3c1f283e70cf222f442482e50d7a001417181d502761f6c402882915d21b2c4b8804b11ee027c0ad82210cc617b4395878506222c12110c24104421c220adc15b0aa908860cb8ba104421fb4112c773053504ee45e8849004b2b1c5918e091695008e2a080010d1a009442a88c9112626ac4d389b5135e18ac011848918aa17ac09d87db100a1994112852b0a5219145694225905220143ed836d0ab104ee1db80bf96de129a011c001004a26bc4d5868d136a18ac2a082e50046328448c4023934e26d44be80bf1052089429481d5100a1f6c3c789af135618ac44988c9044e0574182855b090208c447d82c5004604ea118c5c9008a13643684227934e26d4294852b135e26ac3158be71126232442a8ad30cca198c2a885ed1bb61fec025834511f60b141ba4225935e26ac58f89b4817f26bc46488550fce1d543b68ba1017e2464161819504e22f940ee829d0e4a1c7c597802a817f26ac4da89af16462a640da897d0b9202fc02282dd03ee07e41188782817f122c47d40258a82000434682e5044a0094432889d139227a429288b1044e248413880bf04921f6c402834715d22bfc3198631080109261db8195191d02fe4908271032a0b0c4f485251162236444e886504921e3c3ed8ae9068e18cc31884010af21f8c3f587ed158629dc39f875b0ee6077420c802b013e02fc1cd84ac8833248416188d9113a219438e871f0e5e1c940ab8303193510062f6865d0aae2f721a3c829100a09c429283470d96199458483450bda1fea124c271032a0b0c3f387550eda2f945b481dd013e00ac68a871e844f27244f485251162227443281d5044e122412487db100a20a4574855902ae0db4319863117ba09bc2f68afe86db1b2c1b6866484930edc3f38b6f0f522b1c57784ab080a30b404c803f0e3a1c0c0c78a50844f27244f48525130a27840258445120500960028a15044a150434682e5000a00bc0128419044e149431588b108021f6c46882fa844f) (q (ReplayFast.packedGroup 6 0xbcc0848acb0da6016a0a7c607178501d6357894712560ae409c8d27106a0cdc15687770ef629b450b84a7153a0eac2de8bd8809716fc00080050096084c0ce84db16ea2b2c6938cf48097001400086af10c604e4693883506a20d3c6a381d3086a012c28c84ed0212145a025c2d90b7e3414516890d00960114723401b8002218c4e88c8d13ea22a44748d8913fa21d44a28029003624a2014c2b9037e223c2ca8b51169e030406387f10fee1fe450b83e714da1f7c3ad882b0e962ba4642872f00ea09b4391401b8002218c6c489fd000a16fc00d8acb0c0e0c5c41a83370d9620a4096812916de2b1c7118ced00ed006e2c381a70272349c02d8835173e04241a88ccb086a00a427640018d1a006c00089ac804706a46c64001803626d4000800500463592012c3c5029e225a011ce3b004606e40118e3b0381006e3468001004a38ec00d8d72804b1a3400d8d73004a0014000831f002213fc3c1819f17ed009600d80251ae502a62928190804b0014000831f003600940878c91039e2e6411581bd0d8d00960028001063e006c01280a913360614086810917ee061c32a81af103208e419b83630d8e019c27582250d3e21dc049821d0a4a27c2112c9c908ce273210ec4a9158a1ee43df83d914ce290c1d483ab032215ec4ef41919b761b2a0c2c1cf05e6016402a865504f502a6002831f0322363200dc0050002006c099868d015104ce10982451ac218f4006810d05e6180418e40418d5e0102054c001003638ec0128005048a0904099810f043a06140368249049a02a4113869f044a1a8c70a82891535089e122821d00da043c124824d0152024c5e08059085e358c27686290a3209a414d413384820014000801b048a38ec0128d11086e089c03681db022206bc14485190266375418e8d6308ae18a441b83d907ee170c54d869f10ee024c562829b933225944d18ca1122d090600280010036091471d82d30b4a0904087821d00da09240ee824d1b1a2f04049812b085e358c27686290a321e1c134c4a90f72299c56180410d5e36ba10ec10f06c6002c177872d04390776087806d049209341508c9102660772126c10f012222844c34249814a032c0484241800a000400d82451c76090468842458c7e08446b04241886e000400d8e3b000a089c03681110a3204cc18e8a3b08ae18a441b83d907ee050c25b8ac70fb620a40208c530aaa1abc4bc815f121901060208976844f003c1b18e2b00ae225a00dc68d00350896087831d053e10bc04888a109d9061632a81af046e324200dc025000a000400d8213044a136c0c2822703a2097412f8a0e844f1cb46c64225800a0004012801b0382066c0cf8e011abd08166f889fc8383084c008831f103234bc17981090c162fdc3698d5e8037001400081b90036081415182a905aa047c17982ef041608441b181c100da019432b80a9044328ec02d4205863a0c6c21781c11a22043c70084ed005237ca00dc005040a06bc32a8239046e006a102c00505a606940e08d111c0224b40ee80290a9637cc099842f06390776087849f09da0ba42178a068383380421b84e11b462b5c66841b9863e34040dc81bd8d3e0a8a0dcc191035e08e43698b9a832306943c140258d1a00920bcc611167d04ee02b80550c45022618e805b0212073a012c089000a00040128d7281b720a45638b88811300140008025011216dc06f817f0bfa0aac2c381a30356115c44b831d00b6053c1b1813300ca02a44c340898002001409b80250272225c19b808902760ad450a80db12de27a43cc890281b7036c4bc81558d5e25da06dc0db13ee243449580c1037e307c54582b282770c745e082a50356312a044c2d5011104e6303842f1b4637cc56b8bf109da043c6fa41378b7e0b4c51240db8a4a2c5405ec6af1215022618e8bc1054a06ac056805a809716f45c6402591a60c7c01280230d8213f427f8783080e2fdc5e0810f19221aa454382030b5e1632011c605080e000e2c580170b0d00063468003136a35940018001000a2fac4d6860506fe1b0c3c1820b00370fd436984eb05e1000e0008023000624f4346896f000a27a400d8d8f0c522fac6dd86050bbe082c3c1401b93d227246c789e917d6278c29288b111b222744328a5b06860adc414882d105e2dbc3b68b27158e1f7c38c8c8315d60abc25b8ae9043e0314393801b03821c2c1ce84a68037219444e87fb0aa5000e0028a15000a0004001801b01121a34025409d8f56174c399404b8046001400080030036012c04e86af128e27dc2db80bd103a2dbc25383ab02fe35ca05ecc5d0bce02f204ec0050002000c00d8629191a27f46c485b713de2e8c0bf85fd01be0aac2c389ff0bbe332c1e8881b049a050c58e890a8097196c317862d0c5632344a38879115a23b4183804b16de1db4593874b094e0eac65d8c83030e28042c485bd0b7e263c49585311a29012e18388ed115a21e43ed881d0386317450082b70be217bc2cb872480372fac012804b13ee006c6dd404b804a2fac00d84a2800700040028003009602264bb86af0d1a25e2025cbeb12e2006e30280250b65000e09c868d000620a406d80010036008c0018829103a20143ed809d07f60f8c0448e0513fa24ac1838c5d058606fc0e185e70b32165c3f88b5114da02f429185310b6e012a044c0890912) (ReplayFast.packedGroup 6 0x17147208b0b02a20d8c13c84f5051e0a0c5d9822f00520bb20a8c1c1000201b40a88659021a171458586f309ea0a3c1418683045e00a41794151800207040a88337021a01b437985c51c822c2c1478283041636cc179856505ee1ab40b28095812a251a0b2c6af136626844a28a331215054608686f30b8a390458580d1893e03440a8816518d5001e00081c10de616dc0bf85350a72001c14e829f04da093c605825304b22a8434186130ba1093e1278109023e187c4a9805b093220f4550424f85de0bd418e824f154109b629c85b70de60b7c2af826d18160a861298688853b001c000817f0a7214d40e085b70de639147218dab04da302c129855d0d1109b6585826d0212213c09e8cb684db13d4635400783820004585817f0de616dc7208043000e14e429a827904da2c2c6b9429b934626d4654894684db17f4155417f838216dc00086f304da05fc037836309ea0a3c30f8bb3049308a411982ec82ff00040e0826d02fe2c2c14d829d09e213d41478b0304910a7e40788130fa61ec43e6882102910a7614e85b716161bcc13c82df1c7e042430f884f027a206c17685651a910a7602485b716161bcc26b8e451c7e04240478b8b109e03dc09e881b05da302c1b182530ad61a2214dc0010b6e1bcc7208043000e09e413f8aa109ea09fc2db861f00b62f8c0d386a503e909e64078ccb10262ff46a38c9d0f9905fe0bf85fd18362b42136c5b70002043471f41c1838200ca134c279080509565e582db02de135c62685bf0091093616d8be0824b04941cc42258dee0b6c3ff41c18002089428c84f303820004279828f044a13d42738d730463082c56585e283831e1c0e086af13d226d44c789f713be2b8c6438ae4844f1ba45b04225800213cc6b98225000213cc1268787038213c41478d2704620d441a78d670f0e1b4c1138e2e84630a3c70a8b790461089e2f38629044d09360008225048304e427a828f1596082c36983f509d60baa112c00109e608941208787038235c4278828f0416093460583630da608742ea887e849b20d45ce872d09d6178a120c00109e608941208d72849306ac13d4241800209041b18e351b3d090609c8001093e20d444b823b1a2237340848acb027a2ec211dc437051e1cb41fa42278d5e089a11ac5e915b908c6688843709e20f5c43f88371c6e0fda113c9e9136a263c3de89de844b0004279810d09e20a3c5ce8d73043b1b4c105820f8e5a0bca0eec589047216120e0ce3313cd06f60dc810d093e373403241b980d601b4184419188b6188a0c2c1d303f105e6084817399ee0bca0a7c9e7128a25dc65c892882871a2c34082550511037e17186af01b726844ee898d076e362a054c2f71a990226210841f08a2128203dc9491942244203acd6d0d6e2eb436540078b7e0b4c003404b809620a45918dbb00e901de15b82bd121d01d62c989e0809737dc0c840018d220002014c23b06690006346801b136a00046b28cfd1359006e346801a804b1954176401b8002009442b878700520004167800506260a9401286f515b62a4c00d8857009601d4179811f18b201ec4eb86cd00ed01d65d5865480970b3c1898a9310ae04cc03a807b009606bc30186af1b2d01ee4ee86cd131901d61678313054a2a4c62c811f05e6012c32a40298d1a0004012885710fa009400088570f0e001450a80250036000442b800505c600a4025807500f614944a3892b032a0ae448e8ae118b2243203dca2f009601dc62c86af00f501de357898e8097215c37a82870b8a0b645d740298dea25144ee8d89009631644c68077076e1f1c6c58b510fca0a1c2e28629119e15da012c68d00520004310887d0036000401486210f0e0b3c0028313054a024c5498187004a12a43df8a4300ea2a2467f40758d5e277a012c0010052188400d8787059e001418982a5152627744fe8d89191a33c403a80250caa24a417681bf066e2c9203ac11f121628245868337158e381a014c68d0051012e516890a805300a46b98029139600a44cd8001000a226c3c182350052006c025894713be036403a82b505b20b6c4958cc5121901d6375889b0f0608d418c822f192208e41c8839906a20d3c06a81731a8e13645c786ad1b322dcc20a84748097012c2ec833705b6149406d80a880971bac18c839107320cdc0a98525152a02a2014c68d0036000467e8c270f0e00a400282e30d5e251c4f489df1b9221e445688ed13ee03642f48025121a027c15d8a2d15ce1c1460085230a4e1efc1dc830f061a08fc398402980361e1c61389e7128a277443a89fd1b1223a445489f5191a333c4c68a2d121600a449480258286335c118401b80020014431801b15260c4c16781a30356012c2db86f50d1a2b6c01281cf0112043c3088ad50b0a1a041e280690cb100960d581a301be05fc2fe802500ea1abc3f081dd041d01d640681dd1995012e346800110c6001400d8a9303560b3c18982a51ae604e4625401b8d1a000400d8863000a35cc2db886301be05fc2fe82ab0b0e012c721881b18b205e41e18d271922053c0c28bfd00ea20420c2c5fd0b0e061c357894712562f7c486414f9996203403ac35115bd012e37a85b7050e103c5eb868a80371a3400088631ae61a3400088630f0e0004431887d0036001400086af128e012c49581bf00ea084c0a78d27106a))) (q (ReplayFast.packedGroup 6 0xa4012809f09e635ca04fc001044e037c06e84f1063a189c02a8e15049d009604f8029000202dc01284f1063902de014800109e635cc09c8896813f00a4000800709a6172416986ad026e1ba404f8d7301ba02dc130825304ba09640f985e5034a10bc31340b786c6043410e828e813f00a40008007013e172426982d30d5a1ba46b9409f800213c444b402985c6001c00080290292036c05b809f09e6053c0688dc8813f0004003802901b602dc0a482e3044e027a06dc029066e000427980db0d5e05420a7c9e713fa053c4948c8d150a1dea0a4c00109e605246b94151934626d44bc8947121a0c1c5194149800200a406fce3501bb1b4c14740db936625144858ba90eee29b471140b789a6011416e8e2d06c601bc05b40d1910e36ec35789dd13ea25dc4a2859b125100a6014800109e61e1c068897913fa251c48687ad09890346000802909e6359435789771216388c5ad8650816f134c2e480451c820b7461f856f189901de24783eb03c61bf2014c02905c6001c00084f300ee027e6e5820480ef00042e4804507463902014c001000e134c2de80770052011c16f809f00de15a461f409f805201dc00084f3000e16f404f81d101a209e429a849f016d027e03b800109e6027a014c00109e6001c0148d730422036c06e8aab00cd03761e18e3509c1036e4578a4e8053001c000807709e616f404f80d104f214d424f80db01ba067409d80290b122e141e58dff00b5037647380da805304ec01440db88ea0f0c03440d189e614e408680d0813f027c06d8278813f14e40de4077800213cc00385bd00ee037404f810f01bd027e0a4820d05da0bd404f81090052161a0a4cbd90786019a06ec5bd09e606e40e88d670a6a127c05b84f30272359c41a8535086a08ec396849f1be9036e21a84f504620a3a05bc0db01ba04d41e183cb0b0602dc0344135996e162206eccb70b0d036e06d85890b0a04ec09e40db87860f2c034809f0b0e02de6ff8622813f206c0ad813c80ef16f400084d3008a390416e86e900ee01ac6268563093e03546cc4077851a074c0ce8b85107607ea003c03300020704003809f15260c4c16782a5016e036c021811f05e619542e2807681b72f2c11285c5009102de54981ab051d027e00381c10002036c19b8351069e027c0a88049048a0a7413f80b70c7a19bc13d40b7927e26b46668904813f000437985b704aa010c03b809f016e04cc5d9409f97fa1f3440987d30f6204d40a480c1013e0aec01e81bf01b9036e0e080011616059413680da82cb07040008b0b01b6001c0b68151009209140b2817f053a18f449142859352260c4ea8c51123d05b600086f30b6e2f2c02180771c86196405b8aa11766349c0b6861e81b70704000800701b6054402481f5048a248a13fc991133225ec546899684f7124c624828e848b19f429c824c83eb13c466c41658a6a14e414e41518de6171437c8e410085036e00086f30b6e2f2c021807701b612646938133196e2f3a099c613051d036e34480b7850a0a3a03bc6f305b215b42a340078002070403b8007161609146b9402585de0bb4084810f0caa2fda003c151000e07040008b0b02ca02dc03b80db02660d8c24f84f109ea0c74012827a826719a400b806d07ee196409984f1106e0c740328e15051d036e00081c1000e054403b8b0b02ca02dc06d8499092607d41b1800b001e003444b87d483eb0c7408682f309ea0a3c32a820b16062fda06dcb0b0de6036c0fa8363093e092434384f109ea0a3c127c23904f507d6379806d037205042b884f109ea0a3c26b86ab160609ec0cf8e168373043406fcc61051d036e09984f10cde0c7444b868718360d8c1448e1500c901de00081c11616001c0a882e301b6037c4d1898f12f2277c4a3892b060e01dc59041658a6a14e46b340b782a2070400086f302ca02dc1b1806d021a07d432c81b902660194278828f063a38520facd4509320c741798ceb045e0a3a05bc00103821bcc0b28e4502a2001c585849f049207d40bf829f176618f4477828f016e254a0fac8070d060c7444b862511de08e45fb416582a207040008b0b0de609fc16f826302ca0d8c036810d09da0a3c2b28d451b6619642ed823305e5059624f824902ca18a40bf81f5049e2eca14ec7cd02921e6c3e98bfd075e04d213fc15103820004585800705c61bcc26b86ad01b6096e357809484930924144424f851e1cb469d41f58292203c65087b082ff01b40de865882cb3514403868309262e740868109001e003446b87d482a307040008b0b0de61714720804302a214d429c8d6704fe059416986ad03f2157c12f868882cb07040008b0b0de6171472081510a3214d429c8d6704fe010c003817f066e302c6ae825917c6201c0fa823900b6042417982f702ca0a6a0bfcb0b0de609fc2e2817f17c6201c1278c6b05ea084447741518002070437985c51c82010c0a8827f04b60b4c6c981fa84b707040a8827f00d6000437985c51c82010c12d8c0b1aba2f8c0fa8239051d096e0e0815100021bcc2e28e4100862c2c12d426d8c7e35ca12dc27f0b8a05fc5f18807173a093e084805b0052336a0bfc06b00de096c35282f505da07d4084813c82a300040e086f30b8a3904585815105a61ab40bf8363093e364c43d417f80da0a3c2b282831b65054600081c10de6) (q (ReplayFast.packedGroup 6 0x66c02d8035077e10b425f42e7959a0d941f8831305e6082c109805b006a0efc371411185ae02b40b48ba6811f369c1d4844908d610f2029c01901ce1724065808b0d2a340a00cc0e5003202c425984571bbd006606580e70b92022c07280bb05ae011400c8c4d02a605bc0718a5503de27044d8851b1626014a045c00500f1006607385c9011e032c07282d7008a01b4035814b02ce05345d380ad06220164045840b07f20e9c22d801914561b946e24019802a00640888a870a1d006600c850f06520e4c36f8d0d1b3a27ea045c14b06220b9c0458317877e0c5a173c14b06221704173831788a6106a173c015159d0a7e0cd83291ae9039e06580e505ae0114073806d019e059c7248cad053e0054664429f81ca0b5c0738167174e02b406780cb008a01b461f8163034a114c02d40e781ce032c07282d7008a02c405280ad01c60b9c045829f083e0fb406a42e7802a066c5da8833001a03541f88cc6853f022c1df8d2d00b60a0417340cb81ca0b5c02285b5039a032c56683f3053e029434b80d4819716d416b804519d20394065814b02ce01945d383ef015a108420f8451062334b4714805a839b073413e81f8861b0fcc184c48d08390ba66ad83cb14e1039616b80e5054a0ba400284d906520bea17ec00505f7270435889f885e30b5c52a42e981ca136416b8a551b890b9e0c282e580de01ac13e81f911c60e3a14fc2d7008a2e9c210841f02d2114412fcd2d1aaa016a0efcd651369039e02282d7054a039c0fc838714aa0c4c1c48b8f174e077c2648699000a22044fc41df85ae0a9402280e703f20e1c07a8389171e09f4153819b1bbe077c56680cb053e00d20efc3f30b4619244f640e785ae0a9c0cd82a50626377c52a804503be039c6768ba709aa097c34981cd0b3a16846ac82e505420d943298397091a1bec20e8459146d097e16b82a703360b9a073c2d7054e077c0cd82a51bbe01140b7816706f60e2c5c780e701f2132417481d300de097c34c80050a8a1b5a174c2d7054a295418986931bc20b12073c04501ce0ba40e685a10ca6123421042e983a601bc12f8807011213041fc801301a90b9e16b82a5064a0c4c607832714aa074c12f844f11450b9616b8045006a07f45c3838703f10b1616b8a55054a27f418988948543032c0b38b86853f0fbc6ac429d8b521612147c47108fa15c2146c5bd099a2212093c0b305aa134409380fc84c71a3c348826285130af40df8a4884ff2c444f485bd0b6e263c4fb869104f7153c4da8479163109e63e7877f14dd09b637486c704d3141c0c4425585a6025200dc9fb0a9e12d427c801a84a71a444da42518a9e12d4120c479162907862e789b4833b16ac0ce41659346375c4ef40058d1a001429b89ed02ca09044fc8de313da0bf40f0416580de192c0b284350c96001429b8a4d051e13b46348ddc848313cc002422782ce3872002c68d000908866ea8bf6841b0be417340058d2a001412041db94da2a3c12884a682cb10d471885e5041a004410a400593da0014113816504a60784325843509da076c084822084a72d843c186cf1735093e06183bc835306a416882a28063071c19f82ac805b00c401684bb1125001634688bf02ca12d4349800505fa27b211dccd30ff9089e0b282270476230a122c605086209da11dc23b05fa14ec120c1650d26001211dc165044e27b2118caa71269089e3498024844b27244c08ae3134d03ae1ca80eb072108761178684841b01b421a8cdc840b16a40ee41f585ae208a0f4c4430aa5078e1f783a8837b0e141c58c4c82cb1a343cb81bd0d1a0bf40b284f903c310ec1bc41c18dbe2aea0dec68d13d906e614181a503f506b614181fb04721a120cec2d1144905e6140838f03c208f200bc57f002d05d60b38b6a82b7056c626416d88c602220b5c30718ba0adc38941658c96353a0adc12902e9054657c819516a9052605384b2828336d465541398e5a08e455b413785a6325a09ac2af1516352a099c3e31a31046656289ac81bf114c25040dd8d1e009206dc9b5128e2ea448640d181e6011a05bcc451345027e10586030bbd025e2cf868480ef01bc036836280e3268c4c78947125624341d789de8067149452e8a5a804b1a3401240298de6171472040258d22001e0198001000e134c012807117f631642e1849b059e326429a8ce706fa00a2038c001004a1bdc00384d3196601c45498313059e2b6c69f811907320a9432a816f023e0bca038c001004a1bdc279800709a632cc171807106a20d3c03b8d670a6a123c2b8828f02de027c2f386d3110d01de1a783510dee134c431811900ee14d46b34077869e0d441be848f048236aa038c001004a1bdc00385d900e214d429c8d6700ee025c35186c509e2349a04bc6f709a632cc5e58c7c80ef12542b08d2704d205e402d4071804a000400385d9012e02dc30e8513093e13c46938b9d05da0434084807100b6104c7058d1100ee359a05bc00103ea009204fc0471b96279c4fa8d8b07561de204bc001004a001c014c4d30dee16f465984f11a4e2e7409a82ed02120f0c40d805b0b722ec2012c001000e134c01286f30b86126c356809f0052025c722853503d1027e04f8539028215c2014c001000e00942e180290b8605ac29a8539026606b204fcc0b05420d8a014ca6509e213a45ce40258002) (ReplayFast.packedGroup 6 0x52e485814b12ed058e07a89d312f227f44da890d12c2222c45c414b8f3227f20a4c6b511f904665bb89a282230bcc1768147181503d66368411175903c61a1896881db25e44a38c8913f9039e4f880e58d6a26f2071cbb9019f2ef44b040cd980a016a04bc09709a22c8c4bc80cd13ee1a3c2a389e9113e1a441f189b4819b27f44ef85e9012e0fec59187e70d1e27a45448577030e0eac05f86b312c2340c68d8d71019a1f846ff8691036a2a72066c837160e31a205fc4d1029102e62f58ca281471a3c01289c4812f268c1fd8165017d023e3068a2a80ff17742ef82130422082c40d828b1096161c22583cf1a4e016c34d8aae80f31e94561826a80a70f741f08a02806f1b1c1908a2a806b1cb469a4019808a0b5c0e68035099e135400c4035884238b41f78d42803300dc02282d7039a006403c807f0ca6059c01a8281077a08dc1cc4035803201e402282d7039a01fc3298351042a0d5c01a85a10b3a08ec029407f83f207dc14081b280f31a4c0748037171e291c022808f05ae07341b28167029603d403280a300b60f2c14e8acb1b5100de01a804505ae073400c8381070607e41de86531c5a052c1ab84d909aa133c07a86fb00f206cc03f803703fa023e1f783c3083901fe02d8619167d01e602a81a70172344c2d0841c806b011416b81cd00320a1c2d883bd0ca6059c01a8055047208ac11b81a702f20e64716814b06a21bbc26780f50172344c03c859f081206b203cc41d0ce2369201ac04500320a1c16b85b1077a072c01a816700b606cc01b81fd07de0f0c20e8079044e0e640a5812b01e901e633b829c806f0b5c05182a0806b015c02c849703660f2c30f80970839006616b8045003201e404785b5039a33a4066805b006a0a1c2d883bd00fe194c0b380f5014a00dc1f781fc80ff125c186864108b21a1201ac035099e01fc03c80cd00b60064047804505ae16d40e684d5019e0294150800b05d22e1c1f9830d0476116407181f901ca0c4c60780e70bc2228a073c045011e16d416b81cd019e0294150800b00fe193c3248d910589039616b80cf014a0a92071c3870549033e03f8079019a016c04782d7008a16d467481cd01ca0c3406783ef01c503961df806901c5033e03f8079019a016c04782d7008a16d467481cd061a033c071c065101a319c0028d68819f00d4022808f0b6a133c26a8a710476078a03fc079019a016c04782d7008a16d4674845305e2029403f83ef077e1072066c08f0b6a038a047c079006a132426784d509b20b5c022808f019e033420b840d01ca097c02d80a501da0da414f8e250621039616b8a5506520b5c07680e504fa0e3c1308259069e0d544298da881cb029414f807f01da022c19482d701ca0a8c073806d0cae079c1c783511b52182c075c42d0bb90396052829f00fe03b419482d7001e10a407881e7071e0cdc052807f001e024c19482d703ce0e6436f854308f20d9423f83610c5212a43dc8a670d9627ea066c08f065201e401a84c9099e136416b804501ca0a0413e805b05e20294076829f00fe033434c80e78dbe0d5c1c940e5811e0b5c52a83bd03360b5c02281f9011e0ca401a80ed05ca074a067c079006a133c26a85c710ae21bc2fb84530a2103361df800f07d60c22047c03509b2371401a84d905f901e600c82d7015a05a45c3403985ae011412781f8806f0b5c02281b900b60b5c0228287092e29e420e83bf006d00d600c82d7008a03e453e811103ea024c05880a502a6059c01a8079019a033c072803901d6023c000808b01cd03ae01c80cd003207d40b3804505ae03e405885b5033a07340078cc6811f023c073cc3f083e022422881b900b500e600c804505ae03e4052807903ea059c06680cf01ca00d40a980b10126044453e803907de039c075808f8b92023a075c01903ea011416b80f9014a29f408880b1006a01e40668167019e039401c83ef074e039c007827d07b2054c0498c3f02c607e40d286a504ae016c22a85e1011e1a3423c81190f0d039e000808b19aa30fa072c4c307da366a066c079003234f40728035008a0b5c00c80f9016229f4066800500023712072c111008a16d41f98421091a016c071c1a505020ef2066c06f003207d40b382d7008a03342e48b8f037a0e346978184819b00d400c81f502a6011416b80f90162024c53e808f83de267c4e089b10952146c3884079806a011403c846f0b6a172404582fa80f300640fa8167008a0b5c07c80a514fa023c0678643008a0b5c00c81f502ce033c53e808f022201e406640cf8336072400640cd806a011416b801901f20294058880d0d2e03342e4808b18c903367248cc680f3023c00a86970d2a1a442a4807902c635646ab408f8a8a00142a54035806a006402282d701f202940588111053e01fc0fa816707d6003c194808f06aa0e0c1a780cb957a36a2047c01903ea011416b80f9014a02c4088829f00fe059c1f5800f04fa0fb41f7832901d61b7c375869880a717946d44035808a0b5c00c80f9014a02c4088829f00fe0ca418b805b034a35d200cc2d7008a039406580e70b8217240458019059a0334088805306520a7c01a83ed14aa0a8c07181a503ce016c1c783bf019e023c20d41f188b61442067c019019e033406580e70b92022c072811102260b5c022869505ce09f412e81f106d2)))) (q (q (ReplayFast.packedGroup 6 0x117426f87a307d102b61a180ac81ff209c056c0ad0d1e26ea02ac0dd034a143c37386d9143a11e402a87c70fb2348425c85550176054c5c186b50205015606e850f034a1b6469080dd0226069428786d900aa1ad44bc405585c603740d2850f0dce1b6450e8a6d094e0eac3a58a3114fe1d8423c86c30d82004435a88ed13ee27c412c830304c2139407f8217038604043a3870f087e2eec28889df00aa212a0e1c1e11682070a130c441073e1c8c3d78425090611845ae8ce284b323b445682b714da12a454781db1976277c0c385bf04ed069606e850f0022069412c85c50d22099414e89a704c22e3c3478981139228bc14f89c6853b099408981a504b21a442e2829d01ba143c00882c5059624d460388fa859703742878011059623cc3cc845e859703742878a2d11fa1ad405b8c7509ba24142ff863b0d8e1a0424b8d24858b259c4978a2d11ed0a7613280dd0a1e069412c86910b8a2e3c347868d053a263c4da89e9145e277c150c0d313e10a7635a897f134a26ec51789b901a626f2132c0dd13261a3435a89a284b309640d280dd0a1e1a3c1328b8f0d220a74150897f0d6a1a344c742a185420b141db84a70f7229b456187d905962b8c4dd8c7313c50b2e59589ae858b26a44ec8b1913a90a862df868d01a6039a14ec9c9134e260451789c7053a272a132c69104c90a7e06989ca853b16fc465426584b2069408980dd0a1e0044130826511e623f435a868d016d0a2e536827d0952179c5ac81da84ff1ddc3e38843172909f63f28a6d05c109961328935180e259a132ca2d162a24ba130c93911fe269a12fc6b5126e25a44db8c0711f909761ad8359001d096634780dd034a044c4b28259133a2664348897b132626544c88c7316822b8a12cc995171e1a4412bc8f9162a26420d2c68d01ba095a089c0dd0a1e00441b082d906322dec375845b1a721a3c288833706a604a41cc8265050e044c0d289c5126e26dc12b89bf0c5602b44158b65185225fc3488b8f134a28b447e41a581ba143c3758b7b08b60c6469c8353034a095e3488478834b0d840d280d701ba143c00886eb0d1e2dec22d83191a720cdc1a982d90a2204a41cc82870226095c41480ad128e1a4405b425796de2b9c127c6b5128d069606e850f0dd62dec22d83191a720d4c0d286b5121906961b080dd0a1e1bac5bd845b063234e41a98b8f01ba06920f2c93115c624d20d2cb7b0d6a06940f2423b89f60092113c2ef0b72048c02d4221804a342a10bc21305e506be11c81ae819b0d44176406786a2003a032c06500cd01a616588f11a5a0332033c06900ce003a10acc2f0ab5030e2e284d10086030c0fc42078bce17a45bd89fc834b263c56e85e716f6340a05bc9b5016e28846d741818d6e1ae44da8005134905ce2e08aa282db142430c4115859e1bdc35640d38c0a032e2c284570e2d02ce4a5807b8d7225fa03ac5091579012e5dc809480171a34005858f1472016453584a100960a8c6028239008e1b1c34d8c3e8097163c51c805909422e443518c3e8017163c0698a39015629ac00880b3001634bc023819f05460b3c27c84b108f2012c34f86c68097163c2f3860d13e2012c5b3858f00ea36ec414882b00f62c9c5b2866119bd02ce2c780d3016629ac1e083eb1472032c1518c050472011c363869b083d032e1e080111722107c35480ca81a729ac00882a5055213e42598b91147214341e08b7d033e1aa4005816d00da045406940118d220042089c9e900471ad44dd4011811a004436c817300221ba436c808d08f2008c089820682e734844d24113943a044c58a890c82271e640a440ad8d961ad431589be80230044056808d89f20372008c31f0d8e116c0d1801101b22af402d8b99011a2df206cc0550fd102b618f86c708b6068c511822f1472016c110812d03021f42011c31f05aa294c15182a501ba02b405280d90456016c011845b0d8d008e18f82d5054a02941518a5301ba02b406c8181001608ac02d86e90dd61b64011869108f2044c03582170c1610b42ee862902e61b2c35a80f082e720a45b7831f05aa0a9452980dd0046024c1134113822605cc1b182ee801701a403380650015008e348802281b30c7c10a40238dd21b6416a831f14a603744d186e7054a02940568093054611e44da823b004634bc0d287e100b61a3c34e80d9158a01141ec831684771b6437489d3063e0b5415280a5015a294c06e82a313e2182c511851108ae19542c285a704fd089e35a84a91325081e37586d912f2081c0e742159a522062103c6eb0db225e427c80dd039f1ad44b441a3863e1b1c53086190c36048c6ea81a3039d07f647e86b911e907de3028c22811f023c01b400f80160de2006c7c90b31002e346868f0f62351c2c7800f001a002c35786b5101a1e240fac4f9004907be28d8b1483cf134c2e183a083a71bbc5db41cb89a201145c782dd02b601b40358c3f0cfe29e4061c0c303f507266818d731a3618e404f414b829626ca0dec6b513bd06ce35a898e835b115c1548dd5096214420cec691179605bc33e824d00da081a0b8cc3f00da11bc2b8812902e105e6396812f02f10616396812f0b1605e622b83a5095e016a0a8c6f509a20b6c3488c590d1e1ab42a389b5131e27a42db892b07c605444ef414d919a001447640fb829a03ea0b3c0dd1a05) (q (ReplayFast.packedGroup 6 0x1f41cc40878d1a00042e18257010e06cc4bf408781c6059400882570002170c2d68691065e11e40438a3f0f722b0c35b88b482cb095c06581bc81c7095c03d869108f22c2c07140fd9372246c4dd89c512d224dc0df82bd01fa2d22092c2cf06520494363414392ce26a44be89191356253c53780fd10e624d2016c07b10ce1a3403d8257042e00b4039c32b028500b606580010b5a170c12b81e10d1a01ec10b807303a61714016407380e62ee44c78087936a28bc4f44073810e268a016c02d122e2f244cc402d805a29b42538bb902c900b63d387c700e608940f2802d057228d456c82ad055e21944c289e90b9e0f7c25b81bb036e03141ed421784ae00042e185c501962dec2ff867510ba0b6c11941d383c201ec00085c30b5a17143bb877d0fca1d340e98b7b0bce2b240f241d380021df43a685ad0d1a01ec12b85c30b8a032c0a181d305ee22d435b821683cb245448c8ae31241078603d80cb1276078434689de83c3032c00085ad13aa171448f82b9037e07841568337069217644aa41e1819600042d689d503c2271c12b89b90b86260c3be874d04d62fd20ecc6b5123501ee348807a81fb1dec50b87570eee1f940df8af9032a07641fe857a80f7095c00085c300f60914059807b048a00042d685c5019603f448f8955135225b45d289d481fb01ec12280010b5a171407e894f126a259c48c8c13135503f603d8245000216b412b80fd04be255a07ec0010b8a095c03d824501fa0f8c57c811d92361ae448840fd8fee1d34571407b800216b42e185c500f626444bd8917133230dc6de407b8dce01ec00085c305c6095c12780d70b5a1714065865b0d7a0794446884d130624c448a88c112c6261415c81bf023a0ee407e876f0ee2290c3ab8a771592091c3a585f881fb0ee40ca806317de0a6414580990ea603f20f2c0010b8616b42e280cb03ca38843e58a170509079603d80010b860b8c2d685c50d7a0edc25387b90f7e2b0c3d5802d00e608c457181e5023a2462118c001076e16b42e2893d17a2248203dc257000216b42e185c50196096403d894d129e252c517895680f7236c03d825904be28bc118896684bf1ae44dd4259923e25544b68e2104f2275212bc0010b5a07d2127c0010b8a16b42e180cb0d1a098c12082450a0612f2120c6b5048109163738d1c848326e44bf891b126e23f41d789928123024403240018d1a00042ff86170f06039a119c0e500e1050e475895880031a3437386c7000201644ad850709fa142c22981430022033c00884fd1771050e37386910d1a11e417b80cb02862dec14382279772085e4ef89a30536316448e4143825e050c02a833280031a3437386c7025e016c0c48d2504661a2c00084f30aca085a10fc9ab0a5e26ea000c6e70d1a39340008511099a085e02586ac80031a3c27c80008197183c2db86e7019506f60de89b8841f116c3968226835b307412281ac83e307c436341778dd60ca40bb8abc83c30cac4eb41c380ea1cb4136415b8dd23902090c12102b50696374826d02da0cc430c4125865221bc33a812505490616138828882db05b4363417f8bfa2f3a0bbc2cf0a65056e3028a61025e016c11b81851761051e0a380dd087211dc02a8580828f178c418805510350486226845703ed046e13589948233132c3798c74822718f431f800e81fb1c9c6048a1081f3277c4f4892b016f0ae405b40af8bfe18fc2eb863d0c76003c0a3872d015e27f407c82f306bd03e61a88de0816f2b243ba8a34815f18ec44a863f0bae18f40078147041d025e2ef84770bc502265448a9718bd01fe26882d5016203e202fc9a309a22f2c65a89d313ee1a3c348828d136a268c4c786bd06ce017c4f483e30912196c3d48ac707fe099c1d589c513e202fc68d80970c122fa427081a10fc1017e4d182db01ae263c4f4881d0fb60d9c244865b115a27c403f8691136a31cc595855b138a149c291815300be277c35989611a360c5471486090da5017e2f486bf1416046c02f407f93461a44024898f13e21af426882db0fb6122432d89b518e62cac2ad89c50a32054c07e8b3b015e36dc3598dc9189a2b2c03f806b06a205fa036cc8b12f1006e012827a8027172404489470226004c4d18691099a31d437386eb02321a3c00d804502b601b4056401b8026268c26685c90d1e02244a38c750dd625e434889b50226274c486801b016d04660448094816f274c12089b48027095425280dd094a1a442e48089128e044c23c801312f21bac5c780b681131724169801112c2046434786ad099a022208cc6910dd21b9c08c89a30d1e13344f486c30015046600889610d1e1294044c025177d004e25283670d1e1a444da85c9128e044c4e98119171e1b9c15b8013017612e43e387cf158e1dfc3ed89f1055e15541b582588027136402285c91b322e0c009817700da0fe40444119894a3762089c6e909a631d2081c26900e903fe0088d0280ab1a4406e850f034a1b64089801108f201546ec80ff12ca095c4ca40ff88f2097a02ac0dd0a1e069436c801100aa093c49b40df85e60bb40a38362815b037c61f405581ba143c0d286d90232037408981a50a1e1b9c36c8a1d08f2015442c88cd12d226fc4d289c5056e22c41a180ff14da2a3c25380ad105220b44178b27158e1f7c38c84b702422cac5748553043e) (ReplayFast.packedGroup 6 0xf44fb8001046500f601e89df012a27c4025824081a3132c06a40cd81761a3c4f440bb826626d204ac9f1007a277c0b3804b8dd21bb4073403d93e200544c7892b0092153c43c88ad007a27f43748247065601d40e181fd12f20bdc4a38271032a0b0c42d876f0ed22a3c5218757141a1e043c681590592075c48684d70d2203d44da8ce1036e06ec1b780bb018a054c07b87030e1a04ac3a4875f066604c410d811703fe083201ec6bd0242340a00ac68f002a1ba40258d02802b00f400a85c313e202544a381c301a237041678a930626050c32a81b105e603340b7811f09de2ab2068c0150b8627dc01e89df012a251c4f881c313fa24ac34789e9037e25e417f82bd0112061c3518bc10a0208ca04ac0150b8627c401e868f012a03440fa824701b32efc0fe4095802a170c4f8832b13ee00f44ef868f125627f418080d8802b1a3c4f484d3002a04545e58095128d00f626985bd007a211412b8014807b16f434789e912561bdc379897913ee27c4138813f0b0a085c2c383ab1346061c15e81bf007903464bc89f713fa24ac66189de812b2434023892b0b1e025417180d101b2170c379811903ce21144d183d914b2277a06cc9fd052227c46e4813f0b7a2a8c11940d1848e27c204ac1fd052220fa01bc9f10d1a2efc68181e50dd2046a00ac4d30d1a1ab400a806b006e09b40fe86b7012901ae3478181009713bc012401580d6005426986ad1c8a1a34347809500961abc0a7404b8486091c05e40158e5a011c025848f092a134c035868f05be1a44068841f07f20e9c00a81dd027e05b40c84015802a1cb434680d9035e016c154822f178e140c30e8825022208c2068c68f0e5a125434680ef01a2144c09f807507aa04e470040ef8e5a00541e183c101b206bc5e382a881a31a3c0688503034a2b3a068c48f092a0344146813f004a04ec28a40d18c3a38041ae84391049012e26981710d1e01ac05f8e4500961a34068814f017a04fc11882e31b0d0346025872d0a122af405e404b89a61ab412c804b0ae204a402d80d1084203bc239847b104a02f2025c4d30d5a03cc5c8868f09a61ab4346825b006e13cc025425b80d61a34269814f04b61ab2079c4d301e50966346850709e2340a079c46f01df134c3478691187d01ae03580010d1a059a035c25909a6170c37986ad093601ac25980ef102d01ae37985c30d221a3c12c84d30d5a126c34683c10792097c0f380f309de14142b8826100de01ac2a642619a8a0a3c21c8db30cb219ac11485e284bf118c037847b1a89096624d86f30b86134c0b8c0470d1e1a440b84257822a251a127c2f91521093664689e6848f1ba404742458d7a340a121c6b703f909062778d02846700946814231962e07f2113c62f0c6d089605e89ec844301a46ef812d0a2d087e41f81fc843318b432e8591186507f634781fc805715e40158b390fd9085e2de8aa283db18ac0f640fd89a232d201ac03501f907f6346889112be085c4a884f903f9085e35a896083fb00945dc8c7083db0b0c64f41e583ca257c6e080051101079668384f31771078623482430e5d074e598830b1a65072e100817c839331640e540418d9201020dec00509c106ce0e48dc0800f001400340ab99fa02f2032c0ab00c9041e08380648217042c03240a7814e0192052c0a500c9043e0878064833b270c36a890b0bea26ca0c0c68d1a0500f6253803d03ad00361f181bf001904fe34681278c0a03ec681412189de037207dc60901f6047668d80dc81f700146bb860513f1039e5208120817f1a3c05f811c81ab1a4416d816f049a03ec0ce40bf8d1a039c4fa86b119fe00144df407f81620b54024812700fe1a4440483cf14a62fcc153407f80fe0b542688b3b027e02fc26380d482cb0ae45ed414b837e0ae4621414386262ad456d8d3f073104965948a3480c70b0c031876b048d047601289bf0d6a1a344fb411b992a03f62868abc81cf27dc35a84f9137d02062e282d90a8e1bd414384cd018601bc04040e385a602c46d88219054d032e0a589d0817b02f4002808d1ae502f634680e681671ad44bf40878002340a03ec22113f901ee05e890c80e7192c326800e80e3041417a403d94ee1d62016c6050b0a09dc0f6844b00223082000c2570002170c01e8245016601cc01e80010b8a032c2e18049005a1a44404807b0b5a091412b86e702861a34067852f01f900f6039803d00e2095c00085c30b8a25ec4c9891712ca2db41f18af915da1fdc4a6874d1616046a039c03d00e2095c00085c30b8a1a44433897b1326245c4c883e315f21fdc3a6826b00e6265201ec071000216b44cc8867000216b434880e300e200042d68999005a095c2e185c50092032c404821f00f500b601686e710e600b4008807104ae237a016c0710002170c2d685c500fa00b4122897b122e266447c89331c1a0f1c163803d14f61a445c0402d84ae00042d68087127a1a44016821f01c71a344f440878002095c2e2811d0002170c12b80b30d22095c0fe81330302253a03ec0010b8616b42e280cb123e260c4ea89010d2204cc4d4407184ae021c0388073961601ca038c0e30d1a000404384a504ae171406586e700e21a4416d847900fa2dec36382f7044d01c606580010b86038c34685c5094a01c412b824081c7000404386e7024901f630a867510be))) (q (q (ReplayFast.packedGroup 6 0x5c4ef89a3131e004c005868f004a006c2e289f713e208d44fe8247019d006e4ef868f13d2005c0128691136a022c4d180130016006c01bc15b1a05006e4c783e3121a010c0608af30e2a33ec3e34017802600dc27780138d1e1a444f4801b00de27c400581d500da004c698898f002e26d41f189f713a612244bc88ad11da271423c803d04d62d3c0ab815f0f9618bc316809c80371a3c348800b13a601bc4fb801b131e004c03e406f800201b600b8d0e807b274c4e2847904d62d0401e40638026059a01dc8a510e2280a00bc00500c6277c005801713ee037427c8d1b09de27f44e985e90076038c26882dd0d1e251c4f4806d0fce1ea4591857715120eac0c384b3012605ac4bc82810d2226d401c8a9d131e06d424483e31aa501b6002806313be005c4fb800b01ba00ec34780e3128e134427c89fd0bd213bc68d821b09c605343ed8805103a31744bc828104a625e44f489d313ee002c0ea88ad096a00e44c78489014500e62e48045007201bc056403b800a005c4fb806313be037427c89fd0bd213bc4e98d1b043613dc00580bd03aa21e445684e3029a243434789e900760d9c16c82810d2226d40608095131e172411089470576026c3ed8805103a1afc6e1806d05ee082c66c80a305e60cdc24384eb01b61c9443f877b0eca18a411f82730cc5028e2a986610cce149c31781e11aa1026e3f38b2716fe2a2204ac489167a0f8c317862d0f8a149c397876304e62bfc4028ac715e500ee4ef89f7121a274c4fe897904a6057c15f85e90436002c45680c10282258409b894718ba05ac59b8135103a207c04d8483090e0d043f38b2716ca15f200bc0dd0d1e13ec00b80051a3613bc04580050002002c266854712f2274c14189fd0b8a1a444da81c9121a030415f814102be258409b8947026a0cdc63580b509660f0408781991bfe07ec0da803b15ea0ac200bc00500c627a40058d1b050613dc00089fd0b8a263c34889b5011602544a380a309a203f44bc82b71b8627c404f820b0c52044455c80170fe2024c54780ec814726d44868043057603040fc81b519022a7204ac5c501c6010c0dc408b84aa002a044c10f05e5018e044800500c5022600280890006069c68d80dd13f5022600589fa80ff04345224079890614742a94077886e078c0de406d861e1afa031c0fb13e1017e2d4808a809714840bd4017896605e41e940158d5e032a005c017001616f402f858700c60054008840701b10056495804b13ee005c00585bd13e2018c06986eb12f209c402f8587030e16141e183cb002a0a344a38147057202ea031c01700160a340b3405f8016049c4f8404b8002002c00b81670b7a0f3461280bc8017005c00589470d1e012c266805f12f2018c00085c313fa0c1c4ef89e91256065465e8d4d0ede0eac3ab8a170296227c01d83d9083d018e02f8979002e012c26689df0d1e27a4495800b128e27dc13880d080bf012c4f8805f1a6227f202fc0170016251c02584cd00be27dc34786b30699017e2e186f518e9012e3478025002a274c4d189e91256002c4a3809513fa00044fb82b9177e36dc0258979125609c44ef8947032a23b443c88ad1bfa06fc52583b903ae018c3a987590fca1f7c10c8ac8809700044fb868f0016251c4ef85d9040e0cdc07c400b8d1e1a44005404781fe07f2005c00b005a340c00880d8805b0b540128d1b01622b04529400b936a00b44bc892b057a27a40df89df002e00544e98879115a011c486815f0182012c012800b13fa058c02f89f700da120424b8491063a01dc19b8215056501de17682ef1a36080c086800e80db170c01284cd102e30fc21083c900de01dc23d831d0492037c10e8d1a80bf030415e81bf04e217a463d80891b4220043c581930c5e074a005c017099a00b44f480150002004400582f71bd9012e48689b512f209444e9402d8d2200b44f8817713fa22546fd8166805b26d416789df13d224ac00b8015121a0b0406081bf005a13345fd89f713e205dc4fe8d0b18f61f8c5448187054613dc696402d936a03040128479111d005e4c7892b002e243434880cc802f1a44495802d00fe251c15c8017000227f4025819502a225e465e876f142e06cc4f481bf1539012e4f8802d002e277c2db80fd12f201fc4a3892b0d2200044fe89b5131e1a3c2fe817f13d2061c40d81bf07c6012c65e4017802a00b403f894712560ae4268869113a6263c4da89f713e2122400b897904e21a3c4f481bf07c603444ef813f00be162c00183ab08f230aa02fc92b12f209c40c3881b03ae177c3aa8629100a01b200bc02d094a01fc4fb89f11a6227f46db82e3002e1a3c34d805f0699005e4f88015005a01fc4a3892b05721a446988db705c627f44e9898f13ee122426889b518ea1a3c4f4834d027e06fc1f180a30756005c1ff80791389028e259858b0126061c40d82990097177c3fa876e805b268c348801513a6263c4da804b13ee27c4244801b02ce00b44ef8bd50145006e00d89e8805b169c01640d1837e0ae40ca816517d902ee0fe80f5049d025606e8244809700040b3403d93a62acc4fb4015925600544c7804b0d1e27a401e807f121a1a4405d403d802a263c495803d13ee012c34789e9000227f40248947023216dc4ef81950d2226d41f180cd121a034444f89790fe22a3c65e404b8d1e) (ReplayFast.packedGroup 6 0x10d40214069886e010a02cc07f180100662da8018806f031c034402980b200da00ec01d0051008601080808177170407440558d6e020a000c00100a902e60008426801b000400640118002004201ec001007900960008024816f00046dc40b58002249a059c001139d02c60008870815f00044ba40ad80021c02055c00113e5029e000898a814700044d8409f8002267a04dc001128502560008908811700044f240658002276a031c0030c7617fc3c9806500c6217a032c08b00ca18ec0978bcc811717fc36d863b0d8e018c0c440038002000c17d406d8bbe01b42ee4087810e1abc00b4087800227e2002c005008501c603882b706ee0384181809c810707f44ae407b830e3072024c6db009101d60f483ba80df0bb41058a3880cb18ec2ff87931a4a0c8c22688a6807f00fc032871e80db08441058075001e10ac219806c80cf0d3c0334069818a01a2035c3410081004e2d48aa300d6181444284cd0d26004c681406b879a16a41028aa30f6616a4551860f1bf1015651c822d0a1a27b431d8852809300140d1831f0f2607c469b80951baa0b4432a4029813202840144047838234c427c8d08808700044e0403d93da1b7c55e8123007a0d4c177403d800a270435c895c807704b419882a4806f217c6bd4033816228e436182d11aa9008e11e8a38800700140018dc48023273c4d88d7d0a3600144e0400d8106249a005c6df06a601ba000c68d0006340c000868d0d22000c006847900161a3c05e872117721ad400889bb134a24dc4df80231a6200ca011c00100061a3400586b5137e2ee400889370d22269434789bb001a1c8405e847900661bac0118b7b006e01542f389b9016e246a019c62b10b225a407882b7166600cc41483e507ce2c9c03d4037919616fc07340238dd61a340058337069201bc0fe400d801a00ec19580bc801b1a34005809b00062ddc011800d00061a340058691006e25a44d280f100d61ba40218047126e07b448d8b8f11fa28cc17b803d0179011e346800b000601ac374808a806f1a3435a800a80530124003400d801a000c04d868d001600a40e78b770d1a002c00181490d1a002c1a18691000600dc1488abf1466067458e82f70a5e00f44de403780061a3400586b5126e1adc02340298d22000c3468d230015003634880030d1a002c691868d0016000c04d8b770d1a002c00180b3001a008c01480bf0d1a002c3158003006e1ad43b389b8806f1a3400185bf006d008e001868d00161a3c011400d80061a3400586910d1e021c006409d805a001a006c0bf004618ac0068343013900364b389691226258c297800c813b348c0ec862b037e0af4353832d024a2cca043c68d0006021a04dc5030077000c0c04025804a00ea017c02f004a089a048c02501710236017802504f90226012827e80a700bc0128052810300bc0128a1080ff009401781da80f700945ca4077804a1c22027c025009d01c6017802515a5007e0178025003d01a601287ba80cb00bc3834049805e1c0a020c02f004a280201cc02f004a1cca016c025005e1cba00dc0250e5500560128724800f0094391400382421a44347800700061a3400d84f9001600b400a4003811a00e400d869100061a340058041184e1bfc0aa81df171e1e6403d40418d1e1a4434680070006006c01c85c90016072400a403980361a4434780070d1a002c27c8e110d221a3c0038d1b017a1a3427c883f03fa082c11d801b0016235c04f80710556284c089811109d607440a2813d1bfe02440538014803702f4348868f000e000c27b801b01560a343468039107e07f4693807f106a0d3c0078435066e002c68d83f5052a179c35789e713ba02dc4944039803602ac348868f000e000c26684f7017a1a34005808119f2077c61385251a360a0401c807b0d6e07f4693807f106a0cdc1a78ba9001e2c9c718882918ed006e348868f000e13dc034868d0156000c05e8dc10d221a3c00384cd059e2fec1468313152606c432a8d1b09620bcc11c819f00ee043a001c0bd0d221a3c0038d1b003603ec001868d034e06ac11581a1046e284c044821e80371a4434780070d1a026c05e809d0c7a0fdc08e80590c06127400d83f50bc62d140fe8831030608b41148041009220fc40482a90e6a20dc03240418b8a1a2c34f81f28037026c05e809d022618a4046868d00161a4434785db0146006c35789e7136626343f9804081471a34121800a813b02f404d86910d1e001c68d8603104a177c60c82290d0e1a6c342409b811a1a346b9808d0d1a309c34881df001609d4346800b0a4a1a44347800709ee026c35b81fd0b76336419b86cb0d5e093204dc82d0fbe2cac05f40718bc6179446b80af00e2044a040c0810a8e0b64143863f099a030a04ac31f18de07c2045ca4101c900be452802f0d1e2272017c02f11261a44452407d86b60bb4177810500ea182c51e85dc80eb084c105810b020a10b402d405f8bfe1bbc36380010cb60c644ae88570d72010e4df800113810096472805f1132009402184f91199010e03a88e4804b23940218025119a01d634686b511d901be18c820f0d8d01b6083805a80c711342ee405f8d1a23b2021c68f11c900f6374807480370d447014017801627ea009c0fb00be2a8a005c013002e018c00540138036005c0b3800b0b7e004c37482a08037)) (q (ReplayFast.packedGroup 6 0x21c0558009000a000404f80af0162009404d800d00260894007808305f20ce460080070ace1ddc3c687d915f60cf4018837100f200e4016826f0e7200cc28d8084801f0894004802501360014000809f015e0034009803b015602c4171800f1802026400387770f1a1f1c3ec8803009601e400a804d04de01c41b8833f004e1d143ca81010d2a013400280790a9e02c4051801119c612dc349808b052e0f940c684251976036427240078002027c0578007004a026c5368a8f094e00a465d400f8026009400680ab001e1ddc3ec8803015e009404d8303002b02bc00480050002027c0038025013600ec2b986bd0d2a153c05880a30022338c02b84871726092c0278662801f001c012809b015e089418182e30002027c0068013007602ac2a780b10ae61af45368a31094e12a41d58293001e022c00f80a7076a0eb400a801b009e00743af81c502fa080402e802f16021fbc029401f800e18142c280250012001400085c101a607dc04b844d04ba211c0674013801200140158a1a801f001c01280090c0a191c01a8c1c800f00240438065001e0024002802b016600040578025013602ac045809f01620034011803b003e1f640258079005a0084003801314e62eea010cba114d200da00fc09f0076008c05887e514da01640468ba11462129c17c80910042007c3ae81c5039500ee0508305180100ae00480050056089201bc197060632ea015c03f0dba023a014c3ab00f5009600486950012001401e802501be02cc00480a3015e004458a8095063e00dc0d480ab005202d413882250c0a01f40d6869300e6061c045806d037e2a1c0eb83370ea1009601e80b300120014000809f015e00440328041007600a405a822500c602ac007808b037e02c401180250bda015c3ed8b6f0eaa129c2ba8c5e804b022c01180a301aa06fc1388b151b4218b444780c7004a00b40c5871d005500ee051803d0166002400280af00222c5404a822501be0b44004800500020c7c021807d1b620a8c2f380730076033c0cd80eb0149010e16880650002027c18f8db10546024c0c384a914e615e2020c0090002027c0518011145e011a01ec009044a1b74081403780120004024400f8d26002602180b7017a089400485ff001e349417980cd017a19ea004c0170d6a005c02a8225001202b406680bd1a4a2af2019c0c902c2001a009c041005a00540488af68013005c35a8080800300cc00480af007a000401b83cd044a181406985df0c52004c06d40378a06002401e80010d261a5404580a7015600140598b5f014500d65ab858080630cec6234009807a039401e86950011008e53a8a190061002601e80330012140c008803d014602cc03280af00a200cc04d80050d26022c11280230f8e12dc1f2852d09721f643bb80b107f612940448031006e0cdc013818f0f3e01d4054806e8047140c01e805101461a4c112806501160044019809b1a3e02ac3f28ba1015e140c05980050162008c1338b4f158e18bc3ed8056804700cc04d8d1f023602cc05783d9162a025426786c117b62cd405a8a390a1a142c3618187008a082c01a80230842106c0f584b11875015e2aa855300f2121c04e4051807a347c0028503014e02cc05180ab16be011a021c6b5002d003e00780c1022500fe35c81e4806b1284669864b0bc100ce281803f0156089401a80af015a010c51c850d0d8600cc05a8271195e1a4c0c3822b01160a243148852808f1a4c0454043807e089401a80ad000a02cc057809503de22fa01fc5fb007b02fc00b402981a202ba013c33f00d5003e061800f1156010a006c0b9001a089402f8002801f01a42ee400d8006011c05c800f001a005a007c85f0079003635a80b9001a011c066805b05021b24030885f01ba0144013803f008a0ad41128209001e02dc02b8019812e00a2007c0450b6a073403f8e19001e00640ba40618172011c42f800d01ba009c05d803d00b6038400b405783063652023c0b9008e1b7c0628016808f02f402b822501be02e418c8abc807f2e5c07140278012005c0138003044a02e435a80cd017a016c028807f00aa00a610583f500ce032c17540278012005c00180a7015602e404580e70de202cc35b8083008e027c04d80b100a2037406b800d03aa02e41b38225007e1f6c595851f019a02f402d820b004e00a4032818700c100fe315848901d2088c6148b6f0f522c8c62d8a311636028403b8c31076200fc20240e98c5620144058b6f16461f7c5188b2b0a56014a023c047017101de53a807681cf002400b80030172039c18c805481cf014436380028013000c02880b90012039606f800480a72c6c2ca8593038e014a013c281062a082c013407f8c9201fa071c6f118fe0a0451540e18d6a0332062c6b5017902fe35a80be80a3014406e408780c60892012c0c7018a0092028c225056a02e4043800500061b7c305805102d20e4c1a980df8d72020a043c017010e1ad411280cd0c15011e023822480ff01fc2ee40dd81360aec04a40db879a02ac04581730b1602d40c3818481b31d3c3b4400180022d3204ec15d02ae027206ac3e50766289a069c5850b16170440d40d1857a02d2036ccb100d9033e27185108087043c02140cd89fe010a065c4eb0085030e08480428183043402140bf89f2010a05ec4fd00850206279804280ff) (ReplayFast.packedGroup 1 0xc1128001000e005c002800b01bd001e35a80550002033405e860b00b6082c00c40018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1028 u5 5) u53 53),(R (R Z1823 u44 44) u52 52),Z2782⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3946,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,Z2011,Z2906⟩,⟨⟨(R Z601 u5 5),Z4025,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,(R u110 Z2366 110),Z3315⟩,⟨⟨(R u65 Z824 65),Z4105,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1622,Z2583,Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3878,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),Z1850,Z2802⟩,⟨⟨Z440,(R Z3970 u53 53),Z440,Z440⟩,Z1312,Z2061,(R u123 Z3086 123)⟩,⟨⟨(R u70 Z667 70),Z4042,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2386,Z3353⟩,⟨⟨Z878,Z4121,Z878,Z878⟩,(R (R Z1661 u41 41) u49 49),(R u123 Z2640 123),Z3641⟩⟩,⟨⟨⟨Z163,Z3907,Z163,Z163⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2838⟩,⟨⟨(R u27 Z484 27),Z3991,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1383 27),(R u123 Z2216 123),(R u110 Z3198 110)⟩,⟨⟨(R u71 Z720 71),Z4059,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1540 27),Z2424,Z3439⟩,⟨⟨(R u27 Z909 27),(R Z4137 u60 60),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1721,Z2689,Z3713⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3925,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4007,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1423 u91 91),Z2275,Z3296⟩,⟨⟨Z760,Z4089,Z760,Z760⟩,(R Z1583 u91 91),Z2470,Z3540⟩,⟨⟨Z979,(R Z4153 u53 53),Z979,Z979⟩,Z1752,(R Z2750 u125 125),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1830,Z2786⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3953,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1210,Z2028,Z2910⟩,⟨⟨Z616,(R Z4029 u60 60),Z616,Z616⟩,Z1496,(R u110 Z2371 110),Z3320⟩,⟨⟨Z847,Z4109,Z847,Z847⟩,Z1628,(R (R Z2591 u113 113) u122 122),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),Z1879,Z2806⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R (R Z1320 u89 89) u122 122),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3096⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4046,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1520,Z2390,Z3376⟩,⟨⟨Z886,Z4125,Z886,Z886⟩,(R (R Z1687 u105 105) u113 113),Z2676,Z3654⟩⟩,⟨⟨⟨Z189,Z3913,Z189,Z189⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2844⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,Z1392,Z2258,Z3211⟩,⟨⟨(R u71 Z727 71),Z4077,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1547 27),Z2432,Z3469⟩,⟨⟨Z925,Z4141,Z925,Z925⟩,Z1730,Z2693,Z3719⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3929 u53 53),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1172,(R u7 Z1978 7),Z2886⟩,⟨⟨Z561,Z4011,Z561,Z561⟩,Z1456,(R u110 Z2306 110),Z3302⟩,⟨⟨Z777,Z4093,Z777,Z777⟩,Z1589,(R u110 Z2475 110),Z3563⟩,⟨⟨Z994,Z4157,Z994,Z994⟩,Z1769,Z2764,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1837,Z2791⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3958,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,Z2043,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1505,(R u110 Z2377 110),Z3331⟩,⟨⟨Z856,Z4113,Z856,Z856⟩,Z1635,Z2613,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),Z1889,Z2814⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u110 Z2161 110),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4051,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,Z2399,Z3384⟩,⟨⟨Z895,(R Z4129 u60 60),Z895,Z895⟩,Z1698,Z2680,Z3663⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3917,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2853⟩,⟨⟨(R Z524 u91 91),Z3999,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1415,Z2265,(R u123 Z3255 123)⟩,⟨⟨Z735,Z4081,Z735,Z735⟩,Z1563,Z2444,Z3508⟩,⟨⟨(R Z949 u91 91),Z4145,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1741,Z2697,Z3733⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3933 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,(R u71 Z1994 71),Z2893⟩,⟨⟨Z569,Z4015,Z569,Z569⟩,(R Z1478 u125 125),(R u110 Z2357 110),Z3306⟩,⟨⟨Z786,(R Z4097 u53 53),Z786,Z786⟩,(R Z1609 u64 64),Z2486,Z3569⟩,⟨⟨Z998,(R Z4161 u53 53),Z998,Z998⟩,Z1777,Z2768,Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R Z1056 u69 69),Z1843,Z2796⟩,⟨⟨Z431,Z3964,Z431,Z431⟩,(R (R Z1293 u25 25) u58 58),Z2051,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u6 Z644 6),Z4038,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1511,Z2382,Z3339⟩,⟨⟨Z872,Z4117,Z872,Z872⟩,Z1639,(R (R Z2619 u52 52) u59 59),Z3627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2833⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R u27 Z1377 27),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4055,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1535 27),Z2412,Z3425⟩,⟨⟨Z902,Z4133,Z902,Z902⟩,Z1710,Z2685,Z3707⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3921,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2858⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1419,Z2269,Z3291⟩,⟨⟨Z751,(R Z4085 u53 53),Z751,Z751⟩,Z1575,(R (R Z2460 u44 44) u64 64),Z3514⟩,⟨⟨(R Z975 u52 52),Z4149,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1746,Z2736,Z3759⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3937,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1191,(R u71 Z2002 71),Z2902⟩,⟨⟨Z577,Z4021,Z577,Z577⟩,Z1482,(R u110 Z2361 110),Z3310⟩,⟨⟨(R u1 Z795 1),Z4101,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1614,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3575⟩,⟨⟨Z1002,(R Z4165 u60 60),Z1002,Z1002⟩,Z1798,(R Z2777 u53 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R (R Z1824 u44 44) u52 52),Z2783⟩,⟨⟨Z368,Z3947,Z368,Z368⟩,Z1202,Z2019,Z2907⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1492,(R u110 Z2367 110),Z3317⟩,⟨⟨(R u65 Z830 65),Z4106,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1623,Z2586,Z3598⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),Z1851,Z2803⟩,⟨⟨Z448,Z3972,Z448,Z448⟩,(R (R Z1317 u89 89) u122 122),Z2063,(R u123 Z3087 123)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z4043 u53 53),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1517,Z2387,Z3372⟩,⟨⟨Z880,Z4122,Z880,Z880⟩,(R u65 Z1670 65),(R Z2643 u113 113),Z3645⟩⟩,⟨⟨⟨Z164,Z3908,Z164,Z164⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2840⟩,⟨⟨Z487,Z3992,Z487,Z487⟩,Z1386,(R Z2218 u105 105),(R u110 Z3200 110)⟩,⟨⟨(R u71 Z721 71),(R Z4060 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1541 27),Z2429,Z3441⟩,⟨⟨Z911,Z4138,Z911,Z911⟩,Z1722,Z2690,Z3715⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3926,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,(R u7 Z1973 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z554,Z4008,Z554,Z554⟩,Z1428,Z2276,Z3297⟩,⟨⟨Z761,Z4090,Z761,Z761⟩,(R Z1585 u91 91),Z2471,Z3545⟩,⟨⟨Z981,Z4154,Z981,Z981⟩,Z1754,(R (R Z2751 u113 113) u125 125),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1831,Z2787⟩,⟨⟨(R u65 Z396 65),Z3954,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,Z2034,Z2911⟩,⟨⟨Z618,Z4030,Z618,Z618⟩,Z1497,(R u110 Z2372 110),Z3321⟩,⟨⟨Z849,(R Z4110 u60 60),Z849,Z849⟩,Z1629,(R (R Z2592 u113 113) u122 122),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),Z1881,Z2811⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,(R Z1321 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3098⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,Z2392,Z3378⟩,⟨⟨Z889,Z4126,Z889,Z889⟩,Z1693,Z2677,Z3656⟩⟩,⟨⟨⟨Z190,Z3914,Z190,Z190⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2846⟩,⟨⟨Z501,Z3996,Z501,Z501⟩,Z1412,Z2261,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4078,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1552 27),Z2433,Z3472⟩,⟨⟨Z928,(R Z4142 u53 53),Z928,Z928⟩,Z1731,Z2694,Z3721⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3930 u53 53),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,(R u71 Z1988 71),Z2889⟩,⟨⟨Z565,Z4012,Z565,Z565⟩,Z1468,(R u110 Z2311 110),Z3303⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,Z1590,(R u110 Z2476 110),Z3564⟩,⟨⟨Z995,(R Z4158 u53 53),Z995,Z995⟩,Z1773,Z2765,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3867,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1839,Z2792⟩,⟨⟨Z421,Z3959,Z421,Z421⟩,Z1286,Z2045,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z628 u69 69),Z4035,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1508,(R u110 Z2378 110),Z3333⟩,⟨⟨Z858,Z4114,Z858,Z858⟩,Z1636,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),Z1890,Z2815⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2167 u105 105) u122 122),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4052,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1528,Z2401,Z3385⟩,⟨⟨Z896,Z4130,Z896,Z896⟩,Z1701,Z2681,Z3670⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3918,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),(R u110 (R u70 Z1946 70) 110),Z2854⟩,⟨⟨(R Z525 u91 91),Z4000,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1416,Z2266,(R u123 Z3256 123)⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,Z1564,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3509⟩,⟨⟨(R Z950 u91 91),Z4146,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1742,Z2698,Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3934 u60 60),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1184,(R u71 Z1997 71),Z2896⟩,⟨⟨Z570,Z4016,Z570,Z570⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2358 110),Z3307⟩,⟨⟨Z787,Z4098,Z787,Z787⟩,(R Z1610 u64 64),Z2541,Z3570⟩,⟨⟨Z999,(R Z4162 u60 60),Z999,Z999⟩,Z1778,Z2770,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3875,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,Z1847,Z2797⟩,⟨⟨Z433,Z3966,Z433,Z433⟩,(R (R Z1294 u25 25) u58 58),Z2054,(R u123 Z3083 123)⟩,⟨⟨(R u6 Z647 6),Z4039,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2383,Z3341⟩,⟨⟨Z873,(R Z4118 u53 53),Z873,Z873⟩,Z1640,(R u123 Z2625 123),Z3629⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2834⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,(R u27 Z1378 27),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u7 Z704 7),Z4056,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1536,Z2420,Z3432⟩,⟨⟨(R u27 Z903 27),Z4134,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1715,Z2686,Z3708⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u110 (R u70 Z1951 70) 110),Z2859⟩,⟨⟨(R Z550 u44 44),Z4004,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1420,Z2270,Z3292⟩,⟨⟨Z752,Z4086,Z752,Z752⟩,Z1576,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3515⟩,⟨⟨(R Z976 u52 52),(R Z4150 u60 60),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1748,Z2742,Z3760⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3938,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1193,(R u71 Z2003 71),Z2903⟩,⟨⟨Z578,Z4022,Z578,Z578⟩,Z1483,(R u110 Z2362 110),Z3311⟩,⟨⟨(R u1 Z798 1),Z4102,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1616,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3577⟩,⟨⟨Z1003,(R Z4166 u60 60),Z1003,Z1003⟩,Z1799,(R Z2778 u53 53),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R (R Z1825 u44 44) u52 52),Z2784⟩,⟨⟨(R u1 Z370 1),Z3948,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,Z2022,Z2908⟩,⟨⟨Z609,(R Z4027 u53 53),Z609,Z609⟩,Z1493,(R u110 Z2368 110),Z3318⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4107,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1626,(R (R Z2588 u113 113) u122 122),Z3603⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),(R (R Z1875 u5 5) u53 53),Z2804⟩,⟨⟨Z450,(R Z3973 u60 60),Z450,Z450⟩,(R (R Z1318 u89 89) u122 122),Z2117,(R u123 Z3088 123)⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2388,Z3373⟩,⟨⟨Z882,Z4123,Z882,Z882⟩,(R u65 Z1673 65),Z2674,Z3652⟩⟩,⟨⟨⟨Z187,Z3911,Z187,Z187⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2841⟩,⟨⟨(R u27 Z490 27),Z3993,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1387,Z2252,(R u110 Z3204 110)⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1543,Z2430,Z3443⟩,⟨⟨(R u27 Z913 27),Z4139,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1725,Z2691,Z3716⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3927,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z557,(R Z4009 u60 60),Z557,Z557⟩,(R u61 Z1437 61),(R (R Z2298 u41 41) u46 46),Z3300⟩,⟨⟨Z769,Z4091,Z769,Z769⟩,(R Z1586 u91 91),(R u110 Z2472 110),Z3546⟩,⟨⟨Z988,(R Z4155 u60 60),Z988,Z988⟩,Z1760,(R (R Z2752 u113 113) u125 125),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1833,Z2788⟩,⟨⟨(R u65 Z399 65),Z3955,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,Z2038,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,Z1499,(R u110 Z2374 110),Z3325⟩,⟨⟨Z850,Z4111,Z850,Z850⟩,Z1633,(R Z2593 u122 122),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),Z1884,Z2812⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4049,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1523,Z2393,Z3380⟩,⟨⟨Z892,(R Z4127 u53 53),Z892,Z892⟩,Z1695,Z2678,Z3658⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3915,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1132,(R u110 (R u70 Z1940 70) 110),Z2847⟩,⟨⟨Z504,Z3997,Z504,Z504⟩,Z1413,Z2263,(R u123 Z3242 123)⟩,⟨⟨(R u71 Z730 71),Z4079,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1558,Z2434,Z3479⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,Z1733,Z2695,Z3722⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3931,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u71 Z1991 71),Z2890⟩,⟨⟨Z566,Z4013,Z566,Z566⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3304⟩,⟨⟨Z781,Z4095,Z781,Z781⟩,Z1595,Z2479,Z3566⟩,⟨⟨Z996,(R (R Z4159 u53 53) u60 60),Z996,Z996⟩,Z1774,Z2766,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1841,Z2793⟩,⟨⟨Z424,Z3960,Z424,Z424⟩,(R (R Z1291 u25 25) u58 58),Z2048,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z630 u69 69),Z4036,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1509,(R u110 Z2380 110),Z3335⟩,⟨⟨Z860,Z4115,Z860,Z860⟩,Z1637,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),Z1892,Z2823⟩,⟨⟨Z468,Z3982,Z468,Z468⟩,Z1375,Z2170,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z697 7),Z4053,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1533,Z2410,Z3386⟩,⟨⟨Z898,Z4131,Z898,Z898⟩,Z1704,Z2683,Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3919,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2855⟩,⟨⟨(R Z526 u91 91),Z4001,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1417,Z2267,Z3257⟩,⟨⟨Z745,Z4083,Z745,Z745⟩,Z1569,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3510⟩,⟨⟨Z951,Z4147,Z951,Z951⟩,Z1744,Z2729,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3935,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,(R u71 Z1999 71),Z2898⟩,⟨⟨Z574,Z4018,Z574,Z574⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2359 110),Z3308⟩,⟨⟨Z789,(R Z4099 u60 60),Z789,Z789⟩,(R Z1612 u64 64),Z2560,Z3572⟩,⟨⟨Z1000,Z4163,Z1000,Z1000⟩,Z1795,Z2771,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3876,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1848,Z2800⟩,⟨⟨Z434,Z3967,Z434,Z434⟩,(R Z1295 u58 58),Z2059,(R u123 Z3084 123)⟩,⟨⟨(R u6 Z650 6),Z4040,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1513,Z2384,Z3351⟩,⟨⟨Z875,Z4119,Z875,Z875⟩,(R u1 Z1644 1),(R u123 Z2638 123),Z3632⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,Z1105,(R Z1902 u69 69),Z2835⟩,⟨⟨Z478,Z3989,Z478,Z478⟩,(R u27 Z1380 27),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u71 Z714 71),Z4057,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,Z2421,Z3433⟩,⟨⟨Z905,(R Z4135 u53 53),Z905,Z905⟩,Z1716,Z2687,Z3710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3923,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2862⟩,⟨⟨(R Z551 u44 44),(R Z4005 u53 53),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1421,Z2271,Z3293⟩,⟨⟨Z755,(R Z4087 u60 60),Z755,Z755⟩,(R Z1581 u91 91),(R u110 Z2463 110),Z3517⟩,⟨⟨(R Z977 u52 52),Z4151,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1749,(R (R Z2747 u113 113) u125 125),Z3761⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3942,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1194,(R u71 Z2004 71),Z2904⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,Z1484,(R u110 Z2363 110),Z3313⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4103,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1619,(R (R Z2567 u52 52) u58 58),Z3578⟩,⟨⟨Z1004,Z4167,Z1004,Z1004⟩,Z1803,Z2780,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1828,Z2785⟩,⟨⟨(R u1 Z379 1),Z3952,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,Z2025,Z2909⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,Z1494,(R u110 Z2369 110),Z3319⟩,⟨⟨Z845,(R Z4108 u53 53),Z845,Z845⟩,Z1627,(R (R Z2589 u113 113) u122 122),Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),(R (R Z1876 u5 5) u53 53),Z2805⟩,⟨⟨Z451,(R Z3974 u60 60),Z451,Z451⟩,(R (R Z1319 u89 89) u122 122),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3095⟩,⟨⟨(R u70 Z673 70),(R Z4045 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,Z2389,Z3375⟩,⟨⟨Z884,Z4124,Z884,Z884⟩,(R u65 Z1679 65),Z2675,Z3653⟩⟩,⟨⟨⟨Z188,Z3912,Z188,Z188⟩,(R u7 Z1127 7),(R u6 Z1924 6),Z2843⟩,⟨⟨(R u27 Z493 27),Z3994,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1389,Z2253,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1544,Z2431,Z3446⟩,⟨⟨(R u27 Z916 27),Z4140,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1727,Z2692,Z3718⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3928,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1168,(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z560,(R Z4010 u60 60),Z560,Z560⟩,(R Z1449 u25 25),(R u110 Z2304 110),Z3301⟩,⟨⟨Z771,Z4092,Z771,Z771⟩,Z1587,(R u110 Z2473 110),Z3547⟩,⟨⟨Z990,Z4156,Z990,Z990⟩,Z1763,Z2753,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1836,Z2790⟩,⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1214,Z2042,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,Z1500,(R u110 Z2376 110),Z3327⟩,⟨⟨Z854,Z4112,Z854,Z854⟩,Z1634,Z2594,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),Z1886,Z2813⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u110 Z2154 110),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4050,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1525,Z2394,Z3382⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,Z1696,Z2679,Z3661⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3916,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2849⟩,⟨⟨Z507,Z3998,Z507,Z507⟩,Z1414,Z2264,(R u123 Z3244 123)⟩,⟨⟨(R u71 Z732 71),Z4080,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2435,Z3486⟩,⟨⟨(R Z948 u91 91),(R Z4144 u60 60),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1736,Z2696,Z3724⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3932,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u71 Z1993 71),Z2892⟩,⟨⟨Z567,Z4014,Z567,Z567⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2356 110),Z3305⟩,⟨⟨Z784,Z4096,Z784,Z784⟩,Z1608,Z2481,Z3568⟩,⟨⟨Z997,(R Z4160 u53 53),Z997,Z997⟩,Z1775,Z2767,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3871,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1842,Z2794⟩,⟨⟨Z425,Z3962,Z425,Z425⟩,(R (R Z1292 u25 25) u58 58),Z2049,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u6 Z635 6),Z4037,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1510,(R u110 Z2381 110),Z3337⟩,⟨⟨Z863,Z4116,Z863,Z863⟩,Z1638,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3625⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),Z1895,Z2824⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R u27 Z1376 27),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z700 7),Z4054,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,Z2411,Z3410⟩,⟨⟨(R u27 Z900 27),Z4132,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1707,Z2684,Z3696⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3920,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u110 (R u70 Z1949 70) 110),Z2857⟩,⟨⟨Z527,Z4002,Z527,Z527⟩,Z1418,Z2268,(R Z3261 u125 125)⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,Z1570,(R (R Z2459 u46 46) u64 64),Z3512⟩,⟨⟨(R Z973 u52 52),(R Z4148 u53 53),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1745,Z2730,Z3758⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3936,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1190,(R u71 Z2000 71),Z2899⟩,⟨⟨Z575,Z4019,Z575,Z575⟩,Z1481,(R u110 Z2360 110),Z3309⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,(R Z1613 u64 64),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3574⟩,⟨⟨Z1001,Z4164,Z1001,Z1001⟩,Z1797,(R Z2776 u53 53),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3877,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),Z1849,Z2801⟩,⟨⟨Z437,Z3968,Z437,Z437⟩,Z1307,Z2060,(R u123 Z3085 123)⟩,⟨⟨(R u70 Z664 70),Z4041,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2385,Z3352⟩,⟨⟨Z876,(R Z4120 u60 60),Z876,Z876⟩,(R u1 Z1647 1),Z2639,Z3633⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R u7 Z1116 7),Z1905,Z2836⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,(R u27 Z1381 27),(R (R Z2196 u41 41) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4058 u53 53),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1539 27),Z2422,Z3437⟩,⟨⟨(R u27 Z907 27),Z4136,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1720,Z2688,Z3712⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3924,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2875⟩,⟨⟨(R Z552 u44 44),(R Z4006 u53 53),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1422 u91 91),Z2272,Z3294⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,(R Z1582 u91 91),Z2466,Z3524⟩,⟨⟨Z978,Z4152,Z978,Z978⟩,Z1751,(R (R Z2748 u113 113) u125 125),Z3762⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3944,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1196,Z2005,Z2905⟩,⟨⟨Z580,Z4024,Z580,Z580⟩,Z1485,(R u110 Z2365 110),Z3314⟩,⟨⟨(R u65 Z821 65),Z4104,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1620,Z2579,Z3579⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z1820 u44 44) u52 52),Z2781,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
