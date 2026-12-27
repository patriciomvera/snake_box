import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2291382 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 508967238012370992) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 11274616849) (lf 55528357437477) (lf 55528357437477)) (lf 17114325175) (lf 14564368537)) (node (node (lf 253959) (lf 69826371108926) (lf 253959) (lf 253959)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 17114587355)) (node (node (lf 1677910035) (lf 3211559) (lf 1677910035) (lf 1677910035)) (lf 11879702697) (lf 120410416455883) (lf 130307766132933)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (lf 466969) (lf 132505178579145) (lf 129758144512202))) (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846892702916925472774) (lf 15704342545) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819308705) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 17249050865) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 139652204838996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 14832836817)) (node (node (lf 819742003734659206) (lf 3309885) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959840803) (lf 7315497035) (lf 128108608413863)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 105016045559987) (lf 14295916691) (lf 62129722662989))) (node (node (node (lf 1237127) (lf 16980549845) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 128653061865496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1153025970829459616) (lf 68725718556701)) (node (node (lf 3422740499) (lf 3227913) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 131957099724906) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 1859683)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32989107339284) (lf 15906480325) (lf 7047028777)) (node (node (lf 1318945) (lf 139271) (lf 1318945) (lf 1318945)) (lf 4094124061) (lf 121510599237781) (lf 139104127639757))) (node (node (node (lf 630813) (lf 141304224653533) (lf 630813) (lf 630813)) (node (lf 97318121824393) (lf 109963377180726) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 14832803997)) (node (node (lf 5704425491) (lf 3277077) (lf 5704425491) (lf 5704425491)) (lf 11879702699) (lf 128107668971721) (lf 1876069)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (lf 135802505322663) (lf 14966989007) (lf 1925227)) (node (node (lf 6644097059) (lf 14630469639) (lf 6644097059) (lf 6644097059)) (lf 34638576148527) (lf 51682952757270) (lf 62129856929871)))) (node (node (node (node (lf 548883) (lf 132507057856689) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 1794139)) (node (node (lf 647199) (lf 140204310257855) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 125357748158536) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 30238650327059) (lf 3162411) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833321) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 1728595) (lf 129207784521898))) (node (node (node (lf 303109) (lf 2023669) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 17248542881) (lf 999920078253867210)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 5302198343) (lf 14832771233)) (node (node (lf 3246879172297385738248) (lf 3277119) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12550824099) (lf 6241755205) (lf 1044962122311188646)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 1744981) (lf 68726792429645))) (node (node (node (lf 40134926082057) (lf 17114783927) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 139654083887216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3837319128084159971336) (lf 7181459523)) (node (node (lf 50029859659795) (lf 3342667) (lf 50029859659795) (lf 50029859659795)) (lf 1499191) (lf 5436465223) (lf 132506789404873)) (node (node (lf 10805829785) (lf 10200743943) (lf 10805829785) (lf 10805829785)) (lf 8389107757) (lf 134704470204565) (lf 132507057823917))) (node (node (node (lf 1417361) (lf 139104664395965) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 15436529718) (lf 128104984289445) (lf 128104984289445)) (lf 8338874188302428700867) (lf 139103053717661)) (node (node (lf 5704491029) (lf 3277079) (lf 5704491029) (lf 5704491029)) (lf 12819226795) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 837756402579759250) (lf 3244397) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653869361651925142) (lf 999913480378728646) (lf 59930565173323)) (node (node (lf 11476967587) (lf 1884167) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 1777753) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 14227767313) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551833775) (lf 423388948615282762)) (node (node (lf 1433745) (lf 140754602934462) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 14967087313)) (node (node (lf 84022336846697872777953286) (lf 3309867) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466419) (lf 129207314768067) (lf 9003074085041039229092)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 5704933395) (lf 62129722712141))) (node (node (node (lf 1351813) (lf 2023651) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 92369177608216) (lf 100617059360931) (lf 100617059360931)) (lf 12685025441) (lf 999919527894007962)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 128658162139236) (lf 7315234853) (lf 7315234853)) (lf 127007486189767) (lf 17248755873)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (lf 4094058533) (lf 14027432139) (lf 1908841)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 51132995510293) (lf 110016824881924623630434348))) (node (node (node (lf 110512261243017) (lf 2072701) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174991453258285064) (lf 119858042454056) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 6644342851) (lf 14832853149)) (node (node (lf 12013723795) (lf 3211535) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 128106595147973) (lf 15772459235)) (node (node (lf 10404368998033204142098) (lf 3178845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913945622) (lf 6375989323) (lf 132506789388457)) (node (node (lf 1319069) (lf 12214255623) (lf 1319069) (lf 1319069)) (lf 12685107357) (lf 9002984002601856041108) (lf 139104127590573))) (node (node (node (lf 1679493) (lf 1153060608667254972) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 8523604059)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 12396576851988690042896) (lf 58830516477995)) (node (node (lf 12013887651) (lf 16107044871) (lf 12013887651) (lf 12013887651)) (lf 11732696719070832541726) (lf 729161) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 1085497268139327664) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 423388398255423514)) (node (node (lf 1695879) (lf 17249067261) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 15436775508) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 14967054497)) (node (node (lf 100615985488019) (lf 3309873) (lf 100615985488019) (lf 100615985488019)) (lf 417811) (lf 1053962173398212802) (lf 9003074085041038983332)) (node (node (lf 2214846487) (lf 12482723845) (lf 2214846487) (lf 2214846487)) (lf 279256166205636650) (lf 6107586627) (lf 59930565189677))) (node (node (node (lf 188423) (lf 1859763) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 116558433779736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248493729) (lf 51133398294557)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 15705358442) (lf 12684992683) (lf 12684992683)) (lf 1035941177349128326) (lf 1153043565163249824)) (node (node (lf 6789122479188201341064) (lf 3162439) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094107669) (lf 14027432133) (lf 7047258153)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 414379549934518292) (lf 132507057873069))) (node (node (node (lf 237585) (lf 8389361724) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 131952670539816) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 119311039013061) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3342685) (lf 120407194837147) (lf 120407194837147)) (lf 101717107859607) (lf 7449862223) (lf 1080992019110461608)) (node (node (lf 2885984291) (lf 13422362631) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 6376022039) (lf 9298240007368015970476))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505183301) (lf 8523604047)) (node (node (lf 954848893111279748) (lf 3277089) (lf 954848893111279748) (lf 954848893111279748)) (lf 11216124826914660876304) (lf 12175256455500821782594) (lf 130307766132963)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 3825655849) (lf 14027448521) (lf 486447590205374506)) (node (node (lf 2751766563) (lf 17046683655) (lf 2751766563) (lf 2751766563)) (lf 12819325087) (lf 48933972287513) (lf 508967238281003088))))) (node (node (node (node (node (lf 286725) (lf 508966138500743216) (lf 286725) (lf 286725)) (node (lf 6778331173) (lf 11275477032) (lf 6778331173) (lf 6778331173)) (lf 17114325167) (lf 119311307448473)) (node (node (lf 385031) (lf 69826371108926) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 139650460008506) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115941660810297348) (lf 14967070879)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 129206509478091) (lf 130307766132901)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 16174948557) (lf 129758144512170))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 15704662122) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 17248542905) (lf 122610245066955)) (node (node (lf 1187857) (lf 17249050865) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 17248788697)) (node (node (lf 1253401) (lf 3162431) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 5436448837) (lf 135805189808295)) (node (node (lf 6375596059) (lf 14228168788) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 14698569923) (lf 62129722662957))) (node (node (node (lf 1368199) (lf 16443547861) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 1153025970829394080) (lf 12839352759550854397980)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 7181475939)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30789681315860) (lf 15906611405) (lf 132506789404901)) (node (node (lf 1297054836638056464) (lf 1187847) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 8389107771) (lf 134704738771141) (lf 139104127639725))) (node (node (node (lf 630829) (lf 141304224522429) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 116560447045686) (lf 128104984289447) (lf 128104984289447)) (lf 14161600707) (lf 16980353229)) (node (node (lf 1946361877) (lf 3162391) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3228003) (lf 120407194820755) (lf 120407194820755)) (lf 135801968320663) (lf 13893198023) (lf 61030211084387)) (node (node (lf 6644129827) (lf 14630838362) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 48384015122454) (lf 62129856929839)))) (node (node (node (node (lf 548899) (lf 141303419347153) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 12483436602) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 647215) (lf 140754603131102) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 15436677192) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 2080563219) (lf 3195179) (lf 2080563219) (lf 2080563219)) (lf 16174686381) (lf 120410416439491) (lf 134706081079493)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 696403) (lf 1941613))) (node (node (node (lf 565253) (lf 2007267) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 12685090993) (lf 999920078253867162)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 138553095848026) (lf 4094042157) (lf 4094042157)) (lf 12027628456416746422278) (lf 17248788641)) (node (node (lf 3246879176145877778440) (lf 3309887) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12550824083) (lf 7315497029) (lf 9076843046387410583718)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 51132995625029) (lf 68726792429613))) (node (node (node (lf 79790579942186610048679940) (lf 16577781943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2066251531580122365960) (lf 102265856147496) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4765294659) (lf 14832853205)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (lf 3837319128084159954952) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930775) (lf 6376005711) (lf 132506789404841)) (node (node (lf 1319071) (lf 10201653272) (lf 1319071) (lf 1319071)) (lf 8389107741) (lf 9003002018649834406084) (lf 139104396091597))) (node (node (node (lf 1679505) (lf 1153060609204256988) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 128655075131446) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076626847213796245654) (lf 1712209) (lf 59930565173291)) (node (node (lf 12013838499) (lf 1884295) (lf 12013838499) (lf 12013838499)) (lf 69823216672815) (lf 5973385289) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 132506789224625) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 14228267092) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551833759) (lf 423388948615282714)) (node (node (lf 1695889) (lf 140204243140798) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 17248805085)) (node (node (lf 87421443301523) (lf 3178801) (lf 87421443301523) (lf 87421443301523)) (lf 450611) (lf 981897982156300482) (lf 8707908163813707907236)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 745555) (lf 62129722712109))) (node (node (node (lf 1613957) (lf 2023635) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 100065759117336) (lf 127005338427555) (lf 127005338427555)) (lf 17248526513) (lf 1810525)) (node (node (lf 1712273) (lf 3260675) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 131956697071716) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 17248690337)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (lf 4094058517) (lf 13758980293) (lf 7584161893)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 414379549934633028) (lf 132507057873125))) (node (node (node (lf 6198790635083801870468) (lf 68726792364093) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750325256) (lf 125355600674856) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 14161207443) (lf 3244303) (lf 14161207443) (lf 14161207443)) (lf 3154468903) (lf 128107132035271) (lf 15369789635)) (node (node (lf 10404369013426501156891) (lf 3195229) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 252231819058266134) (lf 7449731147) (lf 128108474212521)) (node (node (lf 1319065) (lf 12214919222) (lf 1319065) (lf 1319065)) (lf 16980091067) (lf 9003002017000365523092) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 1139544861982818492) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 109963645616186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505150531) (lf 6376087583)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 50033081278531) (lf 468429893160960036)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (lf 3825655849) (lf 12396716465226540220432) (lf 495455339820105802)) (node (node (lf 15235113123) (lf 16107233392) (lf 15235113123) (lf 15235113123)) (lf 11732696719070832476190) (lf 5973286937) (lf 62129856946281)))) (node (node (node (node (lf 1335443) (lf 1153054011597390000) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 15302008932) (lf 25841275035683) (lf 25841275035683)) (lf 12819341473) (lf 122610379350227)) (node (node (lf 1433759) (lf 17249067249) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 17248805073)) (node (node (lf 711652314142883974) (lf 3178813) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959873587) (lf 1679437) (lf 128108608643271)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 279256166205636634) (lf 6107586579) (lf 68726792478797))) (node (node (node (lf 319495) (lf 1728691) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 119856968712216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248428193) (lf 68725718605901)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 16108011632) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 1153043565163184288)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825508373) (lf 14832771277) (lf 57731139051561)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 119311307530437) (lf 139104127639781))) (node (node (node (lf 368657) (lf 68726725247036) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 1677893651) (lf 3178773) (lf 1677893651) (lf 1677893651)) (lf 7449468967) (lf 128107132035269) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3211615) (lf 102814874558611) (lf 102814874558611)) (lf 135802102669479) (lf 4058707078566841499718) (lf 1049465172316979368)) (node (node (lf 3422855203) (lf 13422878792) (lf 3422855203) (lf 3422855203)) (lf 16980091037) (lf 5570617367) (lf 9298226494919463764140))) (node (node (node (lf 253969) (lf 8523726942) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 15436562490) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042054213) (lf 8523603999)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 3825655833) (lf 132505178595529) (lf 495454789460115498)) (node (node (lf 55528088969251) (lf 17046757502) (lf 55528088969251) (lf 55528088969251)) (lf 17114325179) (lf 5973385241) (lf 508967238281003056))))) (node (node (node (node (node (lf 286727) (lf 141303419347177) (lf 286727) (lf 286727)) (node (lf 6778363941) (lf 12214255633) (lf 6778363941) (lf 6778363941)) (lf 17114325151) (lf 14564270233)) (node (node (lf 647175) (lf 141304358953151) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 116561655005256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115943859833552900) (lf 17114587343)) (node (node (lf 2080579607) (lf 3309863) (lf 2080579607) (lf 2080579607)) (lf 16174686383) (lf 120410282221763) (lf 134705812644037)) (node (node (lf 12684861595) (lf 139269) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 16174948553) (lf 129758144315562))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 16107044881) (lf 96218610196643) (lf 96218610196643)) (lf 12819243169) (lf 122610245066907)) (node (node (lf 139273) (lf 2105597) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15436824666) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 14832836769)) (node (node (lf 13745439023113) (lf 3211583) (lf 13745439023113) (lf 13745439023113)) (lf 12282388643) (lf 6241787981) (lf 1108013067185963206)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 14698569875) (lf 68727060930637))) (node (node (node (lf 1630343) (lf 138554908639444) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 1153025970560958624) (lf 12839492372788973043740)) (node (node (lf 5570256915) (lf 3195149) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 139653681234026) (lf 15906218149) (lf 15906218149)) (lf 3837319128084159971396) (lf 6778806339)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (lf 32988704571412) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 10805829789) (lf 1105937) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 134705007206597) (lf 139104396091621))) (node (node (node (lf 9887797121271134814212) (lf 139104664527069) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 119858981978166) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 16980353181)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3309923) (lf 120409073901723) (lf 120409073901723)) (lf 7010591510958326464662) (lf 14966972619) (lf 61030211084363)) (node (node (lf 3615787041520735256611) (lf 15301640199) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216705591) (lf 51682952658966) (lf 69826572574799)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057660081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 140754603131070) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 1144036915530023070)) (node (node (lf 3691175955) (lf 3244331) (lf 3691175955) (lf 3691175955)) (lf 16174686377) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 101717040758936) (lf 6107603027) (lf 62129722712165))) (node (node (node (lf 1122437) (lf 2007251) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 12685090977) (lf 999920078253801626)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 139652607492186) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 17248755921)) (node (node (lf 3246879176145877762056) (lf 3350935) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 837769598262853778) (lf 7315628109) (lf 1108013067185733798)) (node (node (lf 10805829783) (lf 1884165) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 51132995624981) (lf 110016824881924623630630956))) (node (node (node (lf 79791760533807327459983364) (lf 139654554501302) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750325284) (lf 109962437656616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5033730115) (lf 14832853197)) (node (node (lf 12013707411) (lf 3326221) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 114912455614661) (lf 13060772240729089523746)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 7449747535) (lf 128108608430249)) (node (node (lf 10805813401) (lf 11274616839) (lf 10805813401) (lf 10805813401)) (lf 11658900734477227884572) (lf 8117540287063797563540) (lf 139104396091565))) (node (node (node (lf 1286277) (lf 1153060609204256956) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 131953610063926) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 1826911)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (lf 855780697969082534) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 9076653869361651826838) (lf 62127843434569) (lf 59930564976683)) (node (node (lf 11476983971) (lf 15704342535) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 729173) (lf 13503521126143666798638)))) (node (node (node (node (lf 1204359) (lf 1153054011597586640) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 14630469649) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9371806279240076607646) (lf 423388948615217178)) (node (node (lf 1302663) (lf 141304359002353) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 14967054545)) (node (node (lf 100615582834835) (lf 3211569) (lf 100615582834835) (lf 100615582834835)) (lf 483379) (lf 1053955576194228418) (lf 9003056068993060733092)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115755) (lf 680003) (lf 68726792478821))) (node (node (node (lf 1105927) (lf 2023603) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 102264782405656) (lf 127005875298467) (lf 127005875298467)) (lf 17248526497) (lf 51133398294605)) (node (node (lf 1204243) (lf 3293443) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 927851487757353094) (lf 1153043565163249872)) (node (node (lf 119307817394327) (lf 3260741) (lf 119307817394327) (lf 119307817394327)) (lf 3422855189) (lf 14832738507) (lf 62129454227497)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 414379549934632980) (lf 139104396091627))) (node (node (node (lf 7379382255801213173892) (lf 8389492828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750308872) (lf 15436415016) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 114912455614601) (lf 15369789603)) (node (node (lf 87421711769747) (lf 3244381) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913847318) (lf 6375989319) (lf 132506789159081)) (node (node (lf 1335331) (lf 12482723847) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 9003002018649834291348) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 9445872510601273245884) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 116560715481146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 702645114753925252) (lf 3211553) (lf 702645114753925252) (lf 702645114753925252)) (lf 11215841098488869093392) (lf 58829979639883) (lf 486444291670442020)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 114912858317001) (lf 495455339820105770)) (node (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819325111) (lf 729113) (lf 62129856946257)))) (node (node (node (node (lf 1597587) (lf 1153054011328954544) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 1884177) (lf 30239321546787) (lf 30239321546787)) (lf 17248542909) (lf 122610379350219)) (node (node (lf 1695903) (lf 17249067249) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 131955623329876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 14966988961)) (node (node (lf 819738705199775878) (lf 3195197) (lf 819738705199775878) (lf 819738705199775878)) (lf 3691405347) (lf 5167996997) (lf 135805324288199)) (node (node (lf 6375612447) (lf 13422362629) (lf 6375612447) (lf 6375612447)) (lf 270248416591036442) (lf 14698586323) (lf 68726792478765))) (node (node (node (lf 581639) (lf 1108019663920054450) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 125354526933016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 855787295642878112) (lf 68725718605853)) (node (node (lf 5570207763) (lf 3178761) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 16913318012) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 1153043564894748832)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4093943829) (lf 15906513101) (lf 7584161865)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 121510599237829) (lf 130307900350669))) (node (node (node (lf 630801) (lf 68726725247036) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 14832804045)) (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 128107668906181) (lf 15772442819)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 14027448523) (lf 1080992019110232232)) (node (node (lf 6644080675) (lf 14227767303) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 6375923735) (lf 9298240007367613317292))) (node (node (node (lf 385041) (lf 8523726910) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 12913288357382577569822)) (node (node (lf 17044108140563) (lf 3309861) (lf 17044108140563) (lf 17044108140563)) (lf 11879702701) (lf 12175328519692063694914) (lf 130307497681093)) (node (node (lf 6241361941) (lf 57349) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 16174948559) (lf 130307900137643)) (node (node (lf 6778298403) (lf 10200743953) (lf 6778298403) (lf 6778298403)) (lf 12819292335) (lf 5973286937) (lf 4169459615997977296944))))) (node (node (node (node (node (lf 286739) (lf 132507057856721) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 12215001142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 119311240331416)) (node (node (lf 385055) (lf 141304358756543) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 17114587295)) (node (node (lf 3691192343) (lf 3326247) (lf 3691192343) (lf 3691192343)) (lf 11879686313) (lf 129206375243971) (lf 134705812644005)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 8855378520966094717072) (lf 1062978719843958954))) (node (node (node (lf 172037) (lf 6577340466) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 16107315312) (lf 100616656707747) (lf 100616656707747)) (lf 17248542897) (lf 122610245001371)) (node (node (lf 270353) (lf 2105585) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 128657491050586) (lf 7315234859) (lf 7315234859)) (lf 4899528771) (lf 17248788689)) (node (node (lf 3246879176145877778452) (lf 3244351) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12282388627) (lf 7315529805) (lf 1108013067185963174)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 981901281160872082) (lf 68727060930605))) (node (node (node (lf 1122313) (lf 17114783975) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (lf 1153024871049330848) (lf 12839492372788972978204)) (node (node (lf 3025491222364862709779) (lf 3244301) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (lf 3837319124235667931144) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3293515) (lf 50031738724379) (lf 50031738724379)) (lf 32989107224596) (lf 1695823) (lf 128108608659625)) (node (node (lf 10805829785) (lf 1187975) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 121510330671253) (lf 132507057823949))) (node (node (node (lf 1286289) (lf 139104664527037) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 125356540198966) (lf 128104447402121) (lf 128104447402121)) (lf 14161633475) (lf 139103053717709)) (node (node (lf 5704458261) (lf 3227927) (lf 5704458261) (lf 5704458261)) (lf 11745452199) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3342691) (lf 120409073868947) (lf 120409073868947)) (lf 9076653869361651925158) (lf 14966972615) (lf 61030211084331)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 51682550005782) (lf 69826572574767)))) (node (node (node (node (lf 1204357) (lf 141303419314385) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 52232909905995)) (node (node (lf 1302673) (lf 1153061708849987774) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 14967087321)) (node (node (lf 3691241495) (lf 3260715) (lf 3691241495) (lf 3691241495)) (lf 8855234388183685070992) (lf 129207314800843) (lf 9003074085041039229124)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 5704933443) (lf 68727060930667))) (node (node (node (lf 1220741) (lf 2007219) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 17046839422) (lf 127005875314855) (lf 127005875314855)) (lf 17248526521) (lf 990912328639266970)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 15436906596) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 14564335777)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (lf 4094107699) (lf 3984911095072614334532) (lf 1108012517094375590)) (node (node (lf 12819112095) (lf 1884293) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 46734814781461) (lf 110016382146554406048989228))) (node (node (node (lf 79791760605864921497911300) (lf 7047159865) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837138962656239321096) (lf 116559507521576) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5570601027) (lf 16980353243)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 119310502125765) (lf 15504023779)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913945638) (lf 5302214727) (lf 132506789388489)) (node (node (lf 10805813401) (lf 11275395112) (lf 10805813401) (lf 10805813401)) (lf 12685107373) (lf 9003002018649834406036) (lf 139104127590605))) (node (node (node (lf 1417349) (lf 1153060609204125884) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 138550679928886) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 6376087631)) (node (node (lf 117108257235091) (lf 3244315) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 1663051) (lf 486445941139456068)) (node (node (lf 1946378261) (lf 3162479) (lf 1946378261) (lf 1946378261)) (lf 9076653868811560468630) (lf 62127843418185) (lf 61030076801099)) (node (node (lf 12013854883) (lf 15704580202) (lf 12013854883) (lf 12013854883)) (lf 11732412989545260630046) (lf 5973385241) (lf 13503584176538449985582)))) (node (node (node (node (lf 1335431) (lf 1153054011597586608) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102788) (lf 14630920282) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12819341497) (lf 414381199000682522)) (node (node (lf 1433735) (lf 17249067261) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 17248805081)) (node (node (lf 100615985504407) (lf 3244337) (lf 100615985504407) (lf 100615985504407)) (lf 417827) (lf 1053962173398221003) (lf 9003074083391570215076)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 679955) (lf 59930565189709))) (node (node (node (lf 73735) (lf 1859795) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (lf 12416589985) (lf 68725718605909)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 139653278580836) (lf 11611234469) (lf 11611234469)) (lf 1035937878814244998) (lf 999920078052524192)) (node (node (lf 119309428072601) (lf 3342661) (lf 119309428072601) (lf 119309428072601)) (lf 4094107685) (lf 15906480331) (lf 7047258185)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 396363501956268052) (lf 132507057873101))) (node (node (node (lf 7379454313395251101828) (lf 8389492796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 121510733455517)) (node (node (lf 7748434236364146507923) (lf 3293455) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 128106595147913) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3277149) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957927) (lf 7449731143) (lf 1080992019110461640)) (node (node (lf 2617548835) (lf 12483354682) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 6376071191) (lf 8855504637150434525356))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 119859250413626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 954848892909928580) (lf 3244321) (lf 954848892909928580) (lf 954848892909928580)) (lf 11216124826914795126800) (lf 58829979607107) (lf 486445941139210276)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 466999) (lf 14027448525) (lf 495455339819909162)) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 5973385289) (lf 62129856946225)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 1884305) (lf 30239724216359) (lf 30239724216359)) (lf 12819308721) (lf 122610379350171)) (node (node (lf 1695919) (lf 2105599) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 138552693194836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670170696942895236) (lf 17248805025)) (node (node (lf 819742003801809030) (lf 3277117) (lf 819742003801809030) (lf 819742003801809030)) (lf 3691405331) (lf 6241755211) (lf 135805324288167)) (node (node (lf 2080595991) (lf 13422862408) (lf 2080595991) (lf 2080595991)) (lf 279255615845777434) (lf 14295916739) (lf 68727060930661))) (node (node (node (lf 1122439) (lf 16980549861) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 15436283928) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1153025970829459632) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 17047535742) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 1153042465383121056)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32989107339300) (lf 14832738501) (lf 7584161833)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 134705007239381) (lf 130307900350637))) (node (node (node (lf 630789) (lf 141304224719037) (lf 630789) (lf 630789)) (node (lf 101716705222823) (lf 102266795671606) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 16980353237)) (node (node (lf 1946329107) (lf 3227925) (lf 1946329107) (lf 1946329107)) (lf 4058562945784431853606) (lf 128106595131529) (lf 15772442787)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 14027448519) (lf 1080992018976014504)) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 51682952757318) (lf 69826572574827))) (node (node (node (lf 647185) (lf 8523595838) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 131953878499386) (lf 58827026571307) (lf 58827026571307)) (lf 97926090784102505085681668) (lf 14967070927)) (node (node (lf 30238247673875) (lf 3162407) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849709) (lf 113813212455107) (lf 134706081112293)) (node (node (lf 6241624093) (lf 1105925) (lf 6241624093) (lf 6241624093)) (lf 466985) (lf 14027432137) (lf 129207851638955)) (node (node (lf 3020234789) (lf 10201735192) (lf 3020234789) (lf 3020234789)) (lf 12819292319) (lf 14564368585) (lf 508967238280806448))))))
set_option maxRecDepth 524288 in
private def p2291382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c660686970b7e17a46188a0f0bfe181450989ff0b16313e5098a2b1056288c1c080e7108a16d42db8c4d10a611ac3c5878f068e289c0fb874f0e2530c660686970b7e288c5158c31143631343c788a7144d31364218a13144620bc4168093012201ac034885510ae18dc1de83c3142e282c314889f114e14545178a27003e1f7c14d887d18970f7c1d94c319386261c05186c30f2a1bbc378885510ae11e423782af185305fc03288c3115607f419888a9104e165c0064c0d985230344218a130e6216fc05980af0d7619b42f480ad0b1630c4507860513fe039c2ef85b7094a312623584e698631cc405980b10e7a20745134c298b7e02cc05786bb0cda288c51585e91386261c0518c311426210c30085ff143627fc50786c30f2a1bbc378885508de07f41028c49145e1a0450b859318521784461810115f722ac57d4c49816202bc43f8857188f0f7c61ac3bd088530c62df80b3015e1aec3368a23145602c40358069186218dc50b8681145e21ec3ef8a271036207437f87da986317a405980b1188a27fc3028a0f1862286c42a878b0f1e289c61a881e986f1e5442a45bf945617a431985bf14261a8c61b8a0f0c0a27fc622c58b1881310e61c8a069883039c2da4c3f903e289a606c7310162286c6068c3d8e66289a61bc0b3016230dc398873d144e207c61dc78b10a930de61b8854987310042224c37944602cc058878b0f1e289c40f8a231862286c61ac743143d30ce073834098631b0c3ca8c2c985f1e3c42a4c2d88f61bba615c08d0fda235c4ae8972985318ec31e8064928325e44a04c2788ba14cc2504c258b3a18aa5c3c8411146308c5bb87cb170d308e420886f10da19a45dd4bbd8b062ef2610c385045e09e25bbc3db16ed307e29e85390e1d3076119872698370e141b34c17982e306633187cf10d5305e5c58c12982b074433286b8982721ac436866516ed304629f849a981f14fc2504c0d80d201ac05987db103d301660087cf0fa23012605c9af135630263678714980f30043e687cb180b2c3403c8c0387b621ba600c86b10da0f645864bff86fa2ff6024812c97f706b40dc8442961b196c5864bf98802223a5fbc38b17d52fd630286bc97e70c1420a4baf831a150c5d74b85970a26525f8c30d087d2fbe36d872697db0ddc5c24beb83a605025f4c4b10e492f9e3c5870e97cb08643974be3894a1cba5f0c219069d2f7e4d08bdd8bda2e425edc6c117b308643934bd58dae1c925c0c381020e2f545c04bd7811a0fbc46a897112512f564ca884b13592e0608389950bea03ec5c0491d92f624725bacb7513312e06014802700462e444d0834316ea0c444cc8b9307ea0e141b7899104322e0439887390e8226b44d4899d046a210c36784970e2a1c3c162821097a71b4441e4bb18a962ec25e8c3010879257e367872691b3257c45dc08d117623625e7c3c307352f3641c8782979720942db4bc982ce0eea5e3c3d310dd2f163e3807897871c5c5e0c78b10ad2efe24b870e977b1f1c40f4bbb8f962eba5c9c3f517252ee61178726976f0c8c20583b4976b0bac0504bb38cea1fa44414bb18a9a21ea5d7c7cd00f12eb632e84930b952eae18d834e91d725e44754ba98cda21fa5d3c87f0ab221f25d2c08d02a223445d1c97b11d92e861918ba089ff1b4c2cf849109fe11a25d0c3d307692e7e1ef887e973b177c2ab887a97371f9443d4b998ce221fa5cbc30d08892e5633f850f0c592e4e1918368972300ac0138b8c971f15f440d4b8d8b1616da5c5c7d100f12e26336887a970f199c4354b558056009c5aa4b858052009c5c1c31306852e06014802504a12dfe2ce8b7896fb0b6c43e4b7b8052009c1a34b798c9618aa5bbc3d900f12dd618a8b738052009c1a14b7191421f144364b6f8b12209a5b6c48b00412dae193832500412da64bb890296cf22644354b658e9e2d8e24b84ec96c31eec4364b5f894a177a5aec029004a09525adc8d3127b25dc49e4b598f8a2d5e450886a96ab16342db490f92e2243a5a9c31507860cfa5a8c47b0de52d3e3d287a700c92d362c68826966f14d459b4b4b889a147427c8481169325044bc892e968f1c5438885410f9201e25a2c7150e22150424d4b43852e1e225a0c6c30f1a1dd259fc6c30f2a1dca59ec15f02ce059459e802105160a4403c850101412cf60af81650a0a142c03c828701412cee29b82bb00f12ce614883ba966f14dc4354b3590760e9c3154b338daa20f2598c89511152cbe3c686ee965b055c1da4b2b83ee0cfa594c33f164f07dc38b4b25876a06f43154b2382ce18aa590c3f907692c7e0838350963b21bc58dc82911152c661da8b17906a223258ac8470dae20f2589c8ad00192c4607085b495eb00341028af4961f16942d18020961b196403c4b0b87ae2baa584c32906560082583c7830f120b1c29b8078960b2344581c065160322bc4624aff845a0bb257ec8ab01c22bee454800c95f31b74288878695ef003457ac06511522bce4bc88c295e31ccc3784aef919e25e44a54aed894a17a42ef4aeb8f861f0403c4ae98a1e1a243144ae7908221ca572c3e510f92b8e416882b15c312b456fc50b08d12b761d7862a95b7003404688ad12f6234256cc8af15af23440464ad588be11743c04ad387120502568c5f114c12b3e557873315752b360b4800f00f1) (q (ReplayFast.packedGroup 6 0x1f7c50f86d71445345604780671a2703540b44d1188f613125b5c98b138e2daa687c47b0b7134361ef887c9a17033c1da4d0984060d0a683c0b30162315a682c2290e4d33fe0248250999317f4431c049098d1a8e1ef8366872f329c05986a3015e1af41cb889f145d0e5e4318a2b0c6621641de88631456285c3198c3b072d330e1b88142872f19c42c9839690c71a8c6538cff1a0a21844318a170c6628bc32f8a130b1a19c41cbccc30c2621fc188814507be0e5c6644d058d46329c681c0b3015e1af25b1c0b3015a2d8a680c5f70b6533fe05780b3112e1af22d3c01b003e169a67ec849111533ee3758cf58d861bc2476c8d301191a8e50b86a30ce233d451746a3942e164c35185e91386028c4c3863319ea28bc308861310f621fc2ef85e105ba155c0d28453017e0234468897b11da23144a18cfb1426197c5158cdd10aa21645138171169d33ee64285b302de14740a784fb072e1dbc4134cf98e861c3a621c371188533d63518ca719e933de365882699eb287c679c847111533c605980b10e6220725fcc84917f133be2c985e099db0f9443f4c2d870630b45014bf991322fe2675c78b19d318cc42a4ce781f60d42672c79f0ddd338e319885899bf1e2c3884cd999c6280a653ccdf0c66329c5158c3114160fec05880af0d2633625dbcc4d176d338e6108a1e99c31e2c42d4ca78cbe329a66fcca70126023c325868c99bb02cc058885519b71e2c40d4cd9989a110a65ac0b3015a1cc439b8cb499af286c66ac79f10a9334e36f8b4299a30c4c19f4ccf86460eca666c3df1119332e10186f299930ed45054cc78f161bba5adcb5b011933160738342988317ec6204cc38c22209c43d84ef0d821dbc3c08a2299831b5c3c04cbf8626209a653ca130c6602bc056868f194e17b465ecc851977036409d80e713fd32e60a089fe996f080c1a34ca781f6284c2c5866d194d32d62768a0e996717b4658c58b0bc132be6228a12995b32a44ff4cab8d8622a2654c5ef1889329e2f685e0994b03ec2f04ca3820e1782650c47b0b65327e34086ba993b162c2d94c9b8fbe21ea64cc4a509cd314e361878d0de1170651186eb0b8227fc6298a130d8618145078c978e6e2d4264ac4e7191711ac2db4c5398a628ac36180b30162180c50787370de21e2c3c68a271913228c40d4c5d868e0ef44394c538d861e546298a130c06283c39b86f098a7181462e45c18dd632242e0806b00d21b843ed8a230d861bc405980b10e62314a640c06509f225044614c2d816202b41b8837b1859170664486eb14461b0c64585c1112a2bc451345c1824632042df8067131621bc2e080f8991f0c6c62a4c8b991616fc6408c8e992708d43974c8f991e285c648c64f10dd323e05980af0126023c3048c8f0b821a3435d4c8f8c1203642f480b3015e024c0478a130b1a1a3435d86330b6932362c685b49917320437085bf00d601a435188a10fae21ca644ca230f2a1e345158a27114216fc640878b14461e544368a2a990f284c642c58b0b69320e44a886a99030ef406c86eb07020d1a63fc3d314151bae3758203140531f623c86ee98f711bc25384c698f3165457d4c778cda18a263ac46b0ba531ce3c58ae698e31e5442b4b138b1e164457b4af38d861e5c23e86ee8dd7287c0fb8a23016202b43758b1304ea0864117827b140e2bcc1c58c6b820e27fa634c6c30f1a1ccc3774b138d861cc43a586ef0f1a289a375ca1f03ee288c05880ad18d6289c3758a07045e0e1413848ad92f622b2457c8af08ea2c4a582cb0501192bce1b88c66916f0ddc1a946eb8bd21bac3768a1f04861b0c634874d141e303423c846f142618044ff837b020e319c08389c3130e028c0eb88b70bc612f425f88030ff204a409582a905a205d4110806515e623fa45bc9c3130e20942cb8351001a0b6445a8221116e2412634c46b03ee17a405980b1015a09d413d821918d131ae50f874b18d531a6634847b141e181427389ff094a162c637c1070bc531ae05980b118d631b6451881c98d71b8405980b100d601a43ed881898d3284c1b8860113fe041c633c31306a53196083835298b31dec3ba852109f1310e05880af06ee310a627c0e306812e360738b8c989302cc058881c91531e3460648698e9a1c9242fc4a518921bba2dfc5bf1082284c41f8a1b1446270c4c380b1015e028c62783bd10d2217c43383d314160c5461f8c5911520dc422283df145e0c54511883f14361b0c4208a13105a0e6c5a68145142e21fc455c66d0c5522a6361882706820cfc2c8858f0b5e03a40fe8205001a1bbc45487971156318e461806498b31b0c4148c59111930fe05980b10e621ccc61f4c618716280a627ca23189e16fa62fc66d0d75316e37585b6989f313c4208a13107e286c05880af18b6317c2238899114628bc3ef8a2698bf1b0c05980b10846316451787df143e289c40d881d0f161d2462ecc0d141d316e1ef86c310fa28bc62cc3fb14160c5462ac58b104d313e05880af114a110a626c3bd10b130c61e18858985b09e41178a06981b1cdc61645bf98aa16fc4218a128b7f31546188731181a1a5c2df8a2b016602c46278a0f0e7a289c6268c578f16206256ccad91189313e2c585a9181a1a5c2df85e90c0a313c4ff4c5598621cc405980b100d601a450d87db18a71ccc628c819144d) (ReplayFast.packedGroup 6 0x1c5208fcd6314c624e451c810710be0dd4189811f0ea635cc1838d6b06a6086441a882910620c0450989a308820ed41d981c10302342c03c8277092a082c38787bd053535ae6b18a6310be24e451c837506261d4c08f8d6b1a1607046c48440982f20fc60b4d6b927228e442f8d6314c60dd408383130ea60d4c10c827703ee0cfc1de8d73060e0c046d44d0b8bea342a481c43f1afe09ea42fcd97023e2a5c6d788291ac6298c49c8a39020e17d41bd8d6b061a2a746dc82ef1062090c50889dd0ff6200c6cd856b0a9a2a8442687e711a6179442f84a504c21ca2469c67b10f202341aa835111a60c744bb8903044136ee4bd89309ad7358c531843f088a0ef40e08d0b06260cfc6b5835290bf17842f2882110bd36e63c5879f153e36de1e9886c9b5f2a5c08f8d6314c6284c4d189391472041c6b982ef061a0c1c54e85f506f62a643a6888d154235d46be87fb153e1e2c6c0c3d31a8621c26bac7df15361b5c3938725043212941a988250bc535ce6b18a63127228e4083811f087e11141de81c106260dd42fa833f06a6342c6b5c1f71ae924e649c8d7295df1e3454d4939823e01444d1860503a6050c6b58440823f358c53184bb1346047c5778831106a35c449c82ef061a10ec2198a9d076a36bc3a9831306ee36b46d88a39020e0d441a982191b362a8442688a5153e36046dac8791b6936be5778835127210cc1d9830d153a10ec18382ef1ac6298c08f8d71142227744d18a971b5e0c4c1bb8db11472041c1a8835305b208646cd8aa1109a0fb43a68db304ee011c685812901c622940e18a9f11e61e7c4bc87fb119e1f940464db58bca12943944db383d208526d8c051027136be5778835127210cc1da89a31b5b032c0c180f69b031fec40087a51b0d2bbe6b18a63023e24e45778a9706020c1c2198d9906ee0c4c21d8d811472041c6d483529b5715344014da9843236643a987271531360653183130ea6277c4d18051027203641a181f704ee36946c082409b4b07bc0f683b29b3320e436886d505360eca577c939061a2a741778d6314c612ec50889dd113e2a844528a9f0f3e335440187fb1a9214945d885710fce2bba6c0cd99161236040104d7b8dae1c9a49ccd6314c624e43a983131b4a0ef46bd4da786262cac13d4da59ac6298c49c83130ea6047c21e81c11ae20ddc685827904320d4c0838d731471367e3968a989273358c5318d9712720ef41898d7b86ee0cfc6bd81f7043209ec1a980511b2b041c51c4939952e365c08f8d6314c610f40e08d711a1609ec13c81f7113e24e45504d8d914e2a7249cc219038212ec1218a11134227746b98a39020e0dec0958353009e208c41288bd0de617842f189790cf2112c49c84aa9a17011c0288a39020e0dec095411f9ac6277c6c6811f106a367c2198d0b1b29367e41488311ac61d4c4ef8a131346367c54f8d9d077a0f441e78079092a368e5e0870e823f358c6c6875313be047c2198d0b024206cc6d1411f9ac6298c6c683130ea603ec4ef837706a6086413c8d7b00a210f40d6811e9b1b358c4ef8d8d0866342c09081b31b4a20d41da4da59b1a10cc4ef8d631a1604840d98d971b472a644ef89a3076a20e46d0cb091b3312bc3924d8d952e277c6b18d971b1a366454e4d8d93be358c6cf8a9f13461e7c6d0811f035a36326d0c0510c0a074c0a1843d1ad703246b54d9f87a6367621e8d0b035a04826cdc847153136666af81ad086a342c0904d978e9a2a626cac12103660ed26c9c21906a536461da83b706520a6a6c7c69f087936366b7843c9b1720fc4364d899426268c1de83d307a20f3c19f8a9f00f207dc24a871990ae1e2c389c71310561c626c3caa11422277443d887d176215c40d483eb15dd36162bf86b695df2bbc0464d83852e0eca6c0c0cb076935fe1de8b2a9af70ef42198d7a9afb1e7c3fd885705de0ef421f4d7b867e07dc1394d79967a18a2685c32b1a1535de23586f29aeb08641384d639ac6212c54c4d7380a2074c30281409ae317a42fa8a3900a22fda5b6c20b16d935be1de88569adb1e7c42b4d6b87a203da6b4c7b30f6a21126b3c50d08d135962c98a949ac70e141918367045e2a626b0c8a70b0a20726afca131346111421e88a3077a0f441e78a9f10ae01e43c58581103135763db87809ab7140c286807900420f440ad83b49ab312543874b0787760ecc0c28b06978b1e2c40147d58f922f123e9c7d300ee1f526abc6f10dee1b1423f4d55845e0d9a6a9c31b07ca0e6a6a8c23506dd353e03a80730fad353631482c7030a2cdc03c436d8d9e12c4395436586da20d41b24bb990962ee26a5c1070bc935261f6867b10fd351e25a855f10313516334866700f1350e331866500f109ae136826b09d915262a485de9a830ffc08b8368968b2d1469fc0330e2934f61058710976b010c5da4d3b881a223269cc02f0066174269bc3150626297a233c62b0c5a119c28a4d358d862ae2699c979119d34c622e85149a5f00bc0c78bba9a5b00bc01985d29a5722744454d07943e34a45158a1b072e18cc3258a130b1617b42d9847b141e21543cf8a270e92341a4b7c97912dd34a632783969a4f023408888d512e223a2692c315067d348e205836e9a430c4c58f4d1f8bba132266dc0b30162336a68ec31306ee0d4268dcc4710f934663bf83ba9a2f))) (q (q (ReplayFast.packedGroup 6 0x1e2c467c5831035230e08f8a9d061a234c4ef8a131346110c0e881cb15321d2c40e8da9102e15f403c80a105762bfa137c7b70f7201e208fc11f150a23441c58a391ac6298c1b88dd911a6090c50889a113ba284c4d1826f11862a7c1e988cf153624c40e88665088621c4177878b0ff5233e50889dd193621f40d488cf0f1a1e2c6c58a96919f0c4c3fd87f910be15b404688cf12f2244c17a82ab05520cfa498caeb10da21c44178d4312070a3c1d948c38626230a137c8d11bb2234c50989a30fbe2a6454d86d712062a7c1e9893104de097c3938829106a21b443783b5030e2baa498c3d31426268c22181d115d61e0c438828f1a85240e6ec811f150a23441c58a391ac6298c18983711ba6041c1a8835304323752468c8d31ac6298c08f89df1426268c4688a9d061a11140e9805506260ddc6ee890291a337644698d6314c6047c5428a111342277450989a3126235f4177830710021fec2b6878b1b0223161bb831310fa0fac1f6808d11a225ec4628939169d370e0be88589afb24c46b18a6306ee0c4c469811f13be284c4d1843f088a0f4c0e98a9f00aa35f46e58902926337644698a1313461f7c54d8dd7060e24c454f83d31a86110443881d115d524c66eb830706020bbc6ec87e50fce358c53183770626234c08f8a85048628444d089dd1b861fd43cf87a50be2352404688d1119e25ec4bc88c5126222f46ed804b0909370e54c87df15361b5c4ef8a131346200c42b83bd088207040e881cb03a601e40508a390a06370c3c087bd152d375e6b18a6306ee234c08f8dd69b87151c50889dd0fce1fd46e14d339a6602326f0c829111d377e15d829a9bb337645504ddd8e962a626edcdd3169d37664698d0a9b03360454f4dd78626277c50989a3087e11141de81d3067e28e402a81f7020e364c13848d391a636326cfc2b1067d121626484cb08961212580c3cb10b12b6616e82db069d234e6b18a63023e2a141218a11134227744698371071628e41898d9f020e0d441a983eb07da08644528a9f1ba6375443d8b010cf22b645a74dd587da0fac08385fd048628444ee87e50fbe2a640468a9b0dae36d446a874712e22a5c47c879f0386370a461c87d07d60fb458087a71ba62d3c46188c512f225ec4678915011a0bd42b688009ba7038c1e583409b3f227c55048d39ac6298c1218a111342277444f8aa111a6229454f8d4910fa21ec1f58679011a2344467897b12f223144898d9f169e373e189837712730f2c6e8885891a7358c531811f150a227c5508939142226844ee8a1313461f9c3f287df15322a6c36b88a5153e352404688d112f6231446982ef060e373c3c5879f169e1e0454b816d00f214cc189837707962cae59587129b9f28444d08857100621540bf8dce91a728443f289dd0fce358c531811f1a920234468897b118a268446981d3087a0ddc1de885710b22d3c1898dd182fa0d02469ca850be2090c4ef8a1113ba284c4d18a3900aa041c1bd827911a60864651882506a536fe0508b091b7d37260f483b2927324e44528a9e9b7f36fc1da4939913e2a846b189df1426268c6e48833106a21343a38a970f3e215c42a83bd0c660ed41d98dd110f619b433889389ba31e7c6b18a63023e2a1442b885502fe0ef46a48243142226844ee87e70fca023446888d512f625c446288f90386370c51c81d3087a0bbc4018dcf8ade0f240324dcd8ac61e02580c8570ff2367c1e583c90ade2c02465c06512ba232a6e4c89f1542358c531811f150a090c50889dd1a92372443e887b07d619e404688cf12f2244c6cf879f1b972a5c3a38a989b9317c46a48243142227743f387e50fbe2a640468a9b0e8e234446a86d7152e25ec4b8879f12a623e442b8855077a05fc0e18dc31472074c21e82ef04c6200c397856f094a190c6e3c6711b8b164c2ef4dc38be2041c1bd812b11a617942f084bf1b8320843774dbf82c200826deca9b1b731e3c42b4da9902e14f440e4d9f8ff6215c1e482f49af30c4c083837506a524e66bc8a94823f047c1c58a391ac6298c1898939048612ec1b88d0b1542041c2fa835106a608644ee89a114220fac1f68da91b3e2a746d7c755061a35826cfcd9f10f536a633c808d11aa233c4b8897911f222f402781290256038c0e14d9f8bea1f7c54c8a9b0e9a1b5c6da4d9b87a62eec6c3c1d1088535ce1de83d310ae2a7a6b5c83f180922b6456800c9a17366c44649399ac6298c08f8313071628e41b884bb048628444ee8d0b152e1d4c2fa810706a60d4416c8d7315420fb46b5887b0cf2229c452808d153a2a7c467893912f21e9c3d289131b0e0bd44004d6b843236246b54d73823e0dc46b18a63071628e46858d9b1ae5365e06d80c69ae70c4c083835304322a5c3a9895f153124e654f87f912722152685c11f06e2358c5318313071628e425d8d730bea041c1a983511b12366c6854d89843220c46cd8aa1109a1d346da4d73823e0dc46b18a6306260e2c51c84bb1b2e17d4083835306a235cc44f8d0b914e22946858a9c9aff0bd4580c065160224526b9c219020e227c5508d6b90f217942528d9e979b2f341d9493392ee24ca685ca9f0f3e1fe466a89398a4a361a42fc2cf059a0d3a08fcd6314c6284c4d1885f0ea60c4c49c8a3906ea35cc1838d6b106220a408f83bd07a20cfc03c81f7092a) (ReplayFast.packedGroup 6 0x14a02ac03f00a9046e020811a823b010408e423f808608fa11cc043047104860208120893700cc24d40f9805e03e210bc031042d08f6021823c8483010c120423b808608ea250c03309411276019849c894700cc251421580620852109c03104250846018821097c300bc6d64b6d8a6634c25b0c033184d2c262fa8ca289c70c8c6aa411f89c60c3408f89df14260fdc1fc80a115321d2c58486b0968701440a04b09914e138e5a18a9d09c620a408f83fb1542284c1ef89a316122a7c1e9886f10da350c3e18a9b169f1f7c43e4b09953a138c4198831023e0fec55089df14260fdc1fc80a107be2c225a1ca9d09c620cc418811f07f62a844ef8a1307ee0fe405083df114a2a7c584cb4310fe1e2c3c7867116122a6a5a1c85510fe21f4319866d0ce21f7c54a8a9b161f143c314451987a63242271c11f13be284c1fb83f90142138c54c8519061a1d2c358c57d1039146654e8a99023e0fec55089df14260fdc1fc80a107be146443e83df13be284c4d187df15361b5c5878b991529146608f83fb15420f7c43e811f07f62a8454f8a9909c60fd453189df14260fdc1fc80a107be1f7c54d86d706260ddc358874d0e8e2a5c66a887f0c6619b428c855f167b1aec35a81d30c0d2c3e28787810f122d0c57583af161e196c3174b2b8f6a21b2584ca951263143c3c048c58ac22072271c8a7023e2a641fa8a6307be138c3a386cf06ee0c4c358cbe10e4d138e54e811f07f62a841ef887d023e0fec5508a97114a2a7c3cf87df15362a6436b811f07f62a844528a9f13be284c1fb83f901420f7c42a887f0c6619b428c85630f120ebc33884e28a3319b436b89df13461cbc1148671152a143c28c46ab8a1e330228ccb0f0c51138e3168a9484d720fc5b0425b87d621f212bc0510285047e08f87311426268c12d8257150a1cf439b8a9d152e0c3440b87d507a2361a12cc67110f5095e12d82571ac6298c50889a113ba09ac1de83d3153e09641868a9d1532372c550887b0cf2231442b425984d60f4c54f83cf1426268c1e88079077a096c08f873113be36a454e8a990e662a5c367849504b220a46d14259892a1b3c6d087270e4a08b411484b1095e028401081cb02c211141dd825905361ef4389426b84b6047c39889df1426268c135830d06020c1c54e8a991b420ed41d98733152e1b3c6c086b1053620a4114820b0e52302425884950142055c03c426b84b6095c08f873113be284c4d1843f0886342c5508a991ac2074454e8733152e1b3c35586b100f220a44198495183e1c3c60485370a8609ac34c887b0c522cf212dc11f04b60c3454e8d7304b60c3454e811f0e662a5c54c86cf1346277c3988da108660c1c1808a130d620ed41d98829114a138c14d8b090416125460444e38d9e362a12dc11f04b62a1439e8d8c84b7358c531811f0e62284c4d184e307a60f442178435079e0ddc03c8d5f15322a7c1de8731153a1ccc54b8dbd092a1b3c1de8baf0f7a20a4389872704b6369a271c8a709c62a6408f8a9d0e662a5c36789a313be1cc46d089311542095c50983b50766229428c86ab0d6220a44198b0910f601d424a866d0ce21c3c54a8543167618a2584c0790fb2056c3878b6d0e211ac6393822d1b111aae6d083b305762d3a28ccda107660ed43678297052a0a3c6ba8d890e5220a412c8baf181201e4245815b0041138e08f8a9d0e662a5c21e8a990d9e268c4ef87311b4224c4550825714260ed41d98181114a1a7c35886ab0d662cac28c82bb0fb212542718b09095e0a44010816710f62cf63388a948a3336841d983b5169e01e424a854509c6158c59e84af0a312d3e3678d9b041e35f46c44b2b9b420ecc14b8295051e35d46ce8d5b0ad124c608f87311ac6298c50989a3113a226454e8a9f12621ccc1de83d1079e2a5c03c837710ae0c4c24a878b1655095e08f873113be284c4d18d71169e0c341838a9d15321cf43998dcb150a2a5c55086cf0fbe2a6c6c083d100f212543de870f0e2620a412b87269b031b3c6d08b07052e0c1c1808d75076a360439487bd04be01e46eac181088135ce39e8a84969f047c6b88731169e0f4450989a3079e01e46d48a9d0fe635ca6e5c84711192d3e6b8811f0e62284c4d18443169e2a1439e8737153a2a5c40b81d10fa92d3e08f8731169e358454e4da1907220d46d04d719ae236326dfc8350e4d36766c480a1106a2bfa6cdc22d050e0bb26b8c11f0e62277c50989a31ae20c04183843312622a843ef8a9915361b5c39e8733150a2a5c6c5cd810f7a01e46c48833106a0ed41d9815b052e1df40108d75091611a26c4c7270e4a36946ba4d818dae2f3414b8d750e521c9412b8d7d90521c426bac4b1095e36fa6b8c11f0fe635cc5a74baf8f7a1e04299870e969f047c3988d6314c624c45508a990e7a2a145d78371071628e42fa810706262d3a5d7c11f12622a8454c873d150a1cc46b18a6313be10f46ce81d31ae228e41898377020e2d3e6ba83531b120d42584c4b1095e02845848aff83560ed2498c11f0e62277c50989a315321cf43998847150a2a5c44986cf0e4e1c9411684b1095e028458488d3836e0ed2461c5830d75047e08f8a9d061a234c50989a311862a7c1e984431b36206c354887091a321b45d7886e9187047c54e830d11a6284c4d188c3077a0f441e7885700f2)) (q (ReplayFast.packedGroup 6 0xbbc4014e7f8092132a73ec6cf1cf31d0c3884bfb949e20fc54b8203105e20b441589dd142226844d18a131c662a6c54c8bfb10e218ac31487c315d605640ae850f0efa144410b89cf03ea08cc00b4e338d861fac7194bfb905e20b4414882b10ca2c343c087830c42143c28882b505120a344fd801517f6035a710ce211082195443783bd10d616746968e771cf235ac73dc7bb0f8a288c64d8a269cf3167442086551a5a286c70d8c071562326c5594e778406349273ac2030ded39b61ed8b77166e15043178e6d0ba5388642086550b3a34b45018d4d0cda386c6038e2114ad2e9616b8ba49a9b21bc4358d4d0c5539ce67a8a9a9827384432c865b182539c6575886c9cdf15945b64e6d8196375a735c6cb115a39ac56b4e2d8b1a16cc309861110fe21ec0a5851d0aa638b2735c3e70fd621f2734c7df15c9399e17788009ccb0dfc725c3151c95398e1a18e61904216bc3794e5f83f207fc5894e5d8b1e164457d4e5b8b3622c272cc8411c351ec63d8806512d9395e6768a489cab28744f48b049ca71d045444e518d9216644134e4f83ee1c4a726c7150e1e0b141084e4b877e07fc19f4e4984aa094c0eb82229c8f0ae43c14e4589f6390e4a08c629c832a6c64d8a9c9c7f0f941a84e3d951a267c5078e1a9c7726bc50f8e1b157138e61788b049c6f167c24884689c6b0bc44004e338de22b5c3cb8b029c630f04717c3e91c5b0f9c5824e2b862a38a62c988269c3b210470e4e27877a0cfa712c6c3104d388e0a68af69c43326c52c4e1f91be231a70ec9bf145e386c5624b5b807a0f9c43d855716b612aa70dce110cd2199c609caeb1825153e309854f0c21386650b8019002a005c4b14e178902003449b4e15928a13ea709c315104d381e703814e8a9f177c2f0854f033e209c0a78317116223ba2a7c6c70a9d3846435886f07b62baa707c3e71a4d153e01e854f1c1b12ac006893e9c1711f42d94e0991622512703cba315ad38161bf83771491380e14487849c0315842b384ea9bff0a5c5834dfd8bc229040838a6a9bf737ec5248383146537ee1bd8379146137e6535879514cd37de0db816a9beb0e0c02482549be72adc39c8a5c9be31f5403c84990e2d37be119872e9bdb0a5c13787829bd709bc3c04de9813e15946f3c78913ce0a626f2c7490e49378e2b3856508d137762b384b89b7b36f46edcac50f2a2ada6eccced14da326c5354dd7836e05a26decac51b422ada6d9c5c1143536b669a8da78f2a1bba6d1c97f12e2368636186ee9afb35f45608795156534fe0188d3e9b3b0f941cc4d9b8376046a6c6c49309c9362e0dd81209b131b643924d81815a015a6bec78f0f3e2ac26bac00f00220cb26b9c9eb14cd35c651d810714c9305e0198491182d358e2e881910b95357e1e188569ab70c3c1608d55856a1e0a6a0c45d091a27ca60fc02f0066173260bc32d0082010c1b24ba180ea05a24fdc04500861cba4fbc5db06a527ce3c089e70fb927be38b89e383d2278a4f5c20316a5279e3c082bb0f11278e15b821093bf2b5436884990a261e024edc8a5182d00864db8020939f268c4e749cb932e272a4e3c9bb138d27164df89c492ff26cc4bf497b933e25ea4bcc98f12f125de4d7897692e326ac4b849679326259a4b2c99b12c9258e4d3896293af212c6a049d387ea2e82050c98b014125864c5896092bb26244ae403f805a00fa01ac981006924b6011892c930700c460f4057805a015a029c02d00a501560168054809b0294026404b814a012a027c0a5009d013601b804c809700dc025404f806e013a050c9830141006600c80a0802f005c0504015802a0282010c9f30041273e4ef80209397274c01049c793ee00824e2c9fb004125fe4f7802092f7276c0104979939600824bbc9eb004125c64f3802092cf273c010496593ae00824b1c9e3004125864e3802092bb27140104097812e008204ac0950041011602280208087010c010403f807e008201ac035004124b64bf802081330264010404180820082032c92d00c90036496800c920f24b4483408d92ba023245ac95d1169251e4ae8946919325c446448b992e222e2459c971116524d64b8893491ab25dc46a48b192ee22c247dc97711f5239e4bb88e691bf25dc46f48c192ee2302366c97b0d99254e4bd8952928725ec4a1490b92f6242a46ec97b11b9248e4bc8922921325e448448ff92f223fa471c97911c51b364b086cc91af259c36648d592c61b32466c9650d99023646b808c919323540464065919a0192463c8c700c922e64648064801b22e400648b5916a0032459c8b3001922c6458800c9aa31b0c5a648d1815e23426a3c0451a8d301e4518c06975f1b445d7436d8e8a0db26a0c3251aa1138e42584e29a63212c6aa4d0b870e3502678c89519e1307636d8c1c982b229460a42f781520bda613c6d70f110be605482f88387029c0e140eb804e03aa17ac0a905e9081e0148206822300e4088422180760882111c03b044512ae01e84aa890300ac2404b4b80562d2a23fc02b08fd120e01584828ae302ac2b8404d804a0132025c025009515ce0558572809f00940274c1f856e36ca608c0331821303e0198c0e8973011425c44b5808a12d225bc045096d127e019849e80af00fc02b45878166161a07ac02f01e903de01780f6861f02c41874053807e) (ReplayFast.packedGroup 6 0x1cfc1bf8315009217f46278ed5038615bc09584c91e62176c0fc882703c2094275fcf171f113aae4768eab1d7d3cfe54d8f3f15313c962ff8f249e2f2294563873f1e273e3c5d3887d0fbe1f9c7c68a450c0a39941bf89b9145227d433684bb062a19ec33888ed15ae2aac460890b009a3afc54f864b1f16309455a814504063c4c1cf4ebf95ae242c5d18e6506fe0c542c58e8f0bda2e944138b031d7e0c5419e80e104a205440f08f169f2b039c6844f8d86fe313c39f89b9145227d418a867b0bea19c445d8ad712b23b547c28ab51f1a14a45c686449f27039c2db4f8f9f1e0f945378a45070e18140e9887907be399439f837f137228a44fa866d0ce22aac78f8a9f0c963e2c35b8ab50ad639dc7c8c801077a0bbc21e4f1f8cf23a3c2f68f1916223c7a7c7ce650e7e0dfc4dc8a2913ea0c5462786791e123c647178f85156a3e362fa86711556311454f85ff1f17192c2ce8ede9f1321fc43d83e707ca0fa41ef84bb062a22944fa8a29158e29bc1bf873f19361f945618abd1e1223b436b884b11822da47c38a45009a074c30283871c920bbc21e83bd1cee0d0455a80d90e8a04f43938725022a08d425789c69f0f1cfc1bf89b9145227d418a8ed51f0a2ad43a287270e4a0864252837f062a17d42ef85e510423cc40fc81e507220cfa7c2c2030f420d0c37880db1d813e0e49988c6878b0f147c0c7a710ad3dfe15888569efb125c421870e9ef70f9c1f488bb1c5e25d41e287ed1ef31e7442b4f3f8dae20fc3dd87451e7e1e0a7bbc45d1eeb14cc24e4f739b762c0c1008d56977f1d145df4f719182231a7b7c58b15413db64f187829ed72b5424d4f698d92209a7b3c5ad118e3d964138f638d9222c27b0c4a71ea93d7e4718afb094e030a63ac0d90ba531ce2ce88410caa31d46394f5d8b26184a7adc8410b3a19542e74f59926611fa773c1e31dcd3be6465891107860c5477c4c178da216742e785cb107a03bc1928c1696bf162c5af4f5785ea200a7a6c37d18653be65a98ef91e993d562ca85de9ea70bcc3d387fa9ea3009c01483449e9f116427d4e9984fa1f9c14289111196288474c8a1c9e9b0e740fc82849e9712940614f4981f632c27a3c58b0bbd3d1622a84aa9dab0df46278ed49e87375c3174f359e6a18a27a0c8ad1e113cfe4f187108ab71d0c36787c50e2113ce5818c6315ae2bec3f284f30ab51e462b787910ff13cf636f883c9e7709f41cc4c7386fe39dc39c8e75077a31ca79cc6130a3e1862707c3e907ce23b449e88e71e12030c2f084a508aa383c39284ab000e12ec36686e10ebd3cde25585e69c671fa47194f35836e18ba783c74100923c1a799c2370e5d3cc608088ad0b2a209c22a85de9e5f299c796caaf1562212c5ea4f2b8306032c07a4f2990862ad2793c8a314d93c96420859d0caa34b42e585cf184a18a406c8183019605a422e85330682027404783bd0a2a2bac5734f2383f203ac1a14f1b862a3c6a719c2030e7238ca790c6c70d8a14b457b4ba5862a0d041cd839901c2068c5d24f199e123c642928b029e3f0f9c1f283e91e12383c76388ed1606002c49e858b0bc616cc23b84aa9e3b20fc3dd88729e370f046e84f1990f23c243fc852d16053c5e142839e9e2b07e41a14f13850a077c1284c4f862a0f046274f119c1e1782787c37f1d1d3c3645189b69e170f1442b82a7073138d63f38e349e130fa41f38ad69e0f2ec42ab84c89c7f0c6c71f4f058aae383a781c3c3062a30c4780c39b0c1621fa5dfc6cf177d3bfe31b8c309dfb13ec4a48065138200320cfc19f017e054277dc1a5033604aa77cc1a11dad3bde05c80bd073a209c16a8ee69deb0c541e18c3110ae14b47258dd31de7190c45c89569de314b432189591c960192777c01712cd2fb65f689949c3f387c07540c38bca177c06181109ddb02dc2cb85e09dd70c2c40f4ee9857e05b41ee4ee78ed60a12772c027004a2e040944ee3892e1c4a770c843014a02ac1a080d90ba611ac24b8a0d0e82132a76fc843092e172a76ecd251c963b6e0fc8af69db312442e54ed7862a392c1a088b9017223c40a84ed59c962c0a769c0e906892e7633c8b9c9da30dfc18a83c31862215c7328d251d1e0d0429681f901c216b463188c71162209c47589090d920544767c28507393b1e6998ec715ad39b6420865510d621bc2ce8e6d1a993b361de886e9d9721bc43687d116193b2625284c49d8f318c23888ac9d8b250c56b4ec38aae177a457cec1104e1bcc19088ae9d831b1c36288ac9d7f321475ec5290b6d3a7643e85590b1619ec41386c70d8a3a7275dc58f0b2222b275cc2ef08893ade36887109d6b07b414c4e0f87d2383a759c04d04a13ac6192832713893abe45d88ed127e239c08880e109563ab623d85b69d5723040264ea9814a02a412a4ea788f61cec2d9882116a10b6e16882db04993a964c089c31ad62792751c989014635ac50c4ea18b663a7e22888269d3b22cc45888f111da054416b839e9d3716d42dc8e5d08fa318a588c591162111c62c784710b653a6636b87829d2f11ec37b4e9593561eec3e289b30fbe26da749cab30fbe2ac2748c6df051a1e0a747c31507823a360748340836306c42214e8b803200540214e898092094a743c7750a421dea742cbe504a13a0e5d1890b050a0e7405c81509cf31b3c3d98e789d03)))) (q (q (ReplayFast.packedGroup 6 0x279475e8f1e9e5f0dfc43e83df15ca1cfc54b8a631cee3e141de8f1794723b260e9838708812fee2f8837f1cca0c545b9873f0fce2fec2c58e8f104e1b047648f13840639dc23d8ea7077a39d43198ecd8f1621c2764caaf13ca2a8c56b8c13160620a42b784771d921c925fdce6506fe0c5454b8a95040639dc6098343077a0f0406c8bfa9d5739b472c8aa69d4b19c41bf8315071e27645068a87151239b41018a850686039c7554ea38cda19c475f837f062a2dcc39f86e1107e3a8c75c87df1d9a193c7528d6b10d6267c3c585f10ff2347c2b5898f03a61aea766c37f0ce219b475f8eb90fbe21f43708ea30cf2399418a8b730e7e2a1c4f085f10f2238bc68f8f0f14762a540e986010cbe1ae275fc0af0166285c32786ba9d73386c55389b31ad539060cc81c29c3720fc7d489358da21eec01880330e2d241e1bf887b0fca21fc1f383e9193633b470d85e91c8224d448388410cbe3b32720c37f062a2dcc1c780a31386283c5118a1f140e2b5c69988ed1f1e23cc47384a51e2e030a70dc87b0fca326c6818935120e16a44208e6b1c35241e3af837f10f61f9443f83e707d2326c676873f062a39042c585ed120e32c42ef8039094a129c79782031f0a3aa47574e4190f61f9443f83e707d233b439f838f142227747208a8514c62a6454b88ed0be23e3c7c288e71e95386e43f83e707d20dfc18a8b73108238847d08e3d1c36080c2f88aa713da28841a1859315ae3bb4707cec1104d24d643d8c9b0dc220fc49a8031006626cc4d78e950dae1c5a681ce0f1a0539ae01780331346197c2ea4e0f815e02cc65386be926b0dfc43d87e510fe0f9c1f48c9b19da0c545b98fa91ad62a346ec8aa713da288455c85f11096164c56b8d330d9e209c4798f171c1d02fe5638eb9062a21ec6768a6d10fe0fa454789b7144e28944da89f1071e17c475f85e10bbe209c25284a70aae1b0455d8f8f10962b04392876f1cd61d7c05f8d6b0c322aa246bcd6711ae3e8c39f89351e253eee7088e7107b2350a7dcc58d062a03840a680c69f6f38bc27886169f6b2104792c65f10dd24d61bf831516e61cfc33684bb0cf619e43388f250b1617b4413893504063eac36286c71d523eb47d9c03d0072178a49ac37f062a162c4138e8f0bda19c449a8ea31d563a944f04eab86fe399418a8b730e7e3c7c5a78eaa9d473a8c50a4eab8ce219e433d837f1cca0c545b9873f1e3e21f43f38eaa926b162c0738c450b6e114429484810c8e24d44ab4f2586fe399418a8b730e7e0e3c7d98f251422277454a8a970c9e080c73b8343077a0f0406c886f10e22fec3c5887d1cea1fe47d2c5231c5d3c9642085ff0cbe3c9435a89a7142e15fc7d24fb39f66284c4d18d6b15293ece2ff8f25182a269c50b89da9f473ae45634f9b809a3e1e12a8251059a0bda75cc37f136e289c51289b513e20c541c786711d7e2aa43278e6d1ad62a7455982030e7239dc1de8871104e1e2c36286c71cea11f47d648d78976359c7cd88d713ea28a41bf873f10fe33b443d8c9b07be0fa41f38a6f0fca2b0c4768ad7157a23045b4884b0dae3e1c522804d03a60e1c75c8e4891af235c7d14fb18c3218440a681471f5f18d457b4ed3862a0f047694fad862a392c747834315fa318a7d5c47d0f4239d27d1c4bb062a0dfc39f887f19da21ec64d83df0fca3e8c4838f3e9f5309ac7d3c3db13b53cfe1bf8a391e7e298c0e98a97070e39dc1de8440920f21fc1f383e919da162c2f688270bbe11542558b5b127e029405489071c913e965bb886e91af0df439f887f10f6326c3f28fa31f0a0df4627831516e6392c2fa88d71d793e161be8c4f062a2dcc72582031d520d0c07389dd1e123e147174ebd93ca2a5c50c80e7188a162c75e8e2e91af0df45b986e11e7e039c2c58cb1068616dc4138039020207e4228800d11ad3e8e42085ff0cbe38ec7cf8ecd9f423b3473b4fa190822ac44d58a1b1c353e7e24b8edf0d9e1d146048e4d10663e760f387269f372b1c43f89b7144e0f7c1f28a6d1f36290c0e98605070e11041ec8b771a8615fc35f4f9b89760fa45128315071e17d475f85df104e11545ad4ebf936e289c2c58593153a39b45544d679d7e359a7ccc4770c6a16ca7c8c5f101853e3e42586d70e5e1c9411b82350ebe20fc3dd878313c60a6438b807705722b5478e865f0935359e6c088a5158e078e5488d671f1e29140e9866d06fe392c563873f152226e451489f5062a17c433d86790ce22aac7c8887d0fbe1f9c56188c915ae23c47cb8a9f0b163a3c4138b030ade11dc68084c50b6e14b425380e11cea1b340a881e3073d3e5e300859d0c9618a435b850f0a12161a7c8c671155629140e9866d137228a44fa831507be0f9443c8f1f14de2a7c1c386010c96050c35b80d90ad63e441a04f8f86fe1cfc4dc8a2913ea17f468f4f8d91f2070a7c4cbb10aaa132268fcc4f0092392c33d86791f1221f43f388c915ae23e476a81c30ade347c0954f8990f238bc2b787f90a5639fa6b3ca91158e26e451489f5062a21fc676887b19360fa41f38a6f0fca232456b88f91e2e29140e98387148a29bc55e884b14520f9c4fa83e9119223a456186d7152236042f880c3094a1cbc3928237046a1d7c6b38a9f0b16383c4134d67945626ec3008143028203bc08b89c71d16167c2488d669e2f) (q (ReplayFast.packedGroup 6 0x2a7c54a8a9b1142193c3da887083cb0dfc0f28483068603643d685cf0b9a2104421846b156a1ce437947ad8cbe192c555448383f2080c4588afb12d2231c49787ad090614ba0f2c6330c8a254457d81f90686079406c82190b9e20a4417884106de29ba366c0bf09e6296436687f49e970f0c18a8c31078a3d2c43f47f58fea21fc4e6899114020f0c18a8c31078a3d2e31f864116060e6c6398ba703462b5a60bc1d9054a0a123fac99114023d2c43f46cd94b21b343fa8c171f7e293a60bc9cd1322280418a85ff0c022934518873d0cf20e0461883c51ba63c623fac66d14b227344c88a010786305c1c08a310cf219c45288f970fea293a7cbc1d31f2e215a7e0c73314a53e5e52c879f0f1e294c52b8f8b1f2d305e60b8fbf939a264450086790fe9305e4e6899114020f0c6188857078a1e9478d8f848d9b29644e689911402305c2f48fc1149e3efc1c08a310c0a29342c586cc9f8318047e083811461305e52c8c17139a28044c88b9b0fe93f0e0ee8206982f293c52c8fc1070228c41b883c31862215c1e2879f0f1e294c52b887b108618cc1f28a4907be27344c88a01071e1f9452a87f31096305c5284fc1939a26445008fbf878630c442b83c510f61e943f28f1b1c5d3d2e1e183151862215c1e28f4b07361e940b98ef299bf07dc66f4fbd81ce04a27ddc0e111613e8e2b7852e9f0b3bcc33a8e2e9d331e7c4014e83857e0c3a279c0bf09e63a647414f4b87860c54618860b07353c163cf87f89dff15bc3fc4ecf90863a9274cc3c3062a0dfc39f8c3110ae0f147a8833f18e63c6c3c587a50f1e07e476783991d3221f2767cf1b062a0f0c7a888791a3e318c77c89090c163b3a741c3c3062a27c44da8a2506fe39dc7328c3110ae3c6c29688cb12d61ebc3fb876787321d9c43e47f798620f0c42b852d06fe3c6c1f483e71c5e19d47688ef08b770dfc74786790ce22e9443e44f3817e13cc2dd8efe8d9b177c25487f48b7717a41e1831506fe39dc7328f5116a607dc618885710fe33b443d8c9b18e618cc78d878b0f4a0fa478287e50fee39545108a191d061b5c36687170b763b8277fc3c313e226d4512837f1cee3994618885710fe21ec78d852d1c5e232c3f4896b0f5d13ce05f84f31dfe21fc1bf8f0593d60f9c1f283e910f6326c3fb8a191d06210c3664eff87860dfc73b8ab310862a7443f8a25136a27c42f68ef787ce0fa47328f0f1da218dc71647f78fca392c18a8b7307ce0f941e1873f1862215c78d87a50fee231c7178b691f0913ce05f8f0506fe13ca3facc31078a190431f8e2e8fe718ec31e8e2e89e71fcc43f8fa31e96164c27986cd9dfe2842279cb5303f2392c4f5887b0fca3c244858c9b07ce0fa418a83c306822dcc4138c3110ae1b3422a8f1b0c761fd477b84f29e970f9c1f283e91f46326c7418f4a9f4700f44ee8f7b8bda3d1a741cb5303f2392c7d182231d0624027a5c87b0fca326c1f383e916a607e47258f091d070c541e1834118623c6c74147f387860c541a080d91d4a21fc1f383e516a607e4725831507860d042d4887b19361f943f98f4b0b263dec48082231f463c247d4c03d0072179a7d1c0a501523e3e39f82529ef723744858285073a05340a380ea9e972d4c0fc8e4b062a0f0c1a08f4b1e3630c23f9c87b0fca326c5a981f91c960c541e183411ba63d2c18a8dd30fca0f9c1f483c3068203647258b7313d630c442b86330c761e2c3f987f70b9e175472a8837106616842cf803313f63dec4f28a191c5d3dee72583e707d20c545b98e5502460f941ef8f7b1daa38bc4808f85806e39227bdca21140a277c4eb809d02353d2e1f383e913c228547418f089e5f3b4c2e74f0586fe28944f883c3062a3cbc54e85ed0b160d047a68cb11dda177c43f8ced1e0a21ea797c87f06fe0f0c73b8ab3144a26d44f88315068203647528aa91d9a2a3c24b8f1f8baa3b4e3198c309d9b164c2f88c310bbe21ec0be863b09523dea75fc1d30d713af62c58a4e9d57383c56b4ea58b3a192c2e74ea3877a349272cc9ab11ae2ac272bc4611c23158c25a4d678cca21ba5fdc20318a52d6e64d8ab883c73cec3c140bf817e296452d88a503c62d6c1c78e5714b229344528993140617c464d8a5714aa39647c78b5f149d078e05f8a5b114a29640f18b5b939a264c4c88a031402296c18a838f0cf619e43388a511ad639b45298a4f0b1617b44138c7315ae254c76080e1162216dc23e86e71da6191a0f1c1e314b1235e70886651f75078e25d88a51326280c500831511ae293c2c585ed16b6294c7d481e296b7209c36285df10fe241e1f48b5a91af22944c98a031cb2078e64d8a56817f235c6c08d67017e078c5fd89069d3b1e2c73a4e31806e00ec4f2820304a1347e05580a9100131ce1f38b8b8fce21f23e7c7cf17152fee1bf8e65062a2dcc39f866d071e19e43388ebf1d461d7c7898c731d4a2fec2f887df10fa1e4468f8e6d1e5e32ac75e4d1f86fe2a8c4f08e311ced31ce1bf873f1e2619c4732831516e600bc4c0899f1356269c2f882031cee31cc68f83430782268c78f80e11d392fee1bf873f1d463c4c33686711d7e0e3c7528eab17f62ac45538a9b1cee11ec32783bd1d9a39d2789cea9040628625fdc5f10cda19c475f86790cf60dfc732873f17f621f47978f131d7b3a3c33c831516e6) (ReplayFast.packedGroup 6 0x20fc3e2837f062a0ef41a080e11e1e0cfc0fc8b731cca22841f383e907b221ac319864f072e350c4c08989134e38b433a8ec69c6702ac05284cb141922be1de837f062a0cfc0fc8b731cee22841c788af152e27944d58a19143618047368a3d1546166c710887a915f22bc45087c512d320fc435492f8cea21ea457c65f0cc6193c1cb89a316ed0e462f483e707ca0f7c3f88315125e27d451489b91c7a229c1bf8e65189e3c9454f80e7186622bc1a18391156a07dc0fc8ca91cb23ca471981f712d13ca63c587b31e522b0a792c9b9145227d42f483e707ca0fa42ff8a910e82012479284a911da02345b4891905ee3922792c4c9098e2ec47d2492f914217a41f383e507be1fc418a837f1cca2dcc7928f0f115e24bc41f89e5143226ec0738c3306860e440fc8ca90c663964438878b0f6a2ac4794c7e910f615443bb492f87ca0f7c49786a50c9e0e5c31988a108860c2c6a18997134e3b242c68c41131d3c9645083df1e52210441f8a1313462a5c10187391ce621c43528f249ce71e2c3da8e729e5322841ef892f0cbe1a94327839713463c962218d778616350a5acc2030e7233d22cdc6711545030e36680c307ca0f7c18a838f06fe166c1de8c3316b228ac5378a45114e015e0e98387088a0afc1ee8193031e1afc0a1858500ad2d6618a837f077a30cc73b83e51aee20fc5ac4d779142340c4d58a3d07b235dc0e98d431e23160c35f4b599142340c18a837f077a30cc1f28b590cc635de5bb802d005e265c4c78b7183a60e1c0a1459b86fe0f941ef83150b3639dc6198e3d114226ec41f8b709377299c7648a3c8b370dfc2d483e707ca0f7c3f88315077e22bc2cd89bb14562ad471e88a701ce0d0c0fb8ca90c6607946bb8e33905620a47198abc9cb338bc78485291d7616da719c7430e4a205438985850b06116c24d4d7787be0f9471e80e7062a0d0c0fb8a2b137607944b4ce7d1579079645381e50fa9166e3f883e507ce0efc45783df1142340c2cd883f1356299c4b486330c9e350c551830b0b1a10fc1c38c41147925a64508d0310e22eec0f2c1d103c922be1bf83150dc2080c39c8b73068638c40708e61115e3ca4413459b9142340c1c983bf0782166c3368b71135227944d58a191cb2301c60a8bbb154621d42c686750c663eda2cdc8a107260f7c43786330c9e241c55187c50b35241e2c686128b37269c7924483819203d2061c6cd06fe030c3368483153e284c4d18c151776166c73b89db152d166e54f88a113422774508837f07ca0f7c18a83bd07820efc483859b152e080c39c834301b621c43278f8b1529166e45089a314260f7c41f88751a860c2c22186a9103e1d0c54c448386fe120c73b87f51e222ad41bf8315068203647678e32890719b41bf83e707ca0fa41ef8315077a0f041df859b1aee25a4101873906863aa406c84831c7a229c06d8f31105a3cfc3d68f8b8cea3c247178ec10de214ac3794f3f8d6a17342b5858508d62a4479cc5fd1cfd3cc618a834301b23a94719c671155525a61de859b06fe1fc43fa8e33145228ac55a8e3d0246014c5b28a910e8201242fe8f891192023447c891903860bdc096833d1be9030e36680c31312028c5148b871421030e1bf83df0d9a030c73b8969153e284c4d18a970f8a20fc7d38f25914221d46a1830b1e47110c354881a92d30dfc73b83e507be1b341c787f512d23c4453788a71e4629140e98387088a0afc1ee866101e61afc35c8ea5027a15f408b868c9e470dfc73b89b913ea1fd418a8341067e21ec06c81f91d4a38845554f11914239ac6818b8692d30dfc73b87f507ca0f7c18a859b1aee25a47198e3d94de29144538ec892d30dfc73b831506820cfc43d80d903f238844b44e3b8616206a5b2c58516c938ce4508f249c4317d42c985e10bbe3cc42ab8f0881870c541de859b018635de1bf8b728b3727d44ee848391423ed20f2c443101a1afa061c1e510f60e4c1df83c106fe0c5406184831e1238bc46e8f390b3616640758f151159120e2a985930c31030e1ef83e5077a079448383c109063c244a986450185241e54f8a3914c6228476448e983a61102061c7f1077e0f9c1f4808d12320bdc1e08e2f10f60ef41bf83150f5a35dc71989690fea03641a181f9018617c471040c390f60f9c1f488ed16d2232447483e5018638ec48388b10e82165c7248827098212fc7df4e3b87ca00242ca8f109aef22ec4ba887b0fe21fb2241c87b07ce0f941f483df0fd2155c1df83c1077a0dfc18a8e3b0be2120c54f8a8511423cfa241c37f0f5a120c1018739068603647cb8d77016e179a71dc0c30bbe239447485970b2a237479188b289071fd424188a11c7638f47cf8fa083cb21ec1c983bf078207942fa85930bbe186430985570a3e38ba710cf8b114221d471087c515453e2e5558ab51f162a427dfc7630ede14ba7cbc7f10f5a25a439c8d77104e3b04794c6c71202245411182f7049935de2c488211aee1732241cabd156a3e7c54841e590f60e441df83c1077a0dfc1f383e507d20f7c3f883150bea079478488bb119225d447c81c3090603643f68e3312d22a5c54f8a1313462a5441f8c0692d31eb43fa8ea5155624be450886e8feb210479444838686049c0fc8f3083cb17d443d87f10fd215342a985571e0e17942ef80fb02021624410859503ca))) (q (q (ReplayFast.packedGroup 6 0x26040118fab1f0a2d427c5c6c50d8e2bea7c4cbf9137d3e1636286c715ed3dce44789be9ebf162c2f78ca29ea31e7c0104f4d962208140fe8f4181d23cfe23e847515ed3cc63c5879f0e2e26aa797c5650c5d3ca6017802d038e045c09c4f1f8022003c1e9832c99eb081467a4e0d904e178c2f08319062e112c2aa8e0c9e2f1efc3de80789df301d403987da88c7118c2af84b89def057c3174ef58b163bc62f78f929dc30ed415c83ba9daf06ac35b42d385a6077c1414ed18ae23dcc4a64ecd8de239ce411833e9cb3147423f4e45904e184c30b84590ed219d42908e449c5b20b43158631032614d403c4af583fa2bd2710c3c90f56215a6f3c6c7062e209a6bbc03d160630526b9c3c30681307e36c86db12fd30562aa8b6583522b5a457c35105b20d4a43ac595094e178a3fbc0db06320d023d6c75300a213a21c8c8391bcd07961be83150b0a07941c880e71a12229c6818ab5135621fc33686b5182a350c5dd8e3a872316144538d0307222a7c4d18a970e72080c739887f0cda1ad46bb881a8723229c2c2887f0cda1ad433887ac83cb16144538d030e9e2d94276846b006612540f28a9f01ce17ec2dc887f0c6619b435a41e5914e1f1441f8b7710ea35dc40f405781861b343f8805703ca17a41e18e3d1cca26a44f28a190fee3bdc72c839083cb229c0f2470b802e006402041e587860f9c1f487f1062a30c47a881e5072235cc31b86051dae28344ec8ed087230dfc6188f1b062a0f0c1a08f5110ae39941c8870b0c0228444ee8a851e3e3bc2385c39118620f0c42b852d06fe3c6c18a83411ea239944e489fd146e3e1471043918c0a17fc51c41e5878617a442b878b062a0dfc6198ec70e15015e06183c31c7a0e44366838f018621440f288a71a060f0c1f283df14ce22bc02b8ecc915f0e4406186cd19f222bc54b882d183d0e4671686cd071e030c42881e5114e0f941ef8ee10722360476b8a611dea28da770ce2d0d9a0e3c061885103ca229c1f283df072236047708ef89e1f074c0a14ef994c628e477ac38703a611140a182bf031e0f72770c84318620f0c42b878b0c660dfc45387f1062a3d445a9834103ee036473e85cf1d9e16845458f2f03a61ae40a1813b070e362a716c0c307860c541be8c330d9a030c1c885f50e171c2c73289a11c5935ce6188637062a0f0c7a889c913fa3b420f2c1e501860f0c1f283df0d9a35cc67c8e3d114e26ea6b9c1e51ae6030c1f283df0d9a3b8476b88a71e513b5e1bf83c307ce0fa418a87410bee39947878c3110ae3d441a086370c7e16b42d888271c663b5c77c876b07393b8606183918d9a0f0c1c84d7383ca030c67cc3c3062a3d320f2c0c307861b343f881e519f23964766860106fe35ca766ce3d147939661e1831506fa35cc2ff89eb1ea2392c1a089e514322a243fb8ecd1de933e61e183e507be1fc418a88a719f23c5c1bf86010bfe39944e4898d13fa28dc3fb8c3110ae0d0478d8e219d9a3bc267cc3c3062a0df467c8a1113ba268473287f71862215c6278b5310f63bc40fc8e2099f317a42ff870b90860df41e183e707d20c547328c3110ae3d446278b5306821e2c29681f703f2036c73e8a8b00921d04385887b1f1233e42c4859d1cb133e63a0831507860d0406c8c3110ae14b43198f511cca210c2e98ee108d638bc01e84c68e173c1c72a41e581860f0c42883e507be1b3445381e5105a1c2c4228f31183f229c68183c3062a048c1be8053183e27ac7a88e4b13ca286467c8a88983f048c4538d030786161461888570c661e2c35a86bf183e07440e5881b060a0c2c03c84931b1a17342b3801501e91c2e4538d0307ca0f7c42189a11346298c78b8ec900a61c2c7328e2c8e17229c68185850e9e13b43858495103e0c2c03c81d11da61afa0f2c6cd114e030c1e183e507be07944578f31937638f61bf8e76915f1b3406183c307ca0f7c3f8837d1ae622bc1e1837d1ae60c544f58f511c960d044f28a19151203647528e3d1e3f1fdc76648af9da622ba6b9ce77152d22be2c288a70d6a0df409183c3062a27ac1a08d7301b217542e784890b42366c4b889d7155d079636688a701860f941ef88af1e2e3c7c794837f186218cc18a83c31ea20f7c79281e5114e1fc45a9834103ee036475285cf106e1c4479781d30886204c35f4f2f939227f451d86711d993ca65308ec9146d3c9601780330ba93c5e78b8a629e3f1d3c2c288a71a062d94016805303ca074c40f86bf0616198432e8078915f030c457802f00663c7c4d14ec78b0a1d3c40a48af8d9a0df406183c307be0c545a98f511c960d040fb81f901b2036c1c88e2d1d4a22bc0f28e7d1cb32a2c2f98e3d0ce2177c01e84a7095228747a04e3d86fa285477a41e5914e340c3ea866103c938b61be8a1113ba2a1467cc5fd0fee21ec6188ef51e0e1fca457c5891e5d0e4645385850e9e2f0440a40c387ca1b343f88315018617a41c883bd115e27d451489b914de0dfc19f834103f2036467c8a9f18660384522860503a60e1c6c08a910272162c07d8cb10bc619e42538f4099f339941bf8601148a313c79249a7893233e2457c8a1077a17a41f283e9062a0dfc7328e7716e60cfc1a081f9115e3c3c07380e1134e27944d58a19143628f41ec8b770c0a074c6a1851b0b062a2435d8c630cda3d7a4d3c5e9115e) (ReplayFast.packedGroup 6 0x26fc64d897f1e621eec4d5878b115634fc18889891302008c1f583ed1fca1f9456b88ed1d82209c37886ef089e07f44584fe5962e2e244df4f3180260044007866d0b5e008458b89bf193625fc566882f107221ac6bac781002601c42b2861d0a252c5e6ba8f31162d3f8e5668f1f08853cc644c8acd801e004c00889c7159a259419189971fd6268c2d780211e6226244c0802310aa215c0bf863f0c6e0f2458189631fc626fc7f290010cda21ec43f87e70fca400e1f68ad6a003003c0098011159a25942d78f310646265c7f589a310aa18dc4b18fe3137e262442b83c9004605fc31f8b030c6620ec315862902ca143c8004fe58026004400785af138e34fc188882f107201bc019807100621f6438b8fe4a003004c008800f004226244c080a10596352456b8fff8cf22e6a7fec1291c8204b27fdc9890046162c0838ca306a222bc6bb85e29ff3041c0934ff7845a3fd618082ec9fdf1aec177856b10053f8e41a83fb1f4f227c340888e91573e9c4d18013001e0044455897913163f8c4e580db1fde0c8c4cd8311105e2c441a08633077a0f0c4e38ff3914a21ba7d3c013001e00447f189cb0646266c41d882f006600bc2e9865f138e2b367988d5e9317004c008800f107620bc019802f0bd217ec7d348ab802600440078fe313960c8c4cd883b131601bc036802f005a01c41c381d31e52050c09c8acd0bd218044554fef801e004c0088fe313963fbc2f4898b00da01bc038832306e20e044c78f29159a266c41d802f005a074c30081391157268c07d8b111f7222ac6594ff184560ff41b24fef86e20e044c78f0f805e00b478748ab92c618cc4554fe386ee04347f18feb134617b4188835107be3fac4d185911fde26fc1f283ed01c2031c2db8343068205c415783bd162220bc4c480130022008c00786330a52318c43788eb138e18dc0a94fef906a223c33685e09fd7004c008800f107620bc019802f0ba618cc32f8feb138d3fb60098011001e1d144bb4d3f8026004400785af004220bc41c87310e6634fa7f5cf3110a93fa608683509fc7004c008800f107620bc45289c71e6221543198d2d1346038431b89631fc619b40868cb29fc720bc41d8d2d13461644188862b028a04340634f318026004400785af004220bc41c803300623cc27eecad915ad16be45385ae9fab0fac56c887c9fa3143c0504fa78ba2273a7d2c2950f053a6e41d882f006600bc0098011001e164c2c58963139e19542e94d399c4a26ca2d7c5af1fa226fa2d7cfa71a720dc40098011001e0c4441d882f107226244c08033004600c47d28d2d13463f544e38fe30e2e26ac2d78993071625e471080e71ba60d0c7f081fd0c7e3a6a2d7c9ab06e20c4439c85af104e3f9c7ee83710622214c372833e9fcf1b8c42a45af8e720c447f4885510b21eac3d48fe70dda16bc1a14fe7904226244c080230b721bcc0bd8fe69fd320844c48981004618fc32085ab0dde1bcc3d58fe783f62c4a7f2c9ab0026004400789b30f2a1b0c42a8da30b56209a7f1c0130022003c4178839006600c47f189ab0e2a1d0c4bb4fe38026004400789c706e21e2c42b885502fe18fc1888fe112ce1ce47ee4fe186e226244c080130022008c007838b12f238840738c63068607f472e88271fbf1b9c2db4fdd86223f6e73a82031fb316c41a14fd5905e3e940098011001e34e4435886f0f161f143da8f1f135626cc1c28b5912cd3e967d28fa7907620bc019802f0bd217442f689a29f4b18cc0098011001e0c447d289a31faa26ac7d389c710aa162c371c8270dc616ca7d3c0130022003c69c83711f4a268c188882f1fb221b41de8f1f070e3e9a7ecc6331faa26ac18887b51faf26cc3618c549fab20bc41c80330026004400780310e2e1e2c3e28855138d34fe69f89aa9f4b004c008800f1f4a197c4e34fd38d8638a27d2c82f0c66004c008800f107200cc01888550f161c5c4d5879512fe3f4c7ea8fa510f53f5641c88790f0213bc31980130022003c32589630b2618427e9c0130022003c43f8fa58c963e7e33889629a73004c008800f107620bc41c8033005e00c47cf89cf1a72174c3198fa5138e215442c8c310f160ef44b2871713561e544bf8fd307561e0a7e9c6a508813e960088013001e3e7c7d289ce9fa32c5c6bac3fb080235d27e7c40111193f361fd888c9f8b074c2224f9f802600440078f9f06fe264c7e58f969f3f004400780131f8a3e7c7e5c74b12ed3e7e008800f00260c444178839006600c44b38f9f077a0cfc10189ab0e2e1e2c3e28fc990ae271a7cfc011001e004c7cf8fc512ce3f24188844703823f2c4bc80e70bf62ffc1a1897b04061d3c4d54fcb8022003c0098f9f1f8a259c7e38fc9802600440078311105e20e44c489810066008c01882ef10121c5c4d58203067e0d0c12a83bd01ce03840748e6110da271c71088271bce1b147608afb117e318c026863f0bee3a9a7e2c011001e004c7cf8311105e20e469f89ab1f2e259c101833f06860ef4073898f1f8e0bbc1268219106a20e47e24fc783a6111a7e2c727135d3e5e01680311f2d3e7e4178839005a00c43988d3f13561ce47cf4fbf8e72080c3784fb7837a06dc1db4b318d0a2cc27d3cc3312f13e9641d882f1f4300cc017865f0ba53e7e4c98f97861a09ea7c9c10706f60d427c2c2031312)) (q (ReplayFast.packedGroup 6 0x339e7eb899f0c66090c1bb8313006600bc0098011001e402c4bc85fd1ba63c944db830d19ce26ac7109029207326244c080230c7e039c1a1847b18c607f472e85b699cf0ddc189835d00de00b400880310ea2339c3d982750f16086442b834f077a0f7c81bc3b305ce0a6a792c31306ee040c6e9863313122604011903513563e0479289a30c7e30cc58188531ff63f763f28fdc9e4b210c7924f8187923e0281ac73d06260ddc0818dd313122604011879f1c423fec3f28ad915ae34cc5818913201b14947ab410387da040c1a84ffb8e7a26244c0802310f621f43fc81a907d615b42b78b049faf18cc0098011001e3f5c80589791ff6400e3a689769ff700cc01684e9094a3fec80185f50bc5402e1c58f0ea00703ec083900d131d3fee019802f0026004400785890b1617344e74fd786ee0c4c0098011001e17a430285ff12f2268c619863f0c820f247fd4ebb98163f5c18688a71d753f5e01980130022003c018802119aa26ac42a878b20161c4a75dc0130022003c42a878b1f96205a69cc351115e400a673c03300621d443894c0b8486265c18985bb0026004400789c707a6339c4bc8c0b136e228c7da89a31a72193c4378871107e1ed47eb89aa9a73268c07385fb0026004400789630b1a3aec41f89ab162e21c43da8d38962f268c07385fb162d3aee4d18b1710dd302e00780110026271c1e9837706260e3c6058ebaa0672104019802f0caa3eb62ce85d29d77003c0088013138e26244c08023114a3eb441f88411356268c2fd80e718660d0c58b82af03fa21c43c590311042163c2c88ebb181a1bbc45888bf08fa231c0278177025940c607385fb1312008c62085b702fe14a4817c3cd1172247a80ec6e7104d3eb60098011001e324443789630c66197c7f289a29817302c399883f1355339e1c58ce697e3228c5f84ce78b760f4c017802d001e22940e9844102720fe409045bb932e34fc4df802f005a266c18d83e5203a40bc1bb898f03a616ec4c9838b19ce04e22ddc00f0022004c4e385bb107e26ac817898f137e0ddc73583e5063626244c080230e72080c2f6834306a20d3c73080fb043a209c80686c5133e3eb423d8ea70a5a1bda05fc0bf137d16ee817898f137e004c008800f138e39ac0e988a50022003c009837707ca0c6c017802d06a203ec09c838b12ce0f944c48981002600440078ced0ce216ec4b183bd192139ae00780130022273c42086011cd540be4df8f9387ca0c6c7c9502d8e8e302280ec99b132e34fc80e502b8c7e215280ec9bf06ee4072814c9cf204f3c9441685cca03b0f0c1f2831b13122604011885718623c2c43e8ced174e3c0478d852d20372e947794d3fa036407469f5025889a13e2811c3c31ad934fe44f8d3ea04331341da4d3f801e00440098d3ea03f164c584501d8806101434280a0882f00bc016841b082e04e269fcd3f1119406e0098011001e227c69f888aa033108435c50179066222a80ac3b30f060ef467050138b3a34b2605c731006600c43998c0aa02330244d74fef8d1618a27f5c62912c53dce378833f0f163c7e1de88709d371cd45fd4d7381ce35ca69fc84712ed2b361fd898b87a60eca455c5e90bee39aa347c0fb19650d760098011001e2b34188882f1fd6268c3478e9b10de0ef41ae89790b5f0e04619435d801e004c00888ab13962b34417868f1d3621ac3c58feb134634fc2d78021005e00b41c381d3027203ec1ae8cb3088a19b47f7468f801e004c00888ab13963a6c4c5898f005e00b434780fb070e074c09c4e9b914a2b32347c00f0026004445589cb1316263c007801300222b3432789631fd6268c41a802f005a0e1c0e98139028632cc1ae868f0ce23dca4c5cfeb13462b344c580e7162f004c008800f0c66193c646896291572b3441788ab0bd217b473548ab905e2b341a48f1f115618cc7f948ab8022004c0078acd06220ddc58b8351020e263c74d80fb1fd6268c2d988ab12f64036017802d03a6181409d48ab8622004c008800f06ee2c5c1a8810f201a0d3c56688ab1a7e16bc010882f107226244c08033004600c423b847b08da26ac38a87170f7626cc4d7874712ce087c10e8afb1162318c47682f30ada1f84400500da01a05fc0bd8feb1346403e2f68c84a01b0c441bb8feb1d1a268a805c74712ed402644b888aa00f148c2928c9c9e6305fc0bd8c849aeb03a42da4b179aea26fc58b883507be224a6bac3df0026004400783eb07da35d47f589ce9aeb004c008800f06ee2b342d78021105e20e44c48981006600c479887e515ae34cc6ba900593563a5438b4d758026004400788ab0b5e008418889891302008c6ba8ec10f461e844138c631d7603a40fe83429e632b341a48f1f105e3cc47f1c8a510d93cc60098011001e3cc43198acd069234fc2d780210f1621843fd82ef1fc6193c0e9896312f23f962c68c409e632b341a48f1f105e3fca6bac8ab1a7e0c444c0802320092c5e0098011001e2b342d78021107219b458b89bf193625fc7988fe510c235d27f2cacd06920044009800f1e3e19b42d78021162e26fc64d897f115634fc188883b105e26244c080231a5a268c4398f1d0f1626ac7f283eb07da21ec3f28ad7200b3b0441386f1200307f475d4fe58cda2c5c43f89be9e6319b458b89bf10fe004c008800f159a19b42d78021162e) (ReplayFast.packedGroup 6 0x1f62455c78b1336215c05f460f8022003c009835d0062066401989af0d9e1c5c3c58c090e86008407f884b1fc2259c30786e100de070444989bf09e625941d98857138e24d46d1829b0ff20b2c7f641c180da003c3128df68333004c008800f1fc2259c307837f01fe26bc4258031006630243a180210e8a267c1ae83bd0d9e1c5c455897f126a271c1e1896507ea0ed41d9806f052a0c3c0e083cb113e26fc81389790bfa0662813c38703a610f20ccc0ff0022004c007896507ea212c1a4835d131226044bc8049204e0dbc10c825304a20bc419e8bff02523ff40cc88f3124634cc1f78ba6a04f003c802c1b3023507061de80ff00260044007843f070e25e42fe81c09157004400780130f16008407f884b06fe01bc03887610fb222ac81387fb05de229480281c1877a03fc1ae80130022003c764844312f20704024812d02560cf407d825104320dba813c0ff0fbe26fc809c401202322644464fc9926a3f22802c3df080221f44df4ffb913a3f3a7f6c0ff069226244c0887d176221ec0d48bd69fc3004c008800f1fc225da7f5c1cb0d6d3f86019803120593f7618f8591104d3f5e23d8c0d104216da7e5c1c118bd3e8631b88589f3f163431b85b49e4b211c4494f2181c2031a76dc3bd0769339e1de8ce69d770a541dd4e6b91f6081a708c2e70f05368e0198031200934fe0ff8eda9a1f19e425485de99cf0ed44b24c4b931226040118c9d0dee3c843794c0b806600bc81349978bf2343a2ddc7df168109ae3ca8da281ff16ec4cb8d3f137e004c008800f1816259c07f89ab04d6271c625882b1052339c398873f0e8226dc4bd89af00221c9c11c82e31ac1339e0098011001e25dc01889971a7e26fc2dd80130022003c605896701fe26ac019826b138e312c4168843134639ac389831306ee362c414882b1312260401187430e8a00844cf8f810bee384443e887b07be0fac75d863f0c8235dc6738b0310a62b5c1a08bb10b62131275dcf8106ba26244c080130022008c0078855185e21643d2897f077a0f2c1da83b316060a5456b85470cea02840b289629c2334fc4df85bb0026004400787df12fe1e043c18295047238443974e6b86260ddc6c589891302004c0088023001e1e2c42a88570c6618fc31b86410792318c4b18ce7136e1ecc4d98e6b15b23a563f48d329cd726244c0801300e221f443d83eb0cda34cc31485470a29339e4c48023160625346c58ce70ff23fec730cbb10ae1339e4c489811fb9312e1bb83131312260401980130022008c00780311b1626bc60486cf0e8a1d0c38b899f00421e2c7c0885510ae18cc1e58ffb0fca2b6456b8b030c7618fc4b19013139d183e01980310e624042135c31300260044007896701fe339c4d5883f07a609ac3c58c4b10d909ae4d5883f07a609ac3078c4b9146312a307c60f104d312e01980310e261c5c3678fed0eb9183e2c489ab0026004400787bb1d2a21844d9877310f613bc307866d1fd509ae4d5883f06ba09ac43689b31d2a1dd443e827d1895339e4d5883f07a60d74037806d0066004400780310d821c5c3dd8e9510fa0f7c1d983b505362294648809b02d503fe1c780130022003c67389c707a603fc4a5891b001e004400989c704061ce41bb831306860cfc0bd83cd00c60aac1598255049a3efc73a8cf504321b044d7897f0026004400788a51cc200844018bb1098615c2730c01300e21ed443688710f0220a432785130ac61cba6cbc2031302008c73a86f1068611443638afb01b60384735898e81ff003c0088013138e080c39c8377062626040118343067e03fc4c78d971f7e1b1c3628afb01c239aa722c87b0aa618626cbc17b001e004400989c713122604011878b05660f3449088cb0f4214ac4db86f311461b1c362886d15f6210407089a281ff0ddc189820306860cfc0bd8d8b11d6004c008800f01ce036c4e7814f108203fc2c48fa099cf080c39c837706260e3c4c480231c420d0c19f83cb1a5a2c0c63188c7122a23ac4998d8b19ce039c06d814f01fe20847df86f30f3e113c23f8df510be0bda6c5c3ed06a2069c43f4d2d8f5239d4294885499cf0ddc10183130e720cfc1e58343071e23ac6738d2d1a7302e40a74d2d86ee38840118313067e0f2c4c488550f52231c46f83431a5a39842f686e29a5b263c4c48033005e004c0088023001e273c0758601017a39144b1864b0b3a1732673c98f06ee080c1898739067e0f2c1de83431c420d744c48981005e00b400980110046003c4298fbf1fb639d436186c70d8a273c294897f15f62c0c05b8351115e0f7c56b83b3076a151c14a81d30c0202840d9813a81ff0c4c4c08023104e379c3628afb01fe365a605cebb0c6634fc4df8c0b132e16ec0098011001e339c2f48d391356362c300884312f234b42c4859d1f3e328a6c5c9971a7e26fc6058ebb0b76339c69c89ab1fae18cc18980130022003c4d1863712c6181c2dd835d00de00cc017802d0022003c018838b03a604e40908d8b0372162c04d8165104e0eec315862d0d820a6c416877d0e2d34e61bb85e91fae267c121831313122604017802d00461cdc7108f25134618fc320847b1fc22c0c81c88bf131e012c0e984cb02722ec407d8d389e4b3f5c4cf837704860c4c01680130022003c018860112f2041c81a8353136e08641868fcb04e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc017802d1326074c4d7813901f61a3c336806f138e2fe44df8da312c6312c1de83d3133639dc20b4c4b914a03fc794806d001e3244625882d02d218aa037c0331356267c45587310b1601bc625899b062a2d4c6af86e5104d312e01980ff07ea138c76488a70ebd01be4288033135611ec2c585b70022003c00980e1193a05f407f806f00da0ef41ee885707ea138c3d589670406312a4c9c35f134600cc4d5899f08f6004c008800f0b1616dc073897886bf0d7c49ac6011e1d0d7e0098011001e04d407f835d12f23d2c49a80fb0236366c1af81b3035a264c4e989c7112626fc6d18963184a18cc81049938022003c00988ab006626ac07f806f00da266c76989bf17f2271c1ee89eb087a098c4c94ed3802600440078da312c640cc6128ed3138d368e2c98da2926b004c008800f0b5222ac01989ab01fe0d744c4802317260da44cd83df0802313c4df8b9912c640cc4e38e210786216449a8d5e9e9703fc1ae800f13670d9c1b583ff0235247e1018d0910462d4209ac0ff005a004c008800f00623d2c4cf8135115600cc4d587370026004400782031c2a247c23c89b30de226bc3618f8512fe38847e487b5138d26ce01989ab0406267c39b80ff06ba004c008800f0f163f844d98795138e228c7f683670432093417788169fdb03fc1fe83ff19ce02827f0c00f0026004401989ab133e1cdc4bb8fc980261b5c5ea8727043209341778d469f0b00cc4d589891302004c0088023001e208441186c70d860cfc1a189af12fe05ec5ea8c63094a2bec05b85e2923f00cc4d58203002600440078e750de61e2c36086c3135e25fc5ea8727094a0864262824d0ad60bbc40c4135848622ac01989ab0e6e004c008800f00423e144e7820317f604d43c587a10f3e1e8c4e388412066247c70ac46f0d8a1bca48fc00f002600444b189c71302008c48f8fc906860d1c4128319062e05c40bf86130c2e22c42a88e149f9303fc03680130022003c0bd80e31a4a263c4b28f2902d6274a48fc9890046318c45c891f1f4e02fc19f4fa79302008c18c8c0b862e2bea05fc00f0022004c4e383bd079a21b444c80be826b004c008800f006626ac39b802111563e144e782030486262401186f70de211bc23c89af10461b1c19f834302f604d44e38c0b18c60aac6cbc2550986200a605c0331356080c37888231b2d04d60bd83bd0022003c0098021006626ac07f835d1312260403780230786388466a896518c618cc1fa8b9315f6302c1b380db046e263c187813508793e1601989ab0e6e11ec73a8033135611ec3d1820316a220842db80e101d23e127cbc84b12ed3d2e4c98df784ee08bc4bb4da38ce21782673c57d10292f0e5d88572926b1ea477948ab8026004400788ab139e0dfc4c98381131e18048054417932624d407f802d0062106420b835f04e124d607f835d002600440078d3112ed22ae0098011001e22ac4db897706e20dfc4c9874b1f2d22ae1b880ff06ba004c008800f135e22ac698893491570dc407f80130022003c1ef8401137e21f43ef897f0dae22ac117893586fe259a455c0ff10960d741b5872f01f612940e0c58b0bc501c63028f0e806701c442189a30bda24d40098011001e01c441f89c71086268c1ae806d03820274019896302d618dc6188ce710b100ce03880130022003c41f89c70382027c019882d0a1e22ac42a8633176f19fc31448ab80e220ac0e0809f0066143c307c78b0f0100ce49a80130022003c038883f138e00cc010806f13660a6c3c7860e8383004c008800f176e2f0c07f81c11156028411b89769157003c009801100e2210c4d1883f138e18dc4b18633137e24d4019882d105203fc1ae86830c5605940d9899b06d20e1436641c18022004c0078bc3126a01c441f89c71086268c41480ff06ba30c442c8965077a07041da82e70142342c0b288aa976f0044009800f00e220fc4e3803300422f0c49a8843134620a441580ff06ba368c6178c3112fe25947d38bb70142342c6228978976f003c009801100e220fc4e38da31862259449a882901fe01b47a588931bee2eda7d3c2e720293d2e34488929b4724d403888431346003c0088013107e271c41486371f4e258a0cdc19b033a21fa5e1c0130022003c4bb8071105224d407f835d06de03ec42189a31056162c2f68be30bc524d61ef80130022003c038883f138e00cc0108843134603fc4c48981004610041fa89bf1e96266a019c0130022003c0198976915725e44b180e71f3d00ce008800f002601c441f89c7006200cc3a187130f1603fc45583f51abe266a455c03100661d0c38987b3001e00440098071107e271c01880330e261e2c414882b01fe01bc39382370536183e42b81c1801e00440098071107e271c1ae83bd07860ecc4b24199870e046a038c0130022003c0cc807101fe070420089be8383004c008800f135e00c40198c09126a26cc03883df0e862d3c0104071802600440078199135e00c40198c0900e2266c3a180ff10963f844289011017d01c60388033006226bc3678c090e8a03fc425835d00de004c00883bb03820a6c04f82e7096a1cba0e0c0130022003c49a8199938e06640198031135e1b3c5e14071833200cc01889af0d9e1c5c3c58c090e8603fc42580130022003c7f0835d107a0704307889311563f24037807107a6) (q (ReplayFast.packedGroup 6 0x30926a2c9ff002e006400a8978936720ec41989b288c713b423184e899e313746084af7912e2bda61eccf11879350e2258f54801f003c716470b801e1c2a3e7c00f0f9d348e0078f1699a3003c7384ca7801e353264fc00f1d95304e0078c129803003c6004c99801e3a2a64ac00f1cd932460078df09897003c6f64c23801e37fa04bc00f012d301e0078dea812b003c04a4041801e010204cc00f0131010e0078042808b003c02249fb801e27ea468c00f11a130160078d448fab003c3ea4bfb801e350a583c00f160d2fe60078d6a84df003c1374bbb801e308a5c3c00f17752dde0078b8696cb003c60249db801e276a5a3c00f16ed2cee0078c06961b003c5864b17801e2cea585c00f168d01e6007807895d7003c5754af5801e2c2a4dfc58b197d0d7e681858b0bda310c05980af015a024404780930c0a27fc0738c450b6e18cc2358af70d760d7c70c866d0202177c4df8c98942f32142c585b70a52112c235863308f6287c50d8af5142e2bde05980af193d2bd636786331386028c4c38f9f0c7228ac41f886f077a0d041a38319062e07dc4588715118e1d1c0ff8a0295db16a44db8093011e024470c8593194e19b42f480b3015a181c4ff80e70bbe17840808c95137f039c25d85931886270c05189870e62310431a86390b6e112c4df83bd10de20fc50d89eb826a280c3a68a1e937f270c051898706820d1c18b85551c2d26de049808f012238642c9866d15d926be44e8dca9357064c0c383b693473d34642499f8a8212724cdc5cb0ba6180c07a49938c0604ea347c00f106a20e4347498f8a66144a4c4c18502d1260615b8298926b003c347491f8312110a46bc37719a122ae2a58b648e771b5c425872e8e331b5c423872e8d1f27ec4bb435d801e0d722aac47d08ea2bd220bc6d70e510e4e2f185550bc1067608285e1033a049a1afc5e11f96049a1aec8a511ad079610081fb15ed04d62c585b7040600b423a8343068e208c18c8f310de222c415988c681ff07dc38c40c3870a0fd4271406f801e010c020831106260c544e589651092348a016c1fd062e0d0a011c38506c9004e18a8e248023039c018400f804617b400780110026008c4e780ff0bea263c1c38934804703fc0168023070e263a036c6d71f4900ce44a888c8047004c008800f00de273c01180331356081407f89af109600b445580130022003c1c289670e7239944b2806d1c42271a036c0ff07ea0d74036800f20660f4c4e9816b036606ac1b78219049a0bbc1798f0d088502fe3388c9a81431d2c5dc4023801e004c008806f139e00cc4d580ff135e212c01688ab13122604011838512ce1ce410180a1068e0cfc69280e3104620944b286f10de61e2c2958c631f4e38544bd80bf18e21e7c4bf89b70dae1d2439382191c1a049412840bf8022004c00789c707a6030a050c8ab00260044007802d01fe00cc4d5838512ce1ce4101806f139e26bc425835d1312008c050834301c6036c05f858910421bc4379852b089e2c0c4638915126611fc0248df504a20b3417b8bfb0f3e25fc4e386d7108220f205fc0130022003c01680ff006626ac1c289670e7204d44e3884103ca1e2c413800f0022004c4e383bd006626ac4c080230d8e1b1445a8921017e228c43641e5801e004c00889c72066258c01989ab040603fc4c48981004639d437886c70d8a22d44588921118e0f34294851d0c2e18441c9866d17323e2209ac8ab00260044007802d01fe00cc4d5838512ce1ce410189af1312260401189eb12ca0fd409a86f10d8e1b146968af6826b003c0098011006626ac4f58965077a0d743c588530f2a25fc1da83b30dae051414a878109de185c4b181651fa102861de80130022003c01680ff006626ac1c289670e72080c03789cf135e212c1ae89890046208c41283150de21bcc4b2878b0a560fd406188530f3e1e541e589b712fe0ed41d98c630dae051414a8fa71c2a11344bd86171bca258c25881650141030e0088013001e271c4208fe280df00cc4d5802d115603fc0098011001e039c1c289670e72080c1a183471046209418a86f10b6a0acc429903080631cec48f402f8796038c1a3402d81fe004c008800f1f2e00bc0098011001e00b48018030805b004c008800f12ce00cc4d5806f00421cd4016879f005e12ec45589890046335442b817f1c4234b47df8e7500ca208c36289371fb611fa037c0130022003c037896680e3384411d406f805e01c44558033135603fc1ae80130022003c037896507ea2e4c1b382190e72080c12682ef114e046c0e5844480df00b401989ab115627aa016c02f115600cc4d5802d0026004400789c700de26fc20b813512f20d7c4cd83150062259c2798203018607941a185ff01ce268a018c0ff005a004c008800f006237da1afc06f137e04d407f8b9313a606cc1af441780de26fc45288ab026a00cc4d58011001e004c07f835d06be0ffc0e58367088211141de83d304c6266c73b896686bf004c007801112f200cc4d5802f115603fc1af85ff1346046c2c580e7172616dc4cd8315203a0d0a1afc013001e00444bc802f01fe0d7420b835f114a03fc1fe80a10af21ad432f8b16882f19b45cf80ff06ba003c1afc11b06d104d6038802e80df404c07f402f86be268c01989ab133e11ec0098011001e22ac09a8c9d0c66) (ReplayFast.packedGroup 6 0x3642e648b7943e286c6838fd103f622dc50784bd10fe21ec16e81a51386028c4c38d0f0bbe2b5c47684a5094e30b4503884b0e5e08bc6f38a0311620dfc10180b706320d0a616c9c3130e27de086834d1c1d0e5e07d8396916f12f407d81fb141e287c035882b106e1b3c36c8a1b1a0e12742e58a13072f11ec4fb41e583f6283c50f80b3016201ac0f286c1105620dc36b86cf0db2288c50d8d07093a3f442e58c9b1426289c62b8c0c83cb07ec5078a1f097a03ec45b80af015a019c04983971436341c39b8fd103ca284c61684a5096a177c00e859f08b620942e680d901ea31840a04c2d81f602bc056809100d61ca439288291066212c2e58a07093a041c00f89ff04720e2c0a041e581f6270c05780ad0146261c2c5847b0bbe16cc2db84a5094e03640be8eed027627fc0838125140e132c42585250e5608641178a0303ca09421cbc1fb141e287c25e89c30146261c6168a2b072e3f4443f887b07be069416e8c5d0f16215c42a83bd02fe31ac509858b0c7e343c65dcad707922c0a635c84318d6167c76c4c6b9fa2024c25a87290e4a20cc42585cf140e041c67689ff141603bc6d2896098bb3f4405980b1012620645138c9b14463174421870f0e22124425a87290e4a079c419884b12c2173c50380ef18d531760358a130b16177c252872510523dac3874397897a03ec3198397015e02b43258cbd142530b6048808f012630b43dd87c51446289c64d86711fa2193c70c4c2d907e07ec50f84bd01f622dc049870f0e2211ac0fb89f71426124425a8c2d01b2171c62e4c2d9eb60e5c2e788330e4927de05780ad0b1632ec2db48b7815e02b47d344bd916e284c25e89f697cf050c0a080c9024127de2c58a1f0122023c04985e11b46178c7e88e19094a18cc683864f0b661b3c515846b0e4a21544148be6916f3f8c25e81fb141e287c7e885e10bca16244108825094a21ec43f88b7185a345c10c89f7140e212c117872514061b3c7e44d179b6a1cb6418872c985b02bc056808f06e230b47e589ff003a36240a0884b024122de39b87411436280c367884317721ca42e58a07043212447e58352897b22dc68b84bd1426210c7f185cb1fa216242f044bd943e22dc3a18a270e8e280c39881fb141e270c0518091011e261c049858b0bc2368c2f183930cf63f4470c86330c9e16cc5158477097a216442a82b31e622c0c71a8ad69a2f11ac68b9003142616cc3198feca007345c7f18fed9fa217827f1c64b072d345e048808f0126162c2c98a131c32345c3258fd09a2f287c45b858b1426124404780910126164c70c87050e021d0c51387470d9e07ec5078c9b14461e0c7528a0301b2345c4ff8fdd870601240944d1781de1b344b08297141522de39881fb143e01ac50d8d071fa221ec2f285e1196612942c48821104a284c7e48a030e96289c3ef8d17144622dc2e5846b093a331c56a48b790521cbc10c822f116e281a7e4ca1b1a0e3f242e68fdb81b234261bf8d089f93286c2358cca973f212c41e41fb943e270c05980ad130e12ec7e48a1b1a0e3f447ed87310e9a1d245018a27173e17942f0887b094a20842cb85950fca1394255846b12761bcc0fd88ac973f287c7e48fdb0e9a280c05780ad01f62e7c65cc371070632e25cfc0fb143e1d24513874d14061cc46838fd11436270c05780ad0146261c7ee89ff027603645cf8a07021e04347f18d4310f61f9c3f28ad7005a22b27f1c0d91fc12e7e05680af027603643a68a030e6202cc5cf84e508d63f861018f969fbb03ec50f8d071fa2286c05980ad020e04140808a07173e3f742724b9f90961c842578b6b173e0dba7eec749144e1d34501873108d621ec4e180a3130e1f9c3f28ad71d82332a7edcfc91a0e3f4450d8a1f138602cc05880ad0146261c27584ed094a116c2358fcb0bbe179441088250b2e165407d887b10fe0f7c16e81a51fb627fc6a58a0710962dac1b7822f14061ce437786f30f1607ec40c88ad144e1f9456b4fdb815e02b47ebc13b02820364630c343040631827e8c0b3015e19b435b4fcb816202bc056808f06e230b44ff8141028603240908961046a09e41bf8a029f93287c05980ad0e8a2d8c27584ed14261294235858b016602bc2ef866d0d6e18cc2d94fa786e2050461689fe9f1321dc049808f015e02cc35b868d0c1219b47c44f978de6208c1a14f898bea27fc2f680b1015e028c4c388a5114e28ac513879f1c4221fc42b885507be0ef41e5843d1de60e2c6968a029f0b0c3440b4f7587b62baa7aac78d0ee527de41289f6994317dc6504f5395aa3dd27a6c2970f0d3d2e194832b13953cbe418878297170b3c5c54f2990aa21643d283c718c53c5e41a83b50776064c15c80789e1f0f440af81949cb7150c0c980788b33166472d4f0d830205aa769c611120e21fc2a981a1017205bc16e88c911da2b5c47888b11d82053c190c321104d3b2e765866517f62e1c1ea886c9c0f186430881a102e6381a765c86f10d60f5c5c34e8b8b0a17fc35a4e778e9639c6116872698fb1ea463e4e6d87860f241f7892318c538e6202888e9c5b100c4464e11940e005c00a8019139538363fc8f530ff61e442b68e389bff17dc7eb4df78b0a229c35f4df1805600a437b4ded9fba0c744584deb80ca25b43d74d9b8dca39ca6b5c3e517ca0d3a6a6c59d1e5e))) (q (q (ReplayFast.packedGroup 6 0x286a27ec4fd06be28bc5ab80b3015e34a435d866d1cf513f650d80b3015e34a435d835f0126023c34685bf10de0ef43048a2f16ae1e2c3368d030a2e284c30085ff0b3a27fc50787371d9a1fdc2f48f610f1621444e180a3130e1bac0fe82050ec21ed445688b1144e25145cd84fd0c8a0d04412887b033a1f9c56b464592aa284c051898701b2038c2e988c70c8a11ac7d1451786be28bc2c580b3015e34a435d866d1a0617a42f085bf10de0ef45ab878b136e11ec39b8c0d0dee145c37587b5144d26de2c585e91386028c4c38a0f0c0a27fc08080e7188a16dc1a3802d08ea155410188ad02f222fc027812c8b7f0d7c5178b570f1602cc0578d290d7619b468185e91052210441f85bf1426286c3da8a270e6627ac28b86f10662315228bc58b0bbe17844e180a3130e115443d887f0fce1f940d28ad71d8230b40808eae86bf2d5c3c580b3015e34a435d866d1a0617a44e180a30122023c4c3809315ee386428b886f108220fc5098a1b187a0d7c507847b181a37fc37b8c9d1ec21b1c07080e9040a3eba28bc08f0122024c6948af71c32164c05980af0d762d5c3c58d03143e145c6218a1b187a19b42f485df094a26dc67d8a22936f372c38c821908020f7c503852f86260d3a28bca1f108e2d5c433808f0122024c6948af71c32164c05980af0d7619b468185e90b8201ac3dd85170a5e18044ff89b71c6e328c2f08a0701f610045b589d7190d14be5ab87bb1446023c04880931a522bdc70c80b3015e1aec3c5866d1a0617a45098aed0c0a283c2c98cb30bbe3d8462180fb077a270c05780ad0146261c50b80d901c203a409c852f0716280c76e8c7e8a5f401c278863508ee14ba576caed14252d5e69489691a5221c41de80b30162286c61f886b10522104509881b13d7340c2f480b3015e34a435d866d1436162c2ef84a5138602b4051898716ae11ac23d847d141e181427389ff0702039c4f54b578bd2162c2ef84a5196603ec2e080af015a16dc5e580d913fe04e43028a1f11531cbc39282650ebd1f6e00e80f48e370a5c4b045c18b82284c5b18a1b0e36283c23d806b097a30cc65a87db145634a441586c11152289c377878b16ad22a62e08a1316c6286c38d8a0f143e1b5c51186c111511c6e6198a1f00d62d8c2e084bd016602b4276871b09c930ce50f86d716c6286c37587db14561b0405980b118661bc4398873318da289a619ca1f0dae288c3ed8a2b16c634a450d882b0f161e345ab8a2697970e0461980e717953396067862a998f119425c45c199ca1702628c36f04ca0da22e0ca2318a217042358b6314361f6c5158d2910561b040608a2f187a341c6638c829a0f2d8c50d8c69144d31460358b630b82086c2358a1b0d8213746728a230dd61bd43c58b63143602cc0588c6918a1170641587db14562d8c69488370ba6286c2e58ce50b811f6e3ed8a1f0d9e341a45bc16707711f6e05980af116e1adc5b187db19cb1b5c50f4cd78c76215265ec3cb1b860d1a3edc8510fb6286c3608a230dd632e63ca86f08fb7286c05980b10e621ccc5138a1f0fb6206245bc8510d8222dc5b18a1b143e1b5c3ed8a230dd61e543788697187d32be41c8831070a0da245bc8b718af030451748b790a222dc50f87db80d201ac36b86cf0fb522de45b8c57144e227405980b1103531763a48a1e98af20dc4158c5d0b96284c62b8c618122023c04986370d02386262ec83710560244047809318ae1a0470c86371426287c2e986d70d9e36ca62bcc2f14461b4466b48b788be11ac360806b16c6286c24e8c57144e22dc39887551996280a62bc46b0d821ccc6724b638d9e287a45bc0b3016220622edc63710a912f622f84a08697059c317421b88be12720fdc45f133d079631b8c4081a7369411c40d181a6034441e41c18bda0702060c0af143e03042f685f11426283c68181e51436341c7c487331bee289a0f2c74516c503060fd8a0f01823d847e88c5d18ad03060f28731097a03ec50f834b0e8e280c63085db0e86289c0fd8a0f138602bc05680a3130e030406c80b7027627fc082804918ba2e6c45b8b691162086c07180e71a66392450982f310863f8c2ea8c6308d615bc73f4c87907a16844b048b7818222dc62ec4bd01f602b405780d9027627fc7e886331fc632ba060cc5d03ca12f407d8a1f06961d1c5018c610e86289c37089c3130e326c45b8c6b116223542cb80c1104d086e178821b04a531ae18b8f14916f12f407d8a1f03ca0d2c3a38a03116e318605780ad197122de0fd8a0f143e07941a58743144e2e6c2ed874714061cc425e89c3014622dc082804911da1f9c178888105b2094a45bca0701f602bc05689ff070e05022edca1f03ca0d2c3a18a270e8e280c25e80fb03f6283c4e180af015a028c4c38107021e04344ff813b01b2176c6308f61173622dc56d4c61897a03ec05680af020e27fc09d80d918bb3f4462bc6331fc6321a2edc3790bb522de1f587e71101176e18e8f14872f0fac3f382f1043e0b7a1a5c4bd01f602bc0568a1b1a0e3f4443f88b7104a0e5c1a581071fae27fa1cbc4bd116e176c2ca8597104a20842c48a1f03ca1cc450d8d071fa207ec5078397142621fc43d82dd034a315c2a687e5098a289c235874b0b9a3f6c5014c579386028c4c38ad711da22b447381fd1f221bcc1c0846b005a) (ReplayFast.packedGroup 6 0x287e5b686289427278c1d94a0f803a05a2505c72706462582503cb031155280e1ef8eda93ff12d439249c3908e20f24c3c2af055609324b0c1ef047124ae12484ca91ff11841c848c9844e0d9a3f9c01b01ed1c6e44e8fcc8dd737042d94645844223fc48982f48b83118425a40918d8e02421afc78d0ff103063998c5281671e2c7df40af855e2c12056c22f0ebd028e3d18c6281271ed4435409183ae1bc2047c7e71001019e0568a1300ce283c2ff8c57113e02ba035cc750681019e2f8806680d312446a04067815e229c513889f145e12ec61980ad142617044e180a30122023c04980c10c021a5c4ff806b0cf219ec3388e190b3a019c43e87df0fce288c56b8a1f0c52309428884b50c8a01a4503884b0e5e1c9441e822f10861d7a034c9c3130e041c1bd887506a20c7418f88ac80cf02b4509808f0122024c057889f145e01ac3388e190b3a19ec33c80c10c0227fc34b88a7144e0d7c515873d1866270c05183df10f2019c5058629184a059c034810706f630f443a8ad712a602cc5118c2f0f1e1e4442b817f0c8502ce0b389c3130e1444322896103aa0a5c45683b3077a1fda034ca0b015e227c517835f1456229c51385c100d22e2c3fd878b0f1e1baa058c2970f0501a64e180a317ad019e0568a1306be28ac5178a27186617044e180a30122023c0348067130e0e3c1f383c51a663ca478c817f10ae1e2c3c78a23184a05a400d82990f0501ae0568a13015e227c51780c10c0227fc34b88a7144e0d7c51589c3014602440478987012621ec43f8b9b0fce01ac70c85931646328c699808d12560fbc1e287f31e5101ae057889f145e229c513835f1456287c64d8a2310fe30cc0568a130b3a18ac31485110c8a02c43c58d6f00d502c664d8a230b820244047806900ce1e0c0588299003605a2058c1670e3501ae1ef80af113e28bc45380ad14260d7c2e0806900d61f743be8843076620f4505884b07ca281a057cc3306be28ac05980b1015e1aec33688c90d0228bc5018a2710fe0f7c40d844318871e2c6b74a0386be28ac05980af18661aec4648681145e02b45098d030cda18044ff85e910fe0f7c30485ff141e02c4051898718c211142218371077a215c3d287a71de605f40bc812d024e01240838a03070a281a464c0ad1426340c0478091012638642c980b3015e30cc35d868d0c0227fc33685e9119130ce0568fe3142523266518a070c1f21247e740ad8b1630cc62e860f145e2324621835f145618145078b9d189216a44e180a3130e31b4319864118fe289c39e8cd9196a281c7c08c6311c6336c50583f51a661f9c5c5887d10020b6405685e30982287c2718a0306fe094a056c123015e02b403380fb022204e405a80f6986731743078a2f186633ee43f8cdd834a178266dc98701462c0c4e18e2f18e621fc33d8ad6996b2e744e180a3130e32d266cc9c30146261c1c38a07196b3524656cc3d190f3e045824c7f86be28ac4648c430c0a183c51785a9016602c405788a7167a19b443f83df0886336c6b74c6d8c1e28bc1af8a2b18da19e433d8c7f144e229c66e4c7f8c1e28bc4648c5d18920d7c51589c30162028c4c3885510b20acc1de8f3118c634cc61e8c73140e282c1fa902698db0d7c5158c5d0c1e28bc62489c30146261c6368a271ffe215442c887b10fe17841598f310fce06945824c6d8c1e28bc1af8a2b114e318605880af10b2311c43f4c5d8c1e28bc2f480c098930d7c515863f10aa0d7c515863f0f4a14ac51388a71a0617a464e4c458c7e11dc2d94c438c1e315a619c60f0cf628ba307c89f0c1d286e2f68c9c8c1f0d7c515858b1866286c5138c2f1446287c1af8a2b0b8202440478093108e222c33686811c32184442a84ef0c1d286e61988c91a06181450785e91892287c3a18a1b187f11ec64e4c3386be28ac05980af0c66318435d4c2d9fce1202464c8c913fe17bc05980af185a1aec3198c44985b30b451789ff0bde0d7c5158c61188930b64648d030b5202cc0588c2d144e207462e8606985b27fc2f7858b06be28ac5918b9d1192270c05980af0146261c6228f810c66190431f8b030d762b5c33687e710f5285e2d1883c919327fc464837b142e281a464c35f145632b431f86410c66162c4ff85ef0b5202cc0578a17140e328c33686b70c0e12ec6168853020e0e4c4e180a3114e227c5138a2f164630cc1558c3d11da22ec46488c1129e23e42b881c3100604ac39f804e987b1f9c12d4c339386028c4c380651606253c56b85710fce2e2c3ff4c2d820e178c651835f1456028c4c38857114e0c4c51388af163e1e9c6bb4b6b8bde2d8e073812c95ef0ac40738346942f0d7c5158cad0c7e19042c589ff0bde16a44e180a3130e229c44f8a27145e03045ce86070976285c57b87e716462b5c6998b0312961e9c730885716af0aac4014b23820a19ec2f04af786be28ac43d867b15ee1e9c42b82ab0ff52bde4e180a3130e0194581894f15ae39845c5880095db0e146984a17816202b4398873f19b127ae2ac8ec2936f1694591471b8b82326c375ca230f06144438d464581aa345419489608b7f152c2ac87f886bf22941af45179fbe331227ec5110c510d7e69480b3015e340c35d85e90cda2d5c1af8a2f09fa0dc41c089ff0c0a18045078a130f1602bc0568cb101f604e406c8dff1cf6)) (q (ReplayFast.packedGroup 6 0x1b0c37950df952e2a6c6348a9ca1bb1c2436a8329003e126c29985390c5a15a41d784b70e431c840fa50db8c521674250849f0a7213442b450d9958e435e5618c69156943564398ae70e0a12820d7c683035e1ada26cc4d921a714e424d4935926a1f7c60f8976a1a3074c79550cf85563bca866c5251de52e265c48628a19318cc8648019002a432e6188964a19301cc41a8193030e0ee414d80750c66006441888550f161e043288512980f01e42848c06a18f06cc0678120a18b2af431b8aa4a18701d403b83dc9a73229c69c44fd8e9e3df21f1c5a309f90f861f083e315ad359e1e18a8293b722946b389daa11f005c8474f11914e3c42860c301217f0ff422250bd861a1d2c13c50bb8b3a35345b6862e97eb16145fa50b980a218140a150b78bfe358a85ac6cf0e4a1cbc3a38238a167082c5a250b18e5e1ca4367875ea15f1b3c3a387269c47051c71150ad913a2232828c6cf20a142ae19383250d1d358e42186cf0e8a358a854c32501291f3e43783db0f9d429e1c38364a14b2ae46dc8abaa147015413850a184560d92099c5d30266172a32bc74d0cad427e3429008a13b340c51f509b822e0d9284cc78f1abd425e2fd85f7146d42561c29070a1270fd41da509185ca206a847c01500322712846c8fb118d422e44e8890a11314443c050878f1e1fea842c44909f5420e03c84990b95420636d86d9008133fe1c18cfea0ff1c9c11b8be8a0fb157c25a507b8c0240842e750799b0205027f8c6831fe141de4218d6283e71e143c081f305313a563f58e94a0eb0e1c5c95073880a2232838c22f10960daa837c6370c2d41b64088805059141a6834862aa0d7167461290698c52057c2848078a0cf279c37e50658b46418e2d2897692070f5448149b39366089c021506185720a7282fc73f0ff141761058714a0b71f944975059913a4162149c293002d41664199017111a06f43428403002d415e11a82270eb9203e40786b8a0ab0f44829c3cf00f141463a28be8a09f0f5c826c3d500f13b2e4508ecaa09720cc41b88932093159c397504787ea0d9a822c87d174e30aa821c28b07654106557873914a93dd655a873914b5019e0338f749cb7019c72d4f1780ce3c5a765c0671d950d76033835c801f019c007470b80ce1c2a3e7c0670f9d3ae60338eb89a47019c6914cd180ce334270dc0671c35329e0338ca6993f019c64f4c1380ce304a600c067180132560338c949923019c6484c4b80ce312a611c0671845301e0338c06802f019c00b401580ce005200cc067003130160338c048fab019c3ea4bfb80ce2fea583c067160d2fe60338bf884df019c1374d2f80ce34ba5ddc06717752e1e0338b8696ef019c5bb4b6580ce2d924edc06713b52d1e0338b469677019c59d4b0d80ce2c3258bc067162d2c2e0338b0a80a7019c029405580ce015203cc06700f12bae0338aea95eb019c57a503f80ce20bc1d983b5051e057c03c503d8e92195e25887288ca7019c32b865300f132e63618cb8a0770b0c10a5039906220cc6b150359f422942819c06715d61e0a777c06700323bba818c84b0e4d234e0de88d2a05b20d46c450298b9e174c2ff849ca043019c32e866100f14076329862ea02b019c00b801500322592805c78120161e12809c067180e1e14446900b8dbe401617482989ac7019c24b8edf0e1e1c546b18543058a01e2801c56308c2144a7fac01f0a1a0a6a7f8c0670a1201e432881590c553fb604d809f096a007408d4e49836639227f1c6b910161ada7d5c1bd1f553f5e3a187269fa30f7c5cc4d118bee1cdc6884b79905a2de27e7c6c318e21e5461b87eb0de231f40bf82af11722c0c4ab8ad70cee190a7e5c7450e4d3f261ef8ba89f63060435d4faf851e1e0a6d9c7551b653eae0da862a9f4f229c7c24d3983a61af20d1c6170c22068c69c4fa38eaa207a7cac30b088d3e263618c0c9e9319b47a44f6b80ce205c40a830b0b062fec5a38870965b20bc1fc842b16593d5608980949e9b20bc41481bb037a0da278cc0670d3a0744137881a9e2b08ac60d4ee7845209da76dc2370e4d3b462b38b9a9d87079c7fa82169d6b0b0c1d94eaf8cf621fc0d285e69cf721fc43d861105ba154c6154da78d86369a736c5350a29398653c82031495397e4168e598c6218a40c381689cab29fc3cf8a789c93033c0b44e3780ce00543854e0f84560d9a6fac067105e20ac14a8b069bdf10444464ded80ce005c00c8015138d370e3c587811af93706028827a9b67014413c4a2f80ce28ba6b5c31b1ad513ce12184f29b5b0df47ca4d738ec236b2690c3751a41269e42189a699eb1e6467a472d80ce060c03c47298e5a1ca22a7c5930a9d35060558ed09a5316347d84d17904637b268ac3cb1cd9015e1218056979717ec5e5455580521552683c0291cbd340e18a8d7280d3117c0344cdb935a395266cc6c31ea9269e3e389a6996b1cd47d54c998e8237d2455c0ab1155305601e8c1498ff1b6c6f74c758dbe3d32636c3851fe12efe4218bbe98c3113472c4c5d854e3b9a62bc6d31c6d1bf61738eb483f71bf40fd498183d2260260fc6d7183d314e274855f09d931260338017002a00644bb4be997d22ed2619c0cf20092ed603380150032005c4fd4b9b80ce2ed2517c017193128ae1f28baa944f0ca441e4a2381b60d0a047cb8b011d) (ReplayFast.packedGroup 6 0x438c6b95141a1c626dc31485a3227f25fc4b88c69004135ce5b0846b0e6226dc31485a3093e271c4bf89710e9235ca89ecb61222e11ac39891390032005489dcded04d725fc1358970a26b19b486b50ef96c2445c3fa81af08d644ac89a913d082a44ec5d091370c5219b487788a319121064438513d96c2445c89c8ba10c5e18b4416888710d544d65b0911703de0f7c2358731226a105489d8ba1226e438c314513b8fea2d8431788331076168c2d2849f0082010c26e842106d544d65b0913908d62e8489a51398d1218a489bc5a30b4a026289ad0f10c5e006400a8b9b1bda20dc419897f12e21cbc6b94ba1803200545d084a0a2572d840d79133226a18a4201866d05ca1fd41ef846b191244aa89acb61035e44cc3149135080619b423590ef87be44aa210c4230841032e06590eea26b0b943fa846b10361cc41ef888721c544ce2d185a5012d108621086be965f2ad45618b2f158d44c66be8856a2432a342fb8a9aa20f127c251801d17411fd626d853909450d8629c881a83df134422d849e835f07bc0d78e5f002e0d8489087f5220d448636a87092241441e1b081af21760e8c573859d03de2db4314866d1cbe005c20690f787be11ac86b436183de06bc72f801705d20d8436a8709092e1e0c5b690bb220e05140c28ae71736005c17486d503ea20d418890f6a25f19b489250f7803e0f7c25a8c7f2231397e0de81b518490d863fa81af01360bac174912f09ba44c40fb801b03de2db472f836107be11ac398866d21ed44c62ce801b217643bc2e7882b105e07d272fc59d0c5a397c87785cea25f026c0d7801f0036127403a816921753d0e6be912f15692f3e6be86f710ae0f0c53c436186c21fd636f912686c307bc1b082e505d20bac04d81af0b3a007c00d83df08d61cc45b690bb0c5205140b490ef110e222403a849d09ba134426d85cf18fe206c415882f1a6a07d469b81f70de62f3c3fa41af83de06bc7a186d50e12448400b8165037a18b40588b6ca2430ca4175911b852207d27a1c1af03de007c1ef846b16c2127c63a84d11e8606f400b8b9b081a446c890512f95861e345635121837a005c2068291173631d41948731224244bc87c81f4a25f20ac41b8873225b0e8c317512b90fe448e55b8ac518d22b22890c73107be31d4871511b852219b419487310db607d40fb90f790fe2adc8708ac49e8731d4194862d0c5205941d788371066005c5cd90f703e906be00f801b035e20dc37d84a116c201d47a18628835f07bc88d84db09ba4484384874522462db489381af002d44a653a85af1469449e1748782a2470f7c88391230cda06f400b8403224b21fc55f51238c5a056400b8b9b05d207d441d8628a24307bc88d84d1003e11ac2508b61222e01d4883801b002e05a43c0862f106643de63f81f70e6243da88fc8a7103544762f68aa0a237007c24f849b0daa1c2403a8533220f441c88bc1bd036a18b2883c01b002e2e6c0b482e90c5e20ec0fa43618826104400b41ef86c2441c0f784dd09b6027400d8d4d02d2060433f86b6a1df060c0b441ef813a0d8404f81ef082a0c94883859d0036445c36a87050e12446c88e85650f0243ba88ec59d161e167404e809f082a1b5488d8325003643be6a6816900e60a74877511b864a2e7a88bc09d06c2441c00f801b093a01d40b48d4ca1af1cc486e41efa20e16741b0809f013a006c1ef846b0e621a2457486291a9a14042b1814502d201cc0c28181053a2b9c0f7849721ae34d488b84011a6e43645e7cd7d179e1bbc53c51179a6a0f7c3988755222e2ad46658a5aa22f43ec53c9115862a2f3a86bc7310e921d3488a90d71afa357c5258e7514f144565608ab3158e29643ca8e7483df167400f849d0daa1c14384911503de0f7c3ae91170622446655e8bcf14f5445e41e81f5110a0994131844683df211c39781ef1079445636a87510e86444c41a8d2aa22720f40fa8849047d441e00f91070a0215742b290ed093544462f685b6831304fc0a0818901ed443e2c58a98a21b162c54e510b953a2e34521510786c219fc88351098b1629d2880c325003e126c82b9100a20f027400f801b220b18b4881c16900ea060424d84dd09b61ada880c1f500ee0a7287fc41d10d543c6344862ca1c719b486ec87f1b790d8604f832921c643746a6859d075e43c436a87050e121d443a181f5107a0d8411f50fb9a6a1bcc6b9820314ad43c686e8d4d07462b9c87d856518ea1cc423590e321e23f246de50fba1c643746a683a302be0ebc2ce801f0e6218a4280850f093a1d2487d50fd8f2a3efa87dc07908d60c2c87c82c89b7b36f456550f983ee43de69a86f3155d43c62ce801f0e62436c5748501093a1d243aa8d3508d643c286ec67f21c643dc3a790dca1ef007c8718b610e6211ac24f87490eaa43da86dc68921b543de63a90f2a1eb07dc43f86f3156d43ce69a90f194aa332c55750ef907a07d41b0884c9a6b34d455750e38652438c36a87050e1243bc6a6859d092e12641d783a302be20f40fa80790e3e0b24183875ca1df19fc87190dd21d3137426d90eaa1c7007c8718d4d21d21404313855d093a43b626e90eb8d6a10a435b50e9a1c635341d18ae70b3a0fec2358c750c52436433683df0e6221fc6de50e38cfe438a873c3d310e5439611381f4a1c72d8400f90daa1c3)))) (q (q (q (ReplayFast.packedGroup 6 0x37a400c4a1f835e192c50f50e99caa2152871cf4310aa436286bc09f08290eae0d7864b075509ae6f68019002e0054135500b8d821cbc69a4f53864a0c9c04c4e5f813a06d45b68630875706bc32783aa965f0c2c64443ab835e14fc25e8c0f0fea07bc5b083df08d61cc41d590e3165d380e33683df21ad2cbe0d78a1f981e168c5b08889803a086e10d8630910f286c54f441d9e8621521d5c01d0436168c31987310c6206f444388890d122e6c00c872f05ca34d440d8f4310aa2cba10dc187036a05a20d7c3df035e107410d900b0e0a1bec8938e030922397c1d58f53110a287a1d5c59d1ea622243c183ab10793d4e7d7906a9c07107480586fb224e086c0d783df21d2380c0de88851ea6122c50f4f53843610748ad8f529c071074701900aa1ef1d1462450e9a0161bec382821b083a43a44448f530f06188c1d58bd2a1d3086c207841d20161bec89381af07c626dc04c90f6a017445c8748e5f0436402c87f8885083a06bc1ef914d0912287a8a6cf771ea5445e8748e5f201643fc20e86892286445a8a4c84110d543fe1fb821aa01743a472f859d043610740d7846b07c626dc8358c250c52025c4b88099051e0e8c7bb8ae71bda1e0c360900aa1ef011402190f6a1d3086c20e8b611ea71e043c28837075e18ba10dc21b1ea612440d78e5f083a1bec89390e91bd20f7c87f912f802a287a87fcf531cbe107410d86fb224e06bc24890e91bd243fa88bcb9b21ed43a689383df184a2c3c0a2816912ca06145739115138d3d4e20e821b0df6449c0d78f531bd206f400a80190cda0f7c34091249ea7107410d8e038df643a42104b0f8b4a2c3c00a4421a2b61e02175c6290c56456c0b484dd09b6060435b421b85d606bc20e8e031cbe445c210882b105220bc2e18f53043637a400a4f53882a1674314850f173638dc80c836a88430bac0d7841d1c06397c2ce90f50436007400a8d4d019610847a9421b8cda06bc20e8e031cbe445c2ce83df04361224892421b9eee18bc0b4807504361e0288bc1af083a380c72f82eb0b3a2ba400c90ff802a2e6c02290f78e323122805c019002a1cc437986ef0f3e00843aa820312cd3d4e7a9900b093943d62ce86290c563ddc065842189ba173a175c1af083a380c72f859d08d6449c5e78f530d8220ac36b84dd09be136c2e780cb184a19b420182e505d60f7c398911f08421d6487a82709c072d8488b8bcf1c0644dc3148de9097a402e03b900a9c072d845d0862f106e1e025e7ce032015287e5d489c4883b06bc5e78709083a287c87f83df07f60fd487b866d110a458c892c87f138943de4db90ed1066168c89b8045216a3122876c9b721d618a250fc09f05d20b948998b6d069618bc04b83a302be123c8a44885802a15941a5c5a5069510765e78705110a25a420e8872910b22141ef912f143e19b47724a1f979e43b40d7888521fe287c87f86fb07be43dc336912507fa212c33f8bb4a1ef0f7c8b287050b3a1bec42590f6a25f2f3c876888507be1d0c8a6912f21fe287e50f8414a29b221487f83df07fa45340d783fd05422f3c87684990b3a1c2431490bb16da1574875815d00f238ec185841d0591459655f8ab9157a458653d831507861d9c6af513b8d9a29ea876c88521fe43b420a809f16da06bc8998bcf07be18a4336913b1dc944665419119159544ee3368743224943b644290ff179e0f7c1fe913b106643b48b087530e9e45a28b0d15b0c5e0514336887f1506445456550eda1da18a289dc88507be458433691651dcb3b9489d887f1acd45a633f9167a11e1b3480a5165979e1c148b081af0df61d3c3a1906522b60ff487f883d064e18bc0b480750936458e33f8018a2c306bc8b0883b0b4616944b289cf138e010c02083c3062a0dac2d7838712f145865e786fb0e0a06bc87b50ed96da1574876915aa2af455c540515f8be217b4542515d94fa1f7c53f5019884640628adc53308ba126a8acca811596455e2798a5aa2ab2a0c88ccac521322b22442cbcf035e0f7c20088850b3a42ec0a29155108e34dc88c515588022f3c37d8705035e20f406a832c910b43fc37d870522ae455444488850c522db4299845d0aba126c26e86b4a2af168c2d290eb0d0244128aac68121ed45261648078a277215c43f91349dcb2b0c5658c9b158d2636772898ca26b2b143c78ac8a1ff02745b69116a1ef20f4315862901aa43aa6b9c66d21ed2f3e6b9859d179e06bc85d816721d618a41d18ae71cbe0f7c23591350e62103489c8019227543de23590dca1d72db422e8098979f35cc5e7884121fe2b9a5e7cd73179e43dc2ce914922aa2db42ae90eaa2ab1674314515386ee0d028a8ca6f1a4229128a7c37714e14536336867f10fe423a8a4c4dd2291452e06590baa2933ddc314514794fa29e473090e0a28713448a150f78cda43da8a2c6950d2e206a50fc59d013e287a8a1c45b09694506067811a96b31e545ac4bcf8d022f3a895c46b21de43646be8d5ea1df29f453c8c6914fd2f3e6b990bb036a032c2ce81af08d61cc43148b6d0a66117404f849d01320a8426e815d0b9e01e4414888b113a109c20e82c903ee084c3a68d35179e2cba6b9d0ef16c235cc452912aa25b084c164512b90d621c4416912c9ae744ac87781af1ae544f600a80209ae744f45b083df08d61cc48a0846b0e62) (ReplayFast.packedGroup 6 0x136c76b477f8436170c8dd8e03024243d4336867f22ce1d5c3ac8c4909ba46a4415883110721b7c04b91c30926173c8c180f10efe01e417d82ed045646da8e1c66d16c218bc8d191b6a3533124701878116c246a4414882f0f060b9c60d91b6a35331242e7918b8f0214248cc87830512464a8b3c5c3237643d433f91430436380c8c591a90ebe1374249916723831b5c8cc878305120b9c8c9872f1052173a87ac5c31c0642b4314862b09ba136c287850916c243d435b51bf86ee0e0451951bd94f22b9453351bb9c061a0457490ad0c5218ac26e84db0a122d8435b81ab21eb060487a8e5f00f220ac8d651b98b9e20bc06b51b7957e46d653d8ced14d146ce1048270a3632a7c5c68a44a35f0a340fa51ad85121e0a8d5c163012942a619390a8a3531d3436b91a79eee1e028d2cf250dae1aac3458719108e1e0c1738bb4a3171b5c8c5470b8e16468e115836706de0e248a0517d905e20a48be51a19e86215c86c519fa33636f28cec66d2246466e0c4887aa25736f4877cdd921dd170e895821b8436170c8c6c8370b3a462e5b087808b87380c2e1517b839637da2e1d17b1056086c3c0850916c23ddc2e184db231545ee8c6917b0eaa0c34299849f215a460c8cad1450b9d0e8654183a11595463610d90dd09b613748c69194a3331b7c8cbc2930f0546562508b6100ee1e043c286df230a0a62216c15902c610b403c519380f20a640788096a30718a48c7862ea1bb3ddc660875a9b4f0054777901512e210de1e18e3c885b3a4404a421b824211ac398821b085a20b4419883b0b3a169460784a1093e1fd45b084dd0e922cec03a90dd0cda369c341867f086d451e1b48367008208c471b50dd8c5a3b5c0b4442d84360484235873121ba40742e2918309ba136c3a487551eb612845b080750c5e375c724814501aa228435f886b10e220a41de842d06d22afc7029146a3230f945315147a28e34946a98a67040629227add0bb1eb6463e0db80caa30743748bacb77093d17163148b611082171286ed17521ba137426d8e0323064636249918b914e37dc0e891899c7601e28c1ce030d0619fc5b684a10c5e01d48c28e5e886f229c6fb881b086e0c1471b8368a1bb086c8ba8e03024211ac24e807500ee460c86e51878be228da86ec66d0e6243728c2c305223d460e33f8b6d0d06460c3ad862f1bae397c00d830304560a7c1765183909618bc7248d131cbe45f611b836e8e1700543858a2f06dd369e6de8abd1b4e21fa86ecdbd21ba369c896ca8107ca29ba6d3d12d07ca369a8bad0ad114e380c8a6c4dd09b61ad26d3cda714f144b68968a669b4f369c53e512d94d637e46d050e394aa015c53d50ad9eee127429f86288437048410d88332159086e090821b203a320e64188290065407632a8c0e8437086c26d812108d61cc444e908b04d639fe182881a84d71a24345826a9cbf00540b44e038c96303a2e2c62921ea02745b643ad862a0e861e1839c843704844d78f77093a127c3ad80750a7214fc80e90db1fde05a400a8303222d06be10190e083132aec3ef8ab8824345342e2849109161c24382821b0b462b5472f845f08b611740d7853f08d6380c328807907f60fd4090884d107a0eb41d08631225a458a090c01d0242194403c85a30c660f7c39887471b02438c89680190cfe45bc318856b0d420ebc164841f031239fa8b7c67f0ad144b617482e50591438e31983df074618c4336887f22f939fe8be887d1cfe44842f6916e9cff39fc3ef910aa0db425c64e4e038b8a1c2410d914d0b462b5472f845b08ba06bc29f865100f245d42d18631075e0e8c164881320d917168a68ad5035e18cc23585c51c0619548714e03835e1714319846b1ae7286c86f45c5a29a117c22e821b035e380c32990f9229a380c0d786550b8a117c22e85a304360f7c39883fb225a0fd46b9884d0c620eb441e518186ee299a896c1af1c06195410d914d08ba194c2d183fb003e0f7c398874b079e0c2c6b98631075e44b273fca57151a39fc520517f86462e7a87cc28f0f0d380e70181af161a1fd45974e03835e14fc25187490436453422e845b0fea168c23587311c0618c43288165075e0e8c03c8af921f241b28beca1b154141b683690910ad20062701c21b229a117422d87f522fa11ac56a8e02a2fb103420780190d1215a28a6c1af0c9645328bdc7510eaa127272fc1bd1cbd45e61948212a1f743ec557514d835e11ac6078c110e8a37a63198c9f94362a62444ca6b0f1e29b21d5cb0d07aa327a10dc1af07561bec4449127229a007c10d8de9037a00628bbca1b22d933c62de8cf0a22f227440d4b158df61c1442386ab0e8e2c548a189610e5d086e2d1801d0a22086a444c3ab1112124424581af08d6193c3199116a2eb19fc349869121220062772c65100f122260d7864b111206bc1d58c110e9e1a04327866d07be3b928b9c58b153d45b653a86cd1541445e88b8c3122d945c688c86cd222d45be3ef8a9c911345342d1845d111206ba88bca7514e617ac88b516d953e2a442f58c9ca1af027486b516b820e28d28a6c1af0c9645328b4c859157945361d581af18221d1432790fea22f29d488485b2a1ff18cc55e8c3114f52d9644c8b64979f17d42f68a38943f271c0108c2f12fd0eae1d581af143e18745e781bd0c9614fc60784bd003e)) (q (ReplayFast.packedGroup 6 0x212c193807710960a7409b8bb5061e430c7a4867f204e0da430384390d6d0c9e724862d0cfe450c5da8237216104de425829d176a19fc7a986b50d760da409b8606853b275c4258237012e0c9c1b740f99f620354066821b0e12125c3a28753092a45648aa818910f619b426d84d109ba048407c914d0c5a1adc2b49103030210e421a843b002a033c03c836505ce0b2207cc4db09ba2db404f8565229a1adc0e881d3087210d421d807905920a8400d81ed02360d9206ac0cd043602745b680f90e9e0a7404e8b6d093614e406a432d90663cd206ac8a701a903e6066809d16da3ec410d812101f20a762ce8f3484cf2afc0c48a6915ca29ea07cc09d16da026c38486fb08d603e419687470ea6126c03b8539053a1a0c0e58feb0c5a05140b181b3012a3cd42f48589107607d4303826504c6099c09c843d01b20ef455f8a690b6e354c53a432d81f202745b6846b065a126c29c81970e623fac79a85e90b1238cc88c8d3722da45647028b731eb63ecc1d086cd22b90e863668a7d14e6292c53f878f1c1903e604e8b6d01361c2437d80f90ea6440404a85a51e6903e6854809b0e121bec196875d093644044258075012a342c2d28163023203e406b432d89ba136c7f54199993629fa066c21b0df6066424c80cd0e121c14090832d0b3a24c4453878323320e8461284211c760ae4185869d0885108614c9193060a46521d0d18d19220a2472f432d84360cb40ccc21b21ea03367d8821b0e121bec3828b95033203343a287470842126465283a10e8e1aac3a288350f062ed417384b521610e86355859d0b52182441e871d0f06466413e8d3722b238145b99197184a0e843669015238244148c58699032a01e21d0cd37145a2a0c1d083c3186205cc8e95197a31a01e48828e5e994b086c37d80cd0e8a1084196c49905d50356341862d03561aea066cfb103322e5410d87090df61c14652875d084212642ce893105d603540668c2481ab1674498884d107a035419642eb8b3a472a066c84d107a0cb406680150b9e1a64175516781e641ea882c28921470bf416450639262465a652c4db09ba3ec40cc8feb194a459c10d84971f621bec382862b2206213406a883c994b136c26e8feb0436125c37d85a520c6465c287867f2209066610d87090df604840cc8ca50842167424c8ee98eba2edc8e590a31a260c9482b829303e9344e0208043004532960cc8fb104361bec38287471096473c21042eb8f02189c0ca807905120bec1644199972a3ec410d87531e92125c8b6874509b6137437d846b1fd60664336867f0b1617b42db80d90bc203ec1754071846201c2175c7812332188c31380d712ed066626d84dd1fd6125424b87090242453435b81d1087601e41648289051a2c3c04c819905d52e567d8821b0df61c140908731194a2e543a28747077a11ac30484210b52167469b91591c0a2dcc6898c25236e173c2f486990d2e1804719838d23a63ba42224e47857e0f72689c1851c8d2e566528fb104361bec382812108d61cc45ca875d0842126468951b7831e391e72383dc9a2716742d48bb72396213441e8d13184a19b48e880cd002a173c18085e90d321a5c22283711a6e0ef43048b731c661e0c15c807902da46dc8e9c85710b214b477987a70562235c53651d18b3a2edc196d199065946de5408acb19da29ba5cacfb1194a086c26e84db1fd621345ca883b1a2618ac8b3c66d236d344e0c28d12972b1bec382883d0df616944c48b9522cd32967d8821b0df61c1465287450e8e212c861849b239f16748e6cf491079329610d87090df632943ae90c3093616745db91cb22ce428e1c28015045631b418081152145472e341842d0c5532967d8821b092e1d4c8b687531e92137426d8feb024211ac8e58bb70bda162c2db80d919493d267588325064e1b344b24bb78a1e2eda652c58b0242137426d8feb23961d4c37d9167003601c43c08ca502ba18ac7a480d6994b048465286271c9245342178364994b18ac06b866d1949459e3c182930572459a8e5c5a513122e540ccc83b1066451c0cc8fee9fd71a0c7f551c98c5618bc3448b6ca3770e640d08150a353328c51f4fef907620cc1b78a2f2376010a7d8c1211f621a2c8d48feea3870e741cd82d5050943be0ac80789fdf04847d8868b21de3fbc3158533085946b678d8ef2a1df1a2c04e8b6d235218a27d8c21b0df604848e1859d0932125c3408c25239243bc5748587235a05a444f8fb0a35b00540ae91ad00f143be3408629113e43ba8e4c681211537560c28dd4a38f098c21e51c590360c1462451c382421a048d486810c52456c44f914ca37720ec419823106dd46a64198892923f063c48f518d80e605748b3c097053143d637d874f084143be5b6901d8d1222427adc5b702fa16ca63fcd351a6e209a2e1c68b1125086e2e1821b203a20b476b45c5976a31fc4fd421b8b86407410d809d1e6a2db42848b4721a9086e2e1821b0b8a2e86420835c8b8b086c2e18b610f0220ac1ae40c98192010210dc5c3203a086c090846b0b8a1a0433f8b6d0c5e3d6c25090df174201d43ac8d351a263b5c414870b1a6e31527adc8411eb61a5c4354ba18cda11ac2508ba100ea392476b917d1c053b5e452886a9c0743bc891477f94ce29ac6348a6c8b87170c8c68e030efe1a0c856862b09ba) (ReplayFast.packedGroup 6 0xf5c2998078893f127c195834b107a21045b044dd83de033431490690a660f5486a44358872127436b84350e9a469a21ac43909a21274066806d0dae07bc090846b0e621d7c26e84350b9220a441a87810f0614cc5b08627051e01e42e7818f07691726336849f0656059c1a58885107a2d840dd85c9237110d64db843489a31aac09091a509a212d224ec4390dae0334090849d11b30ca4611449d83de10e4066806d0dae1c148bf8b150e86048424e866d0f0214cc31388d9106a0ed41dd82b907a201e246ccbd309b30cac24fc021138a24d443d449d83de10e406686d71f5e41a221cc1ef09b2033421c8749215a3ddc79a87310e960d2c24f849d00ee085c46c45c39562295c535820311ad127e23581ae887313640f780cd0242127c85d816502ce270c5c4874d215a08a4194867f002e170c148843897130ca485d815f08d61d7c249807913f70a2c1d983bd07aa46824e1c46b227d127e26c81ef019a11ac250849f16c201dc3a6834b1e6a18a410b913f11b319fc3f1c3290b871b6c7a48233002d13660f780cd0e0a1bec38487430fc642ec24c816502ce057c03c85c30e4220f438f84d90feb0a2c0fa44d98e420264876866d09b1170e0b388470b86270a3f1c745019a07bc38286fb0e861c248ad834b1e6a18a434087210cda19fc26c4721906a170e19489fa89b320f438f8f491dae008464d897e872f1d5487941af92e2259c0d7897e865b097417641ef865a16741cb8b610b4a03340f78c7512ed07be0668397065a07bc2ce84a100ee127c3aa821709ba2d843fa8d3509b23ec42e146258406296a2e1c83b106e229c5c48fea89b3167424f87550b4a11ac39889711996259a0f7c32d0b3a0e5c0f78b610fea169406681210eb225dc7d8916f18923fbc1488225087309a4176432d872e16740f78b610fea0334090832c886b25c44e3802112ce1e7c73a432d8b4a20ec419883713f60cb48b78e0c872f16944198837087227ec21c90cf0e8e1d0c066859d086a13748ad8fb10936146c03b860709b217a438485a510760484235873103aa31d42e18f53013e19fc1878625076609f481385470b3a1624719872115862a6c4f689b114d62b0452b8ac51eb635241cb8c868e4338cc2a3859d0b1218243f1872113ea2a7c4438acb14de3d6c43e8d4907d6191c4a98ad68fc7151c2c4860922de12947198fb30bc6177c0d38bc3159219f43f188d8978738cc3ef8e95151e252c5e184c48e4338cc7d98bdf0e422a745648ca514da21f407083131a920fac4138f6311d925e656387df159510e683280cd0e1210d426e859d09b2456c7d8883b106e10e485485eb914e2cf221cc59d22b643fc06644358b4a16742c4846b086a1d1c3a28d81093601d407b8439139e25ec02085eb12f110e621a90cf0b3a1d1424d85390a36456c3a387430e12169441d8833019a048423587310c1231d42e18fb11ea6151c33f86b70d6a18940e98439076636945e7836704fa37ec8d88e33131a320454d8b8d1481320688587210fbe2a845c68a468e4336e4617878f02fe1fec3ba877705561b246404625907620dc316856907521c822e1c83b106620dc2e186251b4a412c7a44625907620cc6f483bb0c4a224a21ac709086a4194066859d22b63ec424d8539107620dc88088a7167a19fc7f551018b3a456c0668fb1093614e487fc4b70eba45bc7f750f5a0ca3fbe41d88371fdd433e066882d21cd137e54c8bcb147d10d62ce85a50b1211ac21a84df139e0364888504380f22ce61e7904289bf137c2d2858908d610d44e780410bda25e62db80e712f2074c09d4435892a20ec0668121086a19fc34186251672005a21ac4db1076033409086b70d6a10d40e890cea1e30a2c03c50e3852e0eea867d04300f142a633f86971fd53fbe00b82251e910cb636d8165065a0eec0f6872e9fd7005c7a482e3103508c600b82311e913ec60b286830c5937a61d48291112643c46f44f538df6450c7064f49a236005a76bc9c52236423a706c8330b8937a634580169bb317c45454ca5951e2a742f885b6982308dc1b3421b8b3a460c85d8b6d013a032a066c21b019a329432a8c110e8a11ac32a8de8994b0334652821b0e8a192c6084ca5a1fe03325cac1171c6d033610d80cd0e0a3b5a06ac1071c7d03367d8821b01aa03343a18751157e438c8b24b898cfe1ad238ec5f5230d099e316826702d104de00a897681f328bc71b836481ab03540668fb1043603e409b44218f1e0c9e6af8a7a84c736e45364137826e098c39885a90c12446469b91591c0a0a741d087df16e6347c1934137a23204dc150c66d033337640cc8a7c826f04dc8ad862d2206099e2d2862884c71d1c13341378e8a1d4c89d8abe81f33ec406a80cd04361c1409080f9026e1d1c210859d04c6452c2e78601228242ea131c21b02421c143848fb1019a035407c81370e8e108424c859d08d61cc43048c6d004642ec13190570086032c150815d0b9e01e415182c9077a17a42d486011c662af442c88570a5a29ec21d838114861e3c520443b931a46b2210d15b093614e403a8abf031212dc43d866d0c5a15a47248b890b4a3fba09bcfb10436048438286fb01aa03e409b859d0eba212c8e643a18d9a29fa193c78f1b7230bc3ef87fb0ff205fc29290ce853b1b3453e4137893614e403a915b0eba))) (q (q (ReplayFast.packedGroup 6 0xb221b0d055076d0bfe173836084d707bc32784df093e07bc319846b05fe35cc23581ef0c661a0426f82ff04d6127c336848b074e17243a39170874f07bc13586510d060e9a17fc1ef0a7e194403c826b090e0bfc34986911035137e32581ee893f2b54135c1ef0242033429f861f1e2e186c32584a1093608c43a2832b04d5123e194828b0775121e33f86830031117e6d08e7514ad0e5e1d982e1087d0cb682a832d00f10a7e182844283df07bc22e85a3053e18a21b1c385238e306a17dc80f0d6d0a7e0f7845f08ba168c00e812105f60a7c3178f350f022624438887315ce20a44178705113211ac79a862f220e0e5c336867f2246121c3a68362890f1d643858e02872f1cc43a4839686af298c6328a38853f1a040f7845d0b4618bc17d845f0f023cd4090829f06ae00746eb8181131219b4235848706c6448a243c7310cda19fc00c8301087a0e148954357824207bc17d85a308ba3cd4317801d1312375c0c0835686b7212c7994357914e19fc221830500310a7e00f801d08ba168c3178dd700e60a7c0c08f35131219b4245835706b61d1c1b19118876329c46518a4686c70e8464d829c86b71d7433f8019060210f413282ec86af007c00e845d0b4618bc6eb8073053e060479a89890cfe00643a88743060a10f4176823d06b60d5c11842fb83de11742d1862f02be0bec1d8845f0f02116c00f812106c601dc243848f0eae0f4c24f44d18406293a24fc873105220bc81b872e86c707bc22e85a30c5e057c17d8f35024201e41ea8873105e0d8c1d9448f85f60f4c247449d9f760d02247c2fb091b228443843b18e0a123c826887285f71a0417d436185c60b2217dc1ef08ba117c3c085a30c5e3cd41b082fb02be0e9c33f801902420ec41d49055090e3fdc3af43b18e6211ac0af83a7091a19fc00c82cb21be04841d880790a36121c3af80c31b7a1dfc86c8f4310ae2f742f6858b1e622e746a48e331f6632ea1d8c3b1050e0cb48bc83b2891b057c1d3846b21b23d0c6b7815f091a01e41d384890ebe04841d8c3070cfe0064196826d1b1e10fa1d3c709091e01e48b183cf065b0a1c85142fb86c207bc22e845f0f0219b42358731233e07bc22e83610b4618bc0af8f350242122c247875d0cfe01e400c82fb065a0a1c17683a7045621341184361914e0d821b1c28722c50cb6143832d05910d860f7845d0b463cd433f801906c214e473f4361876207bc2d1845d1e6a18bc0af845f0f020d8c3a5812120aa007c109845f08b60d8403c8539091a21148bf849d10360b8417183b3106a1cba24ec01f00320a6c11c83b3106a41221b0c45f093a0bfc1b082c8893b006421a82b5076620d41918961209110d62b0881a876307bc22e85a30c5e3cd422f878106c611ac398867f00320ec43aa84d0876307bc22e85a30c5e057c090875b06060ec41b083b3223e14e482a4361850e0d821d8c75b06060e9c1d8832d05920d861b0807886c7057c2d1812108d61c2424584910e861d4424780790cfe006414382ff05920ef41d38231109a360440d82ed228a1a741ad83630282137a118c7050df620f20f7c231086a07bc0668121093e320424e8b3517860d2c79a80970132312224ec43502420334118849f1902127411884350242033424f8b6d190331d43138b149847235c4e54bc39072189c68c4b898652360a59acb350a662b3659a8627162a0e941dd828f052a01e40c78977159a221226cc66d0f02189c1da883509b12db631383b5065625da1d2c3a50f052cd631783a90f0d2c5619490e2959b06ec06b44dd851e26dc3c186df12ed127e11880cd03de41a4147843502422f344db8b3512ee1b7c611426b865225da118c26b0462127c26e875522e9271611282ec89bb10d4118846b0e6243ca24fc1ef019a13747378f35093e0ca409089c507660a4433f8016938b08c421a83bd157a215c4e1caaf0f2a2ae226ec26b086a033424f8329046207bc090846b0e6242b44e2875505160ecc1ea84d1a1f62af2135c435046209ac066849f03de0484235919d09a1136e113836704da07d2135c49f046207bc0668121239205944e1826b0eaa3ddc86d80170522089418182ec84d7270c24f8231086a0484398875b09b61374641846b04d627ee44e8e7e89bb033419481ef0242224c4e2883110520a2c75a84dc938703340f791c902ca127c194823102421344344801705222b3419491c902ca1344344801705220ecc1de846b23411346194846b13f62712118c4350e0a1bec384849f09a21d4426e80cd03de0ca441e8121138639bc79a8329109a19fc11849c386522ce44e244dd819a07bc34083290c5227145b6828b013e444a268c0cd03de127c21a812109a21c1437d8329107a1c2426e8753138627147378f35162a19fc7a44b15a0ae21324e2c6290c5614cc0af807893870ca459c44dd8eba125426e89358cda17268cd8abe89bb0ca4315815f2085134606681ef0df6127c1948709086a04848e4816502be134431486891e92005c6d282250eba125482944d1a392057c19485332085127e21a81ef019a43b4737849d869625da21cc04100860dc41bb8365139510d6066812108721aac036849d093e10d41948297002e05941dd449f8e921d2c86e44358872134424e86d703de0334090843509ba19b424f86d7105220d443989030f02) (ReplayFast.packedGroup 6 0x20cc2d183af2346127a50fc2bb058e0c8c1d98a13157d25860c4887c910b05941948ae0897b08943d987510e9e1f243e387d5100a2024403815f20aa221425e88b78646424a25ed05502be126c0de83f7097a1674329862f1a9a006428a44bd8cda12f455f488582be0eac37d8b3c8a6b215455e449b887e110c0e6838c8757194c612432d87f620c444986890d16227430e423f8ea208941d5832d105220b441787070a6a1034205840f047e22dc624849b0d122b740fa453591261a243458535002e227469d45358d121a2c44e8d3b110a14d245bc885136d126e24d8c48865b033438b83ab0ea20894196889d0422278c1fd81e706520eec0b28887203a005a443c30505d90cb63a889e3044a0af4161820d09b2126c3af889d06591d7e206840f1891126e24d9138865b278c09083b3065a06dc41a84350c3b34ec62443ab844a0eac414861c8c4f1a24445461d8d0234aa29ac01912ed0eae112889d019a1c5c112875113c61a0437d82bd05860cb4206840f171e3122196c3b3106a224a112c225065a1b441d58b0d1e3a0f5c03c85090f010eae3688fae874b20fc1d58968865b2afc29a832d0312089441f90e7161a0f546868839074a0bfa29ac225019a20fc38b8535041e1872311c099012a025c07c8c228a6b0894066883f0e2e14d4106861d961a439a29ac83f0e2e0844161864f10e5136619588b6865b089441f8b3a84d70f7c8924225844a1b44135832d1262136489381bd189113663c085110c4e188c30e8509162a2b3426c432d844a1b4419680b120c90cb611286d10a6a02c419645358656059c59c89b70c623ebc89385090a1e01e43af8014865b1e042888976844b2afc135822515c620e40c482ff1a1a2ce2112c26b03122b8c686832d019a08944178717041e20ec29a86fb0c5514d619583291076057c03c896112ed0a46315862902be141403c4225865a2f2411281f704161c1c14883bb0766059c0af83bd00f214d42d18c65157914d66898c2285230a6c899883d16720a4431586310a6a3c5a148c29b22663202112cbc9065a033438b882d143e057c0b2807919060a441d981f5077a089400b85010c5218cc8b4429182be01e40b28291002e14044434c8382be01e459c8c8107660ef455e897718cb14146324c8182be01e414d8961012d2f26196826b019a083c38b83cf17913196671862897930ecc13e8abd105a062455d8ab90f1e30bc3bb8b6d8c6613bc314432d84d6284c196883905fe2b8c59cc167136e3b8437d432d84d60cb4571c66d23350cb61358a13019a0cb40b28a1f0e2e278c09083290775287e4178ee1143d284e0c48d0c865b0cb4066826b0eba2b8c108832913c60ecc1dd818500f208440f389e30eba284c00b82ed086610c459a499b8b3a194c4cd4b358df61382509c0cd14252b8e4f18189057a0b0c1068ae19a1a0ecc41d832b064608f41768c4915c20262196c26b019a0cb438b480f879e36943fa432d905e1d740c480cd1a1a0cb450f815f00f2203c5098f491b4a2af41de90a4942715d428086fb0a89203e0c48d0d143e20b4509880e943f20bc00783b49427059c0af809700f2258628288878df618a2407c82f0e3e0a6c5e4432d8eba033403b8073065a203a270c6bb09c21ae2407c82f03123434770816716721c7e6248ae3013104864f18121042109ae38f826b0ea203343688783051e278c38b882f101e234c1e88c06901f24c47d28783052e0a3c00c912f0f02301c1ef86270eff0f441da475f8372064406b471f84d61b447d289310ea2033438f4721802e006400a85f112f51c7e3688f6d0e2e20b462481650c5618c42848abd0c6621641de83f9207d1c2e37d90688e130dbc4e5470586463d2a37dc64d1dc9188675a821084d709ac55f461f87ea429a14fc3f7053d09ae135866d0e9e12f442180cd0cda12f42ce864b0cfe1a0c2e58c49060a451229cc64b0b9512f643d887f15722af45458a991bb20b743f4858b196231140d284bd0c82336c26fc3c91ef112f6642885901d20f2466d426b84d6210c2ce80cd0c962dfc2e585d30c023caa24dc50b0131119e2858018874b059c1da42ff8da61b544bb426b874a1d3c3a880cd0bd6160c2be826b08ce057c17f807884d74154135448f8626331220ecb9d19b50e96326865100f21d44066905504d60bfe45382ff07ee0fe471d857d18910bfe18588a720aa187c2218323204e072c77083b322820a2c15b82ff06dd09ae4188829106a213438b83f5142508c60e08a9882430b0c1db40cd824217241358f25019907be2d1801902ca18c2066c1ef0c9e17240f78231074a033456a853f0c66192c23584a30e9235ca1d2c4df046207bc29f85c90c6611ac5b084bd09461d24443865100f243e420e423184d607bc09086fb093616743298491019a08c4310848f051e0e92118c1ef0936172424880cd0b3a1bec32987430e1209ac319863121f2059c39082310e3e1fd450f449b8b921d0c3a387450df609ac0f7853f0c6611ac8ad849b0b4618c40c3917700f243e44438539185e2a3c54e85f70e090bfe17f823a8e0b2a7488685b28d271aa4221461f914e0c2c82a861b888610fc0e9838c8b93137c0f7863308d6327a29cca1b1535127e25b85691891123e318848f1dc20cac87543a58ca61e1c3108ee1074a0eda1d3c30b20aa)) (q (ReplayFast.packedGroup 6 0x18fc6f54163816219b407a81630513167403980770c962dfc1f182eb02d22c3c065828920520826415878282c72af459a80b108720c24039866d0eaa1cc4304820909ba16943158bb7028a39240b18e5f05121e0c36088a718da34dc413910908760ef46a98a6888770a8c88284db03ee097437986f10a5616ac50888850875137633683e318c908261f1830900e621641de8209219616943158bb71c92058c00a8c6d05121e0c69b86c109b90826104828d05912cd621c8b351579311e02584ca966b0c2431988a710b20ef426d8a99195228fa26ec8271862442226dc38b1f8d136636e851113cd0e9e5488a9f08f6286a058c66d01621ee4137815f157a1e2c42a88570c660ef426d40b181ea137421c866d019a2ad46238bc9074e1bec4db9069016225c21d3cc47051e321c1d38633136e18ac5db897102ca31321d3c859077a0e9c26c820912e113763368c47087213742ce8b35051e2af464f8633136e3094314897702ca143c6264c9f80ee21641de83a709b208244bb4c87906e1e0a623c6dd0a2224c47d281ee89bb19b421c875509ba1bec1f189b720d225dc058c8370161137654c8a8b0bee2af423d828f06122be462384dc98cb3a444bb4c47851e2be431985b31042311a626c6df1f4a005a623cc4d059213640fb8209192e25ea5e4c5831791236636f88d896730cac59c4b358ca641aa593c17d068d10e621c80f50eb6319452a8aaf166a1ed432788a1164e21c404986830cfe0ef44158e3d18923e9453d4b35957a229c59a8c870f16202443f88571e32311a643c8a70b0a2cd4341867f2389320e00a8eee990309bc8c44bf5876a0ecc0af8bf498cb03d421c8c650eb50b6e16d887d059e0b641264c658cda2cd62c28b3518a31edc0668bc898472a6423e863f193d2fe629686ee966b16144538b350f7238ea59ac07903a22cd25fac28f00f12f7e3c586f097931edc2848b6d8c9a151259ec37f1e252c365869068964f1ed432788a1012621c441686290a122d1a571c5090a892b8629588548a7316742ff853895bb19ec2f68ad71606287e3208a1e959b19042f68a1f9e622162509c47d0f521bba4cdc55120492626453871f83a62fd237fc3d310e110e607a84391a6a1d6c52a8aaf1f7e1e2c0668b3b114620bc38f887f07be015c53d83d310e21bfc1da471f914619b43278585223e21c421886ba8dff0ecc0b28167161a0a1c145871e88732af407a843915711be649b847e8c47192c74544399a6a295487e8aae85ff080c65c426b986e2db459f426386fe0d8a12ed097147217f454240f581ea22945fc40f581ea2afa0d9c6410c7e318a07cc115008103d607a86f901f21d4c89d40f981f21b4437c80f5036629ec12e86ff0e0e4224416826307be2af43c08c310a1218cc774425d81ea1be407c875d036629ec368834b04c60f7c55e825d106620ec2d185a518a2010410587170f16357a131c31504c509761a580f50df203e43ae81b314f61b441ef826b070a0c541e18d5f18620d8c3c586330702422438b81f7041609741a2862306ca036408a80fb0ba61c746588a3884d70f7c368866d05fe0f0c6af8c3106c61e2c31983710e2e18a431581f70416083c284826b0c450d8e6af8b530f162c9a17fc3e319d642220d9c0f90da203d469b81b304c60f94534426b82ba01e2131cabd03c70f0c6af878b03c506ce07a8a7a81f303d437c826b0ea6098c53d836301f220a4416882f06e2062443e83df157a466c6288367186219b411590570c6618a431581b3019e28bc285843881f303d437c826b04c629ec1b1837103120d2c43e83df157a466c18a83c31862357c33686330f1603e441b87170416419207cc34b0c5218ac0a2839d04fa03e438b82ff019e32ba07cc1f704160974134802305da06cc06780f90a16188a1b1c18910f619b443e83df133620a4416882f18a22af461886330c56392406781b3131206041b1499b831221f41ef887b0cda0d2c55e8c311abe2d4c319878b03ee1c5c41b82ff19ca32ba131ca7b03122af41e18ae504c629aa49ac37714c122161bb8a6284d709ac8ac46f98df22afa381c15d0c551be607a87510c1229ec50e89e9135a2af452a83c31862357c02b837f1c9614b443e887f174e3c6c80d453587860c541cc434b8e021722135ca7b14aa2ae402b9160844b415445b40f5844a03d469187bf0f7a057c3c59055075e136c336826b0efa143c288836107723edc1ef83f7065244ba135c34b0c5e20ec2d183b9076a0a5c13544dba0d218b441d84bd8efa0ee21d7c6330a6903d6112870101ea1bfc37c84bd0ea60eba25bc3bd10ae2af224fc3cf05760eca1d7c78b157e284c0c483af0fb201d428d85370a860d2c4cd849f15c618a224fcabd0c1220ec0c4887b0a6a215c1de817f17be19e41d9827d07922ae43bb877508b213e450e8e42875f01dc1e782c105760ecc442836081eb12f411286f90eba03d41fa8a1f157e1f6429b85430a7a2b8c19183af0c5220cc26d906481eb12f449a84bd0eba089438180f50fb214dc2a1853d0c5a18a40b285a3096e15a487a40f5879e089415d84d900e61bfc380849f0b3a192c2e985cb0c0203d224fcabd044a12f43c58abf0eba047c15182430e6229a4189818910fa0fac42b8855157605fc31f83771a3e1fec5b98d7e875f0c8c316862902ca) (ReplayFast.packedGroup 6 0x9bc3db826507f61c6c82a883517e9103e0e886ba84cb02c4439878b081e1a244b788cf080622344198849096e10fc221849b03020994317877d05d92ba61c5844492df06340c984430806233a207c873202e222c4488403081e2ba4467d0151abe37b2207c1870c62143c6f680172191078e4248dee826f103c058889d10e604dc066864b0d02032e2ce888b0c5620a406585d2826f02c409b88cf113a0c340f1889d10e61a045c78cfd1116224469b883107be100c3c190151bda0f0c79d41e381621a0432781e2919f02c444e853987f61a04448413781621d6c207889d10e610ec4b782eb0a72189c4468403026d14e644e853905d621cc21d8831106620d43c19005053246344488305012e19b448f80d701f6233a207c0b107f61c6c2078831106a1e04603850907a22fd24b7c68111361614445881b10623552207c0b11d220a3c57c87830f0a143c4b7840d081e04da4b7c8311786224a443c403110d233e6598a988a73301c29c807890e7101434588908a7320c42849012816302c455f45178f42318c01683431cba1bb42db44e181c215520b1c7a102c50c9e4208bc7192903d68868826816303d455780b101ea1cc430485390f1627a455d83271a6a062455c86ef0ff21fec66c8c9b10fa148c5d88b8b204a250c45543278e6213840588abb064e14e4575816d147e26b44f48a1d0f162144304851717422a6228bc38101ce17ec43988211046145a439caf10dde081423e855500ca233c588453981ea02c439886090a7234d40c4887313d226b455d8ab90f1a31a43fc8af110f62c4c291854b03fa162466c8827204a113418c8e0890e7193c1934539819a138419380f501621d5c51f83810c9e17d44b7853915322e342c5887314f60c5470986e7198921ce8278873207e20ac41691271f5624c46244759870228d2270c0f501621d643ab84e1064d2c4e66c8c9b09de31da571c167013113861c580510c9e22940e9860517ee138433f868317ce430471b4add85860afc1384a0790fe2e9c5d24539908214e24e2c0f31d4926ce3e18fae92df15fc5714327864e2afa4a5c82709bb0cd4379432781ea2abc05880f50eae1d64398894b157a2aec3cf89ad143a182442a88571c42357c43d8b5b10fe18cc1de817f14f61f9c3f283df11b225bc51f84dd0b5217fc779851b17ea0c9c195848912ed25be1c581d30c0a01440a18141087a0324180848707c513764d689e9143a2a646118cb3034a040466d8ad71d8213724a5cabd157612ec12187310c1219ec33c879f135a27a450e885510ae05fc4b787e71a66244c4a8894b0b52190c031900c929719e450e89e90cf626b43cf885510ae25bc3f38d3312962a646118add0ae22d5a4b7c17f0ff61fe443e82ab17161494503495980ca233e4ac86469143168c2d289b290231adc8688b788feb0a5c0fa45c9817a03aa058c0b1157d10e619487f484130ca41dc41e38412078a0d8c1bd03610ba617483b487ab0f3c82a86fb11850ea61828f18812719544208bbb012621ac5c38d2f030a42ec7d643a38b16298a15cc7cd07b221c20f1c09303c61ed4416807910e2061431542098f9a21c443582b904110a4682a83f708850a267318826816303d42e480b108720a4455787550e620e8c5bb866d1a6a2a2c43f887b14f60b741f48315143a27a44d68ab915321fa423d828915ad0e8e3aa8b771a6a193c5458a99181a1e2c450867f0d0621c4624904f0606233a148c0f5155e03d421c875501621724327829116ee2ae45458d35153211ec606878b14f6228443883bd062a2f2c3b38a3f07be0e2c0e98b96852303d421c8755016217243278d35136e2a2c4b7859d108230943148ca702ca20144088ae707aa413c1d483a3052214044bb89c518912c3e4208eca92df2a6464b81f7181a1e2c4db88a11d9621c4415882d105e0f54007904f0c520a440b285830a023fac4bb48c988f638ca381c8bf188d172605884390c9e1ed459d88a3061a20ac4388c890f0214c45a34289904e400437940b18e6203d421c875501620a2455e8aaf1a6a28744f489ad15162ae46ec87950de231f426e8c3718e23d8461444dd8f561bc4157885685f70c944644289851202c443f843907be0bec8da4289851202c407a84390eaa167432585c903c621fc1ef84dd064d17262e48f771dee09ba329d05517e9137618688a720aa110c35781d119010c9e2ce85cb20aa40fa17dc385061a1d540f188a7088a10fc0e881cb03a601e46408055058615f4138822b145d0a263b080b101ea10e43aa87f10e6228744d68a8b155e2a6455e85f71c422b3443d887f05ba0a24631896f0fda155c2a68d10851331f44108c4484d70cd42db41e38b0631420b1c5b90b6603a458940b181ea2abc55e8163016210e43aa8731157216742d4866d0f2a09ac6f887e9143a27a47e78a8a82c703d455780b101ea34d421c8755157a2a6455c8795181a2a2a058c1630f1602c41938abc82c7058c336828903c62af2144c2eb0b3a194c1d586290a1201e40ac815d087625da0f1c0b102c610e43aa82eb019a19b45e486fb00f20a243368a7b12ee1b7c21d81c502b20bec31588331076181c18a81e307ca342c534443b8dbe418a175c6dd21110a262d2870282c702c433680f502c62ad453c8a1913520a8c3b087f105122a5c6188d5f159a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28027eec73914b10eae87783aa9af329146bc8a6e9f9f02742878e589f970e342204fc78ea641727ddcd5f14bd34be3a286cf1a5d224e2b184611b4106d60da889296870e2c5a1416980ea141404a816898c309f43bb4b4998c22d245fc4fb7858e1f5a7d9cac30d862ad2234c4af08d13ec63a682729f570b844c04ebf8c023afa7bcca7b1ef22aea206c40d11213e9636a820d0e210c26184827b058a20627bcd09915793dae39e8a8a9ec72ad47df8a5a9ea71cf45444f51896a1ca27a5cac70e662ad27a4c70101992b7e36c8adf00311a3e194868e85fb0f3c17e843c9e7b1cdc39c8a4c9e7741541d944118822372a799cc3306dd2cce1928b3283f73ddc0fd87888d131a246794f298806372a792c09b012a0cac6a64c1d983a005a790c2b505353c762b387249a9b35341dd42e385c61c9a78ccaa115922b1455b8cab15253c5e17387269e1b299c6908a3c9e0f29c46908a469d733ae454e4ef788f6080c5264eef851e1ee43c14ed399723b4a774ca8f0fbe2a32749ce93156d010e2d185a500853b965cd87269daf1f7c66c4043808601143954adf89662b7a769ce9715193b0e1898a6680232a845498a5d148e004455b4eb98fbe2a6a75bc5630e493a4674886529d6b41542204e9180ee19348344e6d8afa19fc40e830b084a1bec35d4e639b0e1f5272fc83510620a545834e5b858a0852725c7b30da23e92721c2fd052138e6368828f1a461e1a697c715058a1c3a59ccd2f02ca2ce458a80949a5f026c04e8d2e9c37080c1444e0f81ce0d12706c07500e61f72704c9b113da28845824dfb9352279450c8b049bdf29bc1898a6f148a0dd61ba8cc49bd30c0c11582789baf20e41b74a278daa289a174c2e9077136b61898dac9b832a7c5228ab514b600445484dbd86523cf26d0c6311cda18aa6c7c323080e383a6c1ca6714d61e345364d6f841e1c426acc2c3042d128e2a084a2863f0c7c45847c78f8e35626abc717019a1c426a6cee10535350645e8c63009a07fc12a4d3b821a319a697c51103dd34ae43f83df11b1285e36e8a16994728f46518a669a33229c18287b3102d33961c490a0999738b480a497b802a006400b897a99771b443d99126994f0c1c1078ba4994b18140e486b8993f15642a587fe972316345c849a38bda268a64ac3c51e5131e663c8214992717f47ee4c918e8233fa635c58d20dd314618c8c6a9833212c62849db907e22944ed8c19168d145e3d185169723009c7694135972204d2647cdf11a81268e01589a2990f17f47834c819be2355a63cc9831d85015e43b805687ab229c1ea439787ee0e5a407c329101d1a7e34f8f18874b00641d243a98d3e0ea210dc5c7043531de1948f4898db229c7b54c6b8b223c82632c8431921271630089c496271a1c5894c1190963042597c7cd165d276e41f89da98a31b6c6494c4d8d9e3f2a625c3852181311e414903898530dfc6354c23914a3ae2609c6df18950ae645182b8980f227411f48058d0220124cdc51d1335300604f8ff497f3147481249a78d9e269a5e4c8a51c3506ae0d58f0c931f11744c74bc3858e396a5d2c38b1b812e3e3dd883f1d6d24c63d98930971b02e48e14b7f9a6a209a5bcd1a914d12d9629b87d696af11ec5394b3b8b2e31e2008c37d002114ee2a1853b103d2cd61d08ac884c7098c5224b1b954232a45234b19a37a2ada57cc01722791d7e23d8a9284cf01d403b85090c9a1d7c13344b7802a12da44bc1e7008521868c88a748d170af416184428cab17b454e44e19062222a164c20f0591126e07484e0812702c40498af90d16126c2c48a7b1a6a384a24dc093093621043458d3514f6443c709449b812602c424d8899194d126e34580930162195444b88610935119e69a8466912f024c0588899180106160c28078900b193c44b9009202e20a4653468b812602c444c8b1b18250d2e2948bf8812702c404988291009024e55e8093069602c458c883110921a2a58cc80501612c4e44f8e38900b227c445475f8df63fc4314468b94d20ddc1b18a7a8c3b143c4f343af9c262a021d2c015002e3d444b8409381262af206fc0df018d024e0498abb155e408c53d432d860e10f2131cca9153d08fe20188908127024c0588263074a0ebc344868b065a187411f87c70faa057c624840d20aa2c6230ec0b1106218721d2c7c507490ebe049826301620ebc196875f11210ebe058809304c60cb43139017106208fc3c587d502be0ebc315432d8162201419643a5912a0e92196c32d047d24c6368893084c702c434080930162098c57cc83f16c909960d581811cbd098e55e80b10126099458d87510696222c4188a5504c629ea311c50100f10e9e1e1901484cb227405841378a0218a2049caaf01621a0409b809307f6422a09bc681167620a48044093816222743408cfd012604dc69a862304ca1d5444e8abd0d0233f43988cb91a6e315426842658d0222741d386330bd6160c2be901710e62244314840304c9188e54d8a7d191e29aa049c093155d032e4248ffa81272be4058889d0b3a1a0432586230c523ddc04983fb1121024e058889d01262af461b863310e6032a57cc137157125be2f68a9e8817102c467c849111912de00b801912e10e9e61b83a6893734d444588491a6e119e62a8a9884cb119c28a4137816204dc40288090f6a) (q (ReplayFast.packedGroup 6 0x5fc32989530a36190c58182af1d2d146600c8017002a22941ae83270a32276c82189ce93bf005c00c8015008a326c4ef874b02d1123e33885930e42005c00c8015008a25744968035145e2e745cc887b1b460f7c0d282dd1a261ca456b8e110e8e27dc4b8403f8032005c00a803f145e09e413a8371070a0e2c0fb8e11091e3512595c40106c9264e07981cf0275259e2bf8d8c8e43259c00b801500322cac2f48045007e38dc39085ed0bea273c6a28e5903a6320c0a08993070e03647088beb062613a41a1820321ee12da5f5c46b092e3f844b84967802e006400a8beb12ce39662f48019002e005401f8e370bea2fdc6a24beb86e217a400b8019002a00fc71b838317d63512595cc49002a005c00c80450bd21cc401f8721165617b42748021139e1ccc24b84b69657005c00c8015008a00fc39085850e9213aa4efca2f13bd1c0600b8019002a0114517870113bf1ca462447019e921c044ef4b098e8a1ca2501c5ff0cbe3b7a466c8a316551c2e00c8015002e0ddc1a48877109a011451787291a9242a44b2831315b2257401a84b70e861d1c3a28021190625ec39087e50fbe2b5c046897f11ba250c7d7821112fe12dc4108019002a005c4b283771052257401a870b1c322e643388da316123d8408688cd1c0e0d740ee8c2909f637b465e8c4501d51c2e41a883310621c2c72c901d0cda1e2c6918ded10fe215c0af8a029f5f20c43df8faea1530c4c56c80150032005c0228a2f0e522574496803519da0f9471f85590bb22eac0868ad7011a209c48281e11d82088425b874309e5004e2c680129107220c33c887a910735244bf83131ed20ddc00a801700322574496803511060d4c1a7810d07d62b5c45686cb104e176443d48839a9225fc1898f6906ee20d44148015002e00644ae892d006a220c41086cb04b62b5c456810d1a3a38fc1ef89651a9a05140638c5101b2036c4e78d4510f619c44b186011d49220e7b488270b2642a456b83eb115e17644414f698b2a3da2854c943104e31642cb81df1159429e3008ed89b0b19746c240e581ca16d25c8cb9110f5429602984eca14720941c083409db3210c76c4c2d942a024c5164c078b1a3e8442a85b3056605ec2958c6300ca24dc4b690a5185a0ccc8518c07104d30b600480bb185942962c685b308da428e2d9852b16222e9457d50a1801202e463589072133154427d428185020e6284bc6d908b61c92849c6711e8d3dbe7b780931ac937e66fc8a6e86ab2eac8b583549bb7376c5654f7995462aac3ca8aa69e632a4423d8ab49b63160c40a4d658b163592171c2e31039028e3d080a29aab039c2fc85b68d1f0cac3474d2786262d32603cf8b0d921eba5d2cde7062e33dc3d744cf899e12d258cc8bb127e162c65885df1a4e00242554af984f209dc1838214912f1b3c5dc480b895e122c273411380a20e2c511830d217a2e9451781c702260b0c2c0c8a7088d044e028830d071642f45d282290b02071c6108a2300f208540898897095e122c273880b15d2111c0dc818f0271202e40590b510521a22089c38b01da044a2c0c07500ee160410a87d510312b8e0e68256895b12b427240b1812602c2511c22d060209e2439c09f01360c0413c8b9b0879044e08981c71b6120161c0831914451d7e65c81fd19ea1b0c61b8c7106960cc41e58827118e166477946898d9e1d14387468190d614f435f4645858a01e20ebc1d7059a0aa432246318aaa16da313cd5f14ed188e3618cbe881b2b045368ab320722a721e2cf3106810c9e452864f064d08fe7498b1883032a843af8ab68127024c340889f047e027c0c083c5111508fe44f868119e608fc20645398f72355440b44d985820b1c221440d90e631220c0c50f0d02334c89b870b0c621364571416980322be2049c89f02d21a2455c85390d02227c0b4868901260604402889f0a7205a434488511ef105a629c8623081a227c313883310e61a0400c801702d1189e5898c488c47227c6034539913e14e20c0c57d0c4e205440e883305821bec35d86290c56060431150898f361e74463497f8032005400b897ea0df0bc469945498b7e15243fc502b8f4a40aa835c5ed153137be2f68a9a980f1a046794bdb904e2f6c1a744219bde2a7a206c681113e33cc2068c0715751036340889f19e62ae444f868119e62014210889f0d021032402c681113e33cc4028abc9cb320a44188d569b4329f47128a7895d3071c5744169802a368472c801502d214527e7c1651b4132563e488188c3b1b3c3a18724878b143c41888330c3a1e247e7801b053106ce1e281b3192941a60f6823890bb0f2442e506586ee29b2829c8c718c622c4829810d115d418e0a8839ca0bb112c2db42b7856e0a6a82bc89919e51e4e3c982f30ff5414e6998afb021a0e4a826c31b1c49412e01e80390381410e00a8019002e405425b858b002625fa81fc73d0e7e2932682c6db1a0940e636189be9fbb3f047ee8ab29f831cfc7e050379ea62acc39b8a8e9faf1b3c7eb4f538e663d4a812cb0b041e01e2811c3fb1b9540763dd883f171e3d2438b418b887e111482a82c703160f7280dca8b0e6e2aba1d7cfb3075d405e7098a7aa027004c53f500d894a1ca2804ca8f181a2aca800ca8b0e7a2aea7fdc6d717d13fd618588169127224c3184fef845a014413a4feb9e26) (ReplayFast.packedGroup 6 0x396c40c4d0d8e96212c11786d90e4d33461c4909a86571b446de8bd31c9a0cac24880949907205440b857d131e3eac3c24c499fe23cd228bc5fb01ce0e043d18c490b6e2f2c41285169893039c1c0802d0dda20141a3817f1e7d11ce45684731605307e6818aa097d71e0c3c485370a252eee0de8014976b101c75d4b9781e6064c2e74b2b876a127c0c3807881e303c404a437586260dd24dbc3e3136e0252104c2970411103e453840e961b16842cf8095105a20dc24b8fc685db17d45214233802a08cc14982ec95ef408484141ad835a1ada577c49900f128be52387df1481281e52185fb153927de3c0806d0a0600523dcc7b91545277e6f889a8939f215c55549cb83762f9a4e3c3f9002925fe0dc8be692ef01e418384da8b4b16942d180948f731ccc55440998b26413204bc74b061a09ca04ac0950132025c00a47238a82174a20bc74b1f0907ee36b87b71032071629887808087229c186804283071edc6d840438e96205c6d4881d0f161ed43dc857d0b0a2b2c4e38015038a105c11487b30f6a2b2c3dc826f0f161b5c0fd878900862f544148833106a3fc4556885710aa0ef431986371542174c0c183b91acd010e3918042882f1d2c36b84170e4e20cc4bb8788838b1d2c40e857d102e1e2c13785850f6a2b2c4e380150f7236a44e581c520fa105a0e2c1c5045225fa4e5c74b102e09bc40e857d0f1616143da8acb138e00540e287b91b52007c4bf49c7845a105c25a8461184e0a546af8a8292ff026c4bd829880871b5c801804312ed25ee82a83f9088525de7f8900292e3074c4b8451782fe145a4b8c605168525966e6873a92c7212c117874b1af5257635d86b90b0a181a496c3871a1a0da22eac8a5168e11022e6c5cd105a175238dc6d7113a211c679871b0aca41248338c26910712c46f247bd888211146ea8e468ed3227c7944755952e1ccc54e472d856a0c3a390c8211f511c662ff8ede8e1733b42ec8e3e815f181402880ae8473079c11c470983fa001c016833f02f6387a380c8550ed218422e2c0390076319c4e844b790f60b7443f441387162e5a0d7c7531ef905a612c8a7080df104c00a404590de1994668403f8a82172a010c5cb0b9e1504396401995121e34546401795de2a5a00ac021096e312400c8035211e211c00a8017008a1b3c2e24021806a423c00b8015003201bc0108045189228bc38c897f007e3a6c641406f806a423c0498e19002e006400a8045189228bc38c88470eaa00fc641861d201625c40b489c7112a01bc5a68203067e273c1de8bba82d300fc6418a2f006a423c00b8019002a011462487190e521c044bf4035835e37b4624803f190600d44bf816916b212dc384884b11063842384cc490d9e2ed20b4c03512fe06bc6f68c49007e320c00b8019002a011451787df0e5205a4380c7310e860bfc4b845598c7e1e6c42a403598921b5c5da803510f619b443e83df0e12006400b8015106620d412c8e9112c500d662486d7007e320c1bf8721035e37b400b8019002a01144ae892d006a28bc394873b0b8a1cc47088d4906262b642ac87011a5a38841018cbd06862c0c63188c71dda2b5c46f8f8b0aae0a246a580ea8e0300fc62486d7002e006400a80450b8a20d43848a2f0e7638442ac887f07be2c1c4f18313105212dc3858c55104e273c2c9870112c61c5c3de86528ab300fc641837f06262b646a48019002e00544ae892d006a21e42ac8d1d15ae04342ec88271d821c2a384c019002a005c6248045145e1ca400c8015002e25940d78ded189200fc36687431b4d06be01f8c830032005c00a81af0e12259402b887c8e131c244bf81af10fa21ec1ef866d06ba20b44178903161a096470c495186860cfc0bd82b3205d1c260d7803f1906005400c801710fa0f7c02b896507a61c244ed84b68e1300fc64180150032005c1bf8e37145e1ce43618fbf04063a6c3c5816911462ddc43689cf10521c2414441af802a006400b8c49007e011451787290e6225444bf87df02d21d243a1897b12e206bc23d8b77139d254600a8019002e312402286d70b8a20a41ae470986220c4c38443a7959a00fc641837f0032005c00a895d006a25941d380571e06281c43e470587ea1c141b74755807e320c71b8019002e28bc00a837106f22cac4e545198d86349a247c9510a5a318c57b8642874b164c3388e070bbe114c27d40af8b0a1d54275403f8032005c00a803f211e024c70c859300de209c62488470d82005c00c8015008a28bc38c872b12fe1d1c3618970807f312401f882910562ed201fc03f002e006400a8045145e25dc3a68728807f005c00c8015008a28bc4bd8c49091e258c28c8ded13be19ec33c803f0e8e1ca201fc01700320054022895d125a00d451789710e6e02bc3a5830d082e00fc3af897e815f090c00c8017002a0e9442b80af1396030c1d340af874a215c00c8017002a25c40108cd502fe1cdc4ae8035187a2b5c6998953122602bc32180630ade3d5a057c3a510ae006400b801512e21c840108cd502fe162c62280ae882f1d2c20b40af8032005c00a89710e6e2574496803500420e9461e8857015e3a5a4efc015002e00644b1804512ba24b401a8a2f10f621fc4ef82dd07be25fc60f87291a261714398874b0e8e384441a802112e20e946768d491ffe335442b896515ae))) (q (q (ReplayFast.packedGroup 6 0x19b476d87270e4a41443158235095e46aa68bca752212297c47b8a4b108a2df651a8a0913aa20fc3ac8a790e72039c2da8ef50a5204d247bc82b17711ef60dc801a8f5f079c10844bf83fa3df46f3442d83a60e1c222441188220f166898cf2874f0d2c705437b81d20f121aac9eb0a910afe2c686130c2242840a7808909f5099e1c590b88067212401940dd950228d41bd916b14122754659867b0cf2037456b83eb16fa0d5206ed16b146a0dec2c585ed0bc62b844cc8a0913aa36ec06e82670b6e04a422584bf0901099e0738a3481bb162c2f680e515c22c0c65986790cf61eac42a8857055e099c06e85b11d821bd2133c37b0bda162c2db8ff908ea070c47988f71a66345c45740e58c820392132c82d04ce40540e581bf235611841324267905a158c132c6290c663102007c54304ca2a0450489d517ae2b340074265834a19ec659400f87be12dc16782d505ba19b43388a7704ca0dc43ac81d3088211143de82bf001d099625b867114ee19b416585a9108a2a045708a5f133228241328a7f1f0201944a7849d0f161e3c53e82670c66216465483bd1d9228d2133c82d04ce18ac5db82eb085a0e9a24ec7fb0ffe1cf42b84265905a20a452f86e115022b842c585a9105e266450489d50fe23ec4463806512da3f1c31986290c5613bc24e877714fa24c41d382651a16257224ec853174a1ebc3bd88230d9212727e3cae10bda162c42c85b510aa2c441998ba50f5e3da44584ae18c7e2b8450d4fb1905a0a8c26f8a7d126231241d34fab9a26222a7d4c747112d301e6038f9e9f330dfc39c8e750de643843d882b31b350d9620083649f2b0c6407083429efb208441282888a2f0dfc1018cc51882208c28b8fbe911f344c4474f5795020c4c1bf8243107e3f047308a79108229d44cc8a0913aa3d5c65a834306ea05ec0708f7d15e239d474b86c71f163cfc1558d409efb2a044208a75048620fc730837f062629e465a8999141225427abc83f1cc2235a239cec10de21bbc0fe84729e4b299c3998a6c87c31b6436d80c885030c6c45888ad11da0f841404f0395ee3e94077415b8c02173c0ad80ee836b06dc0da435f8e660d7a76cc3131fd135562fb8f02976b007c6aa470586921c1256fc1611e49168e2d290ec8b43168c56f416b86462ed20adc59f1db103de2cf80f6812b056c04a415582aa02520b0c161012903b6076809481df03bc04a416782ce025207bc5a1012902d605a8094803b007407b411d803a05aa08dc01d0239006e00d811a9e9b296c6488a909e9328e451d8fa114893c0e2c68f989d77227c3074eb181e6198424b85cc95a701445694e918ce639660878cb28973007c25c40d181a20472723d0c5153138de7388be898931bec6244e1fa096277270cc5250ff105760ae80949c233dec54f45438b1617b45ce429b83a6181435b41ab86220c541898a7f14da2294067c3f51316274c1e98397087e11046ea872d056a01e42a1882917260bec0678095053606ac3e082ea8a870f4c5e3886d0a86110421f818d058201e2440c3eb15b222026cfc3430b6e350c69f499f8792367c42b40699eee01a44cf87809b7b06f47724c5983be31626aac6d521653536518847b1aa91a963528dcc9663198c5a348d191a2111a037c3e5163d00ce598803303c601ba4d5c3151495035e06b809483e3061c4d583b503e20a6a08cc3151505010608c8040978328244ea808c928f15441418911128e023433b899a8b03074c2c047c78e9e1f1a595c2c117f5285e1828403088926de40c84331029233e52b879514a50eee2a18bc316550d9644c88ce822b381408a884b14a904561b88e0507020ddc1b288a514b6229c52c889f14ba1b345258dbd14620c8c0e98ded077a0f3c82a83d11a1641d41b38115077605ac4db8db914ad26de37d832306ce285c33f89b7046a295250bc323002a451c6fa8a1687770eec0f682e70476353436b8bc113ed37b6191843d1bda0ad41d94ded86460c3c17083b286cb28c40e983651b7a11142208dbd057e0c3c6f688cf14b937b66de86cd14960c8c6088a549b7b10041fa8a5d0d9a292a1b2ca3103a636c41b28dbd0c0240841858447088a2f0c1ff80150afa10d435e4dbd9462074c1b28dcd1b7a293a6e6cdcd17f536f651881d306ca18cc52d8dbd08820fd46188a4a9b7b28c40e98db11b7a00542be8365178637b420c911e9bdb0ef452d8a3103a637b42224dbd94620d940e983ff1b7a11042228a5b077a37b615f86fb20690d960e98db11bda384400a83ff022e11042228365057e386430286011b0204e40c783dd01ee41d400d884b047538660e98df720f1384652d81d3132228042be86bf0d761804336867f0d0a3af45278a5114ba18dc309861110b221545cc84b70a42068468a4ded83a636c46de8dcd002a15f435f86bb0c021a142b28ebd14ba3f2422085d507a61f2c5258c6d03e60c5452b882714aa1b0c3a18a529b9b0f647ca4dbd83a60ffc2ea86630b061f2c35d8f4d10d536c618290be9b4f0cec2db4d8d83a6181435f448d8cbe12325cfc6d7173d359e4528870828f051c1cd4d45899a434a689c6850d0e005226ac56703760052184cd0d1d620e14181c22f0e9634c483881b92062420436d8729022a0c0c83e80550612085413b4303845e1d2c394903d002a0c0c6f48fb109aa) (ReplayFast.packedGroup 6 0x16dc23688b10632209c46a8b2701f6042c74a892c964f32cc628867b02a5225e38f889714f5066e0cd81c2878b2a0409a863714ee16a4422800f14e617dc3c58853078a164418c85b7068a0d0423581f706fe1da63898a4b0e3f1d1c05843c59502214c3c581350b52211426b800f14e617dc4cc8a0913aa0f1453e878f211229fc38f8341104a0c5c2db846d11611c7e1bf8a4b08771d447d343c58f162a0409a863714ee0bac429863f09ae003c5398999141227541e2846d0b561c6c38f843b118e22c418b882703ba0d1221dc78b105e20b4414882b05460ac4624834708760dc43c180f9200a0da238fc4d7026a16a44cc8a0913aa28d43ac91291816123a1e2c00f14e604d42fb85a90789135e09a84d714f220fc5668a808e37297c69b915289af04d42d4800f14e611ec07485f7078b44242db4135826a29ea146c3131c5104d653a884314f221045408829026a0a345418cd514fe227461b907314fa1c6c665428d826a29d44218a7910822a040078a73105220ac42a8859186e43a43c583bd14fa1e0c3c08293149639841468a5f078a395c39743c584321bf4648830b146a0e1c2c043ab905220ac6bd85390df90a4e3a58fa6851b29d44208a8106260ddc6c58a09108629e47108999026a21543d488590796318c4ea8fd51a66151c46589190f3e0bdc47588c711be30dc53e882b0f161e042778783001e29cc39b88291496398464c8343049a03ac10c80bd0e5e068c2308a77016a1424149828d0d060eaa09ac633026a29dc4168a7510822a044218a79001e29cc39b8a09133227543af8a7d176e388441784d7078a1c7c52f8d370ed207dc5938ef307963742593c8411502024c541882f0c6620b45db84d7078a1c7c69b8a5f1b16210c53c8e21001e29cc39b882b0a3614b42928b27202a3cd434183ab0a2230948d58229235d2c9e121882910560b2c73b8bc114fd1da646b817f10a63bcc29486f68e3f145c57643c590822a044218a791c42003c5398737133228245258e61078a34b463183cb164d145e1fe83ff2029135e417882906e20dfc3ac83771496297c6988d0b07fa405209aca75026a2104540800f14e6210c53c8737133228244ea875f14fa135c1bf83771496258c52f44d7826a28244208a810c7a266431d884314f2388463188c7001e29cc39b882913aa0f143a589631af6297c69b821906a6135c0fe8599104e04347c544d791ae0d0c42980b71f161bc21e2c633001e29cc4218a790e6e2104540899913aa292c7308e15078a214c1a3833f0176302a1e2c99913aa3efc73a88231f1611ac1a1880501b228d419ec6010b9904d64208a810c7a18ec319800f14e6210c53c8737105e266450489d514fe395409a8a4b078a3e0442b81fd066e0cc419e88c718c616644138f8b04ca2a0c26b8a5f212a2bb407d83df10fe182c06344d7908629e44208a811f02003c5398737133228244ea8d8b187a2f042b68cac878b2104540884314f2003c539873714fe395409a8a4b105e266450489d51c2a1bdc3788f8108d6208c36388c7116209944028a83146a18042e680d906860ddc52f82679fa22bb209ac999141227541bf82031f7e208c36386c51cea3e041a1846b118e036445885cd100a180451a400f8976003c53d87450e9a1d2409a8a7510821da454041358b52003c53d874914fe1d34525874514f21cc4414882b133228244ea91090bda39841bf8cb50a2e04d44228a3501b221447ab8a5f0c0a2dc402384d71d09003e0078a7a81bb074c4538412801f0994541800f133228244ea8d4904ce210c41f8a75150217b42a18acd15c232b453f80dd16f9099e132800f0976099c2f485ed0bea29d451a884103a630d44538b7d0b0a37dc38f9021037a0c2c26c881e84cf29e41328a83001e0d2425d88291056266450489d5078a29fc3998c3510a221047ab8d3714ea44245258377137e12fc71286c514fa39c45f481cb1722345c6b485b71dea03641338a349ad31b9c7ec4d17a01e16cc5888f4097231ccc4168a0913aa0a8c3d1820518921bdc1a18a770b6219c45c84c3595063524540884521d22a0c72a885702fe29fc61e8a790e66266450489d50b5238843b48243178214945d88b0497831fe440187e505ea2f0448c476994f2388453f8733149639846968d16878b0994541800f0692229c5be858503960f1454080dd14ea17fc6fb86bd0c6640840de8859061630d206eca810b0a229c3f889991412275406e871f1b1a1a0c3198c0714ed0f164208d3714ea31543618a7d1ad231b2132c89f0ed20f12007ca5f04ca003c53a88411502210c53c84bb1056266450489d511ee292c73087390ebe34b47108a7d1a2e229c5be8539204245ea68bca791332282472a90e910ae32040bf8f82801f003c540883f0bda16a452f882f105220ac68b84119a160e1c5f483fd1821003e52f885104ca10445418ec90b0a229c5be800f039621fc33686bc9d93297c47b8a4b08222a0c2a184bb133228244ea8a7f20561cfc5668f8100ca318c4a785711c6a34cc33d8cb3034a21fa208c89f08212df6414882b0b0a229c34bc2e317d109962ff8a750bd218148848a5f11ee292c5be8a81146a345c07385b50c6e29dc0498a831dea11ac3198053105a3b241ef800f0d2e1ab431584e71866275c8be82649d9320b4414882b10fe)) (q (ReplayFast.packedGroup 6 0xf5418d828113da28840a58bab043e051c8228dda828f2ac43d583df1816214404984051ef200542a38e09078e051a0a5cab10f5626c41ea83df10a237e46058197082a024c7bc814b01120c6c1cd839f17560d4442983c703be04240d386150c26115c77e428190a237e41ea831b07be302c1408ddb012610147bc80150a8e177c0a5835107360e7c0d388530eda18522efc795143226a44f2879d063639445d5821f043a2df471183c707350a0618d83df10ee10540cb8767174e3f541e38b7c846f21446be874b0ed2020c6fc8c0b0fe20b2c11b83df07ee100c6ed8ba707aa0c6c6c58b9100b20f1c3b3835a846f214414082371bb50a066be83050e92225c428874b0ed21cc40418df90f16024c44e908b08e627ec7bc866d0d3a110c2f88593077a34dc41387211b3639cc0ee8b7306823fac7b085df0bc22ac453c80b70952043c14043d594fa1e5453c435b93da411211bc8511afa1d2c1658749112e233c0418df918161e2c6a491850b06373c5c886791afa229c1828ced10f6321c3f4870314fa074c14840839afa1e2c42885ef1796376c2f88083032e19ec5e0887f12960f7c0d2858b0b2617944968f79094a192c0668b27002a0d6c11b882b07c23eb2041c08310a21e2c6be85ef097630943b488cf1796376c1a48c0b0be21d047f58e311376239c5c883cb07aa21643368f1b17ae21fa473c4a90cf22e9c7c8805707de239c49349bb8e8217c4605804913762e442548bb1099126ee1e580e310b205e45ff408390a21e2c6be85ef097630943b488cf1796376c2f88083096e19b41eacd7d114e0f2c5668859125a18cc0bc817d1d7e2ffc38140838116020c03e8349181635f44288741114e12dc33686711ef20b6c01482b10406318c5588e9510fa0f7c71782cf05b229e412980490e0626ec0e983d4984b1d2c050830d15fa1b646a34c0b8f521e6c5584bcb819635f257ec74b045e1ca211bc84b046e375c1ad496b81d630a22f7c8971afa16143a4878b114e2052242c78b1afa2f042c288970be2160c2b588a715621e6c50c89a91f0a205c4678d8106161d0403c816d211224cc2f7892d090a198402487030c02264c0dd8ebe8bdf2ac43ce879b143226a40b688cb12d635f42c288970be221443b48c630b06065c45389e50fe2162c2f78ba515fa29e423983f920aa376c4dd8d0f06263f545c84afd87860c547b48afd068117be2f78c0b14f12f064538ce7178117be4288d7d08e6376c2f7858b15621e6c3ce8a191352279407380e50b6a019463188530c6e150c4a485af1796252c5c88bf910463a543bd82d510f9302e67c88ce97d310148454bc1802a0c1440b4bb7863a33da5c8cb7d15621eac7044b7d8f3a1e546fd4b27914e15f48b7867f1c7614045934b6d914e2db471d8b2780f21bec207499f8c0a37da4a5c67b19f51da63b4837f119d24b654d8795152d225e546879515111da61bf8a5a8e370ff41ff80148e0729043ca8a3c8b730c2c03c45179a26224226bc7490af62052239c89d20450f8e44f8c38826b34e44fd8d1280e3318c05182050ded003e4cc8a0913aa003c53981350bee135c038883f14f21cdc23d810b0b663bc42db80e1078a0f8c4ea8a091332003c53981350bee135c038883f14f21cdc23d810b0b663bc42db80e1078a214441582050dee1e8c1598a7b14fe3e6446b8a4b0142297a1f1cc631f16252a1e2c0630a5a14942398e750e05042e23d87370bee20843798c0d040608140fe8e5d117a318c29685270b72132c073804a80e32a0426b800f14e604d42fb899914122754038810b14be34dc1bb8b1110b221541e4878b078a31142d98827118e318c465846d116223ac4b58ba50d96078453e834f06a629ec0d2814f07c62a0c0498cc114ee13bc63543e38a8632b21e2c1350b524422085c071026a16a44228a8109ae003c53985f7133228244ea8b1110aa1e2c0858a350eb2039c2da85b91f3e20942c7846b08ee29dc66281f71a7e1da2085c00f14e604d42fb8a8100e20e1c414882f1a1621543c5885907922c4426b8999141227542c58c85193a3114199846d118e318c62a88b111d625043658a7b14fa0994541854309f6068c53b86ab0a2e304480a4071826a16a44228a8109ae003c53985f7133228244ea86330c6e18fc53b80931506042c06c80e701c216b451a83c5069201c442b83c90666231c44b81d3070e31544738d81125a04e445880fb03aa1b2c65980f914fa19b41f14071878a0d2409a85a9108a18cc540863714ee042c0738a350b5a03840498a830c7e135c0078a730bee20b44cc8a0913aa1e2c38d88c71196239c4b5892d116207545d2878f14fa2edc17580f900e124b625388751d5e0442038c78b105e20a40388d0b202901c641788291056449c672836f22fa01c238dc78b01262a0c09a882f105a20a441582a30f4e137c53f8a7d1f622edc1758c4919761e0c8cc82e701f20dba1e2c135150218dc53b8093150618fc26b89991412275452f8d3706ee150c6c58fd515ae267c581410b950204d431b8a7701262a0c31f84d7133228244ea810b14be34dc38d837707922c0c6c58fd50a862b5a085c3c5150204d431b8a7701262a0c31f85a9108a1b8426b800f14e617dc4178829133228244ea88570792231c63188b911d623e40cd8897149630a45ff8e5d146a) (ReplayFast.packedGroup 6 0x33920a3c43f2186062a069d05901ed0336049890f07860c5406680d3046e2a9c4f689b1156215a421b885b16a6295c31d863d040a231c6668b7f0e96051c5e040d39136024c1e183150f0a2c4c445876d111a422c28b84e110661a144fd830506e2263c348869501a6172c1c5859a91170f7c20185351a2609f4797888a89c3226c84585170752285a066c89b0786138406681f71a4a33e42b4c89b0ad20e040e98a4099e31b443c1456986fe0ddc1c0811514d62904200841289c3226c58940cd913633ec2028403002a344c066857d0616109440a86bb0d7a40843a7856909c21c5a2b4ccf122b6116c2b44cfb9136224473e889b10ee0f0c18a86851a2627ec18286910d2a1a7422283710682036467d87170b9a1b047b7882699f7024c1e18315131e1e1455c4cf98da21e0c67389e299ef0dfc08a8ce78ea23e12672ce510ed63392666c60d0b3207641d647858f0a1e0413e8831199a0e62672ce230739338e7c588268f4f38843d38ab299c30ac48468cba8d4709f40f686a30731322e0438150921f017402c807d00fe016c03d890f1bf6357c3cf8a250f1610dc50088a700fe01f403d805d00b2016c7c28c318e96336a589c829138b38b47d5421b908603641a281f71aae1c4c368821a921f0f0c58988590c66357c3c5890f142228542ce884318620dfc1c08a0113fa1c7c30090a7138a3c0c7524c319abe1e2c03f807d00f6017402c805b18621b3c66d4b138b26357c18a88270d821e2c5898c31921e28444218b5306c607dc23584970e22283439885f11c652c4e03f807d00f6017402c805b06fe0ddc5008a051f52336a487c90f186127064148b131781243e2c5890f14020c541e186371abe1e2c50a8827130a03841a281f70dca286438f87130bda322a4c2c315104e357c03e807b00b22614477890d02a231741d64985862a209c50089c1130a016c1e188fb197634941bb8a0519c222c46f38cca99c31b14665ca1919833ea450e4cbb8dca3f0a487c637185a357c03e807b00b20f0c18a837f00ae0d0429a911501c216b40a8882711e2243c62e45d19086125c2ff85d10b9a20dc3198ce10e2d0df61be83c30fee313c76a8edd11ea020401c837d038604aa656c741098d113e2278e9e990f01dc039866a98730a4400a4c3780da00521dcc68f077130d61bf8a5c8b4716942d18e6f0c5d30ae3a180b0981705945904b399262392c00a83f911a62ce2371c37f16221ce41018e2110aa3df460586e2984b1d2c05843218d8e0c82608c8fd040d1bae117827282c7058c3754c0b904a0c5c79f85b2965320e41888b2896df2dbc0354c079172231c47888b1089a068a5cac84b18222e541b4417782ee05ec0964be994a213cc53b4bcb81de17425d8c71b204d2e4636f8782971f2a9c31b8a9a971b15fc24a84ec8f771b445c787bb1ed92df6347883c96db32fc5384b27839625ea204c3b30812101c00a4adb8626364a082c10502022b6a592c5670e512c0661988b695bb12946e349c395521f7c55349bb8dc237cc0218abe925b249c174862b0c5e159400a492782ca2c92473c3c91efe39ca467cb991591225e417883b0b95223e38d8015065a08ac56e476d908e227c794888e8ed303ac0038b8c824b129c2288875024a131a3b2c66f0ce623b2390c74d17711c0e24887168b772b1c2dd8ac28d0f18f446345ef823a1a3a2f0ca650c6e298a2efd09f20e6078c00a45c388f629322cdd09d1531158e22d8e4c8aaf28ec0738a94890f164c33981050bc1121631b8c0688af18cc35b413f81de04fa1f6c6371fc90f56453830d0b0a3e8a1adc63d16010a0667186ba846f020c4e141efa0423afa069c9fb0b0a1d6c40b40cd8afa445a041c0d3032e026c0668851010637e46be87f10f16229c7c28815102e1da4242858306161e5403c89ed1442051c6ed814b208a0f7c1f283d520aa055c6c841478d0e2fa2069c0cd1afa1e2c5e040cd81a621440418df91afa1d2c3b482810126376c0a58c0b019a065c6e7867917210336069866d1afa08dc140878b019a0d6c00a40d390a2020c6fc8d7d0e961da414080931bb6052c605887b10fe0fb4069879d0f2a1fa46e78dfa81a721440418df90502024c6ed8d7d0e961da411b887f07da21ec0a587f113da288406980150a8e30aa069c28110a2024c6ed80831bf235f43a5823719da0f540a3809d02ca170c1de83b501a620e441a868f0e5e118424381ee8503051c6be8851046e0a046ed83c7913a145a140c3c7046e0a0400a819710a23de46be874b119e1da43a48897010637e460587f1096e21ec22b8b9100fe02145d88557190e1fa44d88ab10f56344446385c306261c2442985991cf5115e02c863d10b205c430a861308ae154c3b284fb13da3b121e3c237050200540cb88511ef2051c6be874b0ed2020c6fc8c0b0cda422c6ed86750296373c5c842819afa151c4288f79028e08dc0418df91816229c28b8ddb050212dc43f83ed172218f442c81711eb90a0642886711ef1051e6be885107be051c2398ddb10fe0a043ca859b1afa214411b814708e6376c1fc801507be21fc336878b019a0d6e2be8b270ac62db2140cd7d0e9621443b4814708e6376c1ef8281010637e43f88a2102960d6a140c851010635246fc414b86263f520a3c3df1afa1d2c46788510ed208dc0418df90fe2)))) (q (q (ReplayFast.packedGroup 6 0x53605e8029000e243c1e183151abe216429682b1029a06ce21b805706fe3c6c3b38dea829b05344e48a310316309451d418b817a357c15883c310b214b4014890f03161a1a0a6c0bd1abe0ac41e188590a5a00a44878315070216bc6e981e31de6231c042818a816305342a380bd0052001c48783c31abe216429682b1016206cc2d481e3139228ec069863d1bd6231c101818a83c702f46af82b1078621642968029121e0c541c08dd31de63c041f480571c5e0f9c61889cc836702f46af82b1078621642968029121e214418a8f49070216bc6e989dd152a38bc78040b18f1630ac05886ab046d05362be88a71abe1e2c40a4147804e18fc7b3413d827204f43028d80806b0c3438d8445028e072c1ea803500aa37a205ec31507860d140138d25000e243c6af88590a5a05f40f186e1017a053445c8deb11e223841c088270ed60e641ce81a101720bac0a8414d862a0f0c6af8f0b029a383c2d483df0f3a0a8c0f181b31a4a0dc4066885106fe04543a882a70ba2291c5208f491262228468c8c49006917461ef859a854f0dfc2e88114829b0c541e183451abe0a9c1ce80b9028a3c2c0d083df0f3a02f40f1885902fa1e2c0d980d91a4a0dc41bf8381104e045407586c111b623ac0a88609029a174606e91be829b053451c859b861a0d8e453842c829b1d441c78843029a1c44387820b092242ac06b80f91482229c64140bd862a0f0c1a2885902fa357c692890f0b5a02f41b182a71e160e740d0860d02a223bc46f859a86c702f42d6817d0a5a009c45c88e10b35078e18a83c3068a21640be80271a4a078c2d680bd06c6166e1c080ea86c70f0c42c8d5f0a5a0334487831511b6238447588b91c420a9c7858ab7073a0fa4306815083c70f0c6928381062a357c11b876107860d140d98d2503c60dfc8c0811512c62aba175cfa101d5078e1e1885902fa357c2968027121e0c547108de71172232c47888e112221da48e1863710b506ce18a83c3068a009c6928007121e27c46af8859070214b40be81b3046e2acc3d387611172232c63188e112221da42d680e119c506ce00383c31a4a0e04521837714da0c541a280cd10b218cc1c78b3501b20dc40d98a9d0b5a0f0c066800706c60e3c59a8315104e1b0438f8bb9157506ce421814d0c02173a0a6c837106620ec07b820b0d464392003c90f07860c546af88591b723e0429680070b5206cc31e814d1a4a0d1401388b911962384488859a829b06cc1e180cd0fe236e47c088591abe14b4487863d0052232c48881e3029a183447e88b911c207dc00385a90f3e0c544138cbb048613cc4fc8c35156e1cfc76e834108aa113c06c87690ba2332454941b3800e16a41e188591abe14b47c0890f05d600a40d9837f235906ce1758d5f0f3e0f0c42c8f811b7206ca003c785019a1fc46af879f1f020f0c6dc885905d6001c55084f3036706cc0b983ad03c60764735890c836700a46af879f078621642968f811b72243c18a88b91196338447888fd1222209c10381e3018a222a003c2eb0052357c3cf83c310b214b47c08db9121e0c5456681b3119623ac48488fd03c6216c1a0837f040e001c445c1d92375216e56683c310b2357c18a85ad01c2209c0a881a110b50bae1e180cd10a21fc442c8d5f0a5a1e2c7c08db9121e0c541c78d25068a0dc41bf8381004e05f408a88b9119623c447089110ed216b4070882710b60f7c4459119155a453c17590ab1a622afa445c3e707d23174831485b8a6a44546458c5c8f0b0f0c06687f110b2357c2968f811b72243c18a8fa10c7a2a844d089dd1172232c46388e1122213cc0c58d25068a166e1c0876883170f0c42c863d1abe14b44878315199a062a1b1caa91f422a720f1c3c3062a0e6c1d682d5182d062e6708826819b227c06683c30316078c1b18d1319fa33cc2cd8aba8c17227c4e2459b81262a947c083c310b2357c296890f062a2dcc78d88cb122222e447083411f421da42fa83c31f02216478d831516e6357c296890f117223841a088cb12223e843b48123118e2d4c2e28ccd104e07748e1860b16f10d8e1e18315019a062c0f1834101b22d4c0fb8b730126243c165836315822a9c4f691311abe21647c08fa10a5a3c6c5c788b91196231c2e888e1122233345468c170ed2209c2f8839d03ba3384711804908aa113c65643638806027c1e181e3113e024c4288dcb1c5a20c4414883310b24314066809307860c546af88590f1618cc3c2898f00d60d8c54e879f152d078e44f837106fe045442c859b1a26100c180844503a6078c8df459b8c660ddc44f809319fa46fc5328ebf1f4222120c5c89f019a0f0c6dc818b06fe0ddc1c08a5914da290c20081d30ad3312c28b418b812603341e18db9155227c44da8b5301a7243c1e18d5f10b218f40c59088819b024c48783c3062a1fc46af88590f1614b406687610f3a08dc2b48b7316a60d0478d908900ca25b4069859b10b627847d089dc90b70c540c58a950b5a03847b2459b8f3a14b40028ba5031616b454a40d39abe1e2c0668761046e15a4069837c8ad3226c67b44e18ea2205a1becd5f0ec208dc42185a90f3a0f0c63888590c6614b4487831516e62d4c1a08f1b1de603648448e510b9e23ec2f486010316001401b89c906fa081a0c5c52d121e0f0c18a818b199a209a0c5c6cb0f3a) (q (ReplayFast.packedGroup 6 0x8641274515886e07dc02d807f00ba01f402c807b03da382405480ab09621454512873f10021f7c516884701520294754824f06e20de410c8a050e360d9a28ac4af096212943a284370b461b3c0f687c70a2a17444198847145a18347bd90b7142118363368671142a18a42c286fb057a32522e8c43703ee02a4052837f0ba2092a2d1c6cf03ee016c03f805d00fa016403d81ed1c1202a40528829107e1c1c4218a2914220dfc2d68a251d52092c3a08219141a190c395443780b601fc02e807d00b201ec0f68e0906fe10dc51485ad144a2d6450c86cf0b461d0c4148843142218343a08a0d1bca190e4878a09105a20a425284b1095e17b47a3866d0d0e190c50a46879f9e224c60e81668c8718dc8498855145a1e2c4e0460d80b601fc02e807d00b201ec0f68e090b5a289405480a504a6174610c8fd68b47016c03f805d00fa016403d81ed1c1210dc51485ad144a1b3c3a18b0b1cfa30243c585a30e82283424b8a11121e282442b8855077a18cc31b8a1502be161420783b5125a19fc4198dbc8b4711ac3c586cf00b601fc02e807d00b201ec0f68e0906fe10dc51485ad144a02a40528253043217445068497207a28444878a0910aa215c31983bd0c6e2854605815f18ee168a2e8c0a5015617c426545ad815202ac39f85ac886f0dfc02d807f00ba01f402c807b03da382412180a9014a02ac2d787310ba2156c5128f130d9e1d145068253043218342648e33094a11ac38b878b0ffa1f7c21b90b08c1b0dfc2d787311e261d141f345d18e6220fc78945af86fe016c03f805d00fa016403d85af144a156c41f85d08ab70dfc02d807f00ba01f402c807b0ab617466fd82030e723aa22d7c37f0e7e3c4c41f86cf0a9116b63c788028b4308dc42a459f815202ac74c459588d638ca2b1c1070255152605480ab0e7e158c0fb8bc50e2110de4238a2c86fb0ecc14a8b8917ea059c0b285a1002a150435541ed83da289402d805d00f601f403f805906fa37ec101854886fb10dc0f68a250b2a0df436b80a9015620a4388878b0e7e200a21bc1ed144a0df436b8bd9015202941bf8f8e83db16541be86d7086e167c2d68a190f661c4c73e8829105e210c7eb8bd51e2e1e0456a81ed0a663514801881916720c2c14c45ad84861b8439c837f1fd5167e2ca837d00fe01f403d805d00b2016c2d6859f1bf516b63d987131cfa20a44218bd515aa35144db459f877a0df42d682030ba110de1be807f00fa01ec02e805900b6166c6fd82030b5e10dc1de859f043235ec2e8c84b11ae28122d7c05b00ba01ec03e807f00b20df42cd8dfb106a16b62d68d7a886f016c02e807b00fa01fc02c859b1bf610dc2d6c2190b3f080c05480a506fe092a21bc37d0b2a10dc51486d71af61ca40fa88330f06309c3c587b704de400c230885502ba0014319892d1411165636b824313c6165410b82c50f05166e36b859a8b2b090c4f186d70b2a28942cdc7b30f0516560fb85488ac71cfc75445498e7e14d61bf8ea8886f090c1be84370f76286221bc37f086e289439a86e11e2510de1be88a308271b5c3da87830f02205c40a853905c215742988015168e01e44668871030e20bc59083aa86fb0dfc1be43e988f6132a1bec37d0e623c4a1f3c5f114190f0e74c8a28875b167c1cdc5ed14210df639887430e8a28341be8829109628141bc839a86fb0df439886d7015202941bf8be504a50e6e2f88a250dae02a405280ab1d52132c0fb846b178a1c5a1bec745141a1cc425285f106c7029405584c885d720bc2b1902c843721f443d81a90cf2086c56b82591429086e12c89e083c72e2c17a41b393761ccc564418b8ff6152483741518d52447a0a6c0051505051e183807881a717fc41988291759031642187d50f92459a002c0cd000e02f40fb80051592031452e8c35086e2adc069816d1d1e1f5455088431cfa2afa069c0cd000a03141e18315186a0d0405e8a5d03f2399421b89f90052001c4878d5f10b214b445c8deb12ae034c32180e1028d03160668007000a2b2418688a7018a0e048a78a470b361c6c0a686b0818b033400280bd03ee001c5648315114e0c340a680c5148e0e2c06e86b104e60f7c38d8219069e29c2062c0cd017a00140038ac9029a07dc6d7830d0246015413d8385018a29c20a6c74b157d03d62ff8df6818b291c08381f700aa2b6c13a40358c963afa002c03507860c5442c80f5000a05cc78d81b3073604541ef830d06c60a9a002c0bd0052357c1e188590a5a0ac448788b911e2318c07a8035062a229c0e981b319c20014413811508260f7c29a911503b203143068ef302a2020472e40f59abe0f0c42c852d006a02f40148007121e0c544f884f3031605342d48acd19c203d20a6c007155227c41c780cd166a357c1e188590a5a02f4158878b0052243c18a8a9d1de618040b983ad03b20534559871f04363b3a0a6c2b1005231c437291c3104e24442cb8595116900d605e8029000e243c1e18315006a27c452184f31abe21640c583810b5e374c158852d1de502c61c286ea806b053405883c310a20e3c42c81b3006a3c6c0024035914e0dc48df80350229001618a890f017a00a41e188591abe14b467088270b120ac44658911068216b4779818b0c1a00144ee837d238506ce05e8d5f05620f0c42c852d0052001c48783150365) (ReplayFast.packedGroup 6 0x200a246c657142207b45008751114e0c345de848d145204dc10c84ad140a04cc343878b0faa074442b83bd08861aae1ef852e8d47346c42b4687914e07b47c28a00891b1f145a3848c8caf07b45008751026e08642568a0502660294053830d114e2ef432b8a2b1412415426d865d96d627f232bc1ed1402229c1868c2d1b5e276c5068a290bee3e7c7d083bd09b6039c4fe45ad8afa231435a45638afa00521d6c65d1e2104de03f807d00f6017402c805b19b60eb42b18a0d0be204dc05280ab0b5a194c39884c88ca720dc39345ad875a20dc09b8be2875b158c50685f1026e07b450080a9014a01fc03e807b00ba0164055805b0b5a37ec39b83ad1c66287426483d508d612944fe86010ca61d2c51288030f1a1cbc36b8a208ca72fbc395882b0db22f2a2d6c13703da28048578a1c8ac7158c2d68a248c1b28445868d628ba31ccc68f45ad83da280450e874d026e02a403f807d00f6017402c80ab00b631343938dfb0dae1ccc704878d1005158e0f68563140115a65868ede8ac7061c4fe85f50ac5061e1868186826f01fc03e807b00ba016402d813719b5156e028838b03a625c45f381bb037207bc1838ae887371f2c5a34137826e28241cd8a0d108e28b42568a050be20f945cc813310fe07b405280ab0e1638fc08685dd09921cdc50c89db130a28a21cdc137141207b450084ad140a211c51683e5105236bc5128b4f14420d742b4413783da280409b83f707f200541cd8a0d0cae28721cdc3df07f628b41fb83f9002a12b40f68a01109a2e6450a855b073628922adc0a901561cf44018b4f0f161aac510439b8e96229c7364187871636ca09bc07f00fa01ec02e805900b6336c09b88351062211c516839b144a2e645a78a151442194c28481870f010e6e1cd81ed140240f42ad85f501ba27f22adc1ed14021d341ea811313f90f9e1e98835105216b21cdca0d105220c40f68a010152029403f807d00f6017402c80ab00b617c42d78a2907aa27f406e8a250ab61cf44018a1909961e2c235870f0e8e336a09bc137073617441f3439b873604da2e8c137106a034c82a83b5095a07b450085f5218e16564b889fc886f025403c413780fe01f403d805d00b2016c09b8a2d108e336a1eac4ad140a04cc21b418780ea01fc03e807b00ba016402d8d230f821edc6fd8a290ab6289209bc4ad140a04cc0f68a0100fe01f403d805d00b2016c2d78a29026e0ef442b878b06260cfc0fb81871bf61e7c37486ed144a0f547194187905220c40f68a010e221c5c39887530b2904de2d78a29106a0ed41d981450c1a229c51281370776061c2e8413783da28042d78a290ab6286441a83b5028a20cc2b1838b03a610f419683010c8628445f08687142a3c3c4938079002a19fc09b4687906218dc63585db185e13bc3c587811441190e41988290c0241ec0798af68c1b07b450085630bf30e2c4744563895a281409980a5014e158c4fe45d18c6620a4418855b185e2864510828f20421bec03c8a11142a14fc483870f10f21cc468f45af906a20a445283d30b5b36dc1dd886e895b12b40f68cc11401168e0e983850c0a1d4c4b8805104ae329c08b8b8d00f2063c0c88873002a15e4700829a895b01fc03e807b00ba016402d8dfb095a20bc1918a09000a28a41ae8e090d86384c2c9858b142a0c9c50844ad80b6017403d807d00fe01640f68a01070a12b46988cda895b016c02e807b00fa01fc02c8cdb080228b438d83df03da280405480ab045e167c51284ad10062d3c3c58a210dae25922cfc3851a1a0c0a2b4c0051451156e399859e826704cc1bb8a048a2b2ea435d413382660e044fe43c38ea22ef2099c13303da28040e983c3144a12b468f8515145a14d644f84010ad114560f68a01014a02ac3ef8a21143a08bc42586d70e5e2ee4252874d09922832266c6d7045e212c39780c315da0bec47f90aa895b07b4500873319950f0e0f68a0100fe01f403d805d00b2016c18688a701ba1c6c61886b0875b28445068737119104ce42785e906e207b450085f50bda17c44fe8a11141a01440e9897102860ddc0798a05022e133428a83ad026640844478579095904ce0f68a0100a225c40e9814301e61334054807f00fa01ec02e80590156016c07a8a25214e04cc6fd88410785145626680c9044e145403c8d850afe259c276874d1bb9145618391b2899b124c244807901920c1c11391b286f342ac2448896849f0c8c82341ed80f601f402d807f00b201740f68cda8427039c2fc8bfe83db093c417805b00fe017403e805900f607b470482430a2a28941bc8dfb16b228a42ad81eb04250de628a8a25049e20d4417883904861d0c1bc8741141a14d40f58e4d04221c3415e8725099a229c40f4535849e20bc2d78c091452122c347890f14110de628a8a250e860dfc1278835105e0de43e28a29000a3aa450481f70d1e425c60443798a2a28941bf824f105e0de473e451586fe016c03f805d00fa016403d81ed1c121cfc78985ad13b628a221bc0a5014e158a127c05b00ba01ec03e807f00b2093c6fd873916790de60fb8ea8849f093c5068741086e07dc29a424f886e07dc05480a50a2a093c4258a0506f2092c10c8b08849f145421b824f0d9e37922a4c68b0421093e2d181f7144a1d14367873f049e212c50283790a91093e05480a50e56))) (q (q (ReplayFast.packedGroup 6 0x1d9e02c8ce08dc700d402c86e282c7016401a81628ecb00d402c8c06821700d402c810a8ebf00d402c8764878b00d402c83c48e6b01648664485806a01642424105806a0164082407180b201c2396c059006a345a38fc03500b22f5a38ac03500b2367a386c03500b2251a051c05901451c2602c87088e0f016401a8d3e874b016401a83a48df700d402c8b188dd700d402c8f3e8c63016401a8630891f016424746e980b200d43af46e580b22542355c03500b2414a343c0351675197601a8e168caf01646bf461580b21ec2306c0591a81126e02c80350935174602c89588b8b016401a90448b7b00d402c8e228b3f00d47c54599806a016474a4595806a016473d4573806a01647034563806a16622aac0591a29153e01a80590aa914be02c80351345148e01a88aa8a0f016460a44c9806a016469444c780b235da256c0351cb9123602c8ed4882300d476043e3806a0164784437d806a0164683436d80b200d4717436380b23bca1a6c0351169003601a800c864f00d4459431f806a22b2170c03511610b0e01a8afa855300d402c8ad684f700d402c88ec8497016401a8d3283d700d402c88ba811b00d402c808c83cf016445c41cd80b2232a032c05900c905d602c88c6825f016458140bd80b2318a058c0350a9d028679e8e5314a5020e0418854810b0dac3de836681031d3436b8e36807b227450b403b843e295201cc2e10e5900de0e9899e806b00dc1b8803513d20dfc1bb8381139a27444e4874d00a23ea4117831f15f100de01a832713ea387c4f4803b006e00e401e85ff025e273404086cf10862efc24b8745188e358c3c587150b1203dc0fb85e303ce092c2fa836d10ae0bbc4e485c5077a2ec2040c12f069a273201ac32713ea27a405e89cd010a02044f880bd139a0c344f4874b006a0ddc4e880a10162167c0f58e5a817b02f44e4837f13b21d0404089f1006a0c9c4fa8e1f13d200ec01b800513aa094c71885c505de269c3ea83f5070e41540e6843c817b27643a0808113e2387c4f4803b007a17f467f81f70406279443186cf10860df2040c9d902ea273404080bd139105d619389f513d204bc1bb89d10186001c4ea412f864e27d404289e8817b0c9c4fa81d30e7a27a401d803706fe00144ea82530b8a0bbc425838720ea0f8c09789f88103016439e803b006e020401c897d007a17f41c18c931922094c264812b055215bc0ba827a806b276470f8037007200f401a873d0be2131c26485e30bca11ac2b5856f0b1220942c9866d13c202f430089c900b20c9c4fa8037010200e44be8f810702374c13d812a817b387c32585cb10221732042c00513aa030c2e2403593b227c405e805913ca1cdc4f8832713ea387c0428037007225f401e85f10992131c2f185e50a4615cc41285930cda25344538e2113c22c0c01a89c90702374a05ec9e90e86104470f88430d9e1c3c2488e7d03ee269c4ec832713ea2f040e582c300f20d8c2469055017a27521b1c1f704160d8a246c0f102aa0652161c1cb013a229c70f830b0586083c345844703621c6c75f838c8823229c2084363939a0dfc1b144119c3e210c4f486cf0e861c3c2de85c71cfa07dc4d389d90076205c186830b139a360403c8c9106c6063466189c8864f276c4528e1f1082197c5e389d5062a0c9c4f08ba113da3f4c4f243d587ca2e621bec46b0e861c521b1c03b006e1d04128434d93ca1ce4718412f9c3e00dc01c803d0be2131c26485e51b8e11ac2b5866d13c2180432586b7025e173218fc6db2061028636780a0863b212c208427b91723e320fdc3811f7907b624890aa826f1b543698bca82670c7418f40a98bda298a053c059196604342a1887f096e0d3475540a5852e0a3c0b081570a0e01e203fc1c71eaa2d0a03ec43300f709e413d82292075017638a845b1689013e31f8e0a804b01640128f71009d016e02c8025006e2c1202cc05b00ba01ec03e807f00b202946fd80a70e66289439b8a0d03da36bc50040a7826e086409984ad140a1aac0538a2500b6017403d807d00fe01640528dfb0152382436184ad140a07ec5148b77137e28420fdc05b00ba01ec03e807f00b202a47048a1d014e289402d805d00f601f403f8059014a37ec63883bd03da28043a58137045a0c34055c8a7088620740e585628153016c02e807b00fa01fc02c8cdb014e289409b8219095a281409980a9141228ac5d58a2d07be26ba054c1ed14021d2c18681fb0dae04dc1168eef00f2229c0e8881d12f6158a053c05b00ba01ec03e807f00b202946fd80a901561744401878b0f1a1e7c5108a29143a029c09984ad140a04dc10c8a2d145628241e986d70f0213bc1b183d510f20df4417835c86fb0ed40a2837d142a186430a858d0c662b9c50843d5826612b45028137043214ba1b1c137043212b450281330d55029e09b8219095a2814099884720220f7c5d583fb1411029603f807d00f6017402c805b19b6029450685f1091a28940528a0d0e7a07b450086cf07aa1d1c1b18e33094a11ac39288290e1d02961ea8133014a029c5df8a110cba12b450281ed14020c4c09b821902660d4c07d897087ab12345128137043212b4502813303da280418986570e7a2834306835301f60f542ca460d891a289432b873d141a07b45008a1d0bd217b430646578f16123451280a90156) (ReplayFast.packedGroup 6 0x107c21389a50d7a1aec2f486a50c6640845558a9510aa2b343c586e3102a2a8c4fac74315491ff63618aa318fa269455382370b4231c43fe8cb893e32a544d28d651646287c3fa47fd981a1ff23fbc40114c91d3e2bf8d8c857b252c12541c7838e0af2373c33710ad190630081d300a21d341c48d8504f201e2266c66d1a262ab443d887f07be03744e184cd1549112e1b8837f14a20ddc532800514ee0fd42254631800a29da2c7c30d0b01138e04882208897138c5524327864e23e2198cdcb1549069e54a864103ee069c2ab8a3b03b616dc3fb8aa908d618c42c78aa310ae2a1c3c5874f0e25069e0918a950c8218fc4d2885708960ac42db85ab066a0384472833118aa1c1c22a81a71e8d112e320863f0b5216c41a083170632215c15885ab017a2394161844b1a86069e2f181a7022100d623a86e7006a209a4f6c5ed10461b141a886aa93d3276c55549e5957e024c55249e19546024c55b4351821e0d440d48cb28feb2e74263c24b15c202f2255c3131faa209c4738acd06a22b842f184c719650ec624b84bb15423dbc5388a47020e039c2fd91bf1e0e26dc1d883930bc606a413d893d20ba12aa194c3290fe9125e85b8843092e34bc3a28c0910662c343d78c4c93bb082c3a38ee6835b06ec0d649d980a209d47f78229002a04ee077813a932f0a5400a48ad908622b459448fb84ca29a245ac0d90b9904de30181368edb1f5471d45e194a2024c52e40018012000445a45ab8b5618ec31b89a1025d16ae4d28a950c7e04ba198ca950c8218fc4d288270ece215a0edca950bf6039c2db83810b6a190431f800514ee26947c0812f11ea076c1ba89970bc211b419880251ff90cc61fa8851152a1cfc72385fb0eda2ab40ce854305b60aa20edca950bf6039c2da89a50b6e11ac42881f703b611b423a844f150e2a8c19888570f161c4c3a28e4683b7039c2fd85b50c8218fc1c08f8102ea24cc47d812f11ea02f42d583410fee076c16145ab8bf6039c1c085b50c8218fc2db8331104e35a40ee85ab0901265e1c080e7198a20141a3831705860f2405e458f952a039c1c085f70aa616d42db846d0c8231144d289970b1e208c0ee8341079204bc0ba88f511f616ae1038bff0b233904649458f952a19041c089a5104e076c19883190586123c42b4553934a2a54073899715460e0441088250b1e16448518dd306860f242d58aa913b211dc2a987070ea229422a9c1f7134a11ac23b871302ea01943c587b305c2252455381d90eea1de42a98bf88b572a540738381104a0d0c0fb8dd30b22163c4d28997154640ac4ec870708d616ac52888550f161c4c3a38aa493b32a5407385f71aca16da4cbc5f708f616dc4cb8641021527563c587b50f8a2a9c7c48aa2939b0e0c744440194763e4c53b43c78636272444d844307360c6c44d89c908862f0c1e38abd139a10043058e5f1381273655e84430faa0f444e049c991360c1428b44018636226c0498aaf1df2100451f81d309b201e42c18f111b1a17a43008a8b1532391c61f44018636273444d8093154a183c80f8a6886370fec20184050802272453d801514d20744212857d0636445c3ea826f13a334d40498e29154927262018405002a15f444d8d130d7625a41fd89c8939b19b484549c9957a27060028a7a93770c2c4bd49b7862622ba4d7c08d1231268e2c99016933f1d3c24b85ff0b0a2614276820f00a526163a784970bfe16148108569214925f627886350c2125b62c28df712d32cbc5fd496790422a642d985b5089e11dc37c86cb1571259618684da92b3229c3a8830d1cc63e124a8c20f1dc5253e71080bc852f0a5c5c8494781ce29022e0ceb70b8124c605b83508393072408b8140925b13ec0d148b5916a1202493c0b902de053a487c9e3076d24365d182a892173534526416182c20ed2484c47d0c6a327247fc411055123b62cf86f288ff11fc37948e98ae201944a742e785ce41a2470ce8308811176369845d0e1d20de48582a88df3038407487688af70e0451f400d90460c5c18c86f3001a1be227ec1cd025e246445f8f9a826f125c27e8837026d0e2607983888aeb20ac41b85ce87130e2c571436b871203e41b544b1839a2462249c4b10af613aa09bc843026d0af608b8ad2827f01441c4849300f2314c2448279044e03e409f427984ee0af413c4493892615d427648cd8712095a465cd7b1549232688f857d0b062c9c00a48c78fca0aa2310c85f0cad17be4f1862086c319e412541b581260f9c1b083b3036a17ba09dc1c91eaa04ea388c6cf1f3a1c4245dcb471acd22e611490ae916b019449b4325837a3b42042c3250109118e24b84e909da157c663846320ed22ce4a080bc9163027c4ff48ad89221a3a234c6d908d122ae4a182a89143212c07b82350ca50d664198d0501ed035e855835901ad224e0398c95057a2c2a445c8df02e921ce3a78ee290c703cc0ca485b9abe29ca427c09f070a1c6c5e8483f83fe0f2446b48198bea28fa408c5f514791ff615787cf82fe0d8a3e3c37714d51ef614783608f7737cc5628ab714ba0bfc56547b1a37e0cfa3cdc79d0f3602f21f3c89907f60f9a3d3c2e104f51e1619388f08ed720a43e789688ed30b0c05e418b849602f201fc8331052408401f80788267036c1704035806a04ca053c035014d016601a80590315)) (q (ReplayFast.packedGroup 6 0x2a9c4e1878f1b7230bc1af87f90ffe417c1e58aa30e7a078c5288a87122a15a42d540d1833e2aac2028aad000e29dc13886ad0d4e2a947c087f102de097c42b8855077a0f2c09880d10e7e1cf43dc8a51150e125c0618a950b5635945328fff0bda252c61e82a882631b5c098844b134a01e415a89e7051e02744c78bcd0766225c3df831106462a546b28aa30f72299462a8ae1097e27b2098c53d038903462b5819f15561014556816f000e29dc13886ad0d4e2a9412f880305de1fe43f387e510ae0f2c1de88550dae23647c086b30d361fc403a807301a2027c2bc855d0abe2a1c3c089f30262089481380951476315c2a981da8263299485a8d49105220cc41a82a9076a00842d540d180ea10f436b88d90b0e034400a8e5f00da0a540408e0d07662fac3a282ea81a3055c45b83b5032a06fc417883502620342138c19f080a2ab4555856b0fe23e041388aa713861e3c5a78c9b0ffe417c0d482cf03c60d844894271954a067c555800714ee05bc36b825f10ae0ef413881d103960ad42bb853d186d0ad603c89e7051e1574289811d076d09c60cf8aab080a215c1de8aa51f022ab42b587f102de110c22082ef056a1ffc40187e70e7e1cf45288a870716125c51d8bcf13e1097e36b87f10f161e7c03687810f062a8c2ae8531131e0a3c00a90550b0e01e40ab8689105e0ed2115c89f0661067e3f8816f114a067c58989db11220d7434886950d3a2d9c7f986811f6d067e0cf8a6502de2ab4138822b04be0f4c200425f914a15ac3f886a508860744354807910e21f0c3e88aa713860d7c551422b8fe215ac0cf822b114a05bc1838bfb083e1a9415a81470ed6097c8578aa4883f1fc42b5819f04560c045a3842b083d09c63f8856b033e08ac53288a502de074c1c58445028e110418083070a7a14c41e98a7703e639a4553422b914a05bc5f483d313b60ad430d419f914a15ac3f8816f033e29441158aad17d20f4c19189db0d4a2a8c15a8e9b08862a9c0e8890300f108ae42485de833f067c452816f070a051c2bf80550456145c20f8aac84570e140a38077060208ac4ed8c7904e1051e4528b470baa10fc0e88146883f22942b587f102de01dc2bb857f0a7a14c43528015150e0f4c0e5873d03e611144e18e66833f22943f8816f070e074c21684410baa183c1e98577155a29dc3668301002a33441178aa482df05bc1b8844b06ee0dfc1c08aab14ca294451d88a507fa1c6c0e9819f15520e6c172856b0af215dc5438b4711761cf4223878b1d010e6e452866517f6198c1ec897685cb074c26686ba833f2294186857d223e0e6c4b2416f82de2aac0cf82e5155215f4212863085cb067c2b58405155a05bc55583df0fe22a940038a7710fa2d3c43f8ba707ea10944e187e714ca15e42ae85770dae0c4c6c58d1d150e27cc1a7827b0bba1cf42f886e10bb2209c26281e1089e23520cfc41f080a05bc556819f05ca2aa220fc405155a05bc55583df134a108c21488a715522a940038a771f0221f45a7887f174e0fd44e187e714ca1b5c1898d8b1a3a0d3c13d82a901f608645b48d71021a17642eb882703c2104446a82210892090c09e8dcf01b21fd41a18a9503ee0ca407742e595560f7c0038a7710fe2e9c1fa866d14ca34746b881d30d76131c35e8601190d067e2028aad02de2aac17283df223e1e2c42a86330c4e21fc1fa866d14ca1aec68e81d31ae105be2028aad05ca0f7c0b7819f1552447c4b48b871752103a0cfc16f080a2ab41ef819f008b2a9445284190fe22d3c43f8aa70cda011436b882908362fec4d989e714ee2fa4801872f1ad608bc532441b914a21c435d81d115d5106603a866310e22bac5a78aa6833f22941ef8b470836198c28a416f880a2ab417283df08321c6c5328313084a29dc20f83bd168e160c55483411aa6362c6398ba71a3a05bc486819e883f2294352841f15522ddc2a646a58cc614f4438454d952a22942c28a8713aa31b44388633154a17dc3a1874b154629441018ea6883f1fc42c3841f154910961fb89c6883f2d3c18988a5154e011436b8829069e086439384d30e5d1066452857d0af215742af857715522d1c5a78aa718460114415882913ce01e40e88aa51152111a202c26515490b9621382e50832107c2128b1307f610146898a77002a15f4554854d000e2aaa2a6c9fd1639109620f83df155a15342128aa90d4a2d3c61146a5955a107c2128aa90a9a15ac17282ef07be26945558aa50d9e1a947d48a650dc61cf45438579002a0fe431846e386263e046e78803187a2e9c6c587a50315109617284248a9b107c2b5841905ca109c15a84258afa204c406801518da0fe43188aaa856b2a8c1778aa90f72200c400878b0f3e270c5558aa510e21b5c3c182b517f5107e212841905ca109c17783df134a107c55486e315461ee44fc8aab0f3e189c3fd880307ea0fec2a68a65155a33547c08d490626373c7ea8525031527e64fc8aad162621bc4fecb2b10d927e65548b4f154e01144158d5b060e2fec28a46e393d2107c55486e307f627e2371c41f15521094172842707be2ab455286cf0d4a0c1c37183f913f3001c53b46e3954a3ea453280150a8e131e18989a5187a21fc33686bb20422a547c08acd1b16131a352c87d1ab6270a20fc41f05ca344c7e48aac883f0c34528830b084a) (ReplayFast.packedGroup 6 0x1c745bc440181261b443d984010f02226c6738b13080a422c2b2898f13dd101644d86d10f661e04763831b108e18743a185c088031ecc67843e7913e102a1e1c5ef0e250e6e06c819482c31a3c0b040a58f0602943c041eb83d625d2122c60308c5075e12281d686e72384222401980322a3a15bc093000d040e1b9831318ce040c4db821d0f4d07a60f482b6850720dc141436d8b26188a1b0c45905c10ca636f832886bf0c8c5cf433189ee13c43b440bb817624c2188c73f04a90bae4108fde85cb1b4c38142b586320b82138c20305b509b625b894b055109a645183fb07ce22320dac84107a622641fd8bc710da30143338669057606d2115c5f708f6042c77885b71a0203841e285d0843726cc5fd41db895a209c18c86eb09ba16da0e2c5fd17f9069e3a085270a563ce20cfc75312a105be14a86d1160d04861c383231729034603b80750c02408442186b70a622bdc63a80f6819b229c46188ba808b0c341e1400782de001c554804515560334068895902422a9c3d986d1000a29dc5c48bcd0f02278c05283b5105e1a3c56a871682430484552816f000e2aa406680d112b2011455588a70e862f0440a88170396160c185844100f2001453b8b2d02ae243c73e413192961664154887b10fa0b5412f4121808a2aac0b780071552229c06680d10faa07442218809101a0c143c5876112b2001442a8a770c661aec55287c91b32048441a8a0a82430ecc4698ddf002a369459240d1808a2aac55180d102422a1c09887fd154d04c60228aab02de001c5548aa301a204840028a77019a112c4538131179a067c14a828f0afa160c464801500f20c344098157116e0ed417388351195067e5e68b891546205440d82ef061a29443ad8203049a1b5c10c8781014a0ed441a868f08c21cba098c16f000e2aa40228aab01a2048454380cd1c42229c4d2878b04de215c42a81d108860c3452882031a5a3a5c3e7412181a2001c55480451556112c45389a50b0a36bc52882031a5a3884090878b1d9a1bc473a8855104635a43e74121902a1d2455240d1800e2aa439b8739150e36bc52840cd808a2aac0038aa9019a160c82a8630819b0ef4066878b008a273a066c3bd000e2aa40228aab0896229c4d2881510361cc41868a5110b2001453b905510ae146c4fa8aa3040638846cd8347197a1bcc2d88362808b01144ed8aa2808b05bc0038aa900d6229c06680d1008a1a74406844281a303340038aa9114e05bc4b488710f161ed45c38aa703a21b0c221830d1f7e2942066c0071552229c1de83d3168e29dc2c187cb10360c3471e8a5080d7229c0358b470cc6160c3e586bb0862206a035c8a7007201145c3880d1b0d01162c188a718da22ec40986928073229c4b48871081e2e1a003c16f0fe203440038aab114a00e4553806b071e0f4c2d789db138a2a8c55686c30f1a270c0668af118d221ec0fe8205008a33645a082d50e1901ae03580cd800e2aac45280d106e20ddc1bf838114ca294451d81d30736312c172406b80722a9c0038aab00d629444ed8e9b154501ae0b781c5019a29dc18a8039154e001c55588a50fe205bc4d281470a36198c03589c302622a8c090835f10f60ef41df83c10a960db420c4131800e27a2090caa715461b0c3c68c6906822bc4235849b152a21045b7406b800e2aac0b781470cc622945568b130a2e22344358ff3060220cc2a083bd0682111403581d30aad00e60038aab114a1fc40b7835d105620a44178b13155a00e453b8be9062a03340a3807500ee198c3e0903310e209f437e83bd1836367453240cd870a0e2c3fb4039800e2aac452835d105e20ac5d08a9501a21fc40b783d31bea26cc1da8bfb10e2106c575866d03a237542218cb31ab60e141c58d70800f05bc09880cd155a001c53b88d902423e0401c4121889605b41e5885910ae2b340be878b0f3e2a541a38aa301ee210c45681f70da22f4c38b8faf15dd0336098816f113e145c3058e5f019a29da01cc13101a205bc0038a7711b200e43c5879f15461b443c08783052a067c0d38859077a02941da882f0d1e11742868ad5002a1c5c0e5812104da09a421e40a5852a0a3c05280150a06300421b41a7934a1e9405e88e3025e112c319885306c616a410d8c3d096e19b42c585ed03b6069c51d833f1f2a0a6c18b82c3022221d4543421b85521f9410d419f852a0a3c0cb8d49002a29942818c01086e089201cc7f110ae2154319822b0fca1f9c55286d7007214a431f8525152a03dc1388a651a92023448c82b505ea067c40142b581ee1cfc6968aa31086125c5438f3902b628ea138c0c322fe2944421873f1a5a2a8a01cc3bd0fe226943e780bd0b52092c6a48a650646030c1d98a510072409c51d855703b630a4256422b934a21ec43e822b025e09c44a6808b17161272115c7f10c7e149454a87f9154a067e39e819f0f7104c63f889a5154e1e3c11589c31f0236e46178b4f19360f2c12f82d504e218fc2928a950ff21cf454386330bfe04c2138c1a9017a04bc12589150a46327c82f81e284bf1dd43bb86c90a3e154445984f8845705bc0e2c22b155904c6553878f01a21fc44d289c3154a30bc64d866d0d6e074c09885a90e6a0d7c3fc8aa30e7a067e24b8a86826328ec54a858b03b503463f8856b033e2aac2028aad04e21ab43538f8101a2))))) (q (q (q (ReplayFast.packedGroup 6 0x419403d8e05168e0f641e982650216085414c81730c5209841e98d37168e46fc03386c11056209c2678601074505ce8a783df082a2d3c5cc81bd0f8e142434d406784ca453c832801d126a460439b8e0506e209cc17780670f8e360c0b1c7df0ff5019e033835d0f0e20a472b872a82170f4c52f8265229e34dc00e89350e6e41941de89951c0a075411486db053607dc19d82051b7e07d413e9061073a0e645d0886108f63ab40b18173021501ee1de91811c0a0dc4511807d00f60c34183843120ca06b41ed81f304521b6c13b81f7130609e214dc01d126a1cdc4ca80c10f8e2e8470a8345110a03a40708e970586028a13cd065018240cc3e341f3a3020ef483281ad07a6297c69b8b47003a24d48df837116622b441208601110a0e8c23d82790d76415c298853d229e1a6c33881f31c0509e600e8935132a19b4689914f1d5a209c43f8fff01c210441f142418282272c35c41ad9ada29ba0c8cb4f0f8d007600e91be8287143c3c0407f800a297a00ece0500a20dc40e98605003a050c14d857f028e01fc538889f0c521104183818f20aa0f7203fc07f1c0a0dc400e857f035a29a4028860517ee074c5f381bb218e03ec0a1874d07c2190413c872b015201e44198da3032217720d6ce0500a218141b881d3003a15fc5fb80fb02861294269827900f203cc0e0888480ff38141b8801d0af218140e981ad00fe13ac25c824080ff38140288605003a15e41b881d3035a00540a180d914d21d3411484e900fe11ac244888501520e8c2db41ad80a21a9a00ed1bf1c0a0dc400e81ac8d4f026c5f3401d80a218145fb81d31396181402881d30286007453484eb8c0a074c0288229095e01fc5f341ad8c0a01440e9814317ee29a43a68a2304f213ac2768be70b8e13540d68641032214fc2ef86908b8f22945fd86be853718141b88e0500a2074c4bf8bf6803b1814028829b09d613940c885c70ea6007460746a582be001a34ec3770df50dfe1bf8114833f067c5868a02833f2c3438c8497157a18cc8108c3b033d09163a9849700a2091234dc5a504e91a563198c8d0b491a4e0b385dc8d2316742d580788d1b229c438869112d1008e11780228963229c2be840f231100be01784b11f0d011645380448d1316742d585b9114e205a342c8a70b82072c4ae46838afa16bc35d468182ca17041da883b0bb917be36485ee8cff1d0c394466b853e0052334c751114e0c340e58bbd12f5198e1ef80dc8bdf1b2c286442784721ca21fbc8270ec621ea13ac5770831025e1868275012d07a64218497134e1d0c32d81e920aa39f42f783f704721ca483e8d47084e20522f7c7430cb61a3c4218e7d1b92196c34785ee83d3415473e87430d9e0fd442588b10e2207a41db809513fe01e430e855f1125197636a8d3c85070b54141465b90861b4c248870e8cb31b3c3a38d6e8c9f15a48bf45d78bae193a329c4ef083119461fa83b3049e0e5c21f8da51e41193e2ea80788c9b228c37f464b90da21ac2ea8b468c6320bc435462f8832463c003462da07e29643a08a8e802f005c54e44619e9a291209bc62d08c21f5409b462d933e26143e488728c57043418f449d8d961b246428c9d0a82241c05c849c8807381444f8403060218a61b88fc5237d189e1c08759000a291230dcb9b1fad17ce36d82352061149e3fd852710010f162c3841885f3162c38a40939042024a02fc05f0789078e0f182f8824b17cc0924003862e000a2aec8231ad1064e1fa855c80e701cc0c940a5852e0292306c0731c711826304868c8bbf1824335411d8c1204722d3c6090b4d144e3048512800f18bc00345dd8c56001a0b3c167000d05760ae80068a17142c00345d78cb6001a0acc159000d057e0af800682cb059400345058a0a001a2eac659000d170634180068b5f19fc00345ab8ca2001a2d2c64f000d167632680068b0f192c003450f8a1e001a280c501000d144628880068a13142400345778b4a001a2b4c59d000d024e41180928acb009c3b243c58a520f1215fc637057d123e5bd848e8ab72d74306400380061c220a5c377029510be301855a80fb10bc03e455d870e37b209fc603027d0c763a4831c83e30e1444740e58bf603920c9c19303e1155e36b89f6899f198c340445b88b6133a2a9c81916f1153640c91a88a971d4481245418b1a25f21c1c741139907161c181c48a1b009c37c436ba1560daa27cc7411e7104165c08104819f0c8c06744f180521c1a26ec8a51b9913364218af682271d3408944c780561baa24ec02b0cb9126e1fe8f1482431c6c09043898c060e22249c74909251196014876688c720cc329440986461022230c6031d6111764258eda889717fc6c244378e8a202a214c60113250bf61fb82fc884701dc72142e590860b9220fc89f162500ce44a8032808700f4021441b89161eb220cc629000d102e316800686071d2c117884b15fa42bc5dc846510720c0a13ac27507160152200c48515310f1e2e08724847b167c41340938d8a1b1c355403d84ca0c6c44d89c5106209948458517075200f41e38780807b226c28b908b075200f418284430d0a19b42008b13138a20cc13280cb012621dc4c7840b04de1edc3be8bc3123e144c44385d3003e08f47b7838b1b5e1012205c3050cda226c43b89fb102e45142c286910eb6172c1c58f6f080b) (q (ReplayFast.packedGroup 6 0x28e2e08014812b457c1ef87e510f20a6c1258ba312860da42b680a3012a29e44cc8a732212148a051c6c10dae26b45578a8b08f630342c58f5b014502561ef8761080e025454489090df6122465840958b1a0c8c46c8d55012a1e042778e570c3202b44938eac812b1d845758af5076a051404a90850c3115b68af8a6714c226541d1852388f63ab47ad8eed0146148a1b4ca7514c62a6442583230dae101c6e38da3094a03ec45483688a7b23a440042098dae26cc10440ad955e1d8479680ad0e7514c633d8e588a47104460641b995d606e2203c9b3064608242e085af002a0a542038b068413169429185090a22413c03c84cf02be0822291ccd30d3507ae0f587ec8a2b1044413450b9ed21aaa275c0e1063d006627588270032325c19a8eac89d740dc378820503fa13ac2548a8d181a2a6a254cc9b169e1f7c2df81a9095113ae8048a9c89d329845368a6b1956298a269ca9b017e2a72267c5770d250ad618b82b488a709ec49e8f4487d314441f440098012114c2b943b99e561f6c1dc44cd935638a2253c6cf22fd100e4a183a4820b1c74891867104b2368c6e38593096e3a4c77489eb094e379c082840289732adc562836d14e112a61418b4084031e64100448982020e92234cb99148d112e82d8a93095219bc6e24099956629fc560809914d910f64128616844f2b1455b8a7101322a0a100c2010de107ce28581f2810b089c04242618cf209821d6c1d30c020eb2215c2ef07060864127870508562c02219c6c31c262a0a217c1a919b9106e0198ac48807290c6348a4087e3163477843ef8cce180445281d30b8e14f48a443e9891211a21dbc007162e0eda1b7c1e712ad0d9e0eb834e830b21ac43782c70832177459b8184803f143c20c401b803e1a3c1fa884b046a0d9c1b78387003501d600f8c1319a601d4289439d82be0ddc609816686ef144436e8780813f027c06e407d8c060e243a6805103a601f44b84345914a0a045988d8d0afe2d1a19dc60110860d642e7865901e6133219ccc3d10f6148c43e4273841608a4139432f841608a419442c9860e0f3c14782c8865b1b440e98215084a0c841e7832c8643074c34887810a1241540ca8078842b143c3068c7504290c060b281be854f01b436b82970f02143c2888509084a005482a816085371f9c463401d86ee00720a1c6d7028506e60dc87808193074c30280c8853340ac61e812f04e90a0645284db10e20c1c5fd42798f023bbc0dcc50900f101f65f381bb0372112c03c842f00fa0cb213bc8a50b4a21c213ac5431a920aa2130c4a90bc9095e37386f68483369c74b41d58fce0bd20d6c1d3114a0d7443282408323074c3e988a503221f5c29e85c6832b057c10481950aee03b40d0c511000d032602882571686277406484af0835064618382c709b5019e4168bb50aed00760c88a6f1c0a019c00e8a6d061a46fc1b88581008a06820c8ce0500ce00745368751061a3c9c03dc7c5102d0076033801d14e2100c4ed8a6f113e001452f83fb0a2d007603d801d00ce38140c88a6f169e21fc3e3866d0da229a43a3800514be19c40d6882910663ebc5d7869100f2057c2ee41ad878e34144f385770d2210620c8c07b00ce2f240c8407b80ce276c53783df237e38141b881d300f606b40028a5f03aa1104196843d113e0c048a78c9b10f612dc3e387e517121c7c0cb81a5002a368c10ac6910aee07d628781f38b5e10620eaca6f0fe2019c8df8e05077a415442b878b11121b440ea88851f4214243c041d5a0aa210c30080d1093203dc1058716835b007456841a1a0aa01fa068c3cf07a2133203dc1a9237e074c53783df132a0dc40028f8114be01ec53883f1056e227c492835b088204bc28d905480f729bc7c0800503523814121807b1716078c1f78923122501ee43c887714de001452f81a90cda46fc0e983df003a24d439e87f100ce0dc43fd88010f1622242b6871f059601ec21e83bd20aa21640688633110a3e842848c7504e901ee2b58a6f000a297c8df81d300ce381418380c714d21b443a3807a818f0ef4219828080f701ec00a80a50f020ed441a8eb680f705a4348868080cf007449a91bf06e2460439b806700f6419447d914f03a607541ef8441087a22941778a6f0f3e388406388790ff5031e537879f0e6e2654401856f035a12dc19c8337065e0f2c2aa86f1017a06840d28821018e167a0ead1bf03a601ec83288fb229e019c00e893523021cdc70281d5114a136c177830717f621c43c588030ad614520eac8fb229e21fc47d914f0cf601ec83288fb229e007449a918114de38844ca8e05048621f43f38ba70496244c154879f0e6e078c401856f025e0f2c42b4173935e078a085c509083101ee8df837100ce163c70240679c0a019c03d8a6d0e9629a204fc8a7168e0f6c1e98b871662160c86b90911776033203dc067003a1fc43ab83bd230246fc03d83d3114a2cc41328d3714be453c04f8ba105423afa04fc01d126a2b4444283a31d5a0c8419d829a80f70ef40d6918080cf29a48df81d3003a38141b88067060208b4139903b003e027c7a84067877a460403388a5114e29bc6b6906480cf01ec023801d126a460439b91bf1c0a019c153830d0d6200540de8ad102161aec75f856b07d22212085cbc3102d019e00e8ad120ca0ef48c081ad2302) (ReplayFast.packedGroup 6 0x403c50d80e901c2379c2634199820a01bc2d2859317f6199459886330332298c5368a671e4a0f5465083d914c10666151809506ba2bac41781990ce22e6467683df120629e20ccc01d03322a746548b1114860a047ee900f143606ce07484bf098d025604a8ab3017e2ac204ac09503332fb41f04095953a1464560406f803a041404a806f03321d8420189bd154229c47b78ab703660dd4748858112120c4c41384bf0d8a024c10287a3067e0d0c7ca86f7077e16c4170847511de2514337892c86eb06cc4de835d105212ec428820915063a3c01580810bc2080c65a8e6506ea17440ba872d043a2304759402b86ba20b401544838f161bb4229ce2710e1100e0cc835d105201bc04a84bb003a04141ec8a9714ce3b0c298858b080608246e38543137e30f4229440394ce29e41f286cd0e9a2f6a1ecc10517da0d7441486d707b2416c2c983e102d2252c5cc8dc70fce1c7c25288690d990f862c9905b187a0c4c6a4882709060aa21ecc01d17da0d741048d37001e31cc1938a630746150c62a894b05520bae20880e105d63e52193cd8b19da2b9471f829b021a176428a419980de025425d8105114a18a40cc8e93156208fc12c8bc707a620b4417823d864e21c20ccc01d17da1ccc1ea819909a61634189823c87ab29ac1d18d83076b1b0c70984a8833300745f681991a6e08f43859108847b389454d81c19ffe029a0ccc733178e0f4c416882f10e21e2c1938a9b0b160d54053c3130a621ccc62a8c3d097e1b1413d893d05c23d1408681c080df025400e8105114a2b2454e8ab314da44341898e2515820d74414882f0332029c7ee8081016201bc4b881bb194902c61e983f910e20ed40ab8aea814f19c41898e2515820d744da84bb114a029c007882707a6160448486c51d220fbc438809301621e2c102855d0ded06661ae882d10522acc1048a7f014e3f74040802b8b8200ac2ee88bb02b22baa053c9b50976384c71f80d501f60434521841112e222fc48a8a59009a080c7328f86812b041481b8095137a2a845648a711ede2adc0c08a93062632742db8ef502fa038402f823d00e10256053835d206e04140cc83d9012a003c1f083d514cd0f861ea8a63074629840b48e1312960f8414d4095820a00742258bed0ec20e3c04a8c3d09d22a5c544827517320fbc6aa8402812b04141d181691732252c3f3809489d330f41898d8b0552164c413848388220fbe0868da287b30d7441688290dae00741048d37001e31cc1ec8a630746298462a894b1ffe0aa453383e197da007425f8ead0d8a13aa1eccced1ad619b472b84188333007481b89b5153a2acc536910d151e0c4c23d8d0f193a16dc77a817d01c2017c0c286711d22349c2088881055106164da88510412174453f8205077e0cfa053c1051e3204142068bed030a2e64269858d017e10bc3388ab1014e29aa0c2c105003a10345f683d91a6e08fc0cc84e90cda06144158829105a003c20c8e571ad506164528ff3030a0ef45a3858911ae0d0428d8de71c4a209c102856d15350f664528bc707a620b441788710f160c9c54d8ab114d62a342c585311a1e3ab46068de7187a09ec07086c505c10c9e64d8b4f0cda0f7c20c849f16c9089e3388198820b276c04c41018092071409481c302020c9a04cc51317422294420865f178e026469a89a2813302645d088a51082197c5e38227020a17fc1bc853314ba387474d8ab686f30de4390909507c215d2082c513114a210432f8bc7020a387408c8fd3156d041611380990a262294420865f178e2e84299848310e222ec1ec83db07de0412241cd4f020a18040c84105870a212c082846b010a03dc2e984830fb642ac84a45338d9a0a7453c8e610181089e2898ba1114a210432f8bc715662b0453f86c31c5502664ed809880df2b245368a7f00de290a04cc513114a210432f8bc7174234dc04c85650a6634dc113856594f23f4c53e4533958a0f545354227844e1f7c73481688a272294420865f178e2e842b4864b13b63ed41638b65168e18bc39144718a66144a198c58d0b6a16cc588833108e21592198c58d162216d4170833111de068a352c50d05d60d0a333c827062629a225ec8eb034511d6588858d0b6611d46f387850b1a12f22eaccc501ce316a085c10b19ea1b0c25f84ad104e0c6426385b7066a4382100c6c3040112f62da8927120d042e5798666805717540854029897a1a92013c02b004e00a47cb41098212092a36ec2050a191b563988bb91fb91b4e070805e8d6f3ab4070841084d7209c13586f48d672bcc67a8e8f095a02f2356c2030b1a1b0c7128317063233d43798581098d1aa650d86331d4621c2333ccf5017916062c686391ae9153e3198bfb0d2a16cc15184750a1913de3c58b870de21bbc0b6854e887b13dc21e42e99d9620b433385a5170e219c0af82e90b021772353c6350a191a4e54d86c3152d199e2d2864182ca17042ee462995422adc53890391589183680388e88c071b5c39045e583c2088229ec5270a7916fe295852d193916062d780148ae72b0488690128adb1b1428644a99bce33d4254452f8ba214ba291c66d16bd1226413826b16a1068641d81a121550f5e02f807084131b5c10485c10b5e26cc0dc801507ae057c14a82e90f12144434744078ade14b44014369856a0cfa056c15f00f1))) (q (q (ReplayFast.packedGroup 6 0x16345bf4181954206041f88a4683b30d7441788290f6a0c344518385093606e400a857d191106e60e583ff088906d600e8823153228fc07383410d2a3c7a0d6c64b0f9a2e1c2eb8c0283330f4c0acc425088503360e585a50bba03340ac8b868323228c3da8416802f276c00b8365002e09940cc801704ca06b40c841b38bfe13b20ccc017033206b620f835c833334d415b8a990b1a199a0c8c1b51a6e27420c2c3db037102161c2884b010a180c36b80c3045e21fc1ef872f15da008c72b8fed072100666a48313187a1ccc33a89090b02163400c41479b5a290200fc01f0bba059400a411995622a344a38dfe820b299c5198a6101ce37fa067c56907d1029e2c98552813320d434784af10d101be20886ee802f276c037801701324472037c9db014e005c0378ba1019e0d745d085e9179e074c8af834510ca051a037c0a7020a01bc067c017114a2f3c1c380cf030901be0378016820b029c00b85e9114a197c28981050232074c1c38ebf0d7e158438d860901360dca08cc8a51082197c5e3851305da09643ef829c820b005c05385e9020a04640c482590a25051e1c288a50d721afc2bf85610e36051a08cc65f0bd20de438e41058cbe22940c89148814f029c00b8105174241aa053c119020a2e8400b85e922be2f3c0e980a7030b17b48b640a78dae029c2bc89b30b8d041600b85e9114a04148af8bcf03a606642d2818505421ae20ccc5ed09a506161e981d3114a169413b874f1b1a1f5c2bc842509b1046600b81850231029e1ae882f114a1094481898b17f6029a0c2cba10bd2457c5e78051068a0e2c0d64119802e0414037c5e922be01bc5e74105914a210432f8513178e089a00bc9db002d03261c580c881670b641c140b1862a19c47098f690b0239942a086cb099204bc2de84f50ee20f8c1cf40a78162265a04ac4f30bca28aa01ac47b1d5a01c4070859e8057251c7568a8c80531f7c0608c691dae2d3c64d8b411c4a076416a82a5072a1c3200cc8270552092c13d841100e200d47ca4017802e2afc00b8aaf020a006400b802906ba2294414882f012a003c55d802b18e626b405986cd1c260e0424d8a99147e150c4a58d0b0552005420880a701c219c4756869c80570d7441788290b26169401580a70d9a126c00a40b398e626b47ff894b0552384c1758a98814f0d7441685a503e902561e983f513a6033c4c58b89070e0e1414a823b1e6500a65578abb003a26b41ae882f105a025441283a30b260c9c2d2910907a609dc575815f0051025655d8acf003a26b454c80a7012a0f8453440a78a8629a461e80a70d6e09d204ac35d10a2384c1d3800f07a609dc3c58aeb0dde1bc40b682050a5d006600b8105114a34d400c8f6f156e2b145b68ac91c263a6c5418a5d070a033a00cc017020a006404a8d35159e2abc0c480b30b1209642d283b48167384c1408ab8812b2acc886818480df06441a24019802e34d45678105081a01bc1ea80950b4a0062037ca97137e299a00ccacf07aa0efc1898b7e802f0414452806f002e2b247b7801906ba1b5c41781b3016630d41c0822f0c062bb4523871b03a61cec2b3855f1cae1aec4f38bfa81672a0c1ae882f156e1ccc55080b31d1e24240cc8a5d04063e5408c41b386ba20bc1fa890317f606ca08cc9bd15060464732823d104d06ce45289d3019e06cc1c38c3283332adc55089bd0186180c84a8a830232060407d8375104d02ce1ae882f105a1ccc4de88a510a216941048a8302320f5c74785e1040632d47328f950ba202f450d859f09061bc200ccac9156e2b143618e131d362a0c0618a5c802f01bc0598199002e0d74417826706fd005e05981ab020a01bc0cc82fb114a02cc2c98733003218cc00b8d731bce11f42a742fb85f62aca0ccc0b30b2601bc0cc835d105e2e7418743759f72167c038430f869219c44a58b99096e0f7c38f8aed0d9908f62cf80bc83670d744179095114a0f4c1fa890310e245f41878d8715d50666059819903573a4c12c4199816604142c9806f030a1ccc1ba863317f6005c2da8b111ae60a8c0d94185953a2b040cc86331c4a06ac1c38c41148502ce037818507b202cc11e43d98b4a0d74416882f07ae0dfa059c8a500de06142d2810505f60efc00cc733002e02cc5ee801885f722941b880cf0ae506162d2806f030a08f41ae8209105a20bc1ec8a78847b2acc2d2884b114a3a4c558887d19360f7c336823d0a660e14576814705f618c429b869a847b2f1c1e98323105a08f20c2c5a500de06141ae8209105a20bc00783d98d9a0f5e425822f212a2bb424d873b0e36135400f4185820a01bc0c285a506ea0efe2c483b5876a162c54d43b599363b5c336865286eb1ccc082802700de229400b80b30033006471288270d821c842998a57019e34241c3894681671ccc4118315050229f41e980c310e202cc52b42818f1a12a200cc733003238944138a8d08f632847568ef51eb603842cf83d68033208c18a8018802f2a6c00b83b4830b16944da8a9d221a066456086d7041229fc18a86d5097e209c74786c5030a2a3c3908a59040639941a18f950e5a131c286852d1ce906161048a7f1d1e0c5423d8a1b1dea16dc3698184833322943618e2503560c541c28a7f1fba29641e9820317be21c2037c10500de18cc2d28bfb0b260a8c0cc8aa1156e) (ReplayFast.packedGroup 6 0x7e407082e108aa371a01cc00106ba027c00781850f6a229403d806b040626840668b3117f60c2c0a8844708860f7c0158a63071a048c2c983151a4a0d0c1e080bb01d6236c2cf8e1280572fec1858b31114a1ed40a8844300561a343508038819b0d7404f800f062a080c3da88a508a5027e1ae882b0f6a086c326406b86ba20ac0c287b5007a229403d838f062a055c2f4801316622fec1858151088e110c893802b082a0e340d8898922bd00ae452868d0d7a15f438d40138f6a229443888bb0b063c4435a81cb075210c421a80148003229403d8001035a06d44158829001e027c035801314a6295c08a89910056293a035c731208202842c2869680571b0c25f86b31c25004e00081ad0066027c015882910561694452801313522a5c0358277170e07443418aaf002a0c142218ee51736201c3978523081d01ae0d681b5001e21441de8b470a3601aa04fc1ad105a0332035c3151cca3a3c19f834103f21744286837d1d4100ce03d837e80271ce40d681b5001e004c54d84bf1d1e080c7328d251f2a0ef42638e9d04ed004e39c81ad036a003c2d288a500f61b0c00984d1062a3dca015c5a500d62f3a009c6c30e7206b40da800f062a386a000c07b000200ac0098a5d149e09a4132858d13562dfa015c001152e2adc2c6826900660602009c00100260c4c0158a9b158a16341328b7e80570c4c6a88aa104ca2a62009c02b0026106c535402b9542032c53140138e7217b4356400180f6004c0008a5314ae1464527400180260d2400e807b005626a45588ec3152e16340008a79021217b4338809f01422a245a686c90d9616042a08e9107de343c355831f09e20aa419f821f130d0426765882f07a60d24452807b071a28f41cb80fd0afa00e43368f5e81fb109400a81cb088100064d48001013e2a242fb8b4d0d961b241f281d90b02399423b8bb3145638fc0ba80bd043e0424170409f8c0a03f2000c9a9000228f2015c013069200744288739013e048c015838f04060c4c2c986231bde26c454d8289121216047ca833f0b3e1b9405e82ab1d2e156a015c013013e0d2400e8d3700562a6c53e81570bd203f489041578406163439c84bf1c262424732856d0685051e41382030d8608043798d25068611e41e0888b0b9103f60e9896c813f0db40a38a9a80570d2469b8fd2802701ec00981d30056294c52b8a49149e1b0c1c384dd006e02845a684cd063213dc326402b8026074c452802b13522ac45338a97070e163426e8037151217dc0588aaf14f2212c19182268057004c452873900560f4c7658829105e027c53180a90d5a29aa04fc3870ca100ae39c801303a6229403d802b153629ac53e837f04060e1c26e8037151a11ec354878b08bd00ae009807b06fe074c01585ed14c60e1c26e806b806e457a015c6c30e72074c45282030d5a1bcc3788a6314ea0e1c18a84dd0905004e03d801314a6295c5248a4f0d86163441389ab07ea274c03d8a3100a601ac485401380f60dfc015801315622a6c53e8a4104060c5466240138056027c51c8a3d002628d204fc02b00f60dfc04f89a9152e29e4000c31501ce17ec2c68c410c7218d472885b71cca0d0c24684f111ea3ee400080fd0386084a04fc07b06fe1fc404f8bcf09761ce4013873904021b0c10186ad0de61bc453a8797062a313c7288f5902e9027e39c807b06fe0974013873904021b0c10186ad04121bcc5428c4f08f2027a015c07b00a6055c5588a9b14d629042c685fb07ea274c035802a82af055c51c8a3d0e722f3c356415782ae299c53187390bf61ab20abc07b00a60fd44e98281152e163414e806b8b0a17ec07383d3114a3104319864d170e16dc03581d102ae11ac14f8443002a20242b384e6853b2a5c4e983f51d9620b4414882b07a622945448c410c6619345c384a300d607440ab829f088600546f1842a850301ec1bf87f105022f3c25d873913a6051445280270d861ce41e9838f10a21ab410186f10f161e5c43886e50c6610f400642818e720e3c03d837f04ba009c104c73904021b0c42886ad04061bcc54286f11922326423c846f059a0bdc37282b5122d07662c68bb71ca216dc2d98e650d4d066675e82031ef906463f4887a813f073402489191f0d01ee00b809f0ea20c3403d409f83b2005c0c881990b26027c25c82690303099463f409f9b5e2ddc01e809f0301066600b8191056e27840c281b516ee3dbc2198ac48323005c43b81d91b5e027c0c88b0f0c0e06d40cc859304110666765882f105220ac18688a30e9639dc636819910ca16b2104c671080906d6765882f07a60ba413b4191836a19c42c98191002e36bc43b81d9013e1c7469b88271bfa1b0c65141b58322005c43b81d9013e36bc18688a30b4a06b45bb8d37105620a4416860708ce1d2c73b85ad002a03362e080cc813f228c04f419987a606642128aff002906460ec8877002e228c5bb87b503222a6453485ed030a349c04f81b4830b0d7441587b50b4a09dc15c818483b3005c133828103b20a741508a7b15320c5410442a191460c341c281b91b5e16940d68829105e126c00a857d0b5e17aa14ec385061a1d2c47b88a3053a2d1c3e5853b10d50a7645188d0835b228c0d641d983b2005a140c38507a60fd45f8426796ee005a04fc1d3013e259203dc8a300f5089e1e986508413)) (q (ReplayFast.packedGroup 6 0x17a401980bb15422a5c0088123108a457c3a4858501261b5c08a800109762a7c4d087f1149e134439c800514ea388469682db00ea298c6e784fc80eb000454f8e210dae26841a4884b0212220c6f285930ce20d6c5cc8075094a12bc2f38175034a155405a88df01d632da049c00122be17a454f8a970d2608dc7df8a4f00a2124c089405f80662a8454b801100022a7c05d800514ea047c091805f150a000439b8a9f1c42268452784d11a5a32f416d8003017a1a1c68782bc80bf000454f87490b0a229c01b8ceb102900ce2f68032809b1ce410184bf1c422b346968f95017a131c476403180022ad45488f31097e000452d8625006239d45a88ea71c2a39cc29682b30a1900ce05d804d0066017c55b8a6715c226fc2988543143e239c0a58dfa80bf00cc02f804d017600445f68e21159a03a47b78a71009e0c4c4df8351012503a645380e912ca310c20b40e9959a3884050819900d601ee4a587f480d7052c1388a4880670004026807b0dae1fc44228963000a2f740358a7906be3bbc24280330aed01ae000804d00be01ec0028011108a258c0508bdd0fe21214082878b04de215c0e785ab077a06545398e611d2d017e026807b00221fc402f80cd00d5017e36b884b1bca12bc855831c809b000405d807b0022048c4228acb156a45cc0858a6f062601345488f310e6e286c6f388270b6e1b1407480e100be14341028e7305661bda026c001108a01ec05d8acb021629bc36b8011024612ec3a486050b0a013408ac051015e13b42578b611aba1282026c00106262ad44dc8f7514b618944138f950b3e104445e804d04a2087c13a410b80022ad44dc87610fe2258c7ba8a5b0c4a042c548803116a23a5c0748d9b0b7e0acc30a410b90961b5c0848add1bc904160a18377096a42ac60c81048213212c36b87491bca35ec2578235215604162bb8b9e80f717b403d40cd97da121203dc07b046e1fc406689a915622adc2c58ae110ae0f241e584850a8604bc05e81310b41033603d8011019a041411b8857077a0e2c2c74105846e02847698ef708bd033600885a10c6600da03dc00115863ecc8b9807b01770074017837e80f7000455a807b1b5e3cc45488737091101ee0008ab513723dd452d86250d5a3efc71287970f320c5c39686f30ba216c40bf8cb680230004008847300f6027e54f8083800a29d203dc2b70b1a226c239803d0072183c00e8d3700f628f45208519146501ee2c68d031b4101567128a7c807300041d74033842e08d4194402b805602f2016c3d102b100460008011179e00b436b8033152e2a8451c8a9f14c6041c18988a7000a29d46908da3023e3bbc15383df071a293c34887b704de3754684905503a20e6a019c001002200745e7803313522ad402a8ab6806700440168033148e010c52e8dad14e100ce008802d003a2f3c0198bed159a388403d80e7007101ee5198ae100f500e64538bcf003a38845668bed1f3e01ac01c84170f162154082863f00f726fc6a4809280d7229c36b87490b0a35840c18539060a01e434881d1081e1a0c051403380022f3c5379173000229140738313000234247568a5b1b5e2a42016c001005a2a5c54d8693153e1e547df8a4f1abe047c53a402d979e00cc3148237003a215c5f683c90796168431f80bd005a015651e8a670b16041c255402d8056290481c8a328057039c01684ad0b6e15740154033800229bc7d99173197d00be1c28302802705943428ee10d2100460008bcf0fe2004c4b1837f0066370400880a1131a010454b8a4f147213445428e211a5a0124017404180022f3c1bf8dc1131a2b3401c8a53147a2a240738ef50b16252c614846d020100e60008bcf1b820284566837f131a06644858e21009e080c05e894b173a0b6c125403392c60dfc36b88a710961d242c288831bca35ec22e881d102a1c6c2578219046a3fec177878b04de055402081cb037e170401c85db152e00cc527403980022ad452d80338e72080c126401380022f3c00980550066370400880a1010600e454b8a4f05fe2a6a01cc0a1046e277c1bf885707960f2408c863f021604bc5298a3d151223d4073858b1646070c0e24033861a1d2c6104013800236bc0198013152e293c54d869321fa2a7a019c0010f75004e0008daf00262b0c5588a57128e08dc7df88231a11004e0008daf09762f3c009803313522ad451e8ae10b16215c0728d5f0bb60ef41e48a79173a02f419183f507663bd45918b4b0b323182019c001179e1b0c7df8a5b1d7a215c1e4826b146200ae413801781ca0c5c18c84c6802700042c28749114e2f3c3c5823709ae461440f8ab51eea296c00a830b0d5a17040e5869112b900064ed8267002e229403d8001007a1ed41ae81851056027c01980bb0026294c52789ab0b1a00e43198b3117f600ac620830b146205442219127082a06c44c485c3143500e60c2858d06ba027c00787b5114a21c445d83bd0a3612fc7098d2506821b1436e4013914a000401e835d0066027c007882b030a1ed401c8a97156e1634009863316622fec0158c4105460c2c5338a3d02a2110c89384150362262450d900f151211dc236850d043a28aa009c03d156e22941ae809f001e06143da88711176004c1de851b00d502ee03d873108264102035c5e90b1a0c544d48e130b023494732834102ea) (ReplayFast.packedGroup 6 0x36bc4ce885b14c204bc05e814b1a920aa42a38675084a21ec221859903a23e9c1378a8c8263001400885a9004e1ba40988a7f0186051e008801902262a3c176838b00f904c618688a70216215c1de8daf09b61c74089c5930ce209645ce894b096e07aa085c74b0f163e9a023c001158e000c017804714dd02e60b08014808f0c4c0008ac71b5e2a447e98018800700440018ab7008e00045598ab513522154319863b0c7a215c01583c9151202f402fc5f10b26017c2178b98808f00440008ab5046e1d843c58ab3028e00645444003800200442d48047159626f452e8df304060d6c7108d2d039a05d448c893300063efc42a86f719023e1c411863308d60124684806b948e036419e400380022b2c52e82ff158a1b5c564878b0f0213bc6968e21137a0d6c0e68919040616a47c38003028e2a4a001cd2d1c420d6c0f388f102ea00141018e1500920ad40018d09067e158c42981a2808f0044035804701723f740508ce9005502e62d488550c6637c4374800b14b200ac098400b90aa18f46f8863b1c4205d449981cd1232241405e812f04063efc00582db1042167c6a48b83055202e433a8e44808f00040358f7514b618947b186f71042208c36186c70d8a11ac6848ecd0216000452d804700ad042e294851d0231011e0008f7514b600441558255008e0004563811300322a4202bc00102f626e40e680bd1222248416183cd0172015c1cf887d05ae0a12074c00113720424074406b8f1600442d481570216009c0ac879500d605540b8c7ab06b61ea40e6891905ee05d44998905025e1e54101800b049a235c6a4821d10a60aa42b186750b29056600080270c4a00045378b8311ae05ec1598a5b158e1e2c0a3811515221e5c00c41578f163f740a380a082170d243c580110b52009c085835b0f2a1eac3d481cd02ea241448c89330016055652c81470261002e10182db05ee0934111800b00061b1c64c847e82630064526410b8002009c312810b0002296c563878b0262051c5488d8102aa04543cc801882ab05441a3834302e22094338861282a3000406c80e3148a18045b84147914e1d2401585851dd64082098c52b0a421bcc41081198ce2184208ac001158e16a430a81cd02ea1b0c48c86f31f0e11ac02381131522385402482b5028e1b92089c7490b0a06ca085c0010c4a2b1c0138001021214b431985a900562a4470a864901d225541598368821305f40bf834681d30dbc32440af83a200b2049c733055e0bcc37b88030622130c647405f8032166412c4041914e0e1c0e986011b621a0c0e48014806305fc378834b055e0d8a015c7490bfe00dc8bd8053092635841828014803317c42c98b9904b2252c68782dd03d5004600c8a990002006454f8a9700222a743aa80af00022a7c3cf89a119aa00143748e2110ae29d41e5811f04ca293c2688aa11a5a3efc16d8363025e02f441088230d8a167c82d82a9128200a668484fb017219dc30c4019803200a41328aae80530044014801900720adc31b8cd5157500a6132801980322abc0148019005500a60088019006200a4557403581162e2c29e4031803200741bf8381147e18140e981c712e2014446680fb01b2162c2f682310b6e129423584e50af215fc00a81f100f2063c4274029959e00e42f6805e8033006455b802900022ad40089037151217dc5668ab31f0226a4815812f000a29e42c5894b00f60a6c61e8b8b04b2299c84387fb01862ac43c581430242010200cc0290022006400e837f018640dc01880051caa2d5c12b4031800240dc8af8a911e622b1c8b982411d5a12246f387a10f4615b200cc029006200040089037004e457c02f8a911e622b1c8b980191eb612241158063006900c61a48001002240dc013915f00be2a447988ac7159600c48b980930b6e12242a1894b18e6038447f4029800200440278029156a2acc55b80e914ce2b340008ab513523e0414c40e98bda00045598ab5135212ec0028acd1f0229e40618a531fba01c62c585430c1a38d403d404f800200741bf884b01861c8411786db0db20dac31340298bda00a200cc00116aa1604484858d1e962b1c5658a6f0032416c0a58d49062633b423a824b104e15740384029802212ec01480e900be3884792804f137d03a60008bdd158e2b2c0e08a6e80530044014805f000a3f7439980c314fd00a60008011108a2b1c56591730052150c56186d70e42455c19183f506be0c3c2bb823517123564194405f9c42013c013805e809f208c02740af86fe047c041409f92961c7a027c8210d8e1b1402786a48127000454080c314dd005e1e58e8c8023005c0088a9880eb057c137839c809b0e042fb8acd188a3104778882708da0c5c18c82b5058605d41e4848f10ad005e0088aaf0022005c015d01b22be00e44d68a8b0b1611ec5668ca11d5a18fc07084890b3e253a00bc01700ea0044026802a80eb0dfc4c480af030e0c9406e405f897e017a026c9ad009a36bc52a402b8002004455e401780222f3c01c802b147e0e042c585d51dea388400b402b935a15ec7108acd097e017c4108823009e3f9c0158a3e80bf38845668a1303b602f201cc001157900ce77d887e802300040088473013e0044239803d056e163401c8473006601560028a7880670adc2c6889b08e600f43078d37000a0152008c00100be)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd429487f908be3a4a025c003001a004404980511ffe00042f884bb04862ad407487f11e9626e40348a6f062630f46c58327011a0aa41258a81120a22f4153878b09c6319c083810d0096104457881fd18f60c7a034c58701d215a411780690cda106472b873a80d3000436b87f110fe02141ef860100d2225c57640fd82861c6c576882f020903a60008ab50fe22b0c86c85bb1dae326c5a782d50aa2266c0d488aa80a300040498011001a000c3f885a915223ffc07480010022033c36b874d0bfe161c2b4872100a2454489683df0c821a3c153849f0102383401f40e980022ad43f88ac321b22d2476b409380020044006858700062ad43f88f4b137215a42d48a5b0c4a455c74d8641158602643c58f631cea3b340748821104617a430085ff1a122e745228a9102f6036c23c8093047903a60008a5b156a00447b18e75104611ac45a8d0880df0ce4400405794fa030c535400d80ae000c3f8800d206e00440378003001a015c0558f8106b62a242c986710be212dc08a40ab8f4a335a048cb8b0aa901be002905b0b521e7c0138df1008500a64a08df104063efc16d8e151042208c2cf80290495010e33885f11ec2010a02bc001000600345488057156a416c036c001137219c42f88b991ec2368c1ef804301f60e3c011912c80af00040068a91156a000c3f8903720b61b343128e15000226e4021c5930ce217c412c8b991bce10bc25b8da3053618ac38f400d802216a400184bb0086009c006874d00a228f402b86d70e4200ac53340578fe206aa013c733004d010e0008003017e2b0c36b800d0e9a0144522872114de00ae338901e801b12ec00187f1002216a47e086cd001a009c5298a7913523e041ad905b097600ac021885510ae18ec1de812f129a15c43fc880305360bbc6a4867714ce21fc1fa9027034a20446d140438dae26a43f8878b0f4a01b405e812f129a15c471a824b032e352400a8a671b8602942818224805700044d487f115623d0c7498c9b169e04fc01a86770e3d009e7c0835b20b61e7c66a8df10c760734097817512322534499857119023c14401820303a900360008ab500063f0452d8e9b0c4a1fc436680110bfe16a40068f631cea3b3441088230d8e1b142358d0901b205ec2e6863320420a8c1e680571236147425e400d800226e425d87a10f461b940748823104a0034379844d0231000e0008027137a2adc5648acb000600442d4858700562a4c39b80050dd238845418ac500de010c3c58a5d10ae024442a402b804e2b246d780110006161c013802b159102863208099828630da04bc00514fd024669687ce80df050c1bb806d052e028c26740278006009c0378ab3000200442c38daf156a042c453802f1d86299c186874b135216a442b8d5f077a0f2453c84db10aa28f478687cf020e0f7c28d83530d02110c10c8bc103a2191404b406f804e000c000806f136a024400885870ad216a40028e2114fe030c0508a6d10aa215c1898fd51a921f3c28d851f0a5202ac398903700a2290c58f83df01fa2b0436b82a70132127c3ee40fd8d862cfc37a87790fd207f414140ab800238844da800514fe028442a88570f9e146c1de86e900622b042e286c1054e0f7c70687dd17120edc15d81670a221e22037c091002200bc08585871b5e16a4037873714c20c4c4ce88a7061a1d2c710885510ae216c1de87cf12ca147c51b8b1f07be02ac2218681151a07441378bc080df161c6d7874b0ad216a442a80051be2388442b81310dd200c43e788210a521bdc0fb8097043208b4037814b096e3eec535866d003d01be6f8894b173a1714154871f1a7601ba048c001158e00bc6d78a6f05261e2c0a58d4900022a4439b8a6f06261d2c4dc82430be203f410c8091012e08840fb8901120a38541a1831f011a19e477640fd800229bc6bc8663069d009e0088003004e03f4559411592962e746fd40fd8002294c55a89a90b52161c453802b1512001453c80a110aa215c1de83c907961f3c39a852909f228f40e98ebf0d060a7c05140a18f160a9c11b404790ae215471087ce804f000c01380010022000c2d48fdd158e26d459a8a5904061ba47108d2d022a2b02013c0110b0e16a401580a1008e00140a888551c42001401388a7028e215c01883bd0f9e1b0428d84791a5a117c5258eef00f207440af8683032a0a7c45b838d01f9054600885690f1608dc36b8781054e3ddc0078a4b020a174c69b8fda828f388400286e9149a2a3453982031a5a045665e82a706c630ea023c001004e161c0158d8114b618945488e150be2011c0a38a4508c232644028115012239d476682e108f20aac0ba41478002229c2c381d300823afc3418a6f0cda170446b8ced002a0ef414f8a80822b326415681a70229011e000804714de01f646b817b1705011e0008587008205445228cb7009205da001c003008e2acc03e8ab6827f000455a835b10aa137c0a58d490c7637ec33a819080fb00044538ab5021600bc533867110ae0ef44b2901f1479011e00180471592010c18484b880a300441c5838912e2014403e8a23022e04fc00a40ab8d86229c186877904fa36a47fb9055015504c64538857077a36bc4b2871c808f011c0018e21000a04c4398873702aa29fc0618f2506263f4c0a3415586b600bc18688a70216215442b863b077a) (ReplayFast.packedGroup 6 0x229c3a186cf109600bc525895f1b02086411a80411c9a28d4235838309f20bbc2b5881c8273229c3a1859b0f6634644c083ab1cf901d624a848b20aa08940aa815f21e2059a016cabf03320e3c0c280070dc201d401689ad00722ae452a8a990b162b842f68543159a137c4a5812f017a01943fa88f511d616640a389370386054c43e8a6905aa06ac6c08a8b0e82084c16d8a3f03f204e407d887518a20b0a0d5c4bb034e28fc77a81a996961204364877a82730fd445381d3070e187c6d88139088208ec0c787f2834f229c4c481d3006e16bc2e086910846005203ac6d10f6608542128074805b1d4401685ab0faa1a220d0c14d00a906664e080388323210c062815b0ea219720c2c039000e06144e088a70b0e15a44218641030e005418280af084a1f540c8884d144e056c1c68445087e034482a86af0d3212642a28505099d056e421815a8323229c0c385870ad2190400a8305015e229c3ea81910b0639fa0c8d05500f20a1c20441878b0e15a42be85af081e10643ea8501096106162c38007138200b618688a709c21f540e886830059060e45386830e3611120c0c7b31781017e26f805f02f905fe0a58d490b3224bc125417d8f36335c05e417b976e18aa0bbc7430d9e166c3d98177054e1e044f188291d6e1c4c56a847082ef166c4f18e7882e72edc28540b9810601a203ac075162a1e0c3c0827906ee0a5428783d1017105c63d986d110fe34ac1ef8eef014a08441728c650d1e1dfa0b0d02103a60eb482a80790852431c431415987ea074c1d683871d6905561fa8cce827f3ffc79b40fd8dae15a42c3864103ea00542128df51cbe0a540aa40238ad2161c0fa86d70e421c6c07e813f15da008c72481a082af229c810830b079e3c8a0aacc270a222df20a8c7e502e5051e2cc825b0495000600085de82870004708413f80023832098c00112f104660008420822b00048b9410b800235e2084c00104c50416000896e81eb000489640d380024542067c001236102d60009158814300043ec4093800226e2042c001158502060008a6e80d70004522406980022a7a02bc001158d01560008aca80a30004548403f80020f72018c0011569009e0008a5a803f000454040078006001c55740198b0e006400f85110a120a5401840198ad20f12006c8a70031002e4a5841c800f000c0088007000216a455e89ad00162b3c55d879f000a1ba444f885714f62ae41de83fb0c1620d41d982950a2d002e000803d1a6a2af415b800514f60f9c1468a68800f000c008800b001a001c01340318d1e3cea013c0010b522b3c4d686e9000a29ec710824315762afc55c879f19aa215c0bf802706c600c439a851b0d82200c0f189f312261444287859f084a236405a402795762afc00289ad0b52416c02180268033447c4648583052a41545e64007807e002c18688a7001a000c0088005003229ec2b485870c8201d42ee80070d3e16bc2848c388033000c55f803f00161d843f88daf00322a2a023c8a712ca0eb482a403f80160c340068003002216a44d68ab90dd21cc46b0901a8053352c43c8d208017000c55f800d000641044d6803f0ec200442d4800b1c422aec52a879f19aa080c696810906c602f482d8029004d002e0018011208226b43f88e21000a16a452a8a7b040634b416d800b00a22a2c70a8cbd008e04bc0ba878b122a237c15a829706ee0bdc68480b5193203aa005c1710015014645385690b0e190474580f50b5e0ea400a404b9fea01e201fc00d000600442d482371a6a41047df89910dd2295a006c001157a000e13280010022000c0068acb156e1ccc3cf8cd5000a3e0442b8a83079600fc29285291a5a0d2c78288030dee297441182d103ae030c17a8a7112260d3c6338923034a0fca01fc001159600145418f810b5226f439986e919aa18cc3cf80bd007e29740618a710626012c31087fa809707344b98ad90cae36ac3f7403f937a080c73a8fbf08d6208c2cf8d09100a01aa006c0510096003400187f100ae021403487311ea601540008011019e17fc36b85870ad2190405080811c1a20a4069803f205227cc163828f05820b141dc850f13b101a604289a900ae0044006858700a2090c0258569000616a40028f8114f2190404c878b10aa215c1e580c30e6a299c76187f900d2200a042c001001a015c36b80510486012c00187f1002216a4399879f19aa277c7c0885700620f2c3e787350a3614a478288030dee1f9c3f282ef03c607dc4f989130a22143c125859f032e352405a80150fc608cc1fe8fba80af000400885a900060034025805100ae26a43f88e93010a3d4c2ff8ab11e86161c2b48c9b169e3ffc336867b01260e3c20c84ef0ee61ddc3658f810505024e1bc823e810b00043f88f4310aa1fe42928f810f9e44c202bc0010fe23d0c121873319aa00144ef8f81226200c43e786e910461494782880300ae01a63f387e503c6362c4d740518002012c008800d0ad2000c3f885a90b0e014436b80690a2207cc20c80070b8200543c087891c1a0a54507406980021b5c7c087f10d9a02144d48a790c821a3c04c878b10aa215c3e7851b00d1021600086d71f823e043f886cd0f3e33546f888570f9e146c6968a4b054e1a3c034c9f30fba143c212849e80a300047e08f810fe200442d48f43226216844ef83cb0f9e)) (q (ReplayFast.packedGroup 6 0x21c5e78d370b2619c408980b907ee176c0a3402f800e003409c8013009600bc0d087f10b2600fc049801f020a02c201fc0a50bda020a017c00d0002004c02581a1000e03242c987f122be02e406680d68003012c003800d0e86004c453802f007e027404d81cb07fe014c3038041064605dc02e807300020eec2c1853f0d7a0f0c0dd89d680bb072c4538f1112ba06dc112404180a6012c003800d007e00bc009813900ba003c057804100a902be5e78593000a024c0288069010a009c070806a80bb229c01f809d07fe072c017884b0e861b3c4af82350a922d1402e8d8880a7001c006804b114e00fc04e83ff005e014c3a18585086e02bc0bb85f315bd02be2c28007001a00bc01f8053086e42ac025884b002604e404380070e861b3c3f880af001e2f3c2c987f1018a024c058c069010a02c401340c5979e0292057cbcf107a169c726846b014a2f3c067409d90961d0c367802d08ba187430380150966159c83e86b50d7a20540c687d4807f00bc45381d3070e36c4057809d07fe045c0dc8441027a0c2c0c78121007d02be42587430d9e0054818861d0afa08d4259881501f21f54076813c8097003400389a7114e031c0e580af01aa012c33483f920aa3f2a025c007001a031c05780d5018a0e340a381cb0136027445389a70e86012c330811b0f16215c1de8447088220340de840e8237125c42187430cb639f425a842680971f5402540c5800e003406380d5015e051c69b8007001a229c00984170f163eec42b83bd12b20f7c58f8468815f072c45389a710861d0c367860101aa02bc1ac8965172e152a057c6010136125c42187431b0202bc11c846312be0314321865b1f4a04ea057c60110861d0c3678b0b015e06ec21440f18be229ca06ac743005e03c2063c8a7000e00344d387430d9e004c0c080c701aa054c82a81e90faa19840e8829f02360054406840f0cda159c78e867f106a212c17383b307be21fc783415381aa001c0068013018e1d0c078838d001a001c4538743028e2f043c587d510ae07441de844117e6111a0a3c05501ea034a078c8430d9e212c4508b33107a07b472640d5800e003424b8013018e1c7445389a710861d0c367802f06b20c342a58417103a19840e8857d002a18241168fe30e52116c25285d3123e0f7c6e38f06818f229c3a180c71066190c0628ff4818f1d0c3678725018e159c30440c78c02074c4538d3903de02bc2be861b0d1502be42187430d9e39f40638fe2814b00144cc848514e9011e09b804680bf07fc1a3400d957e066400987f101aa00e400680af0072001c334835b1b021fc4078871d131a017c1fc86690396229c36887b302e2055c0528c5e81e3072c4538159075a26ec0b0400d8026035401c87f1001a02be8af89ad0801003600980d50072066400380af000e011c38e87f106b62634006805f9516017c55c400d8da21ecc0b8800d1dde1e0433690210a0612c2057c8a7008a0c34078866103a20a4405740f18faa10ea057c30d0ea2229c00a80f10afa23142074047914e056402381d3075a360482a8161053e1f2418588c8814b0fe40e588a70b0641540528441044a0e32006c8a7002a109418280af0faa003208dc44708860fd41c640d58072001c00981370fe226b406a8a9881e31f5427040d58bda1212063c8430cc22c2a043c0551506010660f8a46805b212c83f4013800e00b4020808701e2031c0e585c107f2059400981bf0d1e0c8c08d40c7914e1d0c06381d101a903c645387430d9e074c0d380c701e216744dd869081e305942e08641081620cc1e340c7914e1d0c06380d58faa205440b85830b71031e45385ab07a21a0c33540a3914e011482a8964810f229c42189a70ad2161c0af8187094e41543208425002a2564182838d087d01060d0802d000e04e40208093003e02140438069022a04140638051014601ac0708027005e0352070c0e7062a31047b48f1b18522c8c08040a38082001c09c801f010e01a40638051020a045418a808501261d0c36780d7004e3da47098e8f1cca1b2c68781470c66174423b80a30b6e02040708e3f14560c7c087821f0551028e0e988a70d060e1c6d880a301e1051e8078c9d08ee17ba078c3871096074c45386830e362e5441d83c70831035e00f80070272021404988a70dc2090c0178965010203d41de8ed9062a3da45db8d2507320d341528c10818f229c3a186cf0b0a031c03580d51096220c17180150396170435d85ab0d221f5477540d5810203d469040c78b0a229c01b85ab0eda1a42043c00702be01ac24b80510b0e15a442187430d9e0354040884b005e257c0138219046a32441c18e4d03ee0bbc2488b0b03a203c40ae80d703050106020800702721b8400280b917ba2b340078a7d2212156426f85ed00ca079c05e807b126e23e4043808b0fd6066c0a3887d10f6297c1ef82d50cda00bc52580c7146a3bd410981a8818f00bc42588a70e86074c1c3842d12be110418587af018e203473e4041800e057c2c38569092e04e40028b7514e629f42f880411a6e297c7b48153149628d48b5810384c2324c06d810282bf161c2b488a70e863afc06285c11781054e6a4849714e617c409c8a7d134e210c45387430d9e0c342a5819102da074451a916b1a420d4c1308219028e36d43cd86a28083125c53985871086) (ReplayFast.packedGroup 6 0x24ec4a488eb007e0aa456c88af10be04343fd9087029e214c7a786168123032454985f1137a026c0298f6f023e2b14622835102e50056003800301923ea4048801501472fb404f40a190860cbc0ad90210f7e196204fc01901562b442c98f8106b605a44a5812f053500560488007000603247d482430002026c0028bed002a047c7c08083159a014c81580090e7a00845304009922a078c04e8d49187a002204ec88902c629aa00aca730e7a005204dc38b0e8e0d642c3815b117209cc18386428123001c0018001136a012c0028a7f018629b404880418082044a048c001000e000c025800514fe030c536814b136a014c56084df01222a748868a1f00f502463a386cf0c02210c1ac858702b6172c19d8229041610e424c80a080330c4c49c8f81170a0062045c7a50ade215429484f8802b297c53a8d49187a373c00a4073a1320afa00ccc3d1a92006201ec0e70b22084a01dc4bb092e01a40a18f45137d00360068a9c8073001c0008593061d00a636788430c9d008661e82748033416c055818a802b3e04041902b00130a6c01b40078072001c00e837f070228fc0e980090a6a2afa004c007003a0dfc1c08a3f069200f400080090b4601cc8008a8b000a3ffc53d832307ea00543388593173212dc04f4015935a014c04d8ab916b6258484387911b7219ec0484009800e00741bf8381147e26b41b8803d000200445678aaf0f3e27041c78009002a2a2c7ff8042802b0fd430085a903a626b44668389038e1ba442b8ab9077a2e2445b811d01dd002630081d30ad2161c004806f1b1e05ac17e88311052008419040098b5226b43748ab8800f27041c78007007a00044d680150b26002455f889f07f63aec53483130032295439f883f104e02ac49c8065025e1b0449f8029007e022c336866f1bc2336c043803b05e212ec12687fb0eba337a045c9ad00ca24fc01f81e7125223c40ba8a550626164c04e808b07e634741a7810d043a053c1b08618813b26b40978a550e7e0c4c66d808700760bc445785f101133d84126810d09e100fe2c980890ce6043c67785e70be23d12014c9ad017a2b647e685171122397c3368ab90fc21b2c364876f19b60b0c0a48618803327040048abf1d7629a41fd889f002a00f412183130b2626b4055882712723e04097800b077a17e451f88190a9a041c69085e3115e141a005c8d708ca215a004c0150ce221ec00a86710b2626b44e0838f007a1f9c3f280ab1f020d6c5cc806519b6002c0d2893f1d5e17c4004813e802b2704003803d00020adc4f2801514d2213418989390032295441f8c3d1ffe352466d87a515c200a442a8a99031218cc42185690e3200fa00cc03d000e00545348313127227944e08001003221ec33d8679187a00a47c08cda8053001c00087a515c22a642b485870e32400477f8a8a80330c4c4f281890fce1f940298a3f103200a47c08dd31a922c7c2528cdb07be2b8404d8a990d1e144462b401593ca27041c78007007a00041a4832307ea026c00c8a550e7e21ec7ff887d0cf61c7c16782cb0ff6421c3c58ab90da208543c080150a12059411240198002001c4e089e506460fd404d803d10f619b433d867901463e0404e8acd07962a646dc856900322ae2051c3f50646146c570905500262a640aa820f093e161c14582e5099d027612189e506460fd404d89ad03ce04bc47c8915129a070c04e8f6b0e7a168c0128571147e20640f1812d02561ffc07380fb0f162a6465781ae813b090c4f2832307ea026c0f190870ff62ae43c586d105921e0428480128137062446c816f0da215dc583806f051e1a42043c2a905e214f2041cf8120562b3409740739bb2168c40c406f8c8207d400a40538716074c19687bf1a461a441e881948097012c32a85f1048a2a3a025ca43140e17f40cf8a8e808f07340ba88fd040e201417040458792215c15887b0807f1d74195403d80022aea01bc12f0cae01ba017c00514e5004e05682248003004c05d8000802700041c0837f147e229c1868001003a03744b281d30e361ac42be87510022180435f8bc3223d00365ee8484800300040068265007100360008265001a000415b80130b2600bc54c81e5147d00be15b8593007a26b418d8ab9153229a42f686370626005c0178a8b169a00144b3879d00a500be0e9889d0b0a181401b8135178627242214013801a000401e82b7000e04dc0098ab9005e1c744d68a69151628fc52a8313020e012471486cb0d9222bc053812902661d7a017c007008e2702009c0070002270402283fb20aa2562006c0cb0003004c025803f00aa2a8431b8b1b007e0154009804b0b2600045388313154217b400b8637137a00bc1c78007001a028c0bb8ac5169a1b2c029879d066100fe017838f0002012c00987f1007e01765e7859317da19c45ce811312962e6425b8da31b8e002438f817b055100fe01780010026012c0068007014605dc01f40538c6e2edc42e8330807f164c00386e1007e024c08280690102009c04283130ce2014c0288b4d0d921b2c2c085411d220fbc68782f90bde0c7c1548ad9043e0fac42f827f05bd014e3388313097600dc319849d18a900fe3f8803f17da033454d8a630083137c1ad817f02f900fe0e985e922be02a46f78df7131218cc336859306261c04413402f8002012c00987f1005e))) (q (q (ReplayFast.packedGroup 6 0x4a01ac3cb01fe32f2009cfff00e2004c3f3803480270fd419183490e3e0aa45a7812f1536146c153849f002500b60cb802c808b3ffc5278ebd159a01ec306808e802f2f3c000898d000e000c3708a4314b2443454e801718823bd40738ae101ca29b431983f5008a01ec0978065096e23d449b866d0336049c07d89d7007a120422484ce808b0f2402f4041808a0102004c00f0016001c0018001092e1c74316898d008200a407e804b1f023ffc004805b1a9230f46e782a9025e1e9442a85250ff23ba40458a2e80b701fc5304009800218b40048a4880971c740008a4314b22a3c5368ac10626041c7b4810280831c744c680010d9a0e845258a3514e63e047ff80490032022c019812f0796038c42c803f82f20712019c29b055221f45c580b2803319ec019400f801e000400c8ac9137a164c00280ab1f020d6c03281e7129223c401f8aa10bda18dc7cf8fa1185e286c0d18333089e01ca01fc019137a0004564800b14ba3e04007873f01560d6c0f388f102ea237c097893b017a001454185930246001c00185a9092e2a4c2f8844b003629c41898827007e0aa456c88af10be087c02c810d049a053c27880eb08b20d044298616803718040e9884b070e064c12780d1046a03da00cc00f0016001c00180410036028c25d84971f022e1400c805c80370104000800b0d9a003c0e980071096006c7c0804b0646064c68583bd20aa3e8442b84d30f16155a025c00106b61b344cc804501e219c425b807880370e1c0e980070006000424b86011b0205040e480fb0096064c00d80f701a1012e0788da28083003c0e9800b000e000c00089b5166a19c40258a6d002e125c54785f10081012e4258387172604840c9824f01f6415411a8cb301f22a7425984fe801f074c0058007000600040078ac9137a297439f8005150600847c08a710626373c02d8a930be2019c7b78aa10096311404183510552256c457885f043e19f4044406795921cfc6e78005150626f42d48601108615a42c380fd0b9e172c89a80d908d621545c18363080e1494495405b80022b240058a5d0e7e373c1898f81000a2a0c4de8007000612ec24b8aa101060d4402582a915b2021a025caa10bda3dbc0008ac90016297439f80070a8e0e4c1aa842501f61e2c89a80990b820c02007c1d30016001c00180010d9a003c02d806f1f022e1403b83131a9230f46e7804b22be019c03cc00122da442403d404b800201dc6e78c3d1a922e147c08d810d9a074c00380030d9e180442185690b0e173c2e5815b01b203cc2358499170601e40fb80910c82203c0258be6812300043168a4b14e603c47ff82a9025e1e942b7892b100501de000862d170a3e04366800700061b3c5688a6114be292403f83a314c631144a58083159a01ec14d80bd171621f402c809d07be1e2c04c832102ca01dc3de406f80b6003c0e9800b000e000c00084bb092e3e045c2805d0626352461e804500cf3ffc1548083149e1cfc49c812f0a361e9482a88550c6614943fc8eb9054e0654691405d949202a4531873f006d016e00781d30016001c00186cf00022cd45368017092e180442185690b0e36040ad8641144e2f9c321820d101e012e3f185af2031005e1898001136a19548868a9d002e26fc29888e71faa1fd2007c00100161b34091800700060d2401083a11496003c4cc873f1f02011453980f1009645b48848083159a252c472829b00f621f45c5808f05b2094c26184c10b6e178c05b81108097212c2b485871666056a022c00107421b345258f810e7e266400184bb092e45b42f68037959a01c2010c3871096074c5c981210326093c82a82350b3a03e42bb81f2802b12dc38f400b8016001c0018747000200545648a47137a17d40028f811506030c1d88a711e0e2a4c18981071ba6319c4db8219006e008424380ab0896062a01bc5f51ede2a84622842f0726016c0fd402195921cf44de85a901fa44d442a83630a4a14a480684c4802b002c0038003000200547d48021092e2fb404f8a43005629b2010c007000600547d48bcf0b262fb40028671008a017408f8b9d010609b200ac00700061d1c12180151f5200845f6804b00ce30f401b80fd023e020c13a40379a920c4c7c0800517da0004004873d146e2a3477481071a42374c7ff878f193630bc12f8c6703be0a0a004cc3d1a923e045f680011b9e00dc00487a50ade1fe40a88802801304bc0044037987a00045468ee90f1e30bc70c803680cf001c12180030e8e00547d4802100961c747c08bed00022984519873d00fe019c08f83a3010640ac5668ca900f6002431982cb00dd01fe39e85a901fa2224535885510ae1f7c3c887ce80971c747c0800517da000c3678d3700fe29cc51a916b1faa362c690873d1ffe374c633808d0552086448c812f1b6a078c2934021800e000c7d48015048612ec24b8bcf17da3e04022811f010640ac56688f5004a066c5b18021146501165e7800500fe29d48b591090955005600380030e8e090c3678001136a012c521800514fe030c5368313020e3524690814b1ba6011463382191b6a21ec33c827b011a0aa45b48911025e08841698ae103c22a7474380fd1581002e003800301923ea41218001002a2b244de8a9314e21cf418985f1127200147c08a830122164c055844b1c52002c0978065017a) (ReplayFast.packedGroup 5 0x3da43c887930cda04bc2ee807d028a07e418f8597021a037a005c001000a015c02a8009004e3ffc36680b5000e000c049834906460fd4005810500d2045401c894b004201ac067810901ce14a43198c29001a01445ff846d02f20402006c46b0e7e1b8425d8745001a1f9c5c5887d0ff60b643c58e4f04990036154871f1b7621fc5a784810cda021422488d9099d002e0008005001202d4191805700aa3ffc0038003092e006c014871d007100260038003000a015400080570126090c7d4808106260024082806918aa14c42a18c3d055202344a18905012a007c0058085001a032402980511732003e1f78d550749003608c810b03ba0882005c3131ed21b2c18f82211a75002600280070002015c02a8fa901021d1c1ac800900562e6405f806b01ea028404240098002001402b8007092e014402a85f11ffe3ea40408d49187a023448282a912861d1c12186cf013601ac0a3810b01a6041c07e8219044236d443a808503c23162002c00700120074002837f01860532002c009003a0004003804f06fe030c7d48011012e002c0118593001a17c45ce800514f22664021400d818600ba005c001000a44c453c8a7d066e0302004c001000e000c370800b001e00245648a47137a29742fa800515063e040068f6f15422c6c1f680831dea039c566902b0c6623d40ce8065007a070c49b8a93024e12041d880fb0892350c1fa89d70cda133a006c00100122b240078a471f02002c52e873f000a2a0c2fa89bd000e000c24b8a9301160034225835b090e04bc47a82a903860bc45ff8c9901b60cd427881251c5100362d489bd01fa00a489a8a7110aa373c1b14009801e002c0038003000201040048013092e2f3c2c9800d173a005401940138012001c005800f00820004366871d0026112c0518015864600e2009ca43119e164c338848700562e7400a4009800e002c007804100061b840008009179e263400b8f81002600cc3168607004a00b400c8a1f1b9e298a019cfff1f022f3c4c686cf09761d1402e83131a9230f4154824b010623cc51c8a4f1b2a0d5c6908dd30e7e08640cd8db50256091c29e40138002005c7c08bcf131a1b3400380030dc2004c3168607004a00b400c83cb143e24e465e885914720cd401f4019931a006451c858b15c201ec4a580bd0fce12dc5c5808f10fa016433690870ad60b643c58a4104a6026426181cb08ae41b200ccfff0092022c00c812f006500b601b8a84804b28c45268a4f1d7a013477a8ae1159a208c2288cc503ba011a009cf81179e263436784bb0e8a01d401a80130e7e28c4527808315c223d4012819b16c5004e25d8045005a)) (q (ReplayFast.packedGroup 3 0x26fc7ff8d49187a09ec49e80511e8a31bc00940158e7e0c4c1bd891d002a018c2df900708ee0f3440184cb0492235a00ac73f06f6254c049812f0c8e0bcc0ff8a1b0dca365a009c73f06260dec7ff8d49187a09ec49e82a9123a092c04984bb0076004c03185bf200e0f343fc880311ae21e41b340138ab60bcc097400d8002001402b80550012009c7ff800b0102352461e82a91286237413d86cd000e000c04985a9092e01442f8800d0ce200ac5cc80bf07de3d841d282e100c225aa006c005000e000c24b80510002015c02a8009004e3ffc00580811a9230f415483130e7e02d404985690b0e03f4042813110f6) (ReplayFast.packedGroup 2 0x209940034001800e0004002805700aa000c00e804f06fe030c0288fa9002200c47ff806d004603a2001c00500aa000402b80070006002401386cd1ffe002c0408d49187a0aa44a1800d020a01a408a8013002a2e6405f800e8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2291382 : (runProg 6 (evenMask 217) (s2291382,get4 s2291382 0) p2291382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h112 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2291382 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2884 u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3981,Z858,Z858⟩,(R u96 Z1567 96),(R u112 Z2262 112)⟩,⟨⟨(R u7 Z292 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1019,Z4088,Z1019,Z1019⟩,Z1716,(R u112 Z2411 112)⟩,⟨⟨(R u43 Z478 43),Z3500,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u96 Z1194 96),Z1880,Z2579⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 (R u26 Z1391 26) 60),Z2049,(R (R Z2747 u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z921 u51 51),Z4005,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u96 Z1619 96),Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u112 Z3304 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z4122,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,(R u112 Z2472 112)⟩,⟨⟨(R Z526 u107 107),Z3603,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2630⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1455,(R u121 Z2100 121),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2978 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4027,Z950,Z950⟩,(R u96 Z1636 96),Z2348⟩,⟨⟨(R u1 Z382 1),Z3353,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4158,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,Z2488⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1950 70),(R u60 Z2667 60)⟩,⟨⟨Z739,Z3939,Z739,Z739⟩,(R u26 Z1487 26),Z2156,Z2787⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3198,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z983,Z4065,Z983,Z983⟩,(R u65 Z1679 65),(R u112 Z2368 112)⟩,⟨⟨(R u26 Z431 26),Z3417,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1139 71),Z1842,Z2541⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,Z1366,(R u71 Z1993 71),Z2700⟩,⟨⟨(R u1 Z808 1),Z3961,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1545,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2898,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3987,Z872,Z872⟩,Z1572,Z2276⟩,⟨⟨(R u7 Z296 7),Z3256,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z4106,Z1034,Z1034⟩,Z1721,Z2422⟩,⟨⟨Z486,Z3517,Z486,Z486⟩,Z1202,Z1886,Z2583⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2064,(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2930 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z4011,Z928,Z928⟩,(R u96 Z1623 96),(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u43 Z1751 43),(R u112 Z2476 112)⟩,⟨⟨(R Z551 u140 140),Z3610,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u121 Z1260 121),(R u6 Z1923 6),(R Z2643 u119 119)⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2117,Z2770⟩⟩,⟨⟨⟨Z161,(R u121 Z3038 121),Z161,Z161⟩,⟨Z963,Z4033,Z963,Z963⟩,Z1640,(R Z2355 u48 48)⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4164,Z1105,Z1105⟩,(R Z1824 u164 164),(R u57 Z2505 57)⟩,⟨⟨Z593,Z3670,Z593,Z593⟩,Z1322,(R u7 Z1965 7),Z2679⟩,⟨⟨(R u112 Z772 112),Z3943,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u26 Z1499 26),Z2163,Z2792⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3203,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,(R Z4071 u51 51),Z990,Z990⟩,Z1687,Z2374⟩,⟨⟨(R u26 Z440 26),Z3427,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1150 71),Z1849,Z2554⟩,⟨⟨(R Z627 u69 69),Z3813,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1371,(R Z2005 u119 119),Z2706⟩,⟨⟨(R u65 Z824 65),(R Z3967 u51 51),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,Z2223,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u90 90),Z3993,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1578,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),(R (R Z3261 u119 119) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4111,Z1041,Z1041⟩,Z1727,(R u112 Z2463 112)⟩,⟨⟨Z495,Z3524,Z495,Z495⟩,Z1216,Z1895,Z2589⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,(R u57 Z2074 57),Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z4015,Z935,Z935⟩,(R u96 Z1627 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4148,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1778,(R u112 Z2480 112)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,(R u26 Z1274 26),(R u70 Z1935 70),Z2647⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,Z2135,Z2777⟩⟩,⟨⟨⟨Z187,Z3158,Z187,Z187⟩,⟨(R Z975 u148 148),Z4039,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1650 1),(R u112 Z2359 112)⟩,⟨⟨(R u65 Z408 65),Z3384,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1120 7),Z1828,(R u121 Z2519 121)⟩,⟨⟨(R Z602 u5 5),Z3742,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1973 7),Z2686⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3949,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R u96 Z1510 96),Z2167,Z2797⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3208 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4076,Z998,Z998⟩,Z1698,(R u43 Z2394 43)⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,Z1170,Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R Z2033 u48 48),Z2719⟩,⟨⟨(R u65 Z835 65),Z3971,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1557 u32 32),(R u60 (R u43 Z2231 43) 60),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2908 u119 119),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4001,Z898,Z898⟩,(R u96 Z1615 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z310 71),(R u96 Z3294 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),(R Z4117 u51 51),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,(R u112 Z2468 112)⟩,⟨⟨Z512,Z3550,Z512,Z512⟩,(R u57 (R u26 Z1226 26) 57),(R Z1904 u69 69),Z2593⟩,⟨⟨(R u7 Z691 7),Z3911,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2081 57),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z4021,Z945,Z945⟩,(R u96 Z1632 96),Z2336⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),(R Z4153 u51 51),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1798 u107 107),(R u112 Z2484 112)⟩,⟨⟨Z574,Z3642,Z574,Z574⟩,(R u26 Z1281 26),(R u70 Z1944 70),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R (R Z2143 u58 58) u170 170),Z2783⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4044,Z979,Z979⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,(R u7 Z1127 7),Z1836,(R u121 Z2528 121)⟩,⟨⟨Z610,Z3749,Z610,Z610⟩,Z1356,(R u7 Z1978 7),(R Z2695 u124 124)⟩,⟨⟨(R u1 Z798 1),Z3955,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1522 96),(R u43 Z2183 43),Z2803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,Z1705,(R u43 Z2399 43)⟩,⟨⟨(R Z473 u90 90),Z3472,(R Z473 u90 90),(R Z473 u90 90)⟩,(R Z1189 u32 32),(R Z1874 u5 5),Z2568⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1384 60),(R u112 Z2042 112),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u26 Z847 26),Z3977,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u96 Z1563 96),Z2238,(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2885 u64 64) u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z860 26),Z3982,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u96 Z1569 96),Z2264⟩,⟨⟨(R u7 Z293 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z4089,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1717,(R u112 Z2412 112)⟩,⟨⟨Z480,Z3501,Z480,Z480⟩,Z1196,Z1881,Z2580⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1395 60),(R u112 Z2051 112),(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨(R Z924 u51 51),Z4006,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u96 Z1620 96),Z2313⟩,⟨⟨Z315,(R u96 Z3305 96),Z315,Z315⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1745,(R u112 Z2473 112)⟩,⟨⟨Z527,Z3606,Z527,Z527⟩,(R u121 Z1255 121),(R u6 Z1918 6),Z2640⟩,⟨⟨(R u7 Z701 7),Z3918,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R u121 Z2107 121),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2980 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4028,Z951,Z951⟩,(R u96 Z1637 96),(R Z2351 u48 48)⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,(R u57 Z2493 57)⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1951 70),Z2674⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3940,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u26 Z1488 26),Z2157,Z2788⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3200,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4066,Z984,Z984⟩,(R u65 Z1681 65),(R u112 Z2369 112)⟩,⟨⟨(R u26 Z433 26),Z3422,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1142 71),Z1846,Z2547⟩,⟨⟨Z619,Z3769,Z619,Z619⟩,Z1368,(R u71 Z1997 71),Z2701⟩,⟨⟨(R u1 Z811 1),Z3962,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1546,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2899,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3988,Z875,Z875⟩,Z1573,Z2280⟩,⟨⟨(R u7 Z297 7),(R (R Z3258 u119 119) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,(R Z4107 u51 51),Z1035,Z1035⟩,Z1722,Z2424⟩,⟨⟨(R u43 Z487 43),Z3519,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u96 Z1204 96),Z1889,Z2584⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R u57 (R u43 Z2067 43) 57),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2932 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z4012,Z929,Z929⟩,(R u96 Z1624 96),(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4138,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1769 u51 51),(R u112 Z2477 112)⟩,⟨⟨(R Z552 u140 140),Z3611,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u121 Z1261 121),(R u6 Z1924 6),Z2644⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,Z2122,Z2771⟩⟩,⟨⟨⟨Z162,(R u121 Z3040 121),Z162,Z162⟩,⟨(R Z972 u148 148),Z4034,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1644 1),(R u112 Z2356 112)⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4167,Z1110,Z1110⟩,(R Z1825 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,Z1328,(R u7 Z1967 7),Z2680⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3944,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R u26 Z1500 26),Z2164,Z2793⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3205 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z4072,Z991,Z991⟩,Z1693,Z2380⟩,⟨⟨Z443,Z3441,Z443,Z443⟩,(R u71 Z1153 71),Z1850,Z2557⟩,⟨⟨(R Z628 u69 69),Z3816,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1372,Z2011,Z2707⟩,⟨⟨(R u65 Z826 65),(R Z3968 u51 51),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1552,(R u43 Z2225 43),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2904,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z895 u90 90),Z3994,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1579,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),(R (R Z3263 u119 119) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z4112,Z1043,Z1043⟩,Z1730,(R u112 Z2464 112)⟩,⟨⟨Z501,Z3545,Z501,Z501⟩,(R u57 (R u26 Z1220 26) 57),(R Z1900 u69 69),Z2590⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R u57 (R u43 Z2076 43) 57),Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2937 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z4017,Z937,Z937⟩,(R u96 Z1628 96),Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3323,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4149,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,(R u112 Z2481 112)⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,(R u26 Z1275 26),(R u70 Z1938 70),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R (R Z2138 u58 58) u170 170),Z2780⟩⟩,⟨⟨⟨Z188,Z3178,Z188,Z188⟩,⟨(R Z976 u148 148),Z4041,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨(R u65 Z409 65),Z3385,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1122 7),Z1831,(R u121 Z2522 121)⟩,⟨⟨(R Z604 u5 5),Z3743,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1974 7),Z2689⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3950,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,(R u96 Z1511 96),Z2168,Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3209 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4078,Z999,Z999⟩,Z1699,(R u43 Z2395 43)⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,Z1176,Z1863,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u26 Z1377 26),(R Z2035 u48 48),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z837 65),Z3972,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1558 u32 32),(R u43 Z2232 43),Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2909 u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4002,Z899,Z899⟩,(R u96 Z1616 96),Z2303⟩,⟨⟨(R u71 Z311 71),(R u112 Z3298 112),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,(R u112 Z2469 112)⟩,⟨⟨(R Z522 u107 107),Z3598,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1229 57),Z1905,Z2623⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2083 57),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4023,Z947,Z947⟩,(R u96 Z1633 96),Z2337⟩,⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),(R Z4154 u51 51),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R u112 Z2485 112)⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,(R u26 Z1283 26),(R u70 Z1946 70),Z2663⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2145,Z2784⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4046,Z980,Z980⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨(R u26 Z424 26),Z3412,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1129 7),Z1837,(R u121 Z2529 121)⟩,⟨⟨Z612,Z3752,Z612,Z612⟩,Z1357,(R Z1979 u167 167),(R Z2697 u124 124)⟩,⟨⟨(R u1 Z800 1),Z3956,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1523 96),(R u43 Z2185 43),Z2804⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,(R Z4084 u51 51),Z1003,Z1003⟩,Z1707,(R u43 Z2401 43)⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,Z1190,(R Z1875 u5 5),Z2570⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1385 60),Z2043,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z849,Z3978,Z849,Z849⟩,(R u96 Z1564 96),(R u60 Z2239 60),(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2896,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z863 26),Z3985,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u96 Z1570 96),(R u112 Z2267 112)⟩,⟨⟨(R u7 Z294 7),Z3244,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z4102,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1718,(R u112 Z2416 112)⟩,⟨⟨(R u43 Z481 43),Z3505,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u96 Z1198 96),Z1883,Z2581⟩,⟨⟨(R u70 Z667 70),Z3899,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1406 96),(R u112 Z2054 112),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z4007,Z925,Z925⟩,(R u96 Z1621 96),Z2315⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u112 (R u96 Z3306 96) 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4134 u51 51),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,(R u112 Z2474 112)⟩,⟨⟨Z529,Z3608,Z529,Z529⟩,(R u121 Z1257 121),(R u6 Z1920 6),(R Z2641 u119 119)⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1459,(R u121 Z2109 121),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2998 u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4030,Z952,Z952⟩,(R u96 Z1638 96),(R Z2352 u48 48)⟩,⟨⟨(R u1 Z386 1),Z3373,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4161,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1820 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1952,Z2676⟩,⟨⟨(R u112 Z769 112),Z3941,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1490,Z2160,Z2790⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3201,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4068,Z986,Z986⟩,(R u65 Z1682 65),(R u112 Z2371 112)⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,(R u71 Z1144 71),Z1847,Z2548⟩,⟨⟨Z622,Z3773,Z622,Z622⟩,Z1369,(R u71 Z1999 71),Z2703⟩,⟨⟨(R Z814 u145 145),Z3965,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1547,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3991,Z878,Z878⟩,Z1575,Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3259 u119 119) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4108,Z1037,Z1037⟩,Z1724,(R Z2434 u107 107)⟩,⟨⟨(R u43 Z490 43),Z3521,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u96 Z1207 96),Z1890,Z2586⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1425 u90 90) u124 124),(R u57 Z2070 57),Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2933 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z4013,Z931,Z931⟩,(R u96 Z1625 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4139,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,(R u112 Z2478 112)⟩,⟨⟨(R Z553 u140 140),Z3613,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1263 u90 90),(R u6 Z1925 6),(R Z2645 u119 119)⟩,⟨⟨(R u71 Z717 71),(R Z3927 u51 51),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2124,Z2775⟩⟩,⟨⟨⟨Z163,(R (R Z3050 u107 107) u124 124),Z163,Z163⟩,⟨(R Z973 u148 148),Z4036,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1647 1),(R u112 Z2357 112)⟩,⟨⟨(R u65 Z402 65),Z3380,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),Z1826,(R Z2511 u51 51)⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,Z1334,(R u7 Z1968 7),Z2683⟩,⟨⟨(R u96 Z777 96),Z3945,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1505 u32 32),Z2165,Z2794⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3206 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z4073,Z992,Z992⟩,Z1695,Z2382⟩,⟨⟨Z448,Z3443,Z448,Z448⟩,(R Z1158 u119 119),Z1851,Z2560⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,Z1373,Z2017,Z2710⟩,⟨⟨(R u65 Z830 65),Z3969,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1553,(R u60 (R u43 Z2226 43) 60),(R Z2829 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2906 u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u90 90),Z3997,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1586,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3292,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z4114,Z1045,Z1045⟩,Z1731,(R u112 Z2466 112)⟩,⟨⟨Z503,Z3546,Z503,Z503⟩,(R u57 (R u26 Z1223 26) 57),(R Z1901 u69 69),Z2591⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,Z1439,(R u57 (R u43 Z2078 43) 57),Z2758⟩⟩,⟨⟨⟨Z88,(R u121 Z2938 121),Z88,Z88⟩,⟨Z939,Z4018,Z939,Z939⟩,(R u96 Z1629 96),Z2334⟩,⟨⟨Z368,Z3325,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1794 u107 107),(R u112 Z2482 112)⟩,⟨⟨Z560,Z3637,Z560,Z560⟩,(R u26 Z1277 26),(R u70 Z1940 70),Z2660⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R (R Z2140 u58 58) u170 170),Z2781⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z189,Z189⟩,⟨(R Z977 u148 148),(R Z4042 u51 51),(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),Z1832,(R u121 Z2523 121)⟩,⟨⟨Z607,Z3745,Z607,Z607⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1976 7),Z2692⟩,⟨⟨Z792,Z3951,Z792,Z792⟩,Z1516,Z2169,Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3210,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4079,Z1000,Z1000⟩,Z1701,Z2396⟩,⟨⟨(R Z468 u90 90),Z3470,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1184 u32 32),Z1866,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1378 26),Z2038,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z840,Z3975,Z840,Z840⟩,(R u96 Z1561 96),(R u60 (R u43 Z2233 43) 60),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2910 u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,(R Z4003 u51 51),Z900,Z900⟩,(R u96 Z1617 96),Z2304⟩,⟨⟨(R u71 Z312 71),(R u96 Z3299 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4119,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,(R u112 Z2470 112)⟩,⟨⟨(R Z524 u107 107),Z3599,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2628⟩,⟨⟨(R u7 Z695 7),Z3915,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2096 121),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u121 Z2945 121) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z4025,Z948,Z948⟩,(R u96 Z1634 96),Z2339⟩,⟨⟨(R u1 Z377 1),Z3351,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),(R Z4156 u51 51),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R u112 Z2486 112)⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,(R u26 Z1286 26),(R u70 Z1947 70),(R u60 Z2664 60)⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2154,Z2785⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4047,Z981,Z981⟩,(R u65 Z1673 65),(R u112 Z2366 112)⟩,⟨⟨Z425,Z3413,Z425,Z425⟩,(R u7 Z1130 7),Z1839,(R u121 Z2531 121)⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,Z1360,(R u71 Z1988 71),(R Z2698 u124 124)⟩,⟨⟨(R u1 Z802 1),Z3957,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1532 u90 90),(R u43 Z2188 43),Z2805⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,Z1710,(R Z2406 u48 48)⟩,⟨⟨Z475,Z3495,Z475,Z475⟩,(R u96 Z1191 96),(R Z1878 u5 5),Z2573⟩,⟨⟨(R u6 Z651 6),Z3895,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1389 26),(R u112 Z2045 112),Z2736⟩,⟨⟨(R u26 Z854 26),Z3979,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u96 Z1565 96),(R u60 Z2243 60),(R Z2882 u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2897,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3986,Z868,Z868⟩,Z1571,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u7 Z295 7),Z3247,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4104,Z1032,Z1032⟩,Z1720,(R u112 Z2418 112)⟩,⟨⟨(R u43 Z484 43),Z3506,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u96 Z1200 96),Z1884,Z2582⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1407 96),Z2060,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z4008,Z926,Z926⟩,(R u96 Z1622 96),Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u112 (R u96 Z3310 96) 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4135,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u43 Z1748 43),(R u112 Z2475 112)⟩,⟨⟨(R Z550 u140 140),Z3609,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u121 Z1258 121),(R u6 Z1921 6),(R Z2642 u119 119)⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,(R Z2112 u107 107),Z2768⟩⟩,⟨⟨⟨Z141,(R u121 Z3036 121),Z141,Z141⟩,⟨Z957,Z4031,Z957,Z957⟩,(R u96 Z1639 96),(R Z2353 u48 48)⟩,⟨⟨(R Z391 u137 137),Z3375,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1103 70),Z4163,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1823 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z590,Z3668,Z590,Z590⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1958,Z2677⟩,⟨⟨(R u96 Z771 96),Z3942,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1491,Z2161,Z2791⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3202,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z4070,Z987,Z987⟩,(R u65 Z1684 65),Z2372⟩,⟨⟨(R u26 Z437 26),Z3425,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1148 71),Z1848,Z2551⟩,⟨⟨Z625,Z3774,Z625,Z625⟩,Z1370,(R u71 Z2002 71),Z2704⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R (R (R u43 Z2196 43) u59 59) u171 171),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2902,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3992,Z884,Z884⟩,Z1576,Z2287⟩,⟨⟨(R u71 Z301 71),(R Z3260 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,Z1725,(R u112 Z2462 112)⟩,⟨⟨(R u43 Z493 43),Z3522,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1212,Z1892,Z2588⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R u57 Z2072 57),Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2934 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z4014,Z933,Z933⟩,(R u96 Z1626 96),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),(R Z4147 u51 51),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,(R u112 Z2479 112)⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,(R u26 Z1270 26),(R Z1926 u166 166),(R Z2646 u119 119)⟩,⟨⟨(R u71 Z720 71),(R Z3928 u51 51),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2126,Z2776⟩⟩,⟨⟨⟨Z164,(R u60 Z3072 60),Z164,Z164⟩,⟨(R Z974 u148 148),Z4037,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1649 1),(R u112 Z2358 112)⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),Z1827,(R u121 Z2516 121)⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1971 7),Z2685⟩,⟨⟨(R u112 Z778 112),Z3946,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u96 Z1509 96),Z2166,Z2796⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3207 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z4075,Z995,Z995⟩,Z1696,(R u43 Z2393 43)⟩,⟨⟨Z451,Z3445,Z451,Z451⟩,Z1163,Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3818,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1374,Z2023,Z2712⟩,⟨⟨(R u65 Z832 65),Z3970,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1555 u32 32),(R u43 Z2227 43),(R Z2832 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2907 u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u90 90),Z3998,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1614 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),(R u112 Z3293 112),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z4116,Z1048,Z1048⟩,Z1733,(R u112 Z2467 112)⟩,⟨⟨Z506,Z3547,Z506,Z506⟩,(R u57 (R u26 Z1225 26) 57),(R Z1902 u69 69),Z2592⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1440,(R u57 (R u43 Z2080 43) 57),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4020,Z942,Z942⟩,(R u96 Z1630 96),Z2335⟩,⟨⟨(R u1 Z370 1),Z3326,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4152,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1796 u107 107),(R u112 Z2483 112)⟩,⟨⟨Z572,Z3641,Z572,Z572⟩,(R u26 Z1280 26),(R u70 Z1941 70),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R Z2141 u58 58) u170 170),Z2782⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z190,Z190⟩,⟨Z978,Z4043,Z978,Z978⟩,(R u1 Z1658 1),Z2362⟩,⟨⟨Z417,Z3388,Z417,Z417⟩,(R u7 Z1126 7),Z1835,(R u121 Z2525 121)⟩,⟨⟨Z609,Z3746,Z609,Z609⟩,Z1350,(R u7 Z1977 7),(R Z2694 u124 124)⟩,⟨⟨(R u1 Z795 1),Z3952,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R u43 Z2177 43),Z2802⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4081,Z1001,Z1001⟩,Z1704,Z2398⟩,⟨⟨(R Z472 u90 90),Z3471,(R Z472 u90 90),(R Z472 u90 90)⟩,(R Z1187 u32 32),Z1869,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 (R u26 Z1379 26) 60),(R u112 Z2039 112),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z845,Z3976,Z845,Z845⟩,(R u96 Z1562 96),(R u60 Z2237 60),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,(R Z4004 u51 51),Z903,Z903⟩,(R u96 Z1618 96),Z2306⟩,⟨⟨(R u71 Z313 71),(R u112 (R u96 Z3300 96) 112),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4121,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1743,(R u112 Z2471 112)⟩,⟨⟨(R Z525 u107 107),Z3602,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 Z1232 57),(R u6 Z1914 6),Z2629⟩,⟨⟨(R u7 Z697 7),Z3916,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2098 121),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2977 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,(R Z4026 u51 51),Z949,Z949⟩,(R u96 Z1635 96),Z2346⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),(R Z4157 u51 51),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,(R u112 Z2487 112)⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1949 70),(R u60 Z2665 60)⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,(R u26 Z1486 26),Z2155,Z2786⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3197,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z982,Z4063,Z982,Z982⟩,(R u65 Z1676 65),(R u112 Z2367 112)⟩,⟨⟨(R u26 Z427 26),Z3415,(R u26 Z427 26),(R u26 Z427 26)⟩,(R Z1132 u151 151),Z1841,(R u121 Z2532 121)⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,Z1365,(R u71 Z1991 71),(R Z2699 u124 124)⟩,⟨⟨(R u1 Z804 1),Z3958,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2808⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1008,Z4086,Z1008,Z1008⟩,Z1715,(R u112 Z2410 112)⟩,⟨⟨Z477,Z3498,Z477,Z477⟩,Z1193,Z1879,Z2578⟩,⟨⟨(R u6 Z653 6),Z3896,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 (R u26 Z1390 26) 60),(R u112 Z2048 112),Z2745⟩,⟨⟨(R u26 Z856 26),Z3980,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u96 Z1566 96),(R u112 Z2260 112),(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2291382 ok2291382)
