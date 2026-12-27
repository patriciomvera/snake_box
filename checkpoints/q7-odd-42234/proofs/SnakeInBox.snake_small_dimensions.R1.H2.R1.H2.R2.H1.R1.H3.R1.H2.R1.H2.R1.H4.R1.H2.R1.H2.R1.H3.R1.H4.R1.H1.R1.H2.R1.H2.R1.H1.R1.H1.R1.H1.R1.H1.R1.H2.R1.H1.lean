import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1832177 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 35737416605737) (lf 7315497035) (lf 61030076801099)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487979) (lf 1531274456545656852) (lf 16040960177)) (node (node (lf 3422904355) (lf 123159932829786) (lf 3422904355) (lf 3422904355)) (lf 69823216672799) (lf 139103053766813) (lf 3293453)) (node (lf 32438747504683) (lf 125907571876035) (lf 6778806339) (lf 3375425))) (node (node (node (lf 148439304618014) (lf 3391869) (lf 148439304618014) (lf 148439304618014)) (lf 3959840787) (lf 15906611405) (lf 59930565189677)) (node (node (lf 6241624093) (lf 128655075131446) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 119311441649815) (lf 1900760)) (node (node (lf 99517145063587) (lf 138553901154406) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 69825498701903) (lf 3227927)) (node (lf 129205167022243) (lf 56630687948871) (lf 129757943210180) (lf 3244363))) (node (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 101167217803412) (lf 14966972619) (lf 16980484301)) (node (node (lf 6375612447) (lf 117660629778496) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 1794139) (lf 2089087)) (node (lf 30239724216359) (lf 106115691389105) (lf 140202833862815) (lf 3457321)) (node (lf 12684992683) (lf 99135754527523827993837576) (lf 130857454854342) (lf 3490135))) (node (node (node (lf 1252030385236402194) (lf 109962437656616) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1515577) (lf 1008921229322191048) (lf 16040943791)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697948) (lf 68725718605909) (lf 3219847)) (node (lf 1035927981531652258) (lf 6644392003) (lf 12986944728738600452128) (lf 3359031)) (node (lf 7449468967) (lf 58829979623499) (lf 15638257833) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 6241755205) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 128654940913716) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 1761367) (lf 15906709681)) (node (node (lf 11476967587) (lf 138553095848026) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 139103053717709) (lf 3244303)) (node (lf 58827831894059) (lf 125908377247941) (lf 6913024035) (lf 3547567))) (node (node (node (lf 13825851550) (lf 3506557) (lf 13825851550) (lf 13825851550)) (lf 33538661834773) (lf 5436465223) (lf 68726792429613)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 1777753) (lf 15571026104)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548574) (lf 52232909938719) (lf 3244315)) (node (lf 1417261) (lf 127007486173379) (lf 1062977070777794724) (lf 3211601))) (node (node (node (lf 46732801122323) (lf 1753174) (lf 46732801122323) (lf 46732801122323)) (lf 34638307680279) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 1558296054712582170) (lf 1720444884026638398)) (node (lf 56628540203047) (lf 106115557171361) (lf 140202699612319) (lf 3260715)) (node (lf 15906250925) (lf 119311039013063) (lf 130857387475110) (lf 3490139))) (node (node (node (lf 118209782210711) (lf 123156577386536) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542185) (lf 1745043) (lf 17114718415)) (node (node (lf 1297071879269629980) (lf 125358553464916) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1564735) (lf 68725987057749) (lf 3350935)) (node (lf 89464347826477860678582308) (lf 1630403) (lf 123710025113761) (lf 3506487)) (node (lf 11879702695) (lf 12175328513094859710530) (lf 15638241481) (lf 3359079)))) (node (node (node (node (lf 1376393) (lf 3473779) (lf 1376393) (lf 1376393)) (lf 3691421747) (lf 13758980293) (lf 130857723322570)) (node (node (lf 1946378261) (lf 105565330604086) (lf 1946378261) (lf 1946378261)) (lf 104466222637210) (lf 1540282755513507862) (lf 130857723297968)) (node (node (lf 29139809902627) (lf 128657893703776) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 9298167940976811344028) (lf 3424531)) (node (lf 102816082665643) (lf 1630279) (lf 59930162520133) (lf 3227975))) (node (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 11363446580124630417428) (lf 7449731147) (lf 15906726093)) (node (node (lf 12684861589) (lf 123157785346106) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 53332287332425) (lf 208915598639164)) (node (lf 810742502202319010) (lf 1581121) (lf 105784551419033653416149022) (lf 3277089)) (node (lf 3288703013) (lf 1035941177416278210) (lf 61029808365639) (lf 3424597))) (node (node (node (lf 1243039680132513813) (lf 1884262) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 11437233557518980268054) (lf 53331750395977) (lf 69826438324303)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 14832853147) (lf 17114710238)) (node (lf 100617059360931) (lf 869299194305052832) (lf 8265145767599913156766) (lf 3227955)) (node (lf 8707709976289488486564) (lf 128107668906181) (lf 57731273269289) (lf 3342687))) (node (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 12953526455) (lf 1794243) (lf 131407411994799)) (node (node (lf 123156108132508) (lf 139652204838996) (lf 123156108132508) (lf 123156108132508)) (lf 69823350956091) (lf 68725718556749) (lf 3514795)) (node (lf 101716705222821) (lf 55530236715075) (lf 1013431976714764496) (lf 3440955)) (node (lf 12819226795) (lf 129207314768067) (lf 128108474212521) (lf 3506535)))) (node (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (lf 3959873587) (lf 14832771277) (lf 130857655943338)) (node (node (lf 4093911069) (lf 119858981978166) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 14564384967) (lf 129757943038128)) (node (node (lf 55528357437477) (lf 128658162139236) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 53332690034775) (lf 3277077)) (node (lf 129205167038635) (lf 56630151028807) (lf 13134568226422340206628) (lf 3457353))) (node (node (node (lf 10109040946669330530323) (lf 3539327) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103916265447573) (lf 14027448519) (lf 139104127639725)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 95509714830349899919622172) (lf 15101272277) (lf 16980476124)) (node (lf 1368103) (lf 11806208975238779568160) (lf 123710025162959) (lf 3162407)) (node (lf 7315365933) (lf 44535120453701) (lf 13208337187768711561254) (lf 3359063))) (node (node (node (lf 116560313360530) (lf 98967321215016) (lf 116560313360530) (lf 116560313360530)) (lf 104465954168998) (lf 15101206735) (lf 13503516619794991923246)) (node (node (lf 14966579355) (lf 125357748158536) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 53332555817045) (lf 140203706269886)) (node (lf 819750800968704162) (lf 5033730115) (lf 1843297) (lf 3424565)) (node (lf 7449485359) (lf 8560262138234951729288) (lf 128108608659657) (lf 3490145))) (node (node (node (lf 50031738707987) (lf 105565196386356) (lf 50031738707987) (lf 50031738707987)) (lf 12953526441) (lf 51132995510293) (lf 140203773452463)) (node (node (lf 2885984291) (lf 126458199326806) (lf 2885984291) (lf 2885984291)) (lf 69823216705591) (lf 123709890977997) (lf 3178765)) (node (lf 8560118005452542083208) (lf 55530505183301) (lf 1013431976446263456) (lf 3309885)) (node (lf 16040583343) (lf 1679437) (lf 1925227) (lf 3441003))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 11879702701) (lf 5436448837) (lf 61030076801067)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 14564368581) (lf 16040927441)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 96111964126363120197550110) (lf 123709890928797) (lf 3326221)) (node (lf 58826892337187) (lf 125908377182403) (lf 6778806307) (lf 3408193))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 92484965266054652776169490) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 10805813403) (lf 138550679928886) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 14967038103) (lf 1900728)) (node (node (lf 125905424130211) (lf 139653412798566) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833759) (lf 69825498701855) (lf 3277079)) (node (lf 837765199746654370) (lf 12027736546106405347394) (lf 129757943210148) (lf 3260747))) (node (node (node (lf 1237139) (lf 1572928) (lf 1237139) (lf 1237139)) (lf 103366241058964) (lf 16040714443) (lf 16980484269)) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 52232909840411) (lf 210015244632158)) (node (lf 56628003282983) (lf 106115691389089) (lf 140202699612375) (lf 3522857)) (node (lf 15906218155) (lf 99135754527527676485877768) (lf 130857454854310) (lf 3359067))) (node (node (node (lf 1252047977422446610) (lf 116559507521576) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 35737953558581) (lf 1761493) (lf 17114718439)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 68725718605901) (lf 3227907)) (node (lf 1384489) (lf 13356277955) (lf 12986944728738332016672) (lf 3408183)) (node (lf 7449600047) (lf 58829979639883) (lf 15638257865) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 12953460909) (lf 7315497029) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 52232641372183) (lf 15906513073)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 139103053717661) (lf 3260687)) (node (lf 58827831861283) (lf 954875284611965122) (lf 7181459523) (lf 3178821))) (node (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 6376005711) (lf 13429720636300764741676)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 53332287348821) (lf 2072701)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 69825364451359) (lf 3277083)) (node (lf 3288703019) (lf 127008023044291) (lf 1892455) (lf 3342673))) (node (node (node (lf 46732801187861) (lf 1785946) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 6375596055) (lf 128655746220096) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 1558297154224209946) (lf 1720444884026638398)) (node (lf 10847144907794660253730) (lf 106115288670369) (lf 140202699579599) (lf 3309867)) (node (lf 12684992677) (lf 128107132035271) (lf 1908841) (lf 3277149))) (node (node (node (lf 100066162565266) (lf 125355600674856) (lf 100066162565266) (lf 100066162565266)) (lf 106115288719541) (lf 1794263) (lf 17114718383)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 53332555767837) (lf 3416479)) (node (lf 89464347826474012186542088) (lf 1663171) (lf 123709890961617) (lf 3522871)) (node (lf 12819243183) (lf 120410416455883) (lf 15638241449) (lf 3408231)))) (node (node (node (node (lf 1638537) (lf 3506547) (lf 1638537) (lf 1638537)) (lf 3959857203) (lf 14832738507) (lf 130857723322538)) (node (node (lf 4093878299) (lf 109963377180726) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 1540279456911376406) (lf 1071986469257216176)) (node (node (lf 55528088969251) (lf 138553498501216) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 9298154428528259072156) (lf 3178773)) (node (lf 129204361732267) (lf 47833655337027) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 7449731143) (lf 15906726061)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 14564384981) (lf 1711436585126035516)) (node (lf 1026915284316102818) (lf 35738356260913) (lf 123710025195727) (lf 3457315)) (node (lf 4094042157) (lf 1035945575462789314) (lf 61029808365607) (lf 3473749))) (node (node (node (lf 117110136283283) (lf 1917034) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091751) (lf 1513254010252525640) (lf 69826438324271)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 14967070923) (lf 17114710206)) (node (lf 127005338427555) (lf 869299194036617376) (lf 9371954918371161194654) (lf 3277107)) (node (lf 1433647) (lf 119311039013001) (lf 57731139051561) (lf 3375457))) (node (node (node (lf 50029725442067) (lf 139649252048936) (lf 50029725442067) (lf 50029725442067)) (lf 12416639145) (lf 1794195) (lf 140203773485263)) (node (node (lf 123158188531868) (lf 119861129461846) (lf 123158188531868) (lf 123158188531868)) (lf 69823350956087) (lf 68725718556701) (lf 3547567)) (node (lf 128105521160357) (lf 46734412128323) (lf 8302034753247350751392) (lf 3522875)) (node (lf 16040452267) (lf 981897982156300482) (lf 1908937) (lf 3539303)))) (node (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 3691405347) (lf 15906513101) (lf 1941613)) (node (node (lf 6241394717) (lf 123157516910646) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 14564384919) (lf 811059)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 69825498701915) (lf 3326229)) (node (lf 102816082649251) (lf 56630687899719) (lf 13134550210374361710628) (lf 3490121))) (node (node (node (lf 10134659219) (lf 1376296) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 14966989007) (lf 16980484325)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (lf 95509714816837451367415836) (lf 14564368585) (lf 16980476092)) (node (lf 25841275035683) (lf 106115691421881) (lf 140202833862871) (lf 3227943)) (node (lf 90673421238059478307651620) (lf 48933166964805) (lf 13208364209916567142438) (lf 3408215))) (node (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 14027432137) (lf 16040943847)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 53332555817037) (lf 3162371)) (node (lf 1035923583082487970) (lf 6644342851) (lf 53332690018337) (lf 3473717)) (node (lf 3154468903) (lf 8560262142083443769480) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 10404224882845128286226) (lf 109963242962996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864792845495992488) (lf 1531274456747122756) (lf 9372022478413690945710)) (node (node (lf 6644080675) (lf 128657222615126) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 139103322218715) (lf 3195149)) (node (lf 8560118009301034123400) (lf 55531042054213) (lf 1013430876934635680) (lf 3162431)) (node (lf 8781505959783715651750) (lf 5436448843) (lf 61030211084331) (lf 3457387))))) (node (node (node (node (node (lf 141841429446674) (lf 3309935) (lf 141841429446674) (lf 141841429446674)) (lf 11879702697) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 121510599237829) (lf 16040927409)) (node (node (lf 87650737709102135901454371) (lf 126458467762266) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405495) (lf 139103322218701) (lf 3162383)) (node (lf 58827831877675) (lf 125907840344261) (lf 7181492323) (lf 3440961))) (node (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 1695823) (lf 68726792478765)) (node (node (lf 10537361557) (lf 139650191573046) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 122609976533143) (lf 1769656)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 7084410014100092207262) (lf 52232909938767) (lf 3293463)) (node (lf 1053937981860438178) (lf 127007083520195) (lf 127558718357668) (lf 3342667))) (node (node (node (lf 1269907) (lf 1638472) (lf 1269907) (lf 1269907)) (lf 1499191) (lf 14966972615) (lf 139104127590605)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 1558297154291458122) (lf 210015244632126)) (node (lf 56628540153895) (lf 106115691323553) (lf 122610245099679) (lf 3162411)) (node (lf 11879686309) (lf 119310502125765) (lf 127558852591782) (lf 3391835))) (node (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813353) (lf 1794261) (lf 16040911055)) (node (node (lf 53330676293663) (lf 119860995244116) (lf 53330676293663) (lf 53330676293663)) (lf 9298010295745849426076) (lf 68725718605853) (lf 3260675)) (node (lf 26940786663461) (lf 13624713411) (lf 123710025179345) (lf 3424567)) (node (lf 91277957943850287122169894) (lf 58829979607107) (lf 15638257833) (lf 3506533)))) (node (node (node (node (lf 13020446866) (lf 3391859) (lf 13020446866) (lf 13020446866)) (lf 12953460905) (lf 7315628109) (lf 131407546245291)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 1540282755513507910) (lf 15638077617)) (node (node (lf 93469629776035) (lf 125359358771296) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 9298167940976811344076) (lf 3293455)) (node (lf 10994520702001000833058) (lf 1026937276696404162) (lf 7181459491) (lf 3342661))) (node (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782372) (lf 7449747535) (lf 15906726117)) (node (node (lf 12684894365) (lf 117660227125306) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 48934106603593) (lf 208915598770268)) (node (lf 125906229469349) (lf 9371810785588483047582) (lf 69825364418639) (lf 3178785)) (node (lf 3020251173) (lf 127008023109831) (lf 61029942616135) (lf 3375445))) (node (node (node (lf 1243022086335799314) (lf 1835104) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 11437260579666835947558) (lf 1712209) (lf 69826438324327)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 122610379350219) (lf 1720444884026638398)) (node (lf 127004935774371) (lf 869299194305118384) (lf 140202699579551) (lf 3457325)) (node (lf 15906218149) (lf 119310502125705) (lf 57731273498697) (lf 3342685))) (node (node (node (lf 117658348609682) (lf 126455112319016) (lf 117658348609682) (lf 117658348609682)) (lf 101717107974313) (lf 1761475) (lf 140203773485287)) (node (node (lf 123708011454621) (lf 128657088397396) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 68725987057741) (lf 3449251)) (node (lf 101716168335525) (lf 1613893) (lf 123709890961569) (lf 3359035)) (node (lf 16040468655) (lf 129207314784459) (lf 15638241481) (lf 3424615)))) (node (node (node (node (lf 630813) (lf 3539315) (lf 630813) (lf 630813)) (lf 3557187619) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 116560447045686) (lf 6241361947) (lf 6241361947)) (lf 103366643761306) (lf 12617996333166656798742) (lf 130857723101360)) (node (node (lf 55528894275619) (lf 139653010145376) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 9298167940976408625308) (lf 3195157)) (node (lf 102815948431523) (lf 56629748359235) (lf 55531981545509) (lf 3408201))) (node (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (lf 11363464596172608667668) (lf 7449862223) (lf 139104127639781)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 15101272279) (lf 1711436585126035516)) (node (lf 1026919682631049378) (lf 35738356260897) (lf 140202833862875) (lf 3522851)) (node (lf 7315267629) (lf 1035945575865442498) (lf 13208364209916567371846) (lf 3490133))) (node (node (node (lf 117110136348821) (lf 2064508) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091735) (lf 1513262256791076940) (lf 69826438291535)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 999920078253801626) (lf 17114579134)) (node (lf 127005875298467) (lf 869298094524989600) (lf 9371954918370892693662) (lf 3375413)) (node (lf 3288719403) (lf 8560262142083443769540) (lf 15638257893) (lf 3408225))) (node (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 12953526453) (lf 981902380739608722) (lf 140203773485231)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 105180088500219139439820828) (lf 3383707)) (node (lf 101716705222793) (lf 55531042021443) (lf 1013431976714764448) (lf 3178813)) (node (lf 12819226791) (lf 1053955576194228418) (lf 1908905) (lf 3359083)))) (node (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (lf 3691405331) (lf 14832738501) (lf 68726792478821)) (node (node (lf 4093878293) (lf 125356540198966) (lf 4093878293) (lf 4093878293)) (lf 35738222026797) (lf 122610110881991) (lf 24831082546)) (node (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 69825498701911) (lf 3162391)) (node (lf 129204361715875) (lf 47834057990211) (lf 13134568224772871192612) (lf 3162443))) (node (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 103366442524836) (lf 16040730831) (lf 15906676941)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 15101272265) (lf 16980345020)) (node (lf 30239321546787) (lf 106115691421873) (lf 123710025162911) (lf 3309863)) (node (lf 11879686315) (lf 40136939708425) (lf 13208364209366475784230) (lf 3424599))) (node (node (node (lf 47832446984211) (lf 102265856147496) (lf 47832446984211) (lf 47832446984211)) (lf 101167352037526) (lf 15101206733) (lf 17114718443)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 68725987057755) (lf 3187075)) (node (lf 1035927981128999074) (lf 5033746499) (lf 12986944728738600517712) (lf 3506485)) (node (lf 7449468971) (lf 8560262142083443753096) (lf 1908967) (lf 3375461))) (node (node (node (lf 10404368998033204142098) (lf 116560312827956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 1531274456747122708) (lf 16040960233)) (node (node (lf 2886000675) (lf 138552827412566) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 123709890977949) (lf 3244301)) (node (lf 8560118009301034107016) (lf 55531042086981) (lf 6913040483) (lf 3277119)) (node (lf 1450033) (lf 5167996997) (lf 59930565173323) (lf 3195245))))) (node (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 12953460911) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 15906709713)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 139103322218653) (lf 3211535)) (node (lf 58827026554915) (lf 125908377215173) (lf 6913024067) (lf 3522881))) (node (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (lf 33538661834789) (lf 5436465227) (lf 68726792429645)) (node (node (lf 12684861595) (lf 105565599039546) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 999917878962077846) (lf 15571026104)) (node (node (lf 125906229436579) (lf 139653681234026) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751548590) (lf 69825364451415) (lf 3195163)) (node (lf 1053944579064430763) (lf 127007486189767) (lf 129757741613220) (lf 3178833))) (node (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 34638441930775) (lf 16040714439) (lf 139104127590573)) (node (node (lf 6375596059) (lf 125357211287616) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 1558297154291458074) (lf 210015244501054)) (node (lf 56628540137507) (lf 106115557171377) (lf 140202699612367) (lf 3244331)) (node (lf 12685025453) (lf 110514274869385) (lf 1071984270166769830) (lf 3440987))) (node (node (node (lf 118209782145171) (lf 119858042454056) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558569) (lf 1745091) (lf 16040911023)) (node (node (lf 53330676293661) (lf 123159530176596) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 53332555767885) (lf 3326211)) (node (lf 22542605918217) (lf 13624729795) (lf 123710025179297) (lf 3473719)) (node (lf 11879702699) (lf 12175256455500821782594) (lf 1908965) (lf 3539301)))) (node (node (node (node (lf 17717067785) (lf 3424627) (lf 17717067785) (lf 17717067785)) (lf 864788446912544936) (lf 14027432139) (lf 130307900137643)) (node (node (lf 2214830107) (lf 102266795671606) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 12617996333166656798742) (lf 130857723298000)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 8265136760400524181660) (lf 3326223)) (node (lf 10994736874783114616866) (lf 1026937276964839618) (lf 1876069) (lf 3162439))) (node (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782356) (lf 5302214727) (lf 16980484331)) (node (node (lf 14832378013) (lf 119859250413626) (lf 14832378013) (lf 14832378013)) (lf 68723839311917) (lf 53332287348809) (lf 208915598770236)) (node (lf 125906229502117) (lf 9371806279240076607646) (lf 69825364418591) (lf 3211553)) (node (lf 7315234859) (lf 963883583378350274) (lf 61029942616103) (lf 3391829))) (node (node (node (lf 1243039678521843730) (lf 1867876) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 11437260579666835947542) (lf 53331750412361) (lf 61030076833839)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 14832853195) (lf 140203773386943)) (node (lf 127005875314855) (lf 869299194305118368) (lf 9371954918371161194702) (lf 3440943)) (node (lf 15906349229) (lf 119311039013061) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 117659959222418) (lf 128654135607336) (lf 117659959222418) (lf 117659959222418)) (lf 12416639157) (lf 1761427) (lf 131407411994831)) (node (node (lf 105563922088092) (lf 138552693194836) (lf 105563922088092) (lf 105563922088092)) (lf 35738356244511) (lf 68725987057693) (lf 3482023)) (node (lf 101716705222823) (lf 46734143692867) (lf 123709622460577) (lf 3391803)) (node (lf 11745452199) (lf 129207314800843) (lf 15638241449) (lf 3457383)))) (node (node (node (node (lf 147339658756124) (lf 3252619) (lf 147339658756124) (lf 147339658756124)) (lf 3557187603) (lf 14027432133) (lf 129758144315562)) (node (node (lf 2214830101) (lf 117659958689846) (lf 2214830101) (lf 2214830101)) (lf 104466155389082) (lf 14967054551) (lf 130857454665904)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 1826911) (lf 3227925)) (node (lf 129204227498147) (lf 47834058006599) (lf 13134568226422340206660) (lf 3424585))) (node (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (lf 103916265447589) (lf 14027448523) (lf 139104127639757)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 14564384969) (lf 139104127525053)) (node (lf 1026919682631073957) (lf 11806208975238779568176) (lf 123710025195679) (lf 3178789)) (node (lf 4094009381) (lf 1646665) (lf 13208364209916567371814) (lf 3539285))) (node (node (node (lf 116558702747794) (lf 2080894) (lf 116558702747794) (lf 116558702747794)) (lf 101717107859607) (lf 14027448521) (lf 69826438291503)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 1810525) (lf 140203706269886)) (node (lf 127005875364007) (lf 4765294659) (lf 9371950412022486253726) (lf 3391797)) (node (lf 3288719399) (lf 8560226109437932765320) (lf 15638257893) (lf 3440993))) (node (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 1744981) (lf 140203773452495)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 69823350956063) (lf 105181121531399715726917660) (lf 3227913)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 1013431976714698912) (lf 3277117)) (node (lf 16040452263) (lf 1053962173263995074) (lf 15638012073) (lf 3391851)))) (node (node (node (node (lf 13691617436) (lf 3375485) (lf 13691617436) (lf 13691617436)) (lf 3959840803) (lf 15906480325) (lf 59930565189709)) (node (node (lf 6241361941) (lf 126456051843126) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 122610110881943) (lf 15638143161)) (node (node (lf 10773348923201055662114) (lf 128658296356966) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866527) (lf 53332690001951) (lf 3211543)) (node (lf 129205167055019) (lf 56630687883331) (lf 13134568226422339960868) (lf 3195211))) (node (node (node (lf 1220755) (lf 1490998) (lf 1220755) (lf 1220755)) (lf 103366442524820) (lf 13893198023) (lf 15906676909)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 1008925627905638600) (lf 139104060407996)) (node (lf 56627600613411) (lf 106115691421857) (lf 140202833862863) (lf 3408169)) (node (lf 11611234469) (lf 99135754527527676485877828) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 15101206729) (lf 16040943823)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697964) (lf 53332555816989) (lf 3195139)) (node (lf 1035927981531660455) (lf 6644359235) (lf 12986944728738600517664) (lf 3522869)) (node (lf 4228243495) (lf 1663051) (lf 15638257865) (lf 3391845))) (node (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399003) (lf 1531272257522401300) (lf 16040960209)) (node (node (lf 3422871587) (lf 139652339056726) (lf 3422871587) (lf 3422871587)) (lf 69823216672815) (lf 139103053766861) (lf 3260685)) (node (lf 1400875) (lf 11953940561512800755778) (lf 7181475939) (lf 3350935)) (node (lf 35737416622121) (lf 6241755211) (lf 59930565173291) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p1832177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b42572c48d0b6a2b8e4b487be95c32afc3614adf8c961b12410c8210d5926e615686b08f6b1ed44dc822e95bb0bc43624adb800e002c23a4ad98afe16624b3c24f12ce0932384c70900411f663ed87d892ef25dc3034ad785321ac256ac2a50d6124f6002893d0e592b4e415875f04592b4651b86b0959f28dc3614acd8b0a16d2565c21104591fa603884c68ec31d843f4824d0b6e0ba432586d29593046c4c64a2f945e1d823c8c79100412b1e0a285b6958b16dc375c6eb10192b0e1798a2d049a2b06419876590321d9255fc833157b20643f64abb823608b44d9898e957320dc378847a956f1f043ed8768956b093440688230ec52ace3dd882310192ac61cd837b12bf12344af847a944f289c23e4aaf86f611ea556c29904592aae23980889427284c2cc4aa984ee1a8a553c1550b912a960aa85c4938713ec35e478785e2270a379c6f30f0d2a8e32685b495431474361495992b2202a54fc219049d1bb637687e0953b09bc11e4a9b873616e254cc64d0b6d2a5e1bc8596952b18743574a93828a16e2548c5dd0d45256e10c869c8dbf207436f46e18dc20dd44ad4947928e0082547c211049d1826304860708020f9a37cc6f9002d2a3608d898e95170dec2cb49bd937a165a36ec36d07ad1b6e36e86da95130e6c2464a8786f620162cb89bb08f51c3601086590e1a1f3c402418b830a062c26384c5150b01d403c83e507c225023cec9b30b311b2617886c885c3206c3ce42df85c2006416f4a83820e095c1204a81905a26fc32089d2905b1af435d850b14151bd6358881f0dea20b449b4a0d88ba283253fc14f02f526fe16b89be882f106c20b85a094fb199c0a985c294f71b4436a8315130529161d68a4494f3108400f85070c9129de20e838a94eb002c1d58a738b8229c62e2866702b129be48684b511ed29b620e838e94d7199c34b4a6991c2174c48e4a6594c219143238a6494cf2984321864114cb254c00f8a6385ae1af2530c6b90d760b544a94a5f94ba236c2e9886c94bb17342e7886094b7033c06d835092a714044a94a59888610dc34b4a578dea202c34e4a558cd2115c34b4a5386221b52528c2d3047d293e1d385c092fb199c4be4a4d8bbe170a4f6c0af084227b2525c699149307b43474a47839a007a3ccc8090f31291633285c09487186c2d04a418722172251fc2f913fd28f60e5801e947704e412e4a398d5a28de4d8881e946b19743684a33904a1ab2518c51d145928be41787dc945b0bcc3634a2b8a3a27fc514c99d09191ef640c87bc944f257c24647b9905e1ee2512c9910fb91df601083030e16200c3be4a2185b60b645104a23873616d23bac71d10361cb2215c42b0ee92886320801e8fa30af411e470f8fa21ba601086e90e1d287e15282868f5f1ebc41187d4943b19543614a1b84de1a9a50cc087052d285e31e801e942b0b4c35e47438de61d0a509c9b10fb9284650486b0941f26f44c74a0d8c7a1a62505c64113d928263768758940f1bb43d84a058afa16e2501c30504b5280618d829093ff147436349fd888e1a5a4fdc54b13f319dc36849f78d8626c43e949c18da6270436a49f583ea00a24f9c5dd0d4127c613786a48eeb10b436142b98eea0ae24f7c2750d491d5e41187568fbf208c3ef49ed8c86007a4f5c5f30d4127a632685bc936b17dc4da49e78d8e10d436249e5804201f43838727903a1c9a4f1c48d08661b0a4f0c389003d277e137825a8e830a7c35846ef8dde1d024eec69d0eaa20bc40549db8c8e007a4ecc5e513af09e435149d58cc61b4a4e9c5090d7127464118820939f12d435049cd93621d524e5c4b30d490f2e25a853b0af2129c23684390d420f2c1d849c9896e1a824e3c93b0ea9271618589388dd71bac3f549c38a361b1a3afc6f30ebd27062a6866b005126fe16a801e8de31bc43da49bd88fe26ee3f188090f6526e63ed875c936f208c3d749b584ee1a9a4d9c9630eb526c6417882c935f137435849ad89721a8239dc8170e7526ae13886a28edb1bd43b649a984e21a924d3c27506a926962eb86a08f371bc43cd49a38c6a1aea4d0c3a1091a10d42da499f891a1b344cec7bd103220ca4cdc2750d451e4638488170f21266629283a10919265e137825c932b1cac3a4c8030e91264e10982a50459264641787e8931f0dec2cd498d8afa16624c5c2cf003d25c62098970931307540c649878b4a168c20f863f003d26162d285a3083e0e2a4c1c44712e926060d0861892ff05342f285c492fb1994014497b8cb618624bcc57f0c3a18124bbc81f0feb20bc3fa497583f200a24b9c4150386007a4b8c4150d7125be18f831d005125b633486d092cf017c02e896692d71d9c4b4c8090fdd259e0a38149126324c40024965808e11f2079c0f301c1258e37787e292c30514126495f92b21ee24aec5490a8e00a24adc6df0009256637a87ac927f001408e893e92af11cc4aac4710019254e27f801e92a30b3431b494f859a0b2c00f494d8c2618640e78415003d252e087810c929319d43398028928f1c1c4a2c0170dc21bea36dc6db0009250e1f886169283001449fc0170db6206c37c493d90361b6a49dc82f0ec118de31c8637003d24e615e8290926f0be43624935855a1aba499c37b11ad24c601086df103a1c1a497c70700411bb63768824925b11b4495c46f0019) (ReplayFast.packedGroup 6 0x1f5c27786b10132157a592c3010a5e1b1a58cc69b15d21b123f6c7ed103220cc3624b13875e10e42238692961b142c284801e960f1414283801e960b006c00e82dc95e7037c1954a87895611ea4e0c241047a02c402b495b916e0a7c465480b883611823f7c57d150d1f8e133821905d60932243c5f515510f2e59089c116421d841e5866b03d61b4429d8b190bea0f2c0f5866b0da214ec590876116322c1c34a862f0c36172c28b83210626074c4b782e908d6121c58f87ef0dd61f8c443890f11b6282c16d86bd105a135c475837b100b12c440247e38ec22c8458f848708d60ba44b783cb03a619ac0f5831306421b4428b853b16321fbc58386950c5e172c3f188751126226c50582db0d7a20b426b880b11291f8e3b08b21163e121c23582e912de0f2c0e9866b03d60c4c19086d10a2e14ec58c87ef160e1a5431785cb0fc622a4458887714160b6c35e882d09ae22ac405c4b110151f8e3b08b21163e121c23582e912de0f2c0e9866b03d60c4c19086d10a2e14ec58c87ef160e1a5410c895b0c5e186c23187e292b70f2c189895b04ce210a4adc145163e0f2c0f5866b0da214ec590876116322c1c34a862f0dd60ba412689598ec62036411880d0d390eee1dd83b90ab91fbe2e585e7160e240c463889d122e22cc43586951416086413381450c5e2bcc046824d12321af43b187670b0a135c41188090ede1f143f784c7031613142db8077050a10c41f0829d128d0f2e5908b1f0ec200a42a683150646034406d86d107962c144ac895b158b179c427495b890e256c351827b164a2c9a4adc5f50d4609dc442892d0c76048c2d14959964200a406d854d0ec22c7c23683b1094e12a423180d1079628d4191896f08d6121c3758ac50bea1a8c13b887b10ee21d4440888310fa0dec26c847b12b2256a562cb210052153458f80db0ec211b41d884a70952118c06883cb06460c544b788470ec22c7c2358b21005215343688a35161a2c4c52f815f0dd62c143258b290cfa1aec05a850f003a24b40d3810d021e2bbc1bd88db115221844498145158a256a594ca5f0d4609ec4058b278d761a6416c820e90171bac30d86b70c82143c0598243021e2bbc2cc837b0fba22a4449882f1016256a589c4d7161b1ae435e867d0d46288413d47e394be2c32243cb2113822c7c58987e316421d844b784870d762c9631d884e963f2c843318ae713e61774369854d093a27d42e34b13964218bc32e86bb0da625bc58947e396422c7c2598b250fc52c7e5908761163e186c35d8b25090d2c7e5908b1f164b2bdc591c66b063a1b4a58fc7610fc6121c25486bd09ae2c7a590c54b12d92c7e4238b1f108a17344284b1f8dd6201458ec37b10892c3e102866b0d2d2ad62a6854b00511f8e3b084870d7618ec317861b0d7a135c4f986a10b9617d433e86d10da614ec2a5854d105a00a4174831306422c4455a86eb161a2c3c08d85990fc620243d98b1b053622fc4628b1711792c6e45588a911622c5e2588aae956b22cc463829b04262ad23b0c4b713d5121e2358487016a2c4c334866b0cc61d8400e80290a9a1b5406880db0796118c2874761890e02d4589866b0cd2089416e876115ff153401445a98bce16a23b0c6690cd61b5418a8028890f2c4c334866b0ec21ae431d84868ec3084c1088afe890f121c42786630ec22142582c67f16092c4e36886d30a76152c2a68b0316261a8c35084b7162e09cc19281eb16331a4434b864108c12c5e1128b1504f52c4e36986d10a961534581853b0b9617742f385f30bea2c1c5898b15864200a2589c2e905320c940f586950c3618bc2318ab51623084c108888e956b2c3c48b8919113a231c43581450b0a1a741318ab4961f1bac5868b0f04d209944484b0f936623ac55d88da961b1bac430886316170dec584c69d0b2e258c4084b078d0e2c1623084190d712c0e18980289603106434a4aff95fe2bde014896f15ed2bfe4478afb80520c8c57bc54d0da91d8635c867d0d460984340861b0cc619743758299108a17341bd8abb0b2e1f743f1882f10121d6c116810f1076004c1398177107e04e43b04487890e211c35c867d0d422bd625988489367046c4d98ac8890f198c32e8af50dd619ac334864b090e23b447580290d7202e430d867d0c82282c350808d059a029c25488ab04262bdc58188e495ef25744a5c4d506d60fd2243c6630cba1bac23284868dd715f42bf891e890f192c331865d0d722bdc3358b05090e119c2348851097212ec25481cf0c36282c16681a7129622bc57d82130736173434e86eb0b69252e4a58b0107361734572851915fe22c24a5c81110121f8c3f78b070b6e04e4006894b13192c1e2e6884496071a74408880d1012208c3fd87bb0c0a181c4cc83e1030a2c0a582c6b90cfa2bf2581c189128d1c1640d8704960322a457fc2130d392bf624186a0936726cc1164afb8976235257cc5b5144a165a57bc0b114152bd632e8663122e246447485850d7219f450586a1059a12a425984bb097222cc47b88d9121a084c1cd8af515671a74559848c95eb1464232890295e7288444247238042018438588030e452bc6109822c95df11ec4dd859a95db18743564aeb940e11ea3d8c8190f611f8640c87e095d32ba441a479790321e5a3b5c7890ed52ba64b485b49043208c4104ae78cc6)) (q (ReplayFast.packedGroup 6 0xa640fe83e9031218840dd428397221654446887d10b2220c442888110fe13642558bc9136e1dbc23d84c7098a0dec1be837500ee01d403c87a1091a1cd441b86c70d860bec1418431125e20342c186de8f431f7c2178bcd101a087c3718bb70f421bf42e783e90c421f025e6c57d0b062eda5e4c87d11062f2443f45958b2a211a5dac42f176e0fa42e983790802167a5cbc6b90d7a0b5c31b459584262e442ca890d123a23dc48184d909562f244db876f101a11ec23e84c7098a0d6c024807707fa2e5c2468bb5179710bc3c7c37f0f161e3c36d858907452e5e39a87b9106e1f4c5cb86c6976b1234248842f077215743e989b10d8e206c17d87228e431c84384459584262e444258bb510d221cc43284d909562f2c4db880d08f615f41bd859510da21845d885e304c21a8a5e5c86910ca2f2625584d90f761f5441884910abe1b1c05e8b9785f60bc45cb4bb5976a2f1e4248bc5895621325e1c57d1783206c5dfc80d10612ed608d8b91176a1edc48a8913139a23145dc87bb1062124440d805b11362ef6138825a9773084c3ef89b70eae20342be85810b06243c5cd82610d46172c2f188d706f611ec2cf84d7175b186c35c4b9b842608c4578804b00920a6415086e30d7a1bf426b8bac8f6f084c26c8bb90f761f5424684910aba157c21480bd0f6e09941348775098e1f1c3d887930e211dd605e807500f203a43ba80608f6f10a408d8bbd0b02160c3c987ad0f6e1d443af84c7098a2bc403a807907f62e6a3c9c5830b0215f423d847d06f601243c94bbd8236084c388869d0f8e1d7c26384c50ffa2bc403a83fb05422eee07486e70e612ee626c8213136e1d5c3b7880d08f611f43fe84c7098a15f42c085830afe0dec1be804b009201dc5db848d0f721f4c2ae855f084e1e7e07483e90f3e1cc25dbc42f0f270e8c0028792976b046c47f88f5139a13645da87d510621b1c17e82fb172d2ed610989b7101a2ec423d857d04c20dec47c88d31767178c3514bb1842626dc3ab880d04622bc42c085830096012415086db0df22ebe2738bad86fa11ea5d5c3e917531b8c3d04ba78afa20325d2c8831747220428c887e9743239c472851911c52e7e487866d12212e764268b9710952e6e150894097331cb40744b9789b215742af842b00421cc4074808f012e131c23e87b10f8d273617887fd139a1b1a5cac727125d1ff614d87fc97232e445c989010a4e23d25c9c51b0a3a23ca5c8c91511fe14644854b8f843209320c9c1930c292e3621d844507b52e2e0d08b3487a30f3c1e8869296fb2df442b4b899142187444e4b87942e007c1c485a6970b07cc0fb810c9707054c2e44b8183422d8c30947c5804e110430c87c503452dfe2ef85c096fb21045bdc81b107d2de622283b49533161454c4b779222137448348239652208a5bac2f105f22242594c6c710362ca2549ca931563249c30e891c9527249c40e891c93671bac417c61d0b2d208e4538a2d111d20762bf859690370be43634819923a21cc49188a50afa2a4a2a9c0230aa9153e2a980250a9d205e06e806c902b20ec133883e9027243426e8902902322744048874901f06f430947c382121f0a404c11b1325200e120823f039604ca3fec21304d21f6e08d822c8f9f0bac13383368f9317b435347c58c22070c30c47c3837e04c23e0c11913191e8e2e789b28eff12b455840178efe005a002c77f00091c6e3bf871a8e4b1f3c392402190060082373c8030dcd1b9640186e48f3f200c3d14703902e1c0a371c8170dc51c8640b87208e2f205c38b46f7902e1bda3c4c81d0ff91dee40e879e8e2b207438a477390361dea3a2c81b0e891ce640d87388e3b206c38e471190321c4201cc81900711dbe41187c48ea7208c3b74751905e1f0a37fc7890dfd1d3e3c487728e9b1f6c3e447358fb61f020ddc8090375041640481048d3b205434e473390261a72388c80f0d391c2e408869c84471d4c11147038ea2088a0f2c74f03c906ee3a681ba820b1ccc08246ff8e6a041201cc711007100863858020802f1c0c00b46fd8dfa005a373c6ff002d001637380048dcb1b9400246e38dc600125b9c57f16152aee2e98aba95f315f457c47ef8b9a1fba4f4c58513d12b262f789d69313173c56447d184ea1f420d5c1ab131104a6090812903492dc605a851516df007417349ed93da0d525b6c62f0d752dae224843b0d2d10f6348843d0d311fee40487fa96b308b43acc8190eb11fde41187f68e0f028c1a746fb96b619440108707103a1bec5ac86250c46005a5b4c0a905212d9e06c829096cb11742bb49ed8d7627b435e4b638c6218cc00f4b61875a112a382c70500412d7e0e181a496bb14ec36a4acd87362b325adc4ef056a1ac25acc6af0d5a0ad415984ed002d2d5e0f181e104992d561808b538a461b1a380c0170f9e1c025a8c4dd11c92d3e2b7869888371a4420d8696969b034c1a94b4b93a21eea5a4c0ed06a11b7e36f8004968f0b0c35d4b4582160a3a5a1c4dd0d592d060df828e967f19343614b3d83420a3a075c0eb010a038259dc5ef0d452ce61a9834d015a03c259bc3850b412cd614b828f014e2532599c48b04a1285e31f8a168f1f206c3c74b31848200ec4e04b2f829e0962596c21905f20a1a595c9370d8a2ca617888908653055412f43278652008c1934b27904a) (ReplayFast.packedGroup 6 0x232c1c385ed0c6a16825d5cbab09760e1c2f6801107b12eae14188dc9753084c23b8ab3101a295c39987bb0faa20c43aa874d09221b1c5db810f0fa52e864648283123d2e6e2eb85c08fa718ec26fc5e70b45123e31d85a0820b10e423040bd909e153c13e80bd02090fee17e82fb128d02f65c880bd1091079640d86c3112e19341388a9111f102f642580bd09520794489888b10e224a42578213139a237c1ae879111462f0c49041e583ca20f2176c219177d079625481e5095e20ec42b8213139a0d741fd88330e2215f417688c90f2222f21fdc27d16f90d76352827110850796109891510d227344628283122215fc40688310d8619344f9890e817b123c05e8855107a0ba410981e5101a20c4363885683cb20ec2bf85830b02084c17481e517721ff4134829b0eaa1d5c3b68783050e0a1419b807903fe08043718747031d07964e68baa817b02f441e418980b6096a09dc079128102f641d82130236062426f80bd125227fc4198ba10e2102f61098b9b14ae1ccc406871115661f4c3aa87350e9a1d8c41887710aba157c3fe8491098e1314363842907f6038c05e88cf00ea01e41ae8bb903160a1414c82a1069e0d4437c826104e207f438286db114a2d5c09d81e49737046c2bf8b9b0a162e843638bb9124e2c343fe86370eaa1aec3a881c1098a0f7c30b4ba18afe160c2c0857d106620c43f087bd0ede123426384c500f22ea45da44df842611dc5d08a570e6620343ee87550e6a20c424886c709bd2e8626b8855173715fc5d085830b02046c10989ff106620c43ac87bd0ea6124435e829904662bc4143802d04ca01dc030c6df0e3e0182176c57f1735062608d821308ee0bb452b8733101a1c2c55987dd0fa61d5439a874d10621ff42488bb7119e062426fc4df125106263fe811b098e131413f8af104c209940c444df8ffa233c08d821309ae137c26d8bad114a099402e8af10462013c1508bc78e2e1bf25d6c2710d46172c5d68598976f032417d86c30866008438287190e622edc263855f00ea03a25dbc21309be136c37c82a1046600b402742ed90aa0bb43ab8bb68e27013c36d87129773249c14188ce976f1ff45d5c57f10862e6e141885285db15fc2c185810afa1eec3ea8831091a12440648b9b0aba10a45d589270506233c3fe82ed0eaa24bc3a886df0066131a5d5c2fb0e1a1b0a5cdc7bb173612325d2c4bb0f23178c35043a385f61b0c219879107452e6e26b8391106215fc5cd8ba1924e2e7e31786b8973715f44e686c30c962e6c375828311912e6e2ee85c0963703a42b1448f922a244c4348883139a084c4628283122215fc4068ab31062123c40d889a891f09c435286a30976235c1cd85dd121d0a0e5cb850b0a1218dc4df86ba820b0a0c174848f020a21022cac76f098e16542624793864600a2082c10517421e4c483c90d11ee14644814793974a2f1c424821305d21e4c28c88671212046c483479384260ba44898869176e1b4408d87630f26295c3ee87ad0eaa1ff458d88c508f60c441ba8b9e8f6f1f64246871d8f1e1572082c105084f2f1c42341058f6e23a4435890d110a23dc48184d9042604144db876f101a11f423d84c506c201241fe871d091a1ee43e9855d084e2e6a002c37f000a1e3238ec4d908f60ff423e804906c210bc5cd4105842613643dd87d5091a12442ae855f085202f45d58a570e661c2c3d6874d08fa11ec262804906ae0ee4201837f0f161c7417087050db601841f481410222061c0824bab89b21574214835f0f1e1eb43a884c7098a01e41fd8b9b973616242c28baa97372b9c48b478f86be10a423e847b00920ee4201878e8f6f211c42482e90f6e219c44089090236084c483c6d1120e295c34e87dd0f5a1d543fe8b1b118611ec1888375113209945cd813d0ed60932483c57d0afe241433689068f6f2ee43db883c978b1b6c389804c8f6f1edc41d4bb985d2244c43488830da2046c1098bb70ec61eec24687930e661c2c34e86f10e9a258c3af87fd16362314262831106ba2e7e44d8265049a04f45cd4b1b89ae1ae435e861b0532167423c82328f2715f42bf8b9e891f1e4c24747a184262032247cb91116222ac45d88b310ee22bc45684d909561b1c2478833136e1dbc3de8b1b150e11f426384c5076e0dd402580490b291e4e4238b911092212c3c9890d110a247426c84ab04261b1c4198831106e1ec43de87110ede1f6423d847d091a0d7c262855d07fa0ee40248bca8f272f143c9888d10b2220c36384d9106620c441b87b10f7a1dbc3ec847b08fa123424884c50abe0dec1be8375012e00b43d047938f261b1c48a87b710e51e4e109883310621ec43de87110ede12345db84d9098a10bc3c94bb7922621a408d8bb885071b5414147f58ea21fd40c5860685072e4414188b1115622ec4598877115e22b426c84ab091e26dc3b78b1b08f611f426384c5076e0dd402580490b2a1cd43dc88370fa61b1c361855f017e10c40f18775972a01ea2cac48d09222f34061880d00f608543718728891f22ac45884ab115e13643dd87d510621234248855d0abe1b1c3618429017a078c37480210f561cac24784c70f8e1ec458d847b076e0df4229448f817a00cc047807a831301d403b87bb0faa15742af80e307f6109c07487750e5a1cbc247834f06a60b84382894506ba))) (q (q (ReplayFast.packedGroup 6 0xd3c1a98705038e1cb4172808d01d12e562908b9486e71c141b9892e80c3018441e4bfb8d7a1aec323895286e71be41b986de97eb160c2c086de97e71474248406180c221325cec64d1221018603088548747042c0d14061973a0e8c0304a6394c618dc53043a38746215a5f7c8cf05d622923dac7b508f92fa61d6802897cf07640f0816886e70dcc23d47218e4200cc1434721849e2d5c3908062972b10ac2ae43a390760e8c1348a671085167e2bf8a568747299c5ca83a30a3a11ac42443a390762f9c3258bef17d220cc36382f1141614041d1863b118d0e8e35e829915e21d543dc875b12c620ec5f488330d8e0bc417e861b04261e8c464846b118212ac2468a57072216042e083a30b960dec2cf4bf1896e1e425f4c75915e20a645f44bef8d760a64578875513622fba5f3ca6717ce046c5f7851d17e218ec23588f697e309f435d86b90a020b7435d81c70236192c5f8884e932b01f44ca818e97e3179c3484bef97ea1b1a5f6c5e7118d2f9e5338be705fa2fca5f3c4c117cd2e565f8851d172a2fbc362893705d22fdc5f6821314c22fec3aa8a6114c618dc2358a5717ff15fc47d4bfb95e20a6435e8bfb17fb09c441f4bef90661d645f74be997d21af25cac83b02362e545f68bf697f70d340e4895297f304e454c4bf78d8a2fd61788842972b2fc428e85210a46299c5ca4a638a02298a5cac8330eb20a8c2608b9508d623025f8cbf105fa1b0c5338bf390721bcc5ee884285430a8408b8af097e320ec5338bf097df2bc414c8bee97e313043618be7906620c43a988390de62f9c4214bef8d7a2fa435d4bed94ca213a5f5cbbb0abd2fa62808a0a97cf1d64151821305e20a6c19b8af1045e0a1c14281ff04020444024807d0e521cac3a4818f17c61b8a5f2c5e70d452f8e2c5871097bb0a6c5e9c0e506710a8e10982a3009608ba5cac8390de620c43a988330eb2084c178829b050e0a141178337005e01f40ea8b948bab17542d14bc3823615f44c4865717b92ec608d859e973b01844f2c465108d24f60ee89e48e3b2b6447644e78c6e1aea030c061107907961bd887a80ef196c2e04061909a215c5e980611076215403b8bdb10961b0c32586c705e20bec17e821304fa211c26c84e70e3a12a44278b9d03ca1f5c3ea88530e221dbc30084c489cf139c25484b7173a21143eb87b786f61ec423d44e786ba2df203bcbdb00ee212a03cc4e708a101de5d8807710a601e4427471d8d420d74427883f0bae2f0c42840798bce1c7203bcbe310661edc254883104262f5c41b87d90ede211c26c8711098e157c2c6807500f201dc49e80e88f6f084c35087130f6e213a5f1c8310ede1d4c10982f105360a1442384d903152ec641987b11762098435284a9096e211c42284d9155d2ec608d8831042620344188be309522ec44234be38afa20c4423885117621e445f0c4b110892f7e30d86ba97bb166c497840b1289142e35d86bd0a1618da5edc51b10952f6625986a097af162c406413f828604fc49844db89b61146228855c97ab16942d081cd0261105e20b846097a7118c0304bd1828a2a625e5c35d107d1ede2eb8850890b22f41388892817b0b8437c4061972202f42c7848500c223bc4848913111623f449484d904260ee4363881b05e2228c466871b8bce26aa1dcc4ab106620dc3d887bd0f6e1c420f2c6350c221ae40ddc6bb12e20d7a030c85717220184471886511e621fc47a821309b2179c38e88fb0d4212a40f28833106220d441b87b10e221dbc3ec847d08f6162c2c6818b098a131c2af804b00920db437286db07c217f403b85a50e621be408780e9054208040dd41e58d8e079417888c080c3163c5c885e70e3a0184444887d1106220425584d9179620cc41888370f621ef43b787d908fa11ec2468491098a131c2ae802d06ae0f8403a83b906fe013438d878c97971b1c40d82f110ea26ac43c40618e3a2e44109806109522f243c88bcb09562444389890e979723ac38988ec80c3212c42682130e3a2e44030871310a51c7631a86b90d76168420e835f816a143a030cb9104fa018439a88370d8e0bc442189ab16f901862c7871d0d460984109848d09220e445cd85c50c9607dc361883310721d6438886f306be2f2c0ac82451356210c178829b06722bc411780e501f600b40304bcb820e18ec2d1471d97961c745144bcf897e1a825e6c1590016041c4c2471d842623ac26c871d17971b1c40d82f1113e26ac4644bc99792239c25688d6979312ac25788d08e3b20cc41b87b10e221f6438e4485817a121442a4bc390360be413281451785121642b848510792f0e5608b8e97730e6c5724485909a12142548ba8976f0be44b04bb58bda1a82242cb91090a21225d4c5e70d412e861328960890b121442547d385f2093a242c48510751c4e2c2864d101a20c43614485842611dc24282f104d20a6c4ff883310621d643de87110ea62bc4117848d09220a1c088802d06be01d4389448597422ea42eb86a10d4612ec31d87d30b420e0c1c484850d7e26fc0e5827b0262041c55285c3175b111c1d74ba9975216144648bab8c76179c2d083890d4226fc24286be974318ec2f385a1174227cc24286b89743179c31d85a1070e0e0c1b68ba107662eac1cd85d1091a1efc39a8799106e0efc361844d0c961a3a5d5cbab117a) (ReplayFast.packedGroup 6 0x9340a28850983b23e460e88ac86af0d5c2464cd1816a02a41494ccf8a4e1b0a666c41107e5332e16c8b0c999302ac1a84cc7815e03c2662c0a90115330e11f824304ee04ca660c51d0ab9263615686b4927f0df41ba893e8f8303bc2bb413f8afa04640898be7027d044e4c687c1022504fe09f892f02d206d44a24be782862f9c2db41198232044e0898940997f045410a8230996b17cc65a4cbd897a1e4265dc5f50d51305660a89928ce319c46414cb981aa01b265bc67f0aed32d625e86a099670a6c10987a2996301a412f452d8a5a2872657c1e906a528ee02d8a3a995b149c2484cab8c96184a654c2f7128d329e29386c69877146424840c18bca30ea05fc0bf01821b1a0efc1f502b5075e18886d281ff077c0eb40f781fe03dc11641d783ae0cda652c21d1019328e0168940994313843584c9f89c211f20d8c2ab045a06c419b4c9d89d22b522f0c5e10b851c7e4a2871e993707e41964c99855a0bcc1088263106620e43ac87650de608b41268c9782ca32524f2c4e10a4e27944dc4c95855a0cda5e5c11717950e5e29683970919324e1ba86e2992307cc14b4c8f8bea09ea646c5f30d51322e180824f01961b1a498c51b0d8e131c174807105211dde373877687270e4c4984c898afa2aca4e3c24f138e08ba1f3c35907cd2f7602f849096a71b9c3bb82b685df0bbc5ee42fd85fa2d4a202c403080a11ea643cc870672026c04b847c990f028404e847c990b14d436a4c83833e184a640c2f3049931fe4e886ad0b2326dc406859108f531f629f896c8b0712d44f745818b02160c36d4c7b8c5216042c1894098f30dec08d8aee98ef0c2c36a4c7590421f52639c04b18e30df41ba894098df295c40f4c6d8a3a208a635c629055e1ad256cc11d15b131a600d80190c91319e2498ae395c616e2632c5f307b9318e1b48439076931861cf83a11261317e16c82db003d28f635d86b90b4602d451e4c5d88be0f6a62dc3630769316622f857a98af192c3484c558522070414b418d83b603f40c64c5385220a540f88b5e98a304b42d14c4f855a09a408d8c4d8fc21d642cc8c4b8d3608b2624c0d301dd311e2c18c45842a1c4249fc115127d310e15986290d5d31062c18215101930fe1378258987b0a9427087b49877053c13981789873196c2e14c37897226a238ec61b0c5e1c7261ac52711ed30ce10583509863082c34a418f81f206b40c744f5812a13d22fdc77110660a142fd86c4985f207c3a884c48e1f1bc439945318e1e14c2616c58d0dc52ed625e8bb498572e5c2838c2a93b719144ed4c2b972e139c16ac2d5160d30a62c2880c984f005c3d54c258ffa240a611c4af151130862ee86a6983f13bc15486b0983b05145c74c1b87261232605c0e7013e157a081c103181530663ac822e982f168c2d385ed071530565048ad4982728241174c1189d2211a074c0e90abd303e231846517212ba632a839915d22872606c46510952e6626e8ad494830bc436349f78c5a168249ec7c30c2d1cc609c8a4081d303a401087308fa70f7c30847838ea61e0a3cfc213045e0a1c1428049018e24f2396c40d1289180e0bf86128ac70a9c35781af05090186030883c885b18a43e0436184321f4a172c40f08c1018642b883b0c06018417289f710990b964268b9904d20994130860300c20d84396884b09ba0b9417dc4a90d490b9656a88290fb2207c4d8847705f60bf417486ab04fa158c1728b7486c32d4456a8825103e20a43a889b10fb2212c28d86c3108e146c3d882fd04261c4426284c7086218041b08075085a11ec2af855d08061e7a5a8c4e916a12e665cc884c978f12a41ae4b998c0601845cc89f793ee212a5cccb990ebe20ac56a8bbb89ba212a5ccc2f105f60be417e8213054a08bc42584dd0a362b5441487d9103e26c42168b950abe1c1404b8b9893ef137428d8ad513cb28dc363407d818600cc03e47cb8afa173c2cd44f589ea1b9c3e5472d8a3a2bd43524715978e013a228c4ed08a1180e30189e48ac70bc417d82fd05d2084c15286ab04fa0d7435184bb15ea210c422851d0e5a209440f88290eb21ef44d887d905ca13b4277872f0ac6045c38a82331776013a396c51d05e20bec17e8213054a2b545ad86af09da303c4a2872d0eb21ef460689f70ac5303638087ff0a3a1bec606862a981f18a45624bbb805a1242397c945177624ba2b1c72f125e03a42278562981b046c3148233128a1b9c49787190866013c0168494977714845ca842b09da2eec2b14c0b8bfe063a150caf105422f2e0888940963700cc24847498e5601f2396c8330fae1cbc497842b1635180e42b80610e5a213410982a509d22b5440f876d13620a1c14286c50d8e27fc2918c0d0c0611ac43246038952209426082a50c0609941348bca8c0707743ac821315e20a8460581110e561c443a48603031d30362748ad5103e26c436385210a461b1415282130eda0a140ee8287104a1ec42608c0900421cac03e804b08f9302e10982a3045e012403e4c09809211f2396c0610e5a2132603c9690e1530162be8aba980717b425f49e38a5a278a600c52d14522872396c83b05e2210c17882f9085a13a456a88290fb2207c4d888250eb20bec17c82fd04260a945ca883f125e1c6c427811b046601245fa8710885b12a45e542e58abe1b0c2ae80e3085a)) (q (ReplayFast.packedGroup 6 0xab407f8337045a06c40b2814b0e6e047a0dac2f30b66161c651409b855a1e144128833192a0ce449a89b9036a337404d872c9bbf1d94388858712cd31262fb84bb04e61a9a2bdc57b189215c2510c82d1442377a6f0c4bb13d5377e35d8ccb0d71328e156826304221b14419883110721d643b289d10de6093412789b9126a06c411780f7013e10346514ddd82461692570c64d15c22a626edc6bd14421ae24eec7fd0afa27725d6c5c3175a17126ecc463109106760ce80289baf19e43694dd585820afc00f43e187c2251a165c2cb161925de2bf8a950c3a25da6e9c30504b137461cd8ab29b9f099c10d813d1901373632f866100512d4e0dc8b52998b0a5414780d71989372e14782910332020c00f4dc98a322a22683c57f1a0d371e0e581349b8b029c0454dc398be1aec0e682429ab318746804ce58da6355c12f4c27825a31442d2841f19d5302e44d8145121d2f9e29d8b5d0da20c7c4c184a708de01aa5b3c1cb016a0b8a3a1c55d1816309a199c4e915d90ae62f18ce484a309742e28d590b8506ce096824082d3037c5b340c984ca05142e7857d0236166c3ee87e7132224ec3a1875f1a5216e4126825117ce05a41168231086603240d98333013a1c1415c4dc1800e265c137803b100536fe17986ca8347185c30881f3034536f603780e09b7709bc11f42db85b61ae2296c8330fae147455084e916aa14b432b855d164e1ac4356892f080a06e44a24db98c762cdc51e4db7828a17442dc4cbb84f232ea6dac43f06ce0fca6d9c06704bd36c6004806c9b5f19e436c4dad89c21ab26d5c08305291ce632688888e6f1ce439b4da98c3611343474cc189d214743bf84ab106620c441b87b10f7a27443ec847b08fa123435686b119820df404e83a10c52309a63ac6970d22113430d8c750ab9369e67b817582ea00426d2c43705c9368e56786ac9b431ab451b8a2c9b3f15240144d9d8d22366e0de820e9b3315a40768d9796c61a526cac61b0fdd364e0bf86069b232b7451b8d0e9aef0dec6bb4d8f901a20c43664d8d959e2bb26c5c3df12f1362629f80289b0f14cc0144d859a1e360e51b8a409b0319346914d7f93621d4436386c3098a078c218870c9afb19e40144d7b88be323413c801119ed0f6e00883da905f15fc4174c6587de0fc41d74a6d8be6117c25e8c8d0ae209e40088c6507b60d8c5364d7986f60e6c6bbc5cd15f135d625687ee9ae708646b64d7190ee086443a4d6f895614642ae4d6d98de1ab26b5c8b302362172408c81110b535a6131826910b52d4606d832492032d4447384e112011e5e3cb83be9acf09cc6b2c2970216056a6b1c4ab15661a741d0839f0ed6259a6b0c3211ab5357e2a58d5d8ce61b426adc6750da52c0e18a8b029ab3036c4c14b1586462c526abc1f7005135565a886ac86070ab41814d018b9a3402681c5cd1a0531b61988c6c95b308946aa49b38bf226ca288c62115b11436286801b0a21336e34d8cda86070ad41814d018afa340261ec213187935563608060996709a46594079896201e23e2c4490f892a8e2c28aa2885b173c21641af8c9a1b12081c1af02050e8e0f783a2949f293c0144cb9808232e26a9c8ef12522fcc47e4d5185861af26a7c2191851353617c8b8e9a970a64023823e9a9313a45434d47855a2b2e1318aca9a8b146c26e855c9a8712643504d41820e17121b5c36b07e534fe08381de9a7b2704598800703bd022600480889a77179c4cd4d398a42287269bc2a50d5d340e2be8d028eef042409942bb8eee0aea69ac9b708f52a7e1758a9e9a670c2c3694d3180160eba526c663149934be4d4806a9a5b2b443624d2b89d21ab2410c51d09d220842464d298afa16da5f9c4ab17e5349e30e857f152a166414c810f0479349608381329a470bcc2be85cf028a1fb42db4a3989ba28e4690c51b1459347e3de8833146134762938a88904320843dd42b18562346e27986b09a3313c41bb847a9a2f175c3514d1580b6277a4f1c7b91362278a689c1270485344641988310f62274423d8a438d5a0db45214d0f853e1aba686c0570485342e15783369a13021c14a4d078c3a166204bc097184f309c2294d0592d220d45504d0389d234061bd859719ff258c41386ac99fb09943d14cfb8432301a67ccbbf194d088e372822299ef0f6c62d83dc8f3b174c08d879d0ff933d62fa82730d451f3e44788bb17a222da0efc25d03be096a3c1c2eb04321f3c3c1828499e7068430b4ceb848208f40588cea99e308f4677c2c5058e007a676c241047a168c2d280b1083e33ae0e7801e99d3037c0144ce784ee0042672c01107ad2fd621080b5003d00863b784c5098e1b1c21880c5005e02440f180210e1224bc39586e317ea01ec10f880c8eeb0b342838b0714160b2c35d46378996131406280950ee90b3635e86b9059a282a16dc63705b61af254bc7e10eb2312c2cd47738c4e2a5a228ca91113d113e105834c86070a9415983030ee61be204cc4510aba157c2278099128d338e2a68ce1862a1b5266fc67906261b4a66ec6c513ce02fc0ec892e99b7329410d86e299b3005c400862a8b27164c62547af8956012c07387af08f9335e234881788ce0032021c043102d32261088c8899ab0844131824c81cf039c275855e98c7096412e80db00d90f661ee8c6307b1016601f805899a7) (ReplayFast.packedGroup 6 0x3a8c42c4f218a8e25b2738c14517a208444b58c809c6726c47198e07035e39c2641c661190539b627c8e6c9e3f0fbc32f861085670acc3584f1d8cae1c1278dc64d15c93c66434891117a2226a78bc291052a07c40d24f1584ea200a789cb7517dd30ce27e856d1866007a788c86511f223ec44b81450b6d3c3e2688c549e1b33bc6864f0b90c6051444a4f09911226e44654e7988b239e2783c86d12463b446694f058afa288a781c61d118d384648c8e1115dd3c06454886111b6224c3f188bc9dff313c4124efd832a0a5a77dc05710053bce7008ef29df314dc0144ef7913613a444a4ef5857a09d47774ef38fc22af42cb8e169de33bc440e88889de320745d8886e9ddf0a3c0f3834c9ddb2124775c4ad10893ba646c88f71ba2245a773c6c30c9a3b72772c10f1c3539fe73f88b29db322ec4948ed9053e233a758ceb10d853b8e1cd84ad15c93b8643e811b10c53b7e4638a2d11393b764658a2d11413b6e55e8a229db324744938ec912513b5e45082f311953b5604282969da72474439888d01922292768c8c905e6227a767c7f70c0d3b360d08296968333bc5a08e5c9c5b227446382f31c593b2e42684e911d93b264d986ed1529054601481511c613b1e47c8865118223ec6c088969d8b23ac43188bf11da360444a4ec3810a14dc26a4e319c6200a2748ce9100d9154e01385529d83227417c8e2c9d7f216456388749d7b11cc6864ebb922e21b446487fd110d38f64e886b097932f244698e3d11c53ae674c88ea9d3b3a7447e4e999d32248275bc4e910a9360e6c187409d6b0ec425347e3828a1f8a752c6b11cca21dc4dc88a69d13399475288769cb7396c55f8e88953722ec493892310e6229410c81450b0a2a6c3854eb391520bc445e4eb18d8e3a043268ea89d5f34dc4434ead88e63a7a020c04100192fbe5f788ba953725a454d4eab917222c427488aa9d5322d417888c89d2303747484ea7954222c2748c0d509a939be29b8ea709a92b767488add1cde22c2753c0cd0aed3a7e0148e9f00193a9615688a68e931b9c3a44707814e1c1a751c39b1b6d3a86456889711820bac60e4e9f82a2097a611c8eb11c6239c61188d0999302c46644e9d91ea13a44714e9b80522e0c0064e9989d2243a74bc8b51036227a6c3c5371b0d3a5645382f3111d3a4e0ce8612832f065c30b4e91919e230455088c49ae32c446b84e8f91f6244474089fe9d1b0be444a4e8b91720be4451482f9d0e0be44174e39923a249c4948e390dda2bb2744c8b912422494451864d126d20be41788b29d0f3a1c44e482f905e22da743c8a117122072742c8b305e2231a741c8b905e22332740c8b705e2232a73fc2eb118d39f673186b115da256a73dc275047d39e6299844a9cef0c5c0144e7583e207ac0e84e738332185a738c8fb0a3a24425ffcbff11ed39be55088ac899b133436786109cdb13f400f4e6b91da23c40d788ea9cd302cc05a8242865f00941974e6783f21b421a1c3430af13996152829f10f1398e4598741118d398608f823e865f009c1974e5f84322c2272eccef048503fe55f81ae81ef03dc07f4e5b924a228c4908bd110e11f3e45a87cf10b9395e72b88f09cb310441b2838a983b225c60e88649caf238425688fe9cab2cc412e4e53957e2a8a728c21305360a1a727c0611175393646581af1191392e01383249c9319343664d6b9ad621da39cc739110d391e1cd8af89c8b00ec006405380a60032721c5650d2939061b183ae9c7f249432689209c7b12c447a438d871a255a6e0c9971b8201b271dc91d11e2238449489231562340c48a4e39952624a271bc01b003a0b8a71ac8c7055a221224ec49d075d38ce4d886c69c63066c0864e2f863e00a2716c86b122e246444e81af157e2f42715c1f903e2184a714c1eb03f21a52713c219107d389606f80d709a9388e03088b89c4300640d34a9b91fe248c54d88e0943f084c50f45b78b0a16da70fc8ed0b0a23aa605cc0b10d1387603088409c37047c135823c9bf337e4474438d88ca0e3270cc7e1157a385c709ce011c25385e48c88f7122e236470ac39b1545384e2cd89b31c23222408d886e9c1f0d0434a4e0d9232193448b438d801617cc2f3838c9c17246c49088711146222c064c2110191382649488fd0a3a244a6fdcdfb11ed381e487851d11f116ee2dd88dd073623ea702c48d10a2380e1cd88449c031bac48c8585122d37fe48a88f1095623fa6fec8ff122a35244784dfb8a3a24326fcc4e9121937de49a86ad117e37d627488c49be7184c3188b631b5733bc6d54df181b6035414b4def83ea0cb26f6c92109c224123cdc39b077e1e6c3994deb823609a40b5464f8286193c2db4cb1861a0d4a2edc2d90c861aea252c123130904ee2ed85c280eb01d409d415782ae097c65884a51705379633586d29b6714fc36845e18cc61782396c0690e5932c66588db30e5a37940064cb1864632c26f4c317063200a26f3cd570b8937961d585c89bc70c1414849758892037c4ba4d93861e0c340144d7d8cce00a266ec6970d1e07241074ca3865224b264acd93051d2da616880f09317270402b801902651cde21c83ae8e5b19dc6be45af83ba03f42d7814a8b6710842d98351015e007c0e1828e8b6710840e48b69003d132659186d30cd200a20b2c4e10991047e168898a81ff)))) (q (q (q (ReplayFast.packedGroup 6 0x25a43ef882f05020dec6c5870a85033a3445540c78c8a17cc23585590bea179c2e584c105d211947308025084a0cbc140864b067e23fc456886511f2234c47e88fb11c623dc30e837b13663bcc3ee8771106626443668143153214c409c80c7143e370443f433f8c8a172c2f985e70bea11ac2328e61065e09c45558e01067e172c2f985e70bea191423584651cc20a043258aab065e0ba42ac84c11a7e249447788df12362b34256837b0fd6391c4db861f0c42027e23d809f08fd34fe2f985e70bea172c69f8a93108939867008e6111f2234c47e88fb11c623dc708861d06f6165c3ee89911b263c42730c2e91b26397c3f6c4891c022a6c6bb87ed19f7218446e88a9112633ec5e847ed8fda288a6c5c89d043222ca6bbcf7d1e5619341cd886f0c722282140c6450bce17cc2e5832f08b230dc140846b11fe234c47e88fb11c623dc30e837b1de61fe447c88fb0c3a38446bb83911b16112a708c8ff0c9a23ea140caab0bce19141978c3704e238042f985cb05020cfe45a8917123e23ac46d89210c3a12b41bd8b09137a084c0238e61110d0a063228aab0bce0cbc61b8e010be6172c14088b91252249447788df123638fc56687eb0f421f7c4458ee5131d0a06555832f04e230dc17485e71c0217d42f985cb067e34fc54988dd11c21b144188d2705012a4e7008a230fd625a43ef88350d8a39ac1bd8a929a7f12241388e01123a236447488b31c2e0e6c25687eb0fe21e8439a88850926386c02d8d3f132d0cfe1978c3708b2179c70085f50be6172c7ab8f6f1efa12b41bd8e1109ae15dc076833f068a007c34a8f410c36384c58489bd12c6209c7c082290d5d3e0639c888c9c230dec6ac8aef1dca38427bec8dd0c9a23827b7ce0d12393d5e476864d11e12aae012801b09f20fac555464588ca191269ac8b911be21c44668f71114519167b786d10daa3c8423585f50bce17cc2e58b031eae2f2432586451d3a34d2322ce5f179238047be8645116e22ac45c88a911663aac7bfc61d0fdd3dbe23286d11e4211ac36a8b031eae179c341866b0c9638042fa85f30b963dbc19284d701a215e42548d351cbe3df442086458c8a0864451889d11262e241bd8e469cbf380445a891f1cbe248269ac64b11a6238c47b8f1106f634d43f54f7d8e161a744b4876b14463c02322c8bf11a222547b8886289ef191427f86b8813f027c27b4e5f922e23ac46d889f0c3a0dec72f46398432133e6038db6832f254c2678639032d24fe025893e938f017402489c69ef713a46b64f7990da21bc2c28b6510b1392e48f88cb11421f8c4374995804a392a0eac3370672075405d89949eef22142be88869eeb049c0064f73929a07041714f71873625ae3f1896b1b6d3dbe341866b0aee03441924f6b86460c847b54f6d91563c2c5c788949ed73c840144cfd84320a9467e4f6989d21ac47b3c8250f622c5a301c29f13a21d4c68782850c36180a7b2c2191019132618d84c89ec73d8c46c424b8b72092c52b4ecb9d9624927b1c917151223da7b0cb6510f53d7e45a88ad151222a27aec8eb11c63c144684f579e423d5a7adc219050d3d6619086d29eaf1b4436a866b0f2539f673e8eab1bf23b2c30e8d0f117e0ccc4624f5590d6231c3f1889c9ea72e2c0064f519cca1aba7a7c1990c25250e0cc8f4b1286003249fc049127d3d364a886bc9e9706646844cab85e20a6c1098caa9e930c241838028844f2744357822710191f3612c82e90d8913de00b87cd09ed3d1e05580ad047d3d1642088430e822152172c69505ca18521f6c63107d93cce3438f3314153d0e108857d180e2f4279fc1f105212d961098a56857f0afc6ea8e6d16c9108e1f58f3f0845366610386611b313d06135801d047e386c02b803b024a077a555caab09a93cfe33e844a83272d8c33081929e7b375418383508e8b001c02b418d8e8a063279dc8db167e237278ec8b10426220a729c8d30a3a235a05ec0bd11f5372e46e80bd8c9a1b0c05e8e529a3721dc520887897a737546e5452388ba2f4a290c5210a46307c68d86f91e3a1b12153c629054e1aba749cf1f1d2600a279cc37b117d3a4e3308e929e6f22d43a088c89e6b020c736860f1e6702b42bb43ed87da33ca6d5cdab003d39ce2678e728f53039c2ae89450852114e3d484529b1b18742be8bd10fd61f7c4e88ca5136606dc576837509e6044a694ccf3167a0fb46ea4ca9904a026c1f3c2f507cd114e497845301ca158250ec42d0dda32a23d3ccef1b95025e26b895308fa157c2ae81a9012d101e2af855d017e1c143d3845306fa101c2cb43fb943a0fec3634d1b983e0fea685c7a708a52f4e1c68bd2995318a415786ae8287050c32b8d2897a718c41f6897989f2108a3bbc2011a1510be15a8d1a8577251415d8bd3125d06fe0df877687cf0ac465441b786fa189c2cb40bd8d8620c43fb89d110661f846c68d0713662a544bc8409036e028421780bd07cd349e3ef89d11a4d3cc60668f2f814603ba5e1c65517850a0630e87df13a21fdc6838a950532181c0bf880d044e0a0443b8305051d3cb608d8d069e5722d432688b69e53009429b894a8f571fec41a43c38dd21eac1e14cab8ee220cc14286c502fe32aa22ac2a504260a121e1c3c10786100c22a460f89aa183c14a4f27969626e2792c8d109d2235a791c21110f6) (ReplayFast.packedGroup 6 0x287436a85f30796299c4b68b1504f612fc3524ac3814e02b44a584d5086e15da50ec5e71439019e03381de957f2fec27b8c5e95571e844184a1d8bea285404f8a1d116a23ac491891710da221c10985f314ce236c4648ebb053609a43ac8abb0dd618bc6554a1d88d62872387c70f08f528762f9809f143a2a0e4e184fb1e661ae250ec09f142a172c530857d1792393c50e806109ae22b445488b1173e0e6c28e8f2b15c92986459888515b22472515c88d11c231e44394a1d9c9e018445688ab1152031c4584a15931a027a507ca6104ea28542108ceb039a254a4dec219028a099c561498d8bb6254c6ed4121824227024b5c2e91a29256e132883e906b018443b482f980e288a3f8c82513191fb67008d6c8c73186c31c47cd88e23dd2397c12712ad18e623984711eea169a312ce451005166e1bd88e085fb340c7bd8219112508ce3b187e2813f027c428411988f6281c79b409f813e28d442b885508ca179c42785f3013e0bf423585e70bea172c2be82330232166c456885d115622a445388771ad60e6c256837b143a09a41568aef18022a5c2788ca88b3715f42fa85f30c72218445e8f6110f61d543fe4119908217d404f82fd0be611ac22782330afa172c08c8f0111263d943b141198afa166c43288e31182225c1bd821912d61f8c58483950ec6189c3ef89d1194a263c15881188b3720ec1cd857d108625ac41f444f84de11cc238844f1a7908ce119884088f309d408f8644846715f42f9846b0a4617d42e586250c7221844688f6110f61f7440f875504260a9408d8ad5046611e42cd46398afa17d42e58847107a20ec109811b14ae1f744c7462584ea047c31288450c722124376c4ad108d18e6424839b0afa19144318639112919161bd823f047a011c0878a0e8c4b09d470d847308e2113e631842d820e00321ccc8c71bf6360a17ecac5013e28d42fa85f308d60e6403085f3158a11ac1cc8bc90afa17d421686250c8a113c17e4645897e27c2312c8bd1e4a394c6c1444f889e0a7c17886251ed2238a312c39b1455113e45f88c109d2031a216c5f3158a11ac1cc8331090a0a9a1ccc8ad115622a44588eab018d0a9e2f982a711ae23444698e531126330440d42a78afa17d415382fd90d223d444d839b0c710a9e2f98bc90afa17d42e582a7104a207c41487e10f7a2af44d887d90ee60bf41cc886511c6050c216872f05523da2153c5f3179217d42e5844f0f761fac41882a71d3a0e6628e8a88854f307c15386ad0c4e0e62227c5f3179215f4312439985fa0e6442d8a3f10c90e662be8143089e0e644a34625936e203410c88951dee2aba242c5f3097e26a2227c5b50caa251a04fc85110aa191442b88530982172c2f9809f0bce17d4322844f090a380423187cd0c3a193431286ed15ba36444198edb11811f367298dca8ddb19342e585f30bce17d4322809f089e121470084630c4a193403082751a4e14843f58f051e2118964568a2312d220d475345219a4e1fac4188a99035e04e41748c3e890b247448c88b31d8201844f884b31bf6385c55f8b3e889f027c2f385f30b96113c48b890f123e23ac46d89210c3a0dec19986ed1039113e2f3809f0c8a38042fa85f30b96121471d844f0a42249446f891b1d06396c71181af04de20cc3f0898f021e34f2290c5e70c8a17cc71d844f0b9639f440f89b10a42189446e8eb3035d18963f8895b1ed22442290c9191d0a06ba242c8550bce027c32285f50be6172c3f68485123a236448c88b3121a37e47b784b11d82018413887cd1a561ac414c823f008e188c69586250a4220cc3d8847c8a43148459f47cd904a207c55e89b10f9a2a62242c5cb0bce17d4322809f0be61fb4198882f10c2237447088d7115218746958d8d00c2209444984850fc234f40878d06905f172c2f385f50c8a027c3f688530fe30dec30e89b312c6209c695884c8fdb22ac47688e910c623c47ab806104ea349c3f5883117a22a6444a87cd82721f32063c51d0efd027e23280c70bce17cc2e5809f116a245c48f88eb11b62484464837b053e3b2204fc5e7018e19142f985cb098211ac04f453184260a6c55d409f8ab23804227853111fa24a449288df123612b41cd8e3f06f62be42da861f0c421fac4db809e8a631fb446e88e1117a22a429888d88fdb38043f6891d11ee3dbc70b8e8507361fac58c880c8fdb113c429861d0fda230447f88ad1c2236423f6c37b13661f744c8839b15463b62227c8ef117e22ac47688e911e23d5c22745319efa113e30e8d90867f0dec709432f896a2122167c8b30f422212063c6450bea179c2f985cb08d6031c23282cf11fe23e446988fd11f6238c47b8e1106f626cc3ee89911e222a64138833e859f380416788b5122e247c47588db1242397c1bd861d095a09c458489bd0426011c12d8259110e2a0c78a42cf9c020cbc13882cf117224a449288ef11be38fc56684ad07361fac29887a100b6277c44542cf84e238043f6886111ba238445488d90fe2084c12d825910f62cc469282cf089d1fc630e827114ae30a43ee87eb1a0e262454c810f10f604e472a47ed84e238041cd87ed14461fac3f887df0e6a20bc2568189092520be13888ed11d2341c0878d3d1dc11fb61cd8e011eae12b40c4853198ce0cfe09c8258865f38043f68a9b1aee33ec7458a230fd6)) (q (ReplayFast.packedGroup 6 0x14044a98a0b04121a443258857177e1b126e0cb7510ad271e03e86d10daa07e47908a67162a0c944e380d109f632dc35c49c780fa299c4c68a350796027c35086a304c21b4436a81f905d2130419280b9138d316e1bd88a8947b13dc31d8a3c938f35c425484bf1b7238044208749908620fc423883d0536213c4268849138e2d9438887ad0f021d543b88baf190e06c43a48e5080fb11ac03e4b19882a1682581c2751505057e0938cec80fb027c0af899b02be027c4d5807c947f213462b885280fb057c03e8a3f013e0f6c581884887b718b456e8f1f0b4212f422f8c5b190a0f6a581c84110a22c6442b8d71107e027c17c88530b0a30a43b187eb160612f4422839b159236a66db883a96071aa465d826115d7334c41d4a3f9ae2057c03e858f013e2bac6bb8b03116a23ac75c890f11f2221c491889f0a3a0ee451f4d778c5a168456e8e1d190b32ec10683cf0d312c0e0af8d7115d62c0c45888ad117622dc62bc51d0e252c0e03e815f15d62b240304aeb96061b520afc15f10a92b766bb893c82bf01f45758c8502be027c56e81a3108207f64218a6d0f0a215c40a81fd0eca3a846d4889f04323c1a3c2c12d04ee33b20fec2f1053e1e144128833066e343c36281fd0c36315a6d4c853107e211441d85851ee1057e04f8a6d02bd360661488529a4b15dc79784d4990b2bac03e809f190a2b746c08cf50d46098449e884910a2349445388bd10f2233c465885f0ba2084c2c28da78c9a20ba692cd25108124f631685a10b46396449e4d25907a215c10982f11a49360604f8c8515ba36044284d8d907e362e555883c9b031a8c130827b1aee210c6b88841107e0bac692c83d10ae214c692809a990b027c64286a10d463c8425e8b1504f611cc23884a500192bae5758854834718b42d085a31cb204bc09381a29aef18b42d085a31cb204ac09181a29ae71d9438885851c9534fe25584e9118222444678d11147d2bae5758ca5108134962c28710994b211c63cc84d1086212442b8c6389d231e260fc8250e2230662c288529663210c175883e95d7210436a86d10cd22c5436a807d013e1a8c35084a90da219ac19280d101ae211c575815f813e1b443358a35090e057c2398471001a049c4c38e2102192bae16f8e6504f611cc2388059001a048c4c385a30b4a02dc30d836d09ae2bac3594597895a15f42cb4add897a318c354407d80fa215255dc37b1d9129b613786a2906b0e4422683d480fb01f404f8add04c2211c41a827114da09d413c89cf109e35c442888410afa2cc4469887f15762192598ceeb15f120d603e809f139e2104428884f013e1a8456e8b3100fa12f4254826f108e098404f8c19106a20f260ccf6b19092cc64208851109e01f456e8c191092211c04f8c1f1662318e22f85790ae202bc73680ef004a008c6d386990d2e18cc33d4c1f990a1b44335832501a215e422f8b319dd62cc260cc07d108e027c25484bd166105ee106817b02fa041c6e3813506aa07345a74c11841a05ec0be810702c207dc0fa86970ade0d4a598c83f04322be258ccc8516073c845814af98afa21144248597980e165a41ac8430426215c422884905e220d2555c263108520d604d8abd0b2d13d62b184f5050d1e6e2be8710851315f4427407d80fa1b547908b0310aa01f4368809f0d46192c51a828904de09dc700879b116a245c75c891f113e18746b9479b9c0239f4412881f157a295c713888f10ba2b1c2e788b2851301f436a8f21146a39f47008b151ae231ba03ec46b00fa1e6c0c0828910990e66388809a85130a2445c891b12523824466857d148220cc41887110f420864445826f11450a26555828909d20e640308b3110690e661398398955709bc60883988dcb306404d407d909a11ac3cd807d03033ae460f407d80fa1e6c0c088b9123624a470488cd111615f414ecaab1481060603e879b03010a2614488ab11d2238c45f887d04260bc42be8bbf13fd0a2645d88f1119e2474446821309d226e42be8c6e8303211c274884f0afa2c64598887680fb2144235879b09822be445c88ef123624a447e8e09119a3a0c2be84ab148220cc41888370f621ef438887530fb22ebc6a9848d0432087c11080e700b60e7c1d088a313be265c37286e303ea1cac37e832b00fa0a7405c828903021c2257ccc110f360e64541c47308e2318c21689c08f372a0c57c8adc8b2f15f4385896306f61734782879b0b2e192c6d440a5807a029402b496592ca08fa598cca5115a22ec45c88b3114e12ac28e8cc11d4a1b0c4ff88250cae0bdc3d887bd188e3024630848c873332941cc8b309633215c681821316322152681c87f111631e443c4ca5994a22aa636cd71163331bc752439996320e646524b199252233c48e8b1911490e6642a839918da340c6c18d158a3a2122681c8c1198228fa636c897112233046364cfb8afa32ae1bd870e994b23bc47888e3117e31e628e8d8296632cc44564c67921a245443488c51222360444d4c1f916a24844918e071b062322598c8bb117222cc44788a7198228c258cc7410afa086463740c7914a224c44b80c711392be613c8e1c95b3108456c4add813e1a8a56cc4190d312aee1528aba958b12fc3544a83813e266a50ac5d110d5027e232809f150617d450a4a1d910e21f4442887f1aea21ea50aca15013e) (ReplayFast.packedGroup 6 0x226c4de88688c0737042558c791252228c4388a411802099c6ef8832899b186c31689251b0a249a1edc91b123a231c48684e91b050a7643e829d147a3dda1abc58500fa151c2a484cd06ae18d4243858507b600a472a885287b715f434d8e011236227443588c71cfe19743f186030ec50d5e7bb88891caa00a2081c85102062102192c15f12ad040e04b8103108d08864db89d115ae259210fc4ab09d21d0441288290f621ef438887d91a9211f41ab8221043e039c5e2410380fa145c0818ca5131a223468d8061106633d46b88710853b2234441888b09d2340a081c103131a20f2081c07d0a92151c28b829d090e18d40818325090e2f3c2f388c711ee21ac44e8f7111b10c9603e85f310aa151c2a48635064a3794014432592ea0c940f583db0c361a4231ac02905fb0c846f2410382060bf41fdcd3511f90bf642684e907f61974369832503d607c4172861b05f90fee2c78e7d104a1d947258d591e01040e2f986a304c2040c32e86d3064a07ac348861b10aa0f6e1ed8d0f1bea1ab21edc3d31049040e1ed88fd12262334451821902050f6e2c78e7d104a389c6b9429d910600a44458de509d22c54636419784de2a0a081c2eb1ac5025e03e8097053a2104299810310a215f42c283fb044a213c2f38add10a5040e08184fb0d7221442be8585109e18d442941038d3614d429985370ab2145c260819707b600a449188c91242074c7548d831b0a1b1c27884f3106227443a9856308aa1c043a5810287b7130428b85590a6a065c112857d0b0a0f6c3648c590bce2b7474088fb1886237262cce8511ee2364621c6c7133a3382364c91d124e179c56e43db8a2e14d429985370b0a15f41ed82890d92186c31689251b0a232a364ca4b005106d60da8c8087b700a448e89270c5a292a14ec851108201f404b85350a2e0a7453383da8b2f17dc35043db89f61af411286b9039e0b74056861b042628f431783db0b2e1b2447f88c111a623dc70882f106f617343668ef310651b26399880d0e6a20c467088bd11c23df43644597897a31621edc213117e23c47ab82f11b1d0a76109807d012e14d429985370a2e0a7442383db11fa1ccc39a8ce111be0fee2f9859687b714dc29985350a2e089414e884704260fec42487330e6a33841ed85e70be623621edc5971dd61ccc4068ab30e6a20c41cd8f6311c20f6c79d4597897a35ea1fdc3fb0be621241098eeb1c062aca1fdc8490426165c52b880d103e20c456a842f1a6e310c26b84f10c3632341fd88e0991b12f422f8c591c4232320bdc27902f632ea14ec2130ab213040cb829d11fe23045df8a40853b084c112829d0e66295c4068735103e20c46708f510052186c6bb8a4b8be6117c5254d77917a290447044f5840a39120cbc213117e23c4477829b1b060bc46c28a41081a20c44e8875309e9025e03e809710a215f42c28e5b032e089442785e71aee214a5a6c279041a2dac2aa80df1699065e0cb8840994b31e442a41979cb615f41128ca5147a38045308cf50bea065a652cca510a9298e5328a631c01396e2a485470b0a15f472d480b8d2e202c34844cd947a380432e8b9f0c5e13343694e5b8052214c4278e5585de379204bc09710a1394e4188a40812f394c04b4d5b8626356a729c84114ce211c4268c6f10a9393e2a385491c7700a43c0c3131bc91d76131883e812f025c42042ef8c5a38aa14ec8cd053a24a204bce3b012e28f442a409780fa38ec423851710aa210c42482ef097e1a842fa884f0e92025c3aa87b919c10bbe2f983b705de213c04bc4270e921d543ae87b90de21f6424683a10f0221345d780968f03089435c8b9f0c3632cc7bc47498ffa20ea177c6a304c2130467a884d084e084c1128b650f020bbc5988748947b179c51e4e3b9c762102723c6ab1d3a23fc6c188c09c8b17d43484e3b908e31bc4264e23873e2aca710c34b0d3113ae02584eb08f92f0e2e78bc28a5b12ac29641138b9e044a37dc6530df52a0e2358a8280cf001c03341578642055a2d9c5b3168d36e62f48db88f3f173478245db8bb62c1c6ed45c98cda1b4429a853f0da6037c4fa85c9005207c430c8e2b082a36d209fc5cf027d10d621a879e9c371a6c7914e1380323cd2600c3a11801372e1348e7098670c1c77746b789f230ca0abc67902ad16ce35b85b29b8700746e147af89d61eba6e4c3071de9050e2e78142968300745a04dc788e23ab2327c5850c9d35be26c8d6e832700640c94ce1895a2a22666c54119c129462578dc889470cc46c5426b84d6294224ec4450939010e251804286cb0d946664bf5839e2fd2637c21309d231bc56a4b058a3e03942af46cb85ea195c3654ac38a3a2cfa4e3c62d1e3d270e14d8aca87a7389c3884175825e168a03ec9c700fa027c4c68175173e13ec0cb8cf51c39065e5cf862f0d76254c4c684fb1b8e071c34886610d32072c53386a30d4209ec1e98177032e05820bac07d14ce26340ba84fb13861ae45828ac3141505d64e3807d02ea33d44c68e1c9b8f13fc280895314161aec0e38a5882eb11ac0ba4a598d3210f4230417580fa26346b889c714ce027c4208f1302ea2fec31d86b912a61a840e381cb097e1a641e785a882eb26340ba8dc700c105d635c86bd1416190423880a70d461a841c784d5129612fc52c843f086e05d41eb4dc79c02))) (q (q (ReplayFast.packedGroup 6 0x5f427b85e7064a19544ab800b024e261c00d8e69058e020c6d5829103360cb401283f51c49195600c812f130d16c61108830864b179c137832489ef05f42f3862d0e5e168a1fdc5ef0f0905f64248851109a034c1fd817d09ee211c32a88cd10f20584255864b0b1e233c28e86570c9a2fb4465862d138e162464186110c260464014836d0f7602e41f88d49091a00ac3d685b118c2085452b465581a6058442380d307f605f43a188570c96195432b874b0e7218b4308861308e60fc23a5c51d09d212ac4dc8825103e20a43d887bd13621f646048bf3145a2c14391474381a60fec27b88548dc331540d246c984f61a8a31cc5e7179d18d628e88568c0714746df417d82fa210a2c4c5e713ed1406041829682fb05f441e41b58422098c0da839882fb211c0be83fb147a213442a84e90a02215a2a4c549063e1b522b3c2110e21154e4318269112a3c2c1088c8089ef2fec27b894e8a0326e451b8aa089ff02142398ecd12a913c649f8aca87f7034c1fd84cd859a121627f8501129e282c35d445384b6359c12f43fb82fa034c1fd888710fe21f444188851116223466089ff15420ba432584cd0e710fee42a8849090a05f442b884f01a60fec48788c91d7212ac4dc8825103e1ec462389b113c6352460489ff06f60bd422943fb87f62132269c6c70d860ba43258b8a87330844179826307310fee2be851d07f633044ff8aa105d2192c266c473080f2e2c4aa42ff93fe14743bf84ab180215f41088c890e22295c2d682ff0fae1f74203448582fa215c06988e311d6239c474857d099a121423884d3106227446fb861b08e6003474981a106323b52269c9ff15420ba432584731ea5121647188e7117e22541088bbf1461113e4788dff122a13a43da87b10eb237f449f822c87f70fec156844f1222121459f444f89d226e43bf881f089e26c436544cd91ce22fc7ab88ed055a2a84242ca3715290fee1fd88c488f323c448a8929114a2ac427482111ad9113e27484ab0a3a30042278215042e114c1fdc3fb1195114e28e84ab09d226e441288290f621f645d78d490dc2114a227ca570e26207c784442991c623ac45f88e9112a3d5c46882f30b9a2a4a1fdccc115850fc61f881a100190bb647188e7117e23bc44a88f1146207f651b89b882fb034c0b0cb231e42367c5918e2f0da902f603e85370a66058429a82750a2e02f401489230302380417640bd80fa14dc2998161017a211a0b0c2751352364c12c8567195e00a205ec07d0a660584507853504ea14dc28b84c102fa23fc47e88f70052234c2e680bd0303081c3308d9906aa047c291841a82fb01f42998161141e14d429b8517030205f20d1c11f06a906060c0857d11b22274670899d1035060615388a3113a00a4449820719c20dec2e684ad0f7611e45dc87df003611743258d971d0d05f648e8e5711c222940bcc57d030104b6096884082c317cc0b0412d907a04b455f8179119201f429a89230a2e24846c2861b0a6e14cc01485e702fa292c2fc81fc82f305e42c2817d80fa14d429985e702c2068c0fe892482f301f429a85330bce29b40b081a303fa1e141fd4161897a117c3548ce719ed04b641e807d0a6a145c09688c91246058449084fb032e0b6c44f8e01054d0586475891700fa14d449185370a6600a428b8d831b0a13c4279861b0c3a18a437c891f0cc23a4c23884f5001a113c015858105d904b641e898d00fa14d429985370a2e04b447f88c111fa23dc0148d851482186c30e883311f61d9433084f5089e21943f18896825b01f429a8517025a1a6c2be8e01118e246c48e829f1b0a0bc4520861b10621d4c142817f09a6185a096c84700fa14d429985370a2e04b467a844e825b370442b86c7054e20cc448802911461ef46c28ce10c36292c449411989d226dc4e88a431a91040e096815f02fa05e40f4816081a7025c03e85170206034c34d8a63023210a448788eb11f23a6449084ab1c9e248c24289b713a231fc6a48d2b122e0db431c44858f7620c45f98e9712d61b1a214c0970206034c08c857d13de09d43518c03109d034e03e851701a6221c727892316060bb645a889f05da3a5a069c0d302310a9e10c8bc081a7034c420429d879e1682069c40500fa0a740698555089210ec4238a0f0662145c69d842911fe23d447e889711ee206c15388310d1e274430d8d2a8853283c42a8d3b108e0a7403e8517133617cc5e4884d09d2031c10c873314ae2acc38886f1103e0e6c29688e081a7211c14e8a0f04ea01f406f80dd01a6277c1a7829910aa01f428b884d09d21ac440f89b116f9101624289aa87b717cc25f429d80fa151c2a4829c87771fac6db429d84ea00a418986d303da0d4c5b4834c830308646e8411980fa21dc72780610bea2d32081c0970206221c47c88eb121e12ac46488b500fa145c4c68e99124206043a085470a9218d408c8825105220ac243889f0f621ef43ec86f310da0bac23e848d0aba099c3bb83bb080a10a43a141039082040c04b829c86af12ac2c485870afa0a7c27486b1104a20a43d887bd0fb2352423e8ce109221574016840500090a762be807d0a2e0d5c2a98af3053a263442383db0bce180c266826f187e057c613815a8c07391c47e44cd8afa0f6c2f384cd118a34fc46644cd8afa0f6c2f385850d3613346288603122a) (ReplayFast.packedGroup 6 0x71c1474a4b804a13fc33d42239dd6088a524c955051d28965588a648f9b255414b4209890e08223cbc129051d18d622e856b1e5113d62fa86a08447225c45188951122227c449889d10ea026c1cd837b0b9a1e5a104c0350bea33d409587750d42215c41f8855041223ac45f88e910fa15f41cc4209844621442548af9109d04ae01a85e70c6a08242998537025600a453b84f5193607ac0f88a0d0d2218fc6d544f589ea020c0528a171682007c22e8a49141913d6148829719de079c506420580162f52095c0350c6a082429b85330bce004c0148205025637bc0bb812312ad04ae01a82090bce004c29b853300520814506812b010600a410286a10aca324434b42098c6a179c01a8a4b09ea009c22c832d08e608243e084f909fa39b454186c8841311642f387c109fa39b450b820908791f062bb8f3101de02b414844f5806a292c31a84f514ee00a43e084f909fa39b42398a828f8311cc3e087cd14492556239819b12a91f0667782c708ba1f0253bc5e70d9113d601a8a770bce004c0148205141a04ac27e8083129504ae10285e7142e007c27a812b1aae05da53bc5891cb211c453b838b08ba3492525c5e7006a009401186a1151e292c33d84fd0ad6285c3474a8f8b1211c427f8e5914ee389231ac035151e18d2561c0431b8d18d601a86350bce1dd45218ac3004e116466e84431a4a13f47368a170d3207144c34ac3806a1dd45218e7708e62afe0368dc695271ef45494aa381560d5254ccbb910a12a4e476891f19c22372547c5370a66010c6f48dc6950704bc7864a67852e32e412f4a65924623fc4708d791239298e7878e6c949702147618f291cb22c62521c08500460c64229829718aa11cc1488e6d08e23a4400683f102163ca461f801b05cd0c36103830d167128fe7ab88ea9033229440c8211180d28f64288b3f10a52896686808313ed283e76288e8866713a419949f79e7e0a524f1c8bf10c6326443e49c78d321a3c0f6820e92d725ac46c49bd921e21a42e88f1892d7236c7be88611a46224a4a1c8ef1236237c1bd8e0a8f6b207c4d8870c8e5f1ac43578ecb0c3a37e2199cf0906661cbc46347a99236237c49285cd131e1d2e5128a988e2713a4389472f8d5a26e4784861d11091c4e42288531ab2213a386cee71da21b1a381c8450962211a37dceb7108d06be36281af1e1238fa365c8a3137221d2081c5ef04ee040a329c99713ea277a01ac46b006918d61398b3a8c43214c17980ff81fe2a8a30fc8c910f2217c7a188ca8c13098c13388588a5b098c54742e1907e088e108883c831312dc2cb4129839e0b9a069c9b9108500d601a8848818f304c35840bf837e0a3a01ac0bf006a09d406982bd047e37243e88223018e04a40528294825304a40df40c7857a1f441f68405026618cc4a140bf81a60584111803514ce0cc4069827d05c2380406388eb121e221c48b8923123e248430e8f7b0422227c05f8bfd060a062220bc64d10a50c962f989aa817f12ac5f980bf0f7626dc5d742e1806a088c53385f9064a031c475890f110e245c49189211d72227c255821118fe1d8c3dd87d510622fcc5ca8aa116aa27fc1238b570e19031e423884d064a088c01a8a6710aa213c31a84e90efe15f406385f3107a215c3518bfd0422295c38887ad103e14b2063c4e9018e21ec17088e0880b17d44eb4325880a00d2181c30b05ff16cc6a842e199820bfc55040bf89d212ac28e8bf30f761ef44e887d710662c9c69586b10abe2a844ff8b53017e078c1814223806a088c069872f0fa1088e0698161006a1c6c53280d304460b8447588e710fa23b447888950422315a170c84d0e36163c255885509d20b844438923123e381c44f821107722a8459286510ca61bec38488250f621c445f18c0918590b86170883d042228fc42b42e18bce2ff435142238bce271c2c4862d1906168c111893d0f8613dc1c08dd51a1200a400683091a51088e2f3820d190a105c34c4035806a21220bec7b10e2211ec10e821b192500d6069817d064a1ed44c6861f006a23ac47388e911da23bc43181610b9e23c47628ac304de04066938830806b034c0b0861f064a05f44c687b5006a040411188c9122e248c48f8609113d088e0808c67109e13a411186ad103e26c442b851d15863b72111c61d156214746608edc820324a471f874a806b05f44c687b50c3e0c94069827d04de00d4487892312423ae42558100806b09bc3108245098200d448a8911122621a42e78520806b1884700822509560b8401a84e91ef61ab441287b11a9211f41ba80470062200c07a82228c43243425589bc8c3f121c0be46099d72381c30e8da0820308843dd883117e625ac4ff4035925238244928e3f0e262b0c41988310f7a1fdc5f9848d0c0e00d41cf810104450b864de82e11222187448942e1937a380411282e115621874313862909d2147446582210efe33043dd87d50d961ea424642e1919a24a470489251c7e300436187130c42187c4198831106e1ef43fb87d917e612340738035073e1bf437c870305c2040430449bd921a247448d8f6f09d216c4550499d843a1b8a4b2ccb9052d1ed6069817d0f0b255c1f6c1a10e8637cc32f8029010a0a541f68cee8e972484466891b125221c469188a28e8719840cf8df2864b034c0b0832489ef18f459b432581a6)) (q (ReplayFast.packedGroup 6 0x2da05fc279182232ea043c0350eea04ac10480bf004604940cb80870cc207cc0fc81ed1c020a3c14c8cef08ba13e43e085170252172c18b41298d32215c30d81af02b9021e01a812b041204940cb80bf03a61dd404382e903d607c409485cb0e86073422e868719de36ac0d48e75021e0a2c42b8e011c5a1e14214898f0fba1f944b189b10de2209c3638ec71c9a279c256852f056234644a3428b9c0223bc4908929114621c40a287a8839b00d43ba80bf024a04ac1048197010e07c40f581290e86172c714861b18d205740e6851710ae38b43c2842906f63bcc419870c839b07c40de8d0913ee34340e68e6d1e6215da0deccef05162fd420a84d482bb24a471f8a8e8253106c3488cef1b56342400c81bc810f00d4043829919de1174094851702ba172c1018e01062f0c5c1cc88f111c2247455d8926873338b43c2842906f63b1c3868ec9152620ca18bc8fd11de248449488df1c7e3b8a0aec035010e33bc22e815c810f0a441478083010e06fc686415d90ae1a5c34781e702ba0a3c14c8855035f1e1421481af14be074650a8916835f38b41bd8ec910a5049605f8209006a1dd4095827d024a192c33081f303f207dc7008a6712862b2c3c28429035e297c1cc889c835f38b40c888330d8a3b1c7688ad71af1049605f8209006a1dd4095827d024a145c0d782e9062e07ac0fa81f112862b2c1f886c7106620c43f089d103a2390c203c27b0d4907462e58acb0c361abc14c8e351a1207443c2833f08510fc601a869704bf159435042238d8e28dc35741af824a145c05f8209006a1dd4095827d035e159411186a0835f049428b80bf041200d43ba812b04fa06bc111c5cb0406088c4a18acb0f0a10a438681911065088e01180271585080e0cf815d0c2506be34b868f03ce0574634879682bb14045b14125817e082401a8775025609f409285cb02ba0ba418b81f112862b2c0d7844d0d0e088c3098785085238b40c883f1040620cc314861d0c4e18244f38ca9111106be18b8acb05d238a430d87a70f0a10a4716819104be080a0aec1250b9602fc10480350eea04ac13e847302521a3420381af12862b2c3c284291c5a064419f88250fba3b1c4c88e0112aa07ec0ae8b450532295c3578a951712386c48f42039192217c43c88cb1e8622420d7c473017e008c0138abe83231f8455e833f1c2d04a601187c11cda0644101869517ea0a3a092c0bf041200d43ba812b04fa04944a18acb035e113409482e903d607d4348861b044613443c283f10851134623981d08447224443a8d6904450fc6700839914be0dec70c861f04bf20cc41289351f021b120e8c023004e11c4319800d026e38c2094c035035e1174092877512aa1f34041801f04061a440fd8129168a05720d7c0230d2e07ac1018e6d0f8104960118775062e11cc036825f03de07a414782970d22020c09440bf841204ac01a8d870c1e06bc0cb81250d06074419684730f8213e427e8cef017e3c320e8c683004a292c33d80d107da148c238857719de00347a58e6c824b00d40958209035e065c6c3860f024a117422c8687005233bc04283f1052a13f40df8ebc824b0494196847314ee1f0434a84f909fa39b40dec1cd1e1904960de80d10aee15e427c84fd1cda1a7c2398f0d024a3bea0dec08514ee0a4462a82970d2a0b1c73689731d8506be01a8d870c1e1b240d786830cfa06f4196802501a219ec2bb8e731cd906f601a8775025608246c3860f035e19f434286830c961b2417485cb1486215401484430cbe349470084d709fa39b423980ef00da15e4254869f04ba077c083810b03a20a6469688f1145624720d7c6c9006a1dd409582091b0e183c13e84d112860cb404280d1035e15dc5318e6d038e06f414a41af84fa082409580350eea361c30784d112862b2c364832d05d2172c22e868707e2135c7368f4f0f0a10a4716837b1c3221444128833035d0e66463839911090fc604284731d863ca41f8861294c72b2c2e580350aee1a5426b861b0f4e1e142148e2d1a022142268c0350eea290c014845914c61a5410781c7003206f42684a6388b21dd452187a718d2287409484d181de0a5426885768d9300d46c3860f0d921a0c5258a630f811b2601a8775025608243648a7715052b5e5c48ed705e63c0a364c209010a1b2410781c7037a0a4a565c92311e22384467891d114a223443982ad0c1208446024a83806a2a0c22c8028950700d46c386950f4e31a4094828f143b2d7c4b9800b005225ae1d98e788f4f384c5b146c9841200d46c386c908e6021427f827b00de0384352856f0ada39bc34a84151e511e164b588bc8d9300d43ba8473148629dc014806d08b2097c3e0869502b62fd45a2460f841204ac01a87750d9229b43d3832d004a021430787850cf5183e66e845d19de0a546ce81c31cda183c32447a7806a1b24104812b0eea11cc53b87a7149600a422c843d0cbe1f046348e6d00ae2d023d3c41b0d2233bc3d3864918d2073468646c984121b2401a87750256082442a8a4315060ba4014845919ba192c32f84431a4a135c50e8d2d144a23c250ece3510a6187456582ad14392b2e45f88c9118222f46bc88c6951f23f44778921123635e446f4a83948611cc036825f08a6056c0148083168a116409482e7038e1a62111c8970446225253bc20f037a) (ReplayFast.packedGroup 6 0x3cc174827d069237a4184808508d6048c0ca83af0242021c0d58cef058a06f41fc845b041e05842df869282c30a6411280f50b86192c0b041ab800e0a540848d0d003639a44a5408789ee021c093851501663972090c00704ee04820cac22501ea177413e85c112fe1714325810702160a5414c8cef058e0fe44c3816182c223c448a8dff119e229449388731252247455884e904ce1abc2bf8977104a20ac0be86f30e8e06ac19b41618d8a20cc418883710721ef44e887d90de61cbc704891311fa23bc4518871119a354c1d980e7091a099c19b805d03fe080415d86f9073a1b6a091c95701e637a4266807d0bba0d24184846b010a020c53e800b05d20ce414a817f032a042408585c50b860e441d7864b0732083c09183a9109a1b1441889d102c208241d9833313c50ece1f788ee84130ea41a28333041222fa091c5dd02450e662ee85c30c9617141c8842707320ea410186c510a60d14418861d0afe3b3a1ccc5dd0b86171427b85a5182e0f1c340817686732dc44a582ed80362dba041c957099a01f42ee80f305d20fb432d807703422e041cc85c30722184c04183491bd204e40a6861b0c5a0a54184829908d60bb44788915119e22344528929123a182410884e9089e1fc2176c3eb05da0ecc2548c2104c20fbc3568223104a20ac3b286f3079a14742ad833911810fbe48984ab11f90ece1d986ad044620946fd87b10eb21d9423e847b079a147444b887f09e223021e6c8c5079a226a1d9c3b311f90fae74e83eb122623bc25583b287d71abc1118ef7104a1d9428e88c5079b335444143b39c12228c44588cd091a2adc66a4203918e080c48643a9911a249c48e857f08f10e661f7866f13010e36221843f154d058644888a31dee1b2a091c6a30d42002c003816104f625fc0a68123079a05da1a4c1d113ea260c2e141fb8c0a1eac36240f388d61334239807d0bba03cc01280270cca060452785c1075210e40068b8b029a05540858b45052e020c0fd8697068e1a8a0fdc2990722177453b8b130c36285c0fd88f1122a23844398929123a13a41bd8a691c7107ee5e483450e5e209440f87b10f7a26c40fd8349109a13a4410847b06f6234a1a4c8e311ce22fc5188894868b382448988fd119a228c68f848c81e711cc03e85dd01e6255c53e8029010a0a444d586a3069236f2079c4cd08e601f42ee895714fa0a2c014865b010a31541488297021603cc00d80b5129503ce1738c3f00de03ca19fc8ed122223ec4108924862f2214108889c85db0bb443e42bf9bce3a6a145c5c302a6042c76a8028840723dc48e82031139082647188e711e22254101c51d1452180a0fdc8f7123a37ec24641d18b8a355c2e041cd875e25fc00641af897e26920b0c3af02c226120c8c443087e17020c0c5c3088e17120b0c42d0b89021e26a894b08222c6203ec035010e14d40b0807c82f7128c41f415d87363222096cf7d11b5021e2358035196a021a075c0d10af102fe2c28606817b088c42b409784222efa043c035010e025c03e812d107a145c299853704ea34ec05e88ad116a22ac45d88a9005222cc25685cd0afa06047958bb8810f00d404380eb0fa20af413a823f02ba0c1469d8013014a0a540df85f5017d0576052893881d7021c01a877504fa03ac1848305060e057409489430052361c423845902f6197c3d381af025505ee0cb8e01062e0afc0c8415d806a179c01484590a6604ac092843d0c7e285c73680ed196d04ae22c85330d2e082c1a28e6d0aed03ae01a8775010e03ac011812b025221540bd884702ba192c3308e01032e064418b419794be074446c41919c02065c0e68851067e1f744c88a231e21057604380eb025600d409480230eea05ec4238855040e05742e582031c02082430d831710a60e341458191027205fc0fd438d8c9a2142145c1971c020a2c0e688510e960cfa18bc92311fe2384446839b10310afe20b8850839b23dc48b8885039a2272145c91f11f635e448c4209840e1a5422e8dd5149105ee1388a0308e601b20aec20708361a5c79e856f0d4104ae10380350bce283479e80ed142e2d3c35040eb806a1dd4043827d01d6192c095812902f6250c525802908b2110c32f815d0b9619f41c689791baa214c147817f108e28940c8ce010322065c3fc86071c022e2430e88f7122e22140e6c211105d057601a877501d6021c095812902f6361c52580290cbe380422c827d1286192c092843d0c36057442981cd0ff232520e6ce01157a073452f8f5d14ca06467008abd039a297c0c88196839b23dc46c8917113a3a8c4354197839a21ea0aec2bf06921a8a095c0350e36179c00980bf127a19ec22c8533024a283421e8dd51692285a092c20b1cda15dc1a586a281d700d43ba8087024a04a4095817b032e361c239806f01d600a40d78c69143a05746ea828e839b236c44988dd11b23d0c43041af88b230c41c68e6d08e215dc1d980ed0846007a0cbc52317a505ee1388a0304b232e46b2412b806a04943ba89ab1b0e11cc095806f01d600a422c86970d1e082c324815d88e20fac4b5412b9b0e13fc01484590f4e1a3a094c5f5002605ea092c0350e36179c00980bf024a11746ea812909be1f0c147412988ba375431f8a170d1639b40768083199202da092c6970d1e082c31e8a171cda3754076808300b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c4f387208c3f1bec29b43eb91ce0fac2b4847a8adb131432d87d287e3015c42683f1109115463db883287e317744cd807f0aa207b40e4884310ae20fc02b858100fe089451882f3106620c441c87b10eca1bcc2138847109e215440a847b07e211f20e4c2cd05921aec5058e69015207222a8c05700fe17744cd8551131a2a4413083a99722109c31e883f10ae21044268843109e21244258219146233e4419857f0752196c42945518bba266c423853710ae2104421884918c6215229bc84d00af17745368aa900ae002c1b48a7288eb186c35744738a4e212a121c5d31075020e429857f109d015e2ee86a1097a2aa44e7899b0106015c6a085dd14da2aa44cd89cf0d4212f40418a7284730a5414780d7193506f6174828f0c79020e1d78737004e11ca02bc5dd155229b453985dd00ee1a8c13086a109722aa453689cf00fe266c003806f0b82171432586630cca355c09c81bd047211d429b8083064e015c12182991c6e15442b680710c3e18f65f78dc11d29187e30f863d112222944518d91111d18f6055876313a21d4c7ad88b311722a5445b461f8c3e18d405587651066166a2b6c53709aa15b407046359712228a055cb8f1081015e05280570156038223ac5dd0d4212e400389cf08e9187e558892885b3327c23f88df06f6246a11cc23904860b6462f85d588ba271a11cc239039f015c05986be837b198c2ee86a10972273c03f899b0bb6001c6348d0d039e0b8c0de8474891f226417988c280ff177403f800b024e1a8424784bd09722612247c48f1736198c2ee807f02be09bc00581270baa183c350863b0c5a192c31e8551130e186c73485a51336213424188570c3e029442a86350a2e13545c946358d8620c44e88d2b108d187e72e88470b3620c44e88d2b10a9183e5ec87611309123e2ee807f024e16941fd8a7d0016266c35083c5130a2f6439b83af08e7199466e407f80fe17745368aa906d2180a0d5cdc1171d01fe2ee83fb125629b43508603035612ec25e83c5091e01fa0d5c737075e18240ac818080ff177400683fb14da180c1c886a30d4212a44958655133612fc27b801f078a0e9c1e485890b4a08dc304802902b201fc52684731e2e2e442c081aa8c13048c535460394e22e6a0d5c84710ae06ac68888228be3170c0c08d7c810f28b417980871065176644d851b1131166e5958e950d8916362fa8bd88b17041c5d645819202242448984d911dd15a6381884c8acb16042c5862a8ab7310410a862b0b1a20322aac2ad0dc9080e2f282028aa306441fa454981ba15122a3c3b3124d15162a881f50aa9150e23e890109b2242229ac5d90b4114ce0938cd68a5f0b4c35d4523847e33c402a8a468a3f208c51b8ea48a2b0ab417989b9013620ac3ac87650de608b464b8c808a031d9404d44ff8272171a214c8f10b3624720fac1f50a6a119421444fd8c66203c34844f986361b52278ce6716b913461e485c6899b12a43c88bc888f320947a2444f9cd2343221fc367075d10f61f5857f0e1d07d623281f508532b9c03e44238e6a124a20dc10b02b10fc664389d1136e2ebc63583750dce1bf438c8cdb049e017402643ef92da1e4a1f6c14d03010fae473893312190f364e887411196353c44843c78a3e2f721d9c57f156507462eb81d083eb25742a384650cd601f46f285dd03ea07ac4f985c710160f2453543a98eca1ef4126873109190e7648788e711ae338447a43998be237721c5c8f50f3e24321a2c5871c4505de0098176867f247c47d88dd1d4621ba155c2ab0dcd0ce61908dd6866f15fc3ce42bb84d220ea145c4bb1369099e75d88b484a30c445de422b875e0742104c98517aa04c400e838a8407053c1398251165d07fe4c5880283db02142a481ec824b0c7c09241ed810a01f40f685430a8e07fc2f18957001600a41d78679170507fe04281ed0a8e01f44ab802912de19e414541ed810a01f40ff81ec840327e401441ff863a36ba0f6c02900fa27e4042416193f225ba043c7650a590216041851700fa06f42ee84cd032a021c29b8545010a037c4ab89f30d4605a414b8ecd051612a41a382991baa05fc085864b097e215c42a84f70b8a116c1c886990c360cfc0e689771bf104960118124810f01f404185dd032a021c53e8028810f06f403e85dd010606540e881ed0aaa0eac1a48161010e00320f6c1951df2199c1038a6b083615a479e41cd95a21b0a0e4c1bf052906f6041851700fa1774266819512ae002c53e80290a6e151404280df01ba05a414b8ecd05160ca414c817f0212042c32585c507220ebc0e48cef09ee109c0de8203124e25dc49441c9837a23c447f89151bfe24a41d481190f7612320dec6c3106227440d5872f0d5e186c2ea41ab87660d12043c0871431065622284490b8105862aa8be903a104963708296824707b40f485c2810f07bc0f985c28107020c03e80870bba199422c81910d2e1a3c0e48e6d0aee13540928f3082433bac23d40f38fc216741158710810f020c03e85dd010e255c003800b14fa00a4042846b0d461a8425e8635039a0ebc2e28aa502160a5414b833b01a209ec2bb84f919dd021e2ee807708e211ac35084bd075d020e03e85dd01e6255c0058a7d010600943328a450302293c2e081550e6e0cb434b83411589020e041807d0bba255c53e800b099a) (ReplayFast.packedGroup 6 0x984412875904ea09e4443880910d90cee14a832685bf186c33e830f06320b7c19d8567124615b448e433b86320c3c325861b05d2229c45d833b0d8a21dc41889d1126915b618c861b0cfa0c3c16f856714da233c4468cb319ea21ca2b3c30f0c96186c174833b0d8a28dc7a8433b8cfa29b216fc91b124222e44668a6d111632cc67a887085a3034406f867d0c96186c5fa8e25196e0b44187831914da0b7a168c29910aa0b442b3833b0d45159e174856d0b02159a168c2c705a20c9a2b6c2e908c62e442b688550c3e159e69686b5123a223449188a5104a15f42b345958c26110c30b450f8a1e009c0cf828f03f214b6236846b082b184c30c841507e5143e296850f047914b6296826f0b2a06844964595851e0a540c480d71abe00a2296c7d1057a09d4287c1bf047e0a5423180a4812f025c51644a38da21b4c5918ce8877315a43b08426865b123428c884a8657253c28482cc85870094013832a8557239c458890f1136086467d41b18fae1f543d889d105b2352c6504189852a0a3c06b832c810f213442381ed09ae143401e82c30a1e01e42fa8cf5107e210c42481ed0a1a00f441e81ed0a1a00f4251842709ae09f4108884b010e215c35084bf0312214c6dc884f0afe1ccc378873518120f1c2bf87330e1e295c378874d06fa1d5423e84eb098e24fc03d822d05561caa0c4c62f0cba1aec347845b129d021e1088d210bfa1ebc043883310620ee41ba805d0f7a0dec2ca4079908e17d435084a90d4609841e58189091233d44268843107e211442b82f30f5220cc41b88390f621d643b287d90de6039c03c855f01ca20f4108852d181206c438f80628f53348442547a793f61b546eb8afe8a1f145c28786d10daa07e418f879792da00a2287c85703da212c28d884c858707b42868b4708420b0c13c850f015e08341aa47918a36368a3bbc8230e97248c46788a510e61f8c45d45438f7a1ec45e4839d0a86308a3a1cdad0e63281c64f472184de077c01180db02b630fa078cf4701e11c660d082948e2b13746178b428df7161c406439988d2119c0068387073104be2d185a1025e278237ac51b11cd1b9e48e890d0a36240a372c4e108f51b865ab86510e1117262bf857d10a6172442843a98d822e444278b11044a208c4198711108615f441f885109460ea236dc8ad0432225a365c51b16aa02660f180988c6f14ec36b409d8436087437183e50c6d000608a8001197e08b404e87148d931d4440f41e38d86078c36346bf805214fc6ae46938a4e3c6a242ca570eaa1212323c749109d141e4618c2510cd13ee109884089cf18bc5cf85050a0e13ec35d8b070382253432f836b86d6185a242c84f0e92210a164c9950da6112436a41c3804e0cb201ec2c90d7a00f424281c2807b0b2435d86bd0842191c003844f09ce007c629803d1b85113e00c80b31985070e16486bb0d7a10843238cc503862c3400f844f01660424661464785921aec35e89a313b6191c0548e69024e3c5a1b4cbad06d2171233dcd5b1abe338c01444f18a7613c2074cb9501d119e610989dc8bfb2ae46904565897a17cc62e455b85363012230c30b05210fc605a85128453202c2308cdc804300843614039952200e413783f082cb33dc0128b8d006315c42bc80af01dd000e4e889b719421ab423d81b9013a102c37c86e7002e1c643c6880102ca000c02682290ab615944064003800600c463f837e82cb26dc23d840b0ede0dec1b7862b0ab60134018802f101a17f40b2455b936e11ec2058c090ab61b6a337c51d0a3222940fa88988ccf3414511423980ae213411c86670a2e2b9c42b446188c2007410746678cde00e403f85dd109e212433386a1104a1d845ec84a90f62211455788468cdf08e45488277007217744cd88570d42198c2548667104a20a43de87d9091a15741c8844d0b8e33740f486968ccf08e442b81f51096198c2ee86a100fe213c01c8aed1686214c30d8a3500ee1a3c1e4836909390d865c58cd684732a4413b826f0d561b041b08ba50bba266c01c8a9104de09dc35586c106c2199c232805708d219bc53e800b0d82118c6078bad021619e401283af0b82192c11c8299039919e6085832d168a0a5c163808a8cdf2a4413782770d561b0440b83608ccf2a4413b826f0d561b041b084650d822a4413785dd133609dc35583610072015c23186c10d562e4431f88228ccb1ec423d8b1d109d1956083803a8c7f20c44e88f448a6f23d447e84dd11e500e601c84ef84de2a4201dc803007607fa01cc03909db09dc548403989ae015c6ed803910aa21340fa8bba80a326c4690403993e617744cd805709ae14dc6ed8855109a215c4218815107e13b427784bb095211dc1128af505e628c428e883310721d943de86f3107621146e7877718361bf438b86e300a2087402e8b1b0071187e26e890b091e088a2b6c8c51136245448982f3044514de02b853708f20d844c688470aa31364425447989ae07d46ed858087e30fc41b089f3096e12a403f898d0bba015c4cd8843109a20fc42b8847109e212c42285511a410d8629b836110aa215c2ee899b1086015c2c0807f107e213c425851b1a4228e4418861b0c3a1dbc2b6885286c317744cd83f103da187c23c88551082215c3b28489108618f440a829f0e8220fc37a881f04320d844d8876d1b06)) (q (ReplayFast.packedGroup 6 0x21c1068cf507d60ea20a1c14302e2071c317864314f2254c03c8b0d00ca1a045058a910072133417f820f03d6079c6688e1c85ff09845c8827106820bfc4248bfd10ae35c4420884f10a60be42bf83b30ada0e4427f4079838e01943458681141602bc0548643161a254c0b8862f0c82186c3b086a30d420fac03c8271080a081c1a082ff087a29d41fb849d0b8110f66b8843c85bf21f414082de887b065c700844f109d0fde23683f716c200a407084a10b8101e635084a907d61a8c3b081c70c862c344a981710c5e29e426b8857098610f403c44c380ca071c321820f0246050a21ec4d7010e09cc6b8843c80cb071c3218b0d12a605c43178a7909ae1a8c35084a907d601940438273080a35c426183a9096e01e442b843d82e21b9c425851b122210f447343a9907a0ea442b44c3838e18bc3218953161a05c453c8065010e0fac35182731ae2101426b861b079616a42f483510c96198c700869d0e161c443a787fb0f8e21340c585170f361b54174884310a6212c4208605098639420c5c84110a6181c0c5884a86a31b4c06f86d080cb0fac35084a90d4605c40e3862f0c8629e40328547079616a42df83510bd300a42a2866b0da10d46321862f1c02282c05780a912a62fd426b861b06a209ec50083230daa1b4c28b864b0cfe17a42f88485910a121445945f19082173e00885f1090a222442c88810b9e1fd457287dd07221b7440e4485842612122f8c87f10ca32cc46045e99c02241448f88b504ce1fd43aa4351862a0d422dfc54707961a840e38643161a05c43178a79097d0b7e47588e905be218a2d4cb6b12d9151e0328142879338046c78ee90e1e0dec0964143838e18bc0b88e0107d61a842548643161a282c054895314f22fd426b861b079212dc41e8857109e214441d8b9113121f744c887b90ea2295c0a18215042e2124246849118c2030c263884a879312a442b83c905220a54174817f109e21342d4851b0a8d16a648288d50fde23922a3c5a911d617a447644d190ae065c700880d1062113c7b786e70d99113e38589630b321eac77043c9895229840308319916a22a43f788aa80cb0fac35181c7141602a45fa863b0632019412bc4fb107901960e3862f0c862fd450580a90d4618ec18c89ab07d61a840578b0d12a605c453c85f1097e0194129c2fd0cc62b9c52a8029034f037c3694065897e04dc5c8854f14c2094c12b83a507921a5c535897d0b7e069c070810d00ca003212bcb7f12fa038412b85c484a712a4174825309a2192c22783910b89113e227854711fd113e2278d8e89a3134434b45f18c862c340b8862f14f2135c30d864686330a4418c82530be1191e25b8699108a213c41d87770c8e20f23bbc57f0f5623b2323c5d3023616643f287e70de21d7c4218647162e22aa34cc4b709122444441886911ae29bc4628337116118ee1f586a30d42071c50580af0c862c344a981710c5e29e45fa861b04f60d44174863b091212dc1e586990c9625f41848d710f82244443488d714de1ddc47347c190ae1f0447288e911da218c77088d10a3615fc2e98a130d991f0642787ab9076214c42287778afe174c5854699948a202a31dc4bf0c761a5c1e48b7e8c770ba4325866312fa2e441848d7110ae020c6c745d98afe214a227c99f17fd0fae35086a304c2071c3218b0d12a605c43178a7917ea282c30d899b04de00f424383eb0796113a1f5c4a909ae00e422784b7047639a408783eb1176086445243eb832e3804507884f0b322bbc3ee837b12763c0211dce010c7a1ccc34e86f10ed60fac3a5863b0a36176411d89048c773804388869d10661dac3bb444f95b6113a2f4c64d0d9a1eac05f45a990a21fbc422450985f23922282c8f90a4e24121e7cc3512050b7643a889d0fb6216a0e3c6b90d7602d435186a105ba007c62f89bf038e1a642b58a5909760f241af803512ae25fc552827a85bb1a8c05a801d15b214142848419068e271c043848705b905c62f3863b079e1a8c35c86bb016a071c1a3801f083a10642d48171138d0f3e31d85e70d321a8435c86bb0ad62b6405a8a59003e0f3c0e585a883d307dc0f48690861b008c18644f78bd213da3d7c2fd0f5d1ede1038cb08f5f294c6668d888f532c7442347a39abe358457d479b90fe2e8c28e81f5111908ee4b08866839f08ec0e7472b85a6282c3448aa3047d0d7e35c835f0d75187e29f861e8e3f11242a246618bce29b2301c3630c05197e31684de8c3f1504014460d875e1cdc4fe442388461cca305c00b175908160d085a10b2a0d946794181830217145d68e410409159e61786ac838700940e1433b923a248c452887305bf099435a42d18c5a2d8c317861b0cc2183432f865b0d02182c32e802901ae034416882df0ace187c19d888b1146248448d80d105d20d5413086b504f221c235ac211131228bc4b0461f852a269c19345678cba196c3178b630c5a182c330865f00520b4416f80d70c1a159c19d80d10d020ba418483550c3e35c442086b5104a1d943cd8261113a258413c886a8d6b186c35a8d3711091ad613082790c96186c38f85cf0d691c7e30d8d3710b11ad62be86b51d7e0a943d146b58fd61fcc3ab876b12c2204230fc68101a2269a2b6c21912b22e3a2b3c0d101ae1a0448b833b06120d5445a856704ea22d430d8eae8acf) (ReplayFast.packedGroup 6 0x24740a28dcb05e6335448c8765173e18bc41986bb1a421b3405a890d0c962c1c0e0894c812f05c401985f50bba17cc07e83cb038e025c443889f119221b449180c9139a22d2064c0330bba0474482877501f2243c0f288ea812f05c401985f50bba17cc07e83cb038e1aac0b5820d012e217c448814504ca06ac45380c901f23ce204bc0fd079605ac106857d02e200cc2fa85dd0be6071c04b88a504760384447423b806617d442d811b0afa172c3ba82cd01f2226c26b855306f612c45774097806617d42ee80fd079617cc0b886ab012e21cc3a587e301f210a4769420d82e200cc2fa85dd0be6071c08e888d10b2220443a88790fc621dc3ba80f9110621f40f2c4b106f6030a0b5c57d0066177407e83cb023a17d42e587670eca25a4419816b111a220443a88791d7e348439c84e7110505ae3b187df0afa05c401985cb0bea17742f980fd0796071c0b5820d0476216c6b8811b01f2263c44a416b8ece25a437787630fbe15f442f8891028a36dc08d826503ca05aa11dc7630eae1f7c0b880330bea17742f980fd0796071c6b4820d10b60b744c4829917bd08363b288330796047401985f50b960834433887305e63484366864d10d2139c437420d8ece25a437787630fbe15f40a28db7023637ac0f2c3bd0f95071e46c887b10c222f444988db11c2084408d8265028a0bcc64086b50ec6186c3ab8aad0d750656256857d1ba1062e47488b311ee236448b84ad1eaa2adc54440fd823a03f20c2c8f7115a21fc46088650cf223e20bbc8d910f622a443088bd0cf2236a0a5c8e91156218c475887d0cf222fa08ec0330bba0456232807c81fb00cc2fa827b0d4a00cc2f985dd0bea05c407e84bf0eea2114427883f1ae220f442388411076210c4288aab0ab503f601984a90be617742fa85cb02e212e407c8e1d059217a41a8864b0cba38046b8827b01fa114444b882f112503f6421884f02ba20ec41e867910a103e6195882c81c3224443a885b139a2292041c0391096038445980831139038601c884b10ae20fc0418c5b0106229c45880c389b217f2041ce010c7a15b410c8c0b09b208ea037c86f10d221842bf84d91955019642b88411092214c42288510432369a019c065059a376c0198083196a01bc3608e1c80df00cc0328ddb0d46071c50586bd05ae1a84041827b196a12dc03784a9059a190c317861b02e2215c0fa82fd041e16a412985e91c020d44191864b0cfe1b5428b84851086380406188ab116222bc45a84d90be1030e70080c3110221f4441888709b2173a061c83b19662142041c06f0066071c50580650d7a0b5c6ed82cd0c5e186c0b88845109e210c41d85d3010621f447683371155020e1bd8ef10fce1d7c41e8749108101e642e821310b101be35086a304c200cc0e38a0b00ca1af416b82991bb60b34317861b02e2119425984bb0972020c0378e851d0215fc061887910be229c08d8b6500f1030e1788840810700cc0328ddb0d46071c50586bd05ae1a8413d84b9097612cc13086430c5e186c0b8884f018620ec6ed883d08ca1af414c82cd0236020c57880e10eb622f44b185d30b31020e45d88ad116222bc454808305fa166410787dd0b521ee41148a510cc622d2061ce010afe030c49340e199661e7447088db01870bf43318ae7032a08a2037c6c1172201bc36340798eaa2bc2037c261106620c43a9883d109e01e4037408390ba174c454407984862112037c7590fc231346b58115023a3bc41098287108a141c1bc837100e9018e43788611c2a2192019c1c71416019435e82d7059a33d403c862f0d421a8c1308ddb015a0a64046817100c632d425c803300de1d52019c63d1ae2186c427884101061c44385877112c60a1442b884701c2043c07c81ad107e1c443b88285050e1a743b581630c3615b412788530272030c01981770d1615dc28b8c711b1e2c24370873b0b5d018e0e38065059a33d403c862f0d4205c403184b710ae20fc426884101063454153406f9ae2020c52b4063838e282c03286bd05ae0b3467a80790c5e1a8425486a304c2376c0b182990c3605c403784bf0912020c42781850b5618f46b887110d3a1dc43b5883f1082093c1268287050a00cc06180fd03b6052c39e872500c506166b8807d109a211c42287330de20dec23d8b0909b2173448240e18b3a2bc40f2406f838e282c03286bd05ae0b3467a80790c7a0c9c31786a109521a8c1308ddb1ae202b4053817108ca16345c8854f08ce11a4006806f01c2062c700820d030a05720c5c3ed04550616388856d106604e442b88530c16142442840798d4212a4351826100ca376c1668cf51ae2071c50586bd015a0b5c14c862f0c3605c40fa83cb0592062c2f4807906a2378432586631c0208340ae8b310309057643b88ad116622d445888af115214640ae420d913e226c44b8893073619bc55941859ae21c442b687710ff20a1c1428853109603f430281851509062e0c58cb70da1062e30f825f161d050e6f280878c3e1b5203cc3cb03ea0b240b885e906a2192c3318e011082211c598884d0aa235c434e884d0e661cd43b587110ff21f1c424883f065a093c245818a80cb071c321862f02e229e458680650d0201e41e586d30da20d44351834103d61514107808719ea0b2203cc065038e190c586895302e218bc53c80790286))) (q (q (ReplayFast.packedGroup 6 0xd7c00e897108321a5410781e705fa18547ab40839082019442380330bba21440b880330bea17740418a21030a017c2e580fd05fa048405a85e912da145c0a08a890f761d5c427883b10861ff441e41418952030a05ac2fd02420e6c1a883230c96197436a8e010a2e02d4572412198fa1e4c0a140fd82e200cc2fa8a2100be018425c80c3909e20ec1ae8679107902d6257884c812f0e6c5718a888107019401985f30bba17d40b888d1144205da02fc05f144201e6032884680bf019402f806781f2211a02fc065023a00cc2f985dd00ce221c46d889f11d6118c02f850512462a0404b406780ca211c01985f5107620f405a88410cf22a044214065806617cc2ee85f50b9605c403c808300ca019c0618775185635c406487630fd61f3c42b885101fa12d43528261107e0be44b0883a81fb2144031885317a220fa061c0b500ce019403c8477006617cc2ee83b910a220fc0618d71042235445a3887b09ae3652061c0330bea17742f98851016a15f4041885700ca04744258079101a030c3f584d709b22e5c4de88d6818700cc2f984770772059c05a4067806601e413a82d30e561aea032c07904e200cc09086bb0d720b54019807904e2048435c89a908ee047407e830d06be25c420c806504b6127c03484a10052331c225868506a501960b880330be603f404185f508ee01e413885dd00ce019442b811d02422d1c35c84d7135212a4174830f0186192c6e68e0102821b9c0ae8167963a1c3a0aecf1d0a3613ec44041418d9a20cc41887b108f62c7416741218c821a244df89ec81fb11dc03c89a907b600ca061c07908ee047435d86b906be0cf4580408380f20f2c0418a5303ae1ebc12886690a91020e01985f500f20c0c3c08083005219a4369847718fa25b422080fd028210ec1e585f30b9612fc35289ef1c1e35c405a861b089d020e1e5803300f20c0c23b85f306a2333433e8bc9028214bc35c8d7109ae02d43d4870e80f311dc08e80330be617742fa817101060f2c061815d00f20b2404b85db08f20ee40a085e902420d441bd864b08f61eb438789910db61e7c428407981060bf403c83ef0da901e604182fd02ba030c1e58477006617cc2ee85f50b9605c428b861f097e27c403c884882bb030c04183cb08ee00cc2f985dd0bea172c0b8877503920ee425f814110921a9413d84f90636145c369864b1531050608e80330bba05c47008b9f0c5e19740dd8610827b221c48b88c910da22d41348530812f0f2c01985dd0bea172c0b880971ae2145c3688a350c96380452b81850eaa20bc1334121920e062a070c2eb0ad9030e01985f31089020e01985f3108a038423b8121006617742fa8171027a020c13789f11a7a019c0ff81070936265a041c1210bb6215c4218121007a047423b83b90066177405a837b0be617d40b8881501060b6c26b82ab018620fa09ec121016a00f408e80330be617742e58857028205742ed8b910279050623b80330be627c42ed84be827b11dc5e4813d0281057644888c9119e230445382190afa149c2568dd08283243c47a857d07361dfc34984d705b6244209ec4d9162e1eb44d887b90f0e3d7a090c171109e00cc2ee8851006617d441d8843107a0dec08d86790f9621043f28775059a1bc442684d7162d01e6428884f095a2a243df89690f321eec3ef839b06f615f40ca8a050782263c0b3807881c30474425406f8dea2392032c26b0e56073c4e0405f80be025c037803301f2172c14185dd02e238042f9806480df00cc2ee805f042202d404b85f30bea172c0b8812100de30ac7008a9b01921c2c3f5883112c61f3c19f850911b621b454688ea80df025c108805f0066177409080e1016a04742f985f502e2050409e84d7172e0324037413d82e200cc2ee85f3023a02d4108805f012e04840a08bc901c217d409e81ab06762e5c0b54141979205040ae88e111fe0654491415d85f205720a0c28111e104f6108813d10c62e84475413d979208442c8806f979208443dd839d00de09944b08c1d049a093c46d8923078e0e5c2468141027a01741c941ab82e200cc2fa85dd0be602d4108805f012e04845e484d701c20c6442b82df05f206ac132886110ca35d443641ab842200cc2fa85dd15d505ae1e482de8243047401985f30bba17d40b887751aa22d1c2d9861b0c5e0ba426840e1816a025c01985f30bba17d43b187690fbe26dc39a80e10eea35445a38bc91846135c30d806f08f626241bd88da81c302d401987630ed21cd43ab89b70bba084404b85f30bea05c40648c2b172e2db45e48c23073a135c14c8f5f00de30242758baf08f61e84132835b0541017e1088097006617740b883cb00be1d8c0648c2b0c5e197451a83510a8a110430840c99c022032037c86110ca2a24436405f8796047404b8a81006617742fa83030f02084405a85f30b9605c406482e9062a00a4212866912da31f42208bc901fa3804406805f0f760994611806f10cd017e5e48211183a09341278c0b00be03847b688ea81fb18bc30840e184223804406869d0e16295c0ae87eb0ebe258c3d6833f05462ebc6b18511128e050443640c987962a0401985dd0be605c4369867d0cba1ae470084d714ae1eb44248847163a048205ac171109d025e08e80330bba17d42e5817101fa0f2c04b888510d622744638903122e) (ReplayFast.packedGroup 6 0x2184432828110e5075e70089171ede236448e82271219030641f8c37135212cc08080c110a504061288a5303ae11242a440c1907e26ac2ee89a9096630dc2028de110ae172c4288e0104e20304080852110fe018479688410fba0c144c88bf904b1040632686671099030632688d711a62a8408080c085031934333400389c2000a0f0c5b903c216d2135cb2316422bda132c01b08ba10742bd4255896627ba028c051103d094e13d8a90848701bc21d84a282af055c55a423b89ba3c9c246422d8bba0ce43318ae713aa1a3c191843b0051089e33388f6823f214c30e884e81ab047c1a7834d01da082c00f40418cc634ca004c00901aa001a004c04101aa0022106cc3909fa0e8a102c52b05ee1b1a0ffc2ad1941079625c89f281b709bc12c899701b636c20e7c0db00d905de0bb816a83932cfc41987bd157a125451d89e8838f142c66582da838b09cc35241bb9dfe24d2001c9b70006327a0d5c217009208c20cec15519ad025e2be809683370a8c21a414b84c6052a084c22502110656360878483271614349408b88ee0ee2022c4ab104100e62768038801b0114006403f807e0032015c02b00190026004808a800f001c045406b800e01aa036c00700d902b6423884b19422152051c0ad01461c620c5c5ed09760e1c231801107b105ee4258519109905de6b083230d7d05ce40a884282e3011c2a18a3282d71b5436986750c3d059e293889705e623020b0cded11d50576356885482a3161461483ba829f13743c8414b8a0233520a1cc730469050626384c501220d644a0409b8236026a09bca110459026e04d82ad16b104d606f8348821b13641bd85d3100903f625d86a481e7243c5ce8914818318747008aa10cce20cc418887b0fc2089c6834085880a11ac07e807d0bca07d40428033021a004c0798273029e030453f860b038a04d2079c83d0c7a215c42a88471ae2210c0bd8853108a213c04d85550afe18741bd80f2821b00cc07e80b500fa07d40428cbd021904862e1816f0d2d043642788551cfa207c4d88e8f0afe18744238841109a20f41098f7a821324d4156817b15a503f6276807c81cb0eac2e040b583ea215a037c1610da9019e134851480b3046c41d404392021cc44dc40198032019c2318059125a11ac2368043109a211c019885710aa2f6c01988450e0603d441e8581109601bc42180af181211ec27589b90bce12944c2836f103e20a4034810f0dc61d443ec8c150e52131c2af80e500f501be019850d0b021eb44db87b10ea21f5441284c5098e157c7528df70d620f7c03880e30c360a6467980b7052a0ccc08485e7130d010e019885508d6118c033801900861c6c23685e70c1e215c05a849908de10b42e284a9080a00cc2c0892d01de01bc4268d1110962144420851b167e134c429406f91a223ac03788ab1e16218c2e88ae111da18b410240ef880a0182021c4050032019c70e846b08c6212c00c803310aa019c42b80b509321604237846d125a010c42885dd148a01dc15f85c50612042c5a28297053201c4426851b0e5e1b24263404388d6118c425801900661604033892d109a16ac0218856816b101400c846b08c600cc2c08067125a1a844f985e710ae212c70e884d0087146c02188330f62211c057c70300f311ec3d4884e8087214442b84d30d86105c42b401980ce11ac237846d125a12d400c89cf1352172c352826104f200cc2ee85e710ae215403c83b1015e145c29e8029008635c405a810f026e00741f981931c02032434e87630fd61d7c3e789931022221c5db8858816b35c4014892d170a03e40648e010fd620c4388869d0f9e1dc43af881105f215b436681391f0204340bf8454815f00cc4e784b508c611ac23784a71a5e033c2ba857908ba1a341f88a5a80f3118c235846f004a14e422c806b094e15e42b88447069603b428984210d29010e0cd8307052e37141474019939e17d400c85390a7a00a402184b508c611bc23685dd0bce047474f8de903f203ba00cc4b50032101c2fa89ce803300642ee89ce80d3210c15d883c803300cc23184b50d4a09cc350846d00f2129c03480af0bce00a4235892d016a006409b8b8502a203be07c8e010242030e0618840816b03bc2ba857908ba144a057c4b5015e11642b840af896a02bc07780b4815f02bc05ac4590af101e61d88439004a00c2033c46d00ce01e405a80fd096a14ec27886d102862c542238140828714ec5f38b51132a3ad207ec03301f9050625382550d4904f64228b0b109d03f6235846300ce01e405a8b21162a25bc08e8497146a03f4428412191d604f446d411d8d42323c35240b5816a152c36a40fd8b0235c442a8c1f1d4902d636a80b500ce24b424b854d00521b4c35086a5170a05cc13d40f9925a067429640b588de11b436a854d0a96010c74f407980f21e9a041cb15075a2a9a03cc06713f62c5403c827b0d4a125c5734079925a17946a1897e80cf019c2a6854b1c75019e36a831506261e5a032c83f107a270c420405f87c60f82019c033150201e2019c05f00ca020c01989f10966211a019c0670106019401985dd0bea05c4231814a80cf0194033408380be019408e80330be617742fa85cb02e2020c3ba81c9059a03e44738bc910fa23a446888e510c623ac471851914a2046c2be839b15ca1eec32587df0e3a)) (q (ReplayFast.packedGroup 6 0x1f43ab88e90bae168c0878af104c2345a0a3c84703aa02b403e8757136e1f7c109822502fe345c0a385dd0d5212a425e87a9108a04a423d883b1a3211fc40684f30ba62ec40248c7a828f0754056807d0eae051c0bfc26104f209c44c980c3021e213c2eb85a5197a05fa0eac001108505fe4c2800b0c05030e404883a812b160456a40018ea62744109893505e2186c22a817f052a163c08f829b018600045d388ea800311944e889350c361d4c178845502fe0a542c7811f01860cc4000858f0eae084c112827d174e099a000c5f508c626b42fa89d1137224d430d875305e211540bf82950b1e047c06186c10d562e4429b8a4110661ef40008c49038a214442284a91a3a212a000c29513a224d41098757054a000413085931019000652088390de620cc3de89d1126a186c3a982f108aa05fc14a858f023e0a6c1528a951372287c04a840d0426158c3ab86a709521d744268b1b00022e640ea429b88ee02b4061807c815b274415286ab01590a564e889b9126a1d4c1788a1f012a103422a82130ac60a9438087ff0c5617ec2ff8710851f102c20486b2850f0a1c165850a850f3d3435c4285801608020b3c6c302ce1b120dbc62719fe06da03ac35900e90a0e2f6862d0b460a0c2d0416782ce123a141c7c3070a0e041004281950e12ac1b6855d106a12320ddc5ed1391050e08d8269055a26e40dd8137104a18a410b82150eb2050c54b41f388ce335c0d082010b2a07ca132c0d7000d095e66b81a1129a1c62100c6130c2e110c1f941f385da07866f4828e83a3009c011855682cb117c2f984bd002215941ee836304ca2ed41c781e517b205920bbc211044d04d636881350da505ae2d2810717a9058e22286d082bb1ec4412815c81d712e44f740c98bae1682061c65b0c25030626e82b2810f1b44369831d156900b6677850e801f00b40078ba8805b00b400786a1010e1b540fc86690d0603ac0144087805a19ac30f402d805a003c4f8883f001e058c01689ef109e1a9413b8261010e015c42840879082210c41d857d050500b6064885102ee003c35282610d42172c061802d02c6210442781d104f200cc043816b0c6e20f40f088931146228431a80c116e6211a0f0c1e110ca23f408f8cfc83c315f43858a5712d21d540f088611012237a0f0c39b1b51074600786a10bea003c35280c304f505de00786a50502030c36983511b6600a4189827a818703240b1800f0d4a09cc0618850805b058c0168d7082c71b4c368831d0c3d00b60168256819303246d983511eb200a2064c83f0192003c35085e5107503260b18245001e1b44352861f19be09ea043c313062a00a430f800f08b20d0c352402d863613e43698b5d0a82187c29f81f303a1003e0078057001e00b404383210646187c1004087810e35c4064884f0b9212e425e84a903ea212c423884f0f521c3c27080e180662152064c00f010e00b425a84b9097a345c064899504f6032e2eb86630bc22e6c0b68e410b4903262eb831313b20522007c4b5109200cc016800f06420c8c0148177062212e425e84a903ea33d422c866919ba179c428884b108a211c427885510a613847bf400f810e210401682e9097212f425481f5001e03243b187bb1c0a00cc41f821901960fec5648d8b10aa214442388451096149427089670b0e0dbc38740cb9076210410c8cd302e634ec0d640c9907e21440438841019208646c040c9801e00b43168e2b0c3e28d2007c84f010e210425c84bd095207d42ac803310a215f400789b70196032444a889911460dec37240c98ab212a425c84bd010e2104428800f0afa086414282870191032e7b28892801f00cc0fa87950f761fac7028517146a214c4228e050afa0e6c2e6849303c2268442580cb0e120f0c37b800f112a0384451400f873608640a8800e850f28d428b8e04850b1eec0438f651081021e016831d063e187c3cb402d810e00b20e8c96519c906b64ad883c82a706040a480270046054c11581d106c62f520a4cbcd0301051e68b884e81c31384032c37b0c3a11ec4dd881c805b05ac429802d13aa2142016c841065e12e425e84a903ea1614032824501c2051c130826f04e2210c41e821316ca0a6c3aa822f109600b42e88844805b21142c2870b12d2193c399873513420e6c54484230a5200b439141478b560cbc25c84bd02d601940708163006621040fa86a30b96179c0a38149187e277c32a8d3c82932154440887d10f6221408f84e11ae9051e2c28b6510aa1f74796884e81c333d441d40658b0a16ac25481f5050a0a5452b87330d3a0a1c3d687550e6a1dac3a782610d3e381428b86d70cd619a401480b9107e20ec0198841080a2aa4423884301c20bac54f8149028e215441e884b00ca017422a82a309c226640d68372852b21046b88219090e216a143c5ab0e661cd470285170dae192c35185cb0bea20bc43042858b0a16ac4208285107e051410c87330e161cd44b48e050a2e1b5c32586a30b9616da142c5850b562104130828504ea35c4399870b0d3a1cd44b4876b1c0a145c36b864b17fa051459985bc850b210c2c2883f0507051407040879646021a140c4bd0b2d09463388cd719e606841c68de9005237c4194422789ba1c543008d6c818320fc61b89ab1352378420285cb0bba12cc700810103ae0304434886d10de) (ReplayFast.packedGroup 6 0x2112006c84d10ae13a423b822700fa212c28d8761001a014400a8b291b0623044648cc1118d0056028800d109a089c42b847700fa212c28d83b709d221040408825103e20a44d887510fb21b0c36381e31dbe13142638ed1086203142be892f0e221c9c01b807b002a023c1808560810311dc113807d1096213442b8ca10532003427480e900a21d8428d842705ba017441e86c709a60ba40de8291033202946614051801a11dc113807d0ec2213402885f310ae212c28d84e913360184213884100ba1b0c363864b05d231d41058207016e328414c8080816f146c0f18477084e209441487d910a220fc4278b950afa2d540be870881031ab430d868f08b6115c00f802901020a42006c84d044e17cc42b847700fa212c355850d001a27ac5f284a900ba12a428d84e90d86192c63a820b06960d1c27b801f02ea186c5a18743103e011c3a887e9016d05d614e868e801b1d844268051044e17cc42b847700fa212c28d84e9084e0c4c41e800d00ba208c36186c70e1a192c17485890c5a05d459a83d1033e083a02ec0031061003623b85f310ae01f4425851b0f92003402e8848801b208c363870d09a60ba42c4865f070208dc0068290844f2fc40bd83170bc60144426885708ee13a401c8061084e21040f6884b063a01dc08f80e91092209440f87bd136220fc42986c30492089a18ec391074e0e9418e861b023e19c461c865b02b2042c20a431d808a212218bc5e300a2213442b847709d227ac01c8761084e05ec68886c30c9617042e183c502d5014618b805105ba17dc4eb43198f6a03a2028c84d08ee0c640f6884b062e215c25b8cbb00a10c6618b884d10ae11dc420800110620c645be851b08d6212a18cc31710ae11dc000883102f62dea18bc5f7155220f218ac40510850c4e426885705ba11ac4258051908613a44dc8051107d0b7642b884d09d2210c4dc883f103e0b74424428383ea0a0a0f7c16303dd0c462b48845108e213c42684d919f50c3e423813d909e15f409e430d9592175c4d6815280bb20cc02e8836861308140f1892e860f080c03e430381b61892180c42b0e0a342a125c4bb049507be0fa866d0b8617041d383a5082a07060f7841a82b7041c0ad40b183ea2a7412080b11c6e3dcc1718ceb0ce607041b542db801e198c57382db04510026053800885ff18b42d1417b909a05ec68a885685fb1b54368831f0cd217a2037c06f172105ee42481f502f50bae46b838b121d0b2e6da83b1088e1842126c5df0cc6093466e429b84ea003c4e28c7705360b2c69942df84de015c15a8d3c824709c450183050246378a02ec7b10f7a017216ec9b11461037618d82fd0992037406c84528293175c4d5899b134a2b2466f87a705ba0524241816a85bb175c0c085c5156a29ea16dc02700461512060c9910f72030216bc5b70b750b562c585a283270e6c0c942d39c0a12bc42242b5897227c2029c0530e4236c2114c6d1045210ec66e429f930233bc66142818342335a136c29f0f05092e1c385ed07b20e64008422b804e008c115424799ae118c0aa8368829b053466b423191a6174447c40fb81f6040a065ca910cc6032c5cd8439024105360a6860a81f717ac1368c2681d3047c35640c18496124a02ec7d90501013e23b84bb108a213426e84af009e1eec3de89d10fae20cc35880c10d95013e10884dd095e0b4c60d839718760f1c0278831106e27443ec8b5b0182136c5f5404f80ba08444ff81e301d2091c38487590e2e1b8c07d8c4b04620ad402740e98fae03a2169ccf9101a1c4418087d5106203a205ac0b511f109763d687b91c0906de1cd883b1832133a097c5e7142e04ba010cc010a4e138466786c7167e078c10286e90f4a06dc513848d12be1eec1ba8020836f15f429384e10b5a0e7c0db83e90ace1314314874d10520f9a033c885113a0c5c463886b00ce246a12cccf308260a120e7c25d039e0962167c997039e30fa166c6d3052e0b2e06c871e857f265c61f832300d90aee44c889d1136216c0868892856718642208414849314744ff8249092103a60f18b2701d10aae36986d11c562ad2151c26f139634f214dc2bd18ee30cc55a42958c5a1624347845906ca184213fc4dd16861ac426284c7037210040498cd88437086c4ce4267898e09fc363424d8bbe29ac0f589d482c324840b08f36845f02b4418420d88e621220b3c16703da166a0eac5a506c626120b1c5e5026b19b42e081630269063e1378cec828f13744dc41238e0e002205ac57d11ed025634786910b86170422c845f024634c40ac40018002215c05a89d10d56003c04a40b583ea000442b40ad800202d4425800110ae003c05684dd109902b64e88ad4800302b40a38001031e07540ed88c683ab051c05681e50002063c4648213174d063e0a380ad03ca12e43a98757054a084c1128c37197606b44c9810f08ca20ec40481db120607544088b2d05f2063c22a41db89722ea20eac6fb17ae245c32f891e831f1d5c61b84b9197606b4117802f0122044408789d117961b8c27187470d66186c311818f03b60774126876510661b3426f846508c60f3a0d6c22502ff06b441d4147909a274415289af181a02b64e88147015a327442640ad828e02b403e89d1054a1aac13e8d370c3605fc2c7872f0cb61774106861282ff27441528d370c36)))) (q (q (q (ReplayFast.packedGroup 6 0x13a46aa882510521ec43de87d908f615741b6844d05720e44196884880ff17740158477179d010e03f802b010611dc00681af0bae05ec00b81f510962134274883d00861eb43d88751104a131c6508ad500e20a642308840808720f42c78477084e13a423d883f06da084442485350232186c3dd87d500863dea041c079002e094a03cc02b02f6005c00681f51096213427480790b1e2b2403f8843107a26e441f8849104a20a410887b10f7a1f64021871080f313b4006816308ee00ac2138017109a13a44ec8843109e03a441287b10eb211f423d883f107a24fc6a3405d904a1ec403c402b963e003200bc017001a00ac0ab800d002e00ac041805d0db1020e33b872d162a328a02ec083125900ae00b800d109a13a401586ad0c3608b2015c477002e00ac13889a9176612fa015c84d09d211dc213817b10521f642ae844d002e00342ee86a119ea093425f4017801a00ac23b8017097e0c941db84a902f607d4425884d09d2017413782730126163c141802f003e3a92017c4e9104a207c3d8875108fa11ec4288853098a131c01783fd06b216140028711042a20f2049c27304de005c006802b08ee12fc192817b109a007c4208843030a21441ab8c6f1079023e144885080bb00ac23b8017097e17cc3514043895612343c78d6e802f26a4006801f005600344f8884102f607d4425884d08ee33d435080690be6109c00b8842805700344268043135233d4350801f0be6022c4f8884100d200aa021c043001a1e8c08f84b7109a13a423b86ab02ba02ba028c67b108501364298045821e0bfa021c00d109a33d45d486610bce1c6c3b086a30952098400f8841005720ec42284e91d4a20943d8847b1a320dbc41e8c15181213ac5e54017907a084c00b401f81ba13e200bc4e908ee07fc1568043104a207c09b883b108a01243d88751022e044468c814108f50036006884d10ae11dc274801f135610142ee807d1096146c0158061002d00ae426885708ee003400f89ab0bba01f4425851b0be626a425484050e3609c435584e90362157c07187b70056056c61f82e90b621b1a015c84d10ae11dc00689ab0bba01f4425851b0be6101413886ab153a09041518299008e32842a18824803f003442b884d108600ac425801f04de0bec112851b09d2017436381e3040a01343ea855f172a0cd43848ca10e2e0112026c4e904410116412881f10521ec43a887d908fa131c073802f0099007e42684e910ae210c015884b0a36360c420801f107900e6156883c8057003423b807d03da00e4420830700c100564d887510d8e0054361401f8a3613a423b86ab13720ab4412881f039a1ec44d887510d8e078c10284c5098e24c4174843100e20bb4382892f18aa1e2c393877b003e02040468043090201ec258835907fa085c1bf859f07d1005e23b884103da212c122833102460a6465081cd103e26c43a886c7002b078c26284c7018a10c43be400d88ee2134006884b03da210403e885709d200e403084050a3e3a947448b75104a207c69687590eda36340cd883c801b00ac41987b110620054006884d09d211dc02284e910ae2744356851b0ede131420086b10372131c049858f06b2005c3c6837f0962000a015c84d10ae146c00a800d09d201440158be108f60db42c48a3c80572134006801500a2215c28d858f08ee13a42eb86c30c962e6c2e1839103aa041c015861b01920db4022c70308f500ae42b851b03c61b0c36384e916861c540228825103e10c43a884c7018a1c14497878b0e4e00ac40d8081090211f41ac83fd09620dfa040c02f012201ea015c64b0b56215c28d84771126225c25880e508f635fc015836f0072180436f8c4510e9014642b851b09d21eb43d88751104a1ab435880378372131c04984c508021b1c36181e3018a10c44a34015801a213442b84e9002a00dc425851b00a20204449889d113e0264258857d1a0217343d687b1164e2ba4313862913621d444a286c703c6131c062892e8103213442b851b066213a4040883310621ec44e8876f0d5a03a435884c5098e10042fc80930372336458b88db0e0215f43bc8711054e084415b4081909a215c28d84e90d86192c04087ad0f621d4441284c50d5a0274074408190ae213428d86c30c9613a4040808f0f8e209426286ad013b0f7c30d8610811f213427488570a361b0c04085f916aa078c04788d9122e12c468c8d3908f624bc1b7877b0f120fa426287150e9a18ac41481b90d61023e5aa851b03c611dc58b88db0afa34e4384870302f902060968b171c1901464268857006e212c28d8015001a13a42d580510102209440f87b113621d4426283df011e047c04c8b551036053c36381e31afe10c43008709013a1c4204cc893162e2272047c5dd080a196c03b8c390c2218c4082860902b2260470e40818bba1ab4074861b080a196c61c868f03d236940ac810b0c29014623b8038806f11dc03e8039002a11dc0f680ef108100560068845109e2134274800d002a212c7b38036802b005442b84e90a363b7c02884b1162e1eb44db87b10ea21f5441284c70abe1ab435880bb03720262028c8931a4222f200ac4e91062274401b8015109500de23b86b100fa07b401c8e88802b13a442b883113a203a42fc86b10d5a06e43b7851b098a131c200809319b213a441987b1162e) (ReplayFast.packedGroup 6 0x8c425802f0042012422680308043000c007800100ae0044243819708ee01f442584e110ae010c41288331942059c0dc804b0c4e00841bd847b0f661e6442183bf0562081421989468093000c007800100ae0044243819708ee01f4425885709521a7c02188251066328414c804900970f3c76f4049804219142be80b51da2329a010c8db117a00844694043909613840088664806f11dc000800300ae01f442584e1090e004400788570d4229b42548019005e186c34881e70c2500be270847700ba36b200cc197023e065471687ef00ca247a00bc6131b361a52000c001109e20f400c884b09c2005c67a8011005e20943d8883b108a174c5578143178d00be42584e115aa26e465088410532048c4214019802e000c67a8001002211dc03e81ed13e617745488841096a26ac1308019023e214c7a888250fc21d64015888510b221ec1bd85d3103900ae061884e802f005c0008011000604a40bf802b109613840008003005e209440f8765006e213c34d89b1001e215c2bf883f0afa322c4288d7f13e6149c197403785c21c42017c001002e004400181290056212c270800f10ae03a46d68ca10c3606e401b802f107a10bc427883f04221c4452b870b0d3a20cc3ee89690ed6322c41d819710a22f0c5634037800600ac4258dad0c36000427080e9002e0044094808f005f27cc2ee865b096a0252015c011000211dc001800f10ae005c09486ab00fa07b44f985dd1522210425a8261003200dc017864b005500de08f8d37107900be412881f0eb226c449b8810805717744f984b500322a442e085c3012a31a4015800b06ce056401186090112097c2b584d4805712d424e83af0e6e1834095834706961adc2bb40198cb630e403b84fd074631944bd4017802211dc001800f10ae006408e84b5002e212c03e85dd1522196c03b827b024211c439b4019800211dc001800f10ae00bc00b884b00fa021412940018022006401580011096138400884770006003c42b804900862ea425488490a4e38143dd87bd13a21dbc4198ca1006e1ab2024c003001e215c56480168057179c015402f80220062015c011003226ac1228001107a212c0088003001e215c42181ff104a207c3d887bd1362081427084771092211437689e5072e32b460482f50e45000600884770006003c42b807d03da175c420802b005e0124025818102aa05ac10483631736192c41e800110622fda025c00308ee01f42eb89ce8093000c008847700fa00ac2eb89cf0087175c0a9402f8bae273c4d5830c8057000c564847703da210403e8011001e215c67a8a91005e192c0158b2a805f175c09d8b9b02da0752015c831000220f200bc83d1092210c41f82f313c9004665a8002801b0f7c67940058022339c0d94003800a00ac0068487000617cc3b080111336005c17e8b23005e05a406f8cef058a1b4c166845b138e19740d2841f00162de41eb4017800a0034001876102f617cc4cd8487044a00ac00b884d1082010c51a865d008b0b240d385e8808713a402188250e82210a021c1730eca392c4288ea11086161410f402f96460bf42f985e90e3e115c66e400388ee000c31c8043005e1c4c4264043800605ec0068005005607d442684e908ee1aac51a865d0da6037c2f484410086186c319863115b61f140b8829e808728d4220865d0c2100be015847700062f240bd884d09d223e448b88db04ba2c5a001c00d000a121c015826b1082000c51a865d1abe2ad436982ef03d607c40cb82e50c36011442882190279000e002800d04d62104243802b002e07d4425884d08ee000c0cb8e01023e0aec10c830f122e21b408688da800700ac42880051a760034045826b1082121c0fa884b008a20ec42180030465001641e802f001a01345648017000a06b40dd884d08ee1c0c33d804303ea212c274805104d621041528c3d10762114429883f009601242c28b6502a21c3c40f8755072a0a3c150404d80be010c0178017109a13a423b8703107e084403c88250f621d64388804d108611ec2758c091a8e161c2f7884506ee2f2c41d407989d2034a02fc043005e005c42684e90bda20fc026882501a5013610887590e22210c6a385850099011600b883e808700ac428402f805e00140158017001a21342748045008601461358b10808b07d44258e010cf628d432e8517156a021c15586d303e23a2430d86190d660f7c6174043801a21342748711104a26e41358841054a1acc028811e805f00140158017001a21342748887110a09ac3b08d7110f612c467d4005802e00ac00681f5109621342748477107e214441e8211000a00bc42783110afa17dc38888251372275c421402f800a20f400b883f04222124015885108ee109c0bd800d03ea212c42684e90b1e2b242f78d8d108608ec4dc82ad073604dc022802e800b20f4424802b10a2005c41f8477084e05ec006884d09d220ec0d68043109e00142c28853050618e2002c1f5109620fc428883d107606b4021884f028a08441a2880d0d3a1c4452b8ab30e1e1eec3e387ad0736380c1e384c5181213ac14183fd000a2f2c42986ff030e060c02f404384220d142be8c8902362034385869d14ae1c3c1d0873f0f761fac4b1875f0f5a0df41e381ab09d604fa015c07f0086177400b800d03de047c03c84770056109c0bd81f5109a)) (q (ReplayFast.packedGroup 6 0x215423382e90006335c23182810e320a6467782c704ae192c4ba8009004a034418f88570d8a20cc4188abd13a21dbc00c825919e600ec1ef8411081e007c0bd84c509ba08e41da82eb097617cc1ea401f897215ca00cc47510a900264a48c9a80070124232801f01c2000c1388a031ba60c140248cd702162d1414b8df10582001a001c04b003200b4024827d0012118c001401593a22d0a001c11f1096000c4198831157a27445a180f305d6015c13780fc800705ec08f885710961b0c36380f305d213743568015104a016c3de802704de03f40968003095e2122013c84b10ae1b0c0178f81187612a4013401582f6047c42b824513be096c1398057103e26c4361801501e500263558049001207cc00480490032212c30d8057103e26c4231804910ae05ec2698cd68013012413780090c6233bc291400980920a042ca8de90012277a025c6ab0092012c31681f319ae049c32f404b8032213402485e7009609bc0af8cd6809700b442b884b0a36137441e884303fa28f2017c8c111f2384443f8acf126900b60288049005a09c40ce8dd2805b01242ee802d033a30e2016c84b10ae006402584ef00ae207c101824504fa01340bd884d002b1d444d8806909ba005441e84dd005e0164435802d1231015e5a186af11060ab446240518092175c5d28246803301240f280188097012430d8251023d00660258049186e006441e82b50091013623180488097012461b84b913e221e40f2801c803f0c6c4ea801e805b26e41568269103e07344d887510ca200b426384c5005e0c2403983e502221b7a024c0330061011e59e8ecd01b2029c003404381b2049201dccef071214cc2d3400983c2002414b4037855a052c10880f68063211c00088548023177461c81c100ee27cc6f084b3002225ea017c9b914120ab460a8235098e13140e68091086200b200cc01901c1009e0118026805b26e440f87510d8e0bdc15683090e4e131c040802c804f08940348857003a1aac42182ad08ca335c42580611082009c36386c3040a134c17480f309ba26e440f8751098a24c4263843100e20c2477e872705ce0204046802d818e085c03d4027803a1194425802d1085008e42b801d108600040e2884719ae1194607884b00462104013802d906227440a3884c804f134c386402390ae089413e8061015a07144188822803b210c00cc01d0032005c25c800f10ae089435580230d421a94130802708ca00b4017884108ce335c0f981a116c619f434382b30a06028c2bb402f90960bc405682131062290465383cf01362192016c463002d00a60568e52804f005c25c82250239008e00b8021897213d200ec017097213d400e800f10ae006408f8935104a2af43f0801702ca065c010898908c6018a010c4631c2d007600c811f126a209448b801d10da313c0b28196803b005c25c822519ea047200cc1db002f00044234011832210fa001ccad1091000600084770006003c42b805700fa212c2708011175234ec2f384a9096a29b468881670c960a5438685271c221412008c4770002000c02b807d109613842438011001e215c00b899b04ea27bc254802f0c36047c02187c7104a20cc6508299003a08fc00c81330479007600e820b01aa00dc1748adf0d2900660528299001e215c38c8745108203b4059826706aa145c3468576802f008c0018001090e015c23b8017096a006416f826f02b6265c167803a8033000c007800100ae12d4254847700fa212c27084870022215c3558173003200bc30d8049004e008442088430e82360c41285270eca3a82013c01d0ba90086243847710ae33bc0c481bf0332397410780470d220b6432587ad1362059a00bc02300220004001848700ae065c007885713e2005c226845d08b200a405c8021004e1f84018804b005a38047168a8b0329012e001800f08ee000402b807d109627c400b845d0046116401480b90d421134010802700621d9429e86870d4a09842708011108218f441f82190fda0864127805b08da0b2c25340318002000c02b847700fa212c27084870d56047c016863f0006003c31e885713ce166c42080010006121c02b800f10ae00c432b81d903ba21b4464826d113d00c608f85f9004e000424386e9100e19643b288411eaa15f41e940278002000c02b800f08ee01f442584e1090e1aac42b8825106636b465080e9053206e428788410c7a0584731859b0552279c3138657128d0086000800300ae003c23b807d1096004442b8eed005e010c010883303c6059c32b8504802f008c01880010006015c00789f108ee01f442584e1090e004442b80271dda0064017861b002d00c6000800300ae003c4f886a108ee01f400888570c961a0c0138eed02ce010c4194027804e009429e8579019e11b475a4027805214e4018402380220004001848700ae065c23b807d1096138400788570046009c3258dcd03ee07e40748c3f104a207c55e89b10d86333c28b8f11096a273c2c186830061009e23b80010006015c03e884b0022009c13a89ef040e12a401b86950c3600ba01bc56f08ba068a013c4770002000c02b807d10961384008800f10ae00dc25a89f1125a008c013800b00d60ec425380f90a2e0c6201bc023004e00042438477006e012c137865300da00ea025c01100060004776847700ae01f400781d103a6) (ReplayFast.packedGroup 6 0x454425800b006f0054425802710a220cc3de884914a22112004c857000618f40b98008805b215c0018027000e098413b826f009a18f40bd800980122b0441140278066009a010c5dd05b5007e401805303bd00664cb82bf06050056003884c8027214442481f51096146442284af073620f4019823b10a9002e3c38842800f01240018841001e215c25c81e500421a843528261000e0ad431e846300121d944198b290a2e027c10640098006210441f821915d5001e07081e5001500160078003146a1974231804480070134424800910a200cc42a8001108e004c0028003107e08440038de1036e2112002c0050629004e00a8013107a038400080eb108d0056009883d080a00cc42a804d0012001c14d87d1057a09d469d899b10ae043c700811f037e172c2f981d70b321f7471982e9069e0a4c06680f08027210c002c049003e004c00380050b1e00cc42a811f003200243758331000620fc00a802d0b9a0e6c01b862110ad00de2fa803310aa000c41f81f51096121c35080570952030440f402d802a01340198855002605ec00380050b1e047c1988009005a215c0fa884b1bc2121c02b88d716960b4a016c04d00662154009817b000e00142c7811f000620fc179884504460a2c01c4015806621540098007000a163c08f80190662000c41f802d002a215c6338a3918190056026803310aa05ec003858f023e00240fa884b1bc2235c00a87bb05a500b6026803310aa004c00380050b1e047c00c80090dd6000c41f83b70b9a0e6c01681f5109600dc01d87bb0fd629446058a04807717342c7811f0dd61f7c4e88015185226cc3b980e910d208741b884e5022500de488833f002a1faa016c019073600142e683b70026001c00486eb0b1e0cc40268003107e215c63382f3146203fc4198abd067d004e00c80050b1e0cc40268009000e000c41f800f097213d40b2885714ba06541798ec7073603fc429400580122144024800510ae003c0fa884b009a001c0198de110aa004c47b811f121a236400a87bb14a1004e0198855009a0cc40028857001e05ec0248de103ea212c0048003000e20fc5d484a90026007c70287bb13a200b407d8037137220f201bcb7709ba30a41088882805b179c3518b23009a003c17e8de1000e000c114827b0e3e1b3c00e804302d22d0409382c7170d007e0268848800b0384001883f05e60cc4016883310721d643b286f3000a20f413181b5006d001600f8017000e047c00480050516062a002c003000e007c08f8009002e004c081884508ca0cc4001883f05e600b44198009003e005c003811f1096214455e800903b6000c00389bd0f7a1b04026803b14a23844002403b8ba220ea00fc331000620fc179801f005900160048003009a001c00e80050206062c788884510a62b34428402d80021b040048003009a001c3628e6b0e1a3dbc0ed817a803f20c44e88001000620fc17986c10012013400386ad0d5e0284157801f03da28fc47288ed11c6387c0fd84e307ca33e410d86fc803f20c44e886af055e1ab40508299126a1fdc4198abd000620fc179801f005900be1188864805b1b04004804d000e09f47c088871112221443f8585017e092c0fd887b07fe0e6c37c818d13d1007e4278cd71a26007602a812e80330024428400b803a20f2004c01f005a002430d800b0092175c0018ba501920e0c23182d5030208ac0ac400b8016002430d8007023e1aec42a400b800e0024005811f10aa186c02489d3129d002e004861b005a007c0248ba50bae03242d18383039604c423182d4801300242eb8049174a00b400f846306d22bf40b5400980923034003802d0066215400586ad104a1f840048857005e007c024803d0662006401d403d805a007c0038003107e20f40338211003500260208008807700cc42a8911110621a44868f2d1bc2174c46b4019800e00b4019885500161ab441487d9103e26c441287e10bba007c2d58003107e146c0a78b5503c6192c00c89f30952213c41d8d45172a31d422686e904161a3c40386490cb20fe418085d31e5a20f200cc003107e00b40198855029e146c003883d02ee232a005c4c1005e00cc42a8813005a1374441801f10d2046c001883f042217740248109118a01044f9885717b20064005402f83ca0122016c03d004f08e442a400b801614da00fc04908c6007a012c4650091007e02485e5174a053200dc5d90e21006628b806e801b000407040098bba198c5738b230946090c66e8a910d2e11140b785c6800f00cc0188287000e118c0bd84651096002466b8ecd167a01c414c80470036192c36a88570d8620c44e8876f0032003426540078012335c7668465167a029c00380cd004e011c25c8574803700241b0400b8972013c41e400999ae002c233828d08ca099400d820105a2118c004830b08ca215c00582651e9202a4051884b08ce0a34038898105660f7c21b801f1722132c3b7883109a50026005828d08ca119c06b8003001210541598a350385002e232802519ae068438c800b050a16547a4803305d9002e66b871900160b045b1400b99ae1c644a8861b0532118c0d0800b08ca0ba4016802f12de19cc1598a34805f21540bd80bc805b335c23281a10016000c00781c305a21052013c1a117ea0962012c467004a0af473d8719007d0096232884b007a))) (q (q (ReplayFast.packedGroup 4 0x540fa884b09ba00140018e8904a635c4065884f023e1acc00d88248003001400380031082018401988550002211c004820310ae00cc42a8463002d00260198855000a012400488570016004c00b84b3004620f200bc005000e000c420817b107a08bc5944013800e215c0028855038a12cc0bd883d0006210401488428017001c004800500063872004c0491bc2013400280150026210a002c487004e21440038015004e0014005803310aa013400c8003108200240fa884b09ba005c0bd8dd905a60f343dd4019800a00cc42a80090cc2047c013800b032e00540fa884b09ba001c02689f10952005c137801f0032041c54e82990d66207c3a88e3d0faa000c120805505c606a407a817b1082213c2ae88531d92100c2628075098d00260198855000e009c005804d02f60014001885700123ac40168851106620c455e88530072286c254801d005e380c0e4401d804e0014005803310aa013442b8007005a0024001817b1d6220c44198abd10a600e4428864d006e00d416b8d270272075c4cb8c3f01b600740c78cb9058636ec2a48b671c6e0fd426a40398b96179c6938e16801700cc6f08030800b01246f080048013001c0bd8008800b071c23180270006002c243800504de198400f8019020e02c2005c463004e215c0018841002a) (ReplayFast.packedGroup 3 0x2400380010bba26ac008811f1522098400188411a6e20943ac802a801320f40048005076e001c00085d717b2345c13089ab107e000c5648181027221046a680ab10ae0ba40a440098002000c4208763015a2eac42a4007822a003442380331bb2118c00388550ab205ec00283b70006210416987bb015a20f2003c04d109a20f4428884b001e215c42480031082038405687bb000a34743768005001e215c001884101c202b43dd884b1092347425487630426000461b86a5107e098413c82f915d500160248de1108900060198031001200042ee8de117b2001467a8020800b00cc42a80090bba00045ec8de1026a)) (q (ReplayFast.packedGroup 2 0x9d45488005090e34ec68e81930f761ef44e8876f1066000c41f801f039e04e404b827f1219000e0008049000e095442b80eb02f6000c40d8840801300040038d3b109e00040038275152221440008049000a001c12a80eb020220fc4f784a902f6000c42081791bb1001e02480070002276441e803310aa) (ReplayFast.packedGroup 1 0x250002001c13a8a9110a20004024800713de2bd400488571096000400389ef0952266c2e5804901d600cc42a825502f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1832177 : (runProg 6 (evenMask 217) (s1832177,get4 s1832177 0) p1832177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h56 h58 h59 h60 h61 h64 h76 h105 h122 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u120 := (R (R (R Z4028 u12 12) u56 56) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1832177 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1174,(R u6 Z1915 6),Z2712⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1433,(R (R Z2142 u41 41) u58 58),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z809 1),Z4132,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1553,Z2365,Z3378⟩,⟨Z1006,Z1722,(R u57 Z2496 57),Z3614⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3874,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1235 57),(R u70 Z1951 70),Z2760⟩,⟨⟨(R u6 Z653 6),Z4072,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2205,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z873,Z4156,Z873,Z873⟩,Z1578,Z2390,Z3425⟩,⟨Z1048,Z1763,(R (R Z2588 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4018 u12 12) u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z695 7),Z4092,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,Z2276,Z3211⟩,⟨Z903,Z1618,Z2418,Z3512⟩,⟨(R u70 Z1091 70),Z1823,(R (R Z2641 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4036,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1375,(R Z2059 u72 72),(R u120 Z2836 120)⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,Z1530,Z2335,Z3320⟩,⟨(R Z950 u67 67),(R u1 Z1659 1),(R Z2459 u64 64),Z3572⟩,⟨(R u7 Z1129 7),Z1860,(R u120 Z2680 120),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1202 120),(R u6 Z1923 6),(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z4058,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),Z2170,(R u120 Z2898 120)⟩,⟨⟨(R u65 Z824 65),Z4138,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,Z2372,Z3385⟩,⟨Z1019,Z1736,(R u57 Z2503 57),Z3620⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3878,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1275,(R u7 Z1965 7),Z2771⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2223,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z882,Z4167,Z882,Z882⟩,Z1583,Z2395,Z3445⟩,⟨Z1057,Z1784,(R Z2593 u122 122),Z3690⟩⟩,⟨⟨⟨Z431,(R (R Z4022 u12 12) u76 76),Z431,Z431⟩,Z1334,(R u71 Z2004 71),Z2804⟩,⟨⟨(R u7 Z703 7),Z4096,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R (R Z2301 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨Z916,Z1625,Z2424,Z3522⟩,⟨(R u70 Z1099 70),Z1830,(R (R Z2646 u113 113) u123 123),Z3739⟩⟩,⟨⟨⟨Z519,Z4040,Z519,Z519⟩,Z1386,(R u121 (R u105 Z2100 105) 121),(R u120 Z2840 120)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z4116,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1534,Z2341,Z3328⟩,⟨Z973,(R u105 (R u65 Z1681 65) 105),Z2470,Z3578⟩,⟨(R u71 Z1142 71),(R Z1875 u5 5),(R u120 Z2685 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3839,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1220 57),(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4064,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2193 u41 41) u59 59),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z847,Z4142,Z847,Z847⟩,Z1567,Z2378,Z3405⟩,⟨Z1032,Z1746,Z2547,Z3645⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3882,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1293 u58 58),(R u7 Z1974 7),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z4082,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,Z2234,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z892 u66 66),Z1587,Z2404,Z3472⟩,⟨(R u6 Z1069 6),(R Z1795 u67 67),Z2606,Z3710⟩⟩,⟨⟨⟨(R (R Z447 u2 2) u12 12),(R (R Z4026 u12 12) u76 76),(R (R Z447 u2 2) u12 12),(R (R Z447 u2 2) u12 12)⟩,(R Z1346 u59 59),Z2022,Z2820⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,(R u105 Z2309 105),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z935,(R Z1637 u128 128),Z2430,Z3557⟩,⟨Z1105,Z1839,Z2657,Z3757⟩⟩,⟨⟨⟨Z580,Z4046,Z580,Z580⟩,(R u124 Z1408 124),(R u121 (R u105 Z2107 105) 121),Z2845⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4122,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1538,Z2346,Z3337⟩,⟨Z988,Z1696,(R Z2482 u128 128),Z3593⟩,⟨(R u71 Z1150 71),Z1895,Z2689,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3861,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1229 57),(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4068,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,(R u105 Z2198 105),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z858,Z4148,Z858,Z858⟩,Z1572,Z2383,Z3417⟩,⟨Z1039,Z1752,(R Z2563 u58 58),Z3656⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3886,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1307,(R u71 Z1991 71),Z2788⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,Z1505,(R u124 Z2261 124),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z898,(R Z1610 u64 64),Z2413,Z3498⟩,⟨(R u6 Z1077 6),Z1800,(R Z2618 u59 59),Z3716⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4032,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R (R Z1370 u89 89) u123 123),(R u120 Z2045 120),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z727 71),Z4106,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2330,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z945 u67 67),(R u1 Z1647 1),Z2435,Z3566⟩,⟨(R u7 Z1120 7),Z1849,Z2676,Z3762⟩⟩,⟨⟨⟨Z599,Z4050,Z599,Z599⟩,(R u124 Z1419 124),Z2135,Z2850⟩,⟨⟨(R u1 Z798 1),Z4126,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1547,Z2357,Z3372⟩,⟨Z1001,Z1705,(R Z2486 u128 128),Z3603⟩,⟨(R u71 Z1156 71),Z1905,Z2700,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1193 120),(R u6 Z1918 6),Z2713⟩,⟨⟨Z616,Z4055,Z616,Z616⟩,Z1440,(R u105 Z2145 105),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1555,Z2368,Z3380⟩,⟨Z1011,Z1727,(R u57 Z2497 57),Z3615⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3875,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1237,Z1952,Z2761⟩,⟨⟨(R u70 Z661 70),Z4075,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R u105 Z2209 105),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z875,Z4157,Z875,Z875⟩,Z1579,Z2392,Z3427⟩,⟨(R Z1051 u69 69),(R Z1769 u3 3),(R (R Z2589 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R (R Z4019 u12 12) u76 76),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z697 7),Z4093,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,Z2291,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z905,Z1619,Z2420,Z3515⟩,⟨(R u70 Z1093 70),Z1824,(R (R Z2642 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z4037,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,Z1376,(R u121 (R u105 Z2093 105) 121),(R u120 Z2837 120)⟩,⟨⟨Z739,Z4113,Z739,Z739⟩,Z1531,Z2337,Z3321⟩,⟨Z951,(R u65 Z1670 65),(R Z2460 u64 64),Z3574⟩,⟨(R u7 Z1130 7),Z1866,(R u124 Z2681 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1204 120),(R u6 Z1924 6),Z2729⟩,⟨⟨(R Z628 u69 69),Z4061,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,Z2188,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,Z2374,Z3386⟩,⟨Z1022,(R Z1741 u66 66),(R u57 Z2505 57),Z3632⟩⟩,⟨⟨⟨Z368,Z3879,Z368,Z368⟩,Z1277,(R u7 Z1967 7),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z670 70),Z4079,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,Z2224,Z3158⟩,⟨Z884,Z1584,Z2398,Z3446⟩,⟨(R u6 Z1060 6),Z1786,Z2594,Z3696⟩⟩,⟨⟨⟨Z440,(R (R Z4023 u12 12) u76 76),Z440,Z440⟩,Z1336,Z2005,Z2806⟩,⟨⟨(R u7 Z704 7),Z4097,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R (R Z2302 u41 41) u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z921 u3 3),Z1630,Z2425,Z3524⟩,⟨(R u70 Z1100 70),Z1831,Z2647,Z3746⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4041,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1402,(R u121 (R u105 Z2102 105) 121),(R u120 Z2841 120)⟩,⟨⟨Z775,Z4117,Z775,Z775⟩,Z1535,Z2342,Z3331⟩,⟨Z975,(R u105 (R u65 Z1684 65) 105),Z2472,Z3579⟩,⟨(R u71 Z1144 71),Z1880,(R u120 Z2686 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3840,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4065,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1478 u125 125),(R (R Z2194 u41 41) u59 59),(R u120 Z2908 120)⟩,⟨⟨Z849,Z4145,Z849,Z849⟩,Z1569,Z2380,Z3412⟩,⟨Z1034,Z1748,Z2548,Z3651⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3883,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1294 u58 58),(R u7 Z1977 7),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z677 70),Z4083,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,(R u124 Z2252 124),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z894 u66 66),Z1589,Z2410,Z3483⟩,⟨(R u6 Z1071 6),(R Z1796 u67 67),Z2607,Z3712⟩⟩,⟨⟨⟨Z457,(R (R Z4027 u12 12) u76 76),Z457,Z457⟩,Z1353,(R (R Z2034 u8 8) u56 56),Z2821⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1520,(R u105 Z2313 105),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z937,(R Z1638 u128 128),Z2431,Z3559⟩,⟨Z1110,Z1843,Z2663,Z3758⟩⟩,⟨⟨⟨Z587,Z4047,Z587,Z587⟩,(R u124 Z1410 124),(R u121 (R u105 Z2109 105) 121),Z2846⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4123,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1541,Z2348,Z3339⟩,⟨Z992,Z1698,Z2483,Z3596⟩,⟨(R u71 Z1152 71),(R Z1900 u69 69),(R u124 (R u120 Z2690 120) 124),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1231 57),(R u70 Z1947 70),Z2753⟩,⟨⟨(R u6 Z648 6),Z4069,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,(R u105 Z2200 105),(R u57 Z2927 57)⟩,⟨⟨Z860,Z4151,Z860,Z860⟩,Z1573,Z2385,Z3420⟩,⟨Z1041,Z1754,(R Z2565 u58 58),Z3658⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4015 u12 12) u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1312,(R u71 Z1993 71),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z688 7),Z4089,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1506,(R u124 Z2263 124),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z899,Z1614,Z2414,Z3501⟩,⟨Z1079,Z1801,(R Z2619 u59 59),Z3718⟩⟩,⟨⟨⟨Z474,Z4033,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,Z2331,Z3317⟩,⟨(R Z947 u67 67),(R u1 Z1650 1),Z2442,Z3568⟩,⟨(R u7 Z1122 7),Z1850,Z2677,Z3763⟩⟩,⟨⟨⟨(R Z601 u5 5),Z4051,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1422 u76 76),(R (R Z2138 u41 41) u58 58),Z2858⟩,⟨⟨(R u1 Z802 1),Z4127,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2358,Z3373⟩,⟨Z1002,Z1707,(R Z2487 u128 128),Z3606⟩,⟨Z1158,(R u6 Z1909 6),Z2704,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3824,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u120 Z1196 120),(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨Z622,Z4056,Z622,Z622⟩,(R Z1450 u61 61),Z2154,(R u120 Z2892 120)⟩,⟨⟨Z814,Z4134,Z814,Z814⟩,Z1561,Z2369,Z3382⟩,⟨Z1013,Z1731,(R u57 Z2499 57),Z3616⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3876,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,Z1958,Z2762⟩,⟨⟨(R u70 Z664 70),Z4076,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2214,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,Z1581,Z2393,Z3428⟩,⟨(R Z1053 u69 69),Z1775,(R (R Z2591 u113 113) u122 122),Z3670⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R (R Z4020 u12 12) u76 76),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1322,(R u71 Z2002 71),Z2796⟩,⟨⟨(R u7 Z700 7),Z4094,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,(R (R Z2297 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z907,Z1621,Z2421,Z3517⟩,⟨(R u70 Z1095 70),Z1827,(R (R Z2644 u113 113) u123 123),Z3735⟩⟩,⟨⟨⟨Z512,Z4038,Z512,Z512⟩,Z1377,(R u121 (R u105 Z2096 105) 121),(R u120 Z2838 120)⟩,⟨⟨Z749,Z4114,Z749,Z749⟩,Z1532,Z2339,Z3323⟩,⟨Z952,(R u65 Z1673 65),Z2466,Z3575⟩,⟨Z1132,Z1869,(R u124 Z2682 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3835,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u120 Z1207 120),(R u6 Z1925 6),Z2730⟩,⟨⟨Z633,Z4062,Z633,Z633⟩,Z1468,(R (R Z2191 u41 41) u59 59),(R u120 Z2904 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4140,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,Z2376,Z3388⟩,⟨(R Z1025 u5 5),(R Z1743 u66 66),(R u57 Z2506 57),Z3641⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3880,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1291 u58 58),(R u7 Z1968 7),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z673 70),Z4080,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2225,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z886,Z1585,Z2399,Z3469⟩,⟨(R u6 Z1063 6),Z1789,Z2600,Z3707⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),(R (R Z4024 u12 12) u76 76),(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,(R Z1344 u59 59),Z2011,Z2817⟩,⟨⟨(R u71 Z714 71),Z4100,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2304,(R (R Z3237 u59 59) u61 61)⟩,⟨Z928,(R Z1635 u128 128),Z2427,Z3531⟩,⟨(R u70 Z1102 70),Z1834,Z2650,Z3749⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z4042,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1403,(R u121 (R u105 Z2104 105) 121),Z2843⟩,⟨⟨Z781,Z4118,Z781,Z781⟩,Z1536,Z2343,Z3333⟩,⟨Z979,Z1693,Z2474,Z3589⟩,⟨(R u71 Z1146 71),Z1886,(R u124 Z2687 124),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3841,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4066,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2195 u59 59),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z854,Z4146,Z854,Z854⟩,Z1570,Z2381,Z3413⟩,⟨Z1035,Z1749,Z2551,Z3653⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3884,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2784⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,(R u124 Z2255 124),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z896 u66 66),Z1590,Z2411,Z3486⟩,⟨(R u6 Z1073 6),(R Z1798 u67 67),(R Z2615 u59 59),Z3713⟩⟩,⟨⟨⟨Z466,(R (R Z4030 u12 12) u76 76),Z466,Z466⟩,Z1354,(R (R Z2035 u8 8) u56 56),Z2823⟩,⟨⟨(R u71 Z723 71),Z4104,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,(R Z2326 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z939,(R Z1639 u128 128),Z2433,Z3563⟩,⟨(R u7 Z1113 7),Z1846,(R u120 Z2674 120),Z3759⟩⟩,⟨⟨⟨Z590,Z4048,Z590,Z590⟩,(R u124 Z1414 124),(R u105 Z2112 105),Z2847⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,Z1543,Z2351,Z3341⟩,⟨Z994,Z1701,(R Z2484 u128 128),Z3598⟩,⟨(R u71 Z1153 71),(R Z1901 u69 69),(R u124 (R u120 Z2691 120) 124),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3868,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1232 57),(R u70 Z1949 70),Z2758⟩,⟨⟨(R u6 Z650 6),Z4070,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1483,Z2201,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z863,Z4152,Z863,Z863⟩,Z1575,Z2388,Z3422⟩,⟨Z1043,Z1757,(R Z2566 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4016 u12 12) u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z691 7),Z4090,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,(R u124 Z2266 124),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z900,Z1615,Z2415,Z3505⟩,⟨(R u70 Z1086 70),Z1803,(R Z2620 u59 59),Z3719⟩⟩,⟨⟨⟨Z490,Z4034,Z490,Z490⟩,(R (R Z1372 u89 89) u123 123),(R u120 Z2051 120),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,Z2332,Z3318⟩,⟨(R Z948 u67 67),(R u1 Z1653 1),(R Z2456 u64 64),Z3569⟩,⟨(R u7 Z1126 7),Z1851,(R u124 (R u120 Z2678 120) 124),Z3775⟩⟩,⟨⟨⟨(R Z602 u5 5),Z4052,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R (R Z2140 u41 41) u58 58),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z804 1),Z4130,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2359,Z3375⟩,⟨Z1003,Z1710,(R u57 Z2490 57),Z3610⟩,⟨Z1163,(R u6 Z1912 6),Z2706,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1198 120),(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨Z625,Z4057,Z625,Z625⟩,(R Z1451 u61 61),(R Z2169 u122 122),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2371,Z3384⟩,⟨Z1017,Z1733,(R u57 Z2502 57),Z3619⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3877,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1274,(R u7 Z1962 7),Z2770⟩,⟨⟨(R u70 Z667 70),Z4077,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R Z2221 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z880,Z4161,Z880,Z880⟩,Z1582,Z2394,Z3443⟩,⟨(R Z1054 u69 69),Z1778,(R (R Z2592 u113 113) u122 122),Z3689⟩⟩,⟨⟨⟨Z421,(R (R Z4021 u12 12) u76 76),Z421,Z421⟩,Z1328,(R u71 Z2003 71),Z2797⟩,⟨⟨(R u7 Z701 7),Z4095,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,(R (R Z2299 u41 41) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z913,Z1624,Z2422,Z3521⟩,⟨(R u70 Z1097 70),Z1829,(R Z2645 u123 123),Z3737⟩⟩,⟨⟨⟨Z516,Z4039,Z516,Z516⟩,Z1380,(R u121 (R u105 Z2098 105) 121),(R u120 Z2839 120)⟩,⟨⟨Z755,Z4115,Z755,Z755⟩,Z1533,Z2340,Z3327⟩,⟨Z954,(R u65 Z1679 65),Z2468,Z3577⟩,⟨(R u71 Z1139 71),(R Z1874 u5 5),(R u124 (R u120 Z2684 120) 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z3837,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,(R Z1210 u72 72),(R u70 Z1935 70),Z2736⟩,⟨⟨(R u6 Z635 6),Z4063,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2192 u41 41),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z845,Z4141,Z845,Z845⟩,Z1566,Z2377,Z3390⟩,⟨(R Z1027 u5 5),(R Z1744 u66 66),Z2541,Z3642⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3881,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1292 u58 58),(R u7 Z1971 7),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z674 70),Z4081,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1496,Z2228,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z889,Z1586,Z2401,Z3470⟩,⟨(R u6 Z1067 6),(R Z1794 u67 67),Z2601,Z3708⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),(R (R Z4025 u12 12) u76 76),(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R Z1345 u59 59),Z2016,Z2819⟩,⟨⟨(R u71 Z717 71),Z4101,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,(R u105 Z2307 105),Z3257⟩,⟨Z933,(R Z1636 u128 128),Z2429,Z3539⟩,⟨(R u70 Z1103 70),Z1836,Z2651,Z3756⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),Z4043,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R u124 Z1405 124),(R u121 (R u105 Z2106 105) 121),Z2844⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4121,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1537,Z2345,Z3335⟩,⟨Z982,Z1695,Z2479,Z3591⟩,⟨(R u71 Z1148 71),Z1892,(R u124 Z2688 124),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3854,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4067,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2197 105),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z856,Z4147,Z856,Z856⟩,Z1571,Z2382,Z3415⟩,⟨Z1037,Z1751,(R Z2562 u58 58),Z3654⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3885,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1306,(R u71 Z1988 71),Z2787⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,Z1502,(R u124 Z2257 124),Z3204⟩,⟨(R Z897 u66 66),(R Z1609 u64 64),Z2412,Z3488⟩,⟨(R u6 Z1074 6),Z1799,(R Z2616 u59 59),Z3715⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),(R (R Z4031 u12 12) u76 76),(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1356,(R u120 Z2043 120),Z2824⟩,⟨⟨(R u71 Z726 71),Z4105,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,Z2329,(R (R Z3262 u123 123) u128 128)⟩,⟨Z942,(R u1 Z1644 1),Z2434,Z3564⟩,⟨(R u7 Z1116 7),Z1848,(R u124 Z2675 124),Z3760⟩⟩,⟨⟨⟨Z596,Z4049,Z596,Z596⟩,(R u124 Z1416 124),Z2117,Z2849⟩,⟨⟨(R u1 Z795 1),Z4125,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1544,Z2353,Z3353⟩,⟨Z1000,Z1704,(R Z2485 u128 128),Z3602⟩,⟨(R u71 Z1155 71),(R Z1903 u69 69),(R u124 Z2693 124),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3873,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2759⟩,⟨⟨(R u6 Z651 6),Z4071,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2203,(R u124 Z3098 124)⟩,⟨⟨(R Z868 u2 2),Z4153,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1576,Z2389,Z3424⟩,⟨Z1045,Z1760,(R Z2567 u58 58),Z3663⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z4017 u12 12) u76 76),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z694 7),Z4091,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,(R Z2271 u76 76),(R (R Z3210 u122 122) u128 128)⟩,⟨Z902,Z1616,Z2416,Z3509⟩,⟨(R u70 Z1089 70),Z1820,Z2639,Z3721⟩⟩,⟨⟨⟨Z493,Z4035,Z493,Z493⟩,(R (R Z1374 u89 89) u123 123),(R u120 Z2054 120),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z732 71),Z4111,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1529,Z2333,Z3319⟩,⟨(R Z949 u67 67),(R u1 Z1656 1),(R Z2458 u64 64),Z3570⟩,⟨(R u7 Z1127 7),Z1852,(R u120 Z2679 120),Z3776⟩⟩,⟨⟨⟨Z607,Z4053,Z607,Z607⟩,Z1431,(R (R Z2141 u41 41) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z806 1),Z4131,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1552,Z2363,Z3376⟩,⟨Z1004,(R Z1716 u2 2),(R u57 Z2493 57),Z3613⟩,⟨Z1168,(R u6 Z1914 6),Z2707,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1832177 ok1832177)
