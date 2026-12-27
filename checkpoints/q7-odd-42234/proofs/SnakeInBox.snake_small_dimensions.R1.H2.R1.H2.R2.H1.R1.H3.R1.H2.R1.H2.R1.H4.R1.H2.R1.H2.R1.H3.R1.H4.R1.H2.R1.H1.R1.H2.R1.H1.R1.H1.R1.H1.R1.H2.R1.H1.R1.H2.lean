import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2307565 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293455) (lf 548869) (lf 548869)) (node (lf 3691421747) (lf 13422362664) (lf 3691421747) (lf 3691421747)) (lf 62127843434569) (lf 61030211084331)) (node (node (lf 46732801122323) (lf 3506491) (lf 46732801122323) (lf 46732801122323)) (node (lf 137451705696443) (lf 138552693194836) (lf 137451705696443) (lf 137451705696443)) (lf 6375923735) (lf 1144046262788374734)) (node (node (lf 50031738707987) (lf 3506535) (lf 50031738707987) (lf 50031738707987)) (lf 106115557171377) (lf 68725987057693) (lf 206716307046456)) (node (node (lf 106113677910169) (lf 1187847) (lf 106113677910169) (lf 106113677910169)) (lf 8560262142083443769480) (lf 1585320401457348688) (lf 140204578824415))) (node (node (node (lf 10201727113) (lf 3408153) (lf 10201727113) (lf 10201727113)) (node (lf 31339772796951) (lf 15704342580) (lf 31339772796951) (lf 31339772796951)) (lf 132506252353741) (lf 137454793089226)) (node (node (lf 2080579607) (lf 3424585) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472891) (lf 139653681234026) (lf 139101174472891) (lf 139101174472891)) (lf 1117015867454554312) (lf 132507192107241)) (node (node (lf 6241361947) (lf 3391859) (lf 6241361947) (lf 6241361947)) (lf 6644342851) (lf 123709890928845) (lf 9445854496202495295672)) (node (node (lf 26940786663433) (lf 10200743953) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 123709890896033) (lf 141304358969569))) (node (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 31339772813337) (lf 12886425658) (lf 31339772813337) (lf 31339772813337)) (lf 6107586579) (lf 16980484331)) (node (node (lf 31338296188951) (lf 3391829) (lf 31338296188951) (lf 31338296188951)) (lf 11732696719070832541726) (lf 12765561280206010400794) (lf 9445818464107210014896)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 116561924391109) (lf 69825498701915) (lf 1711436585126035516)) (node (node (lf 4094009387) (lf 14630469649) (lf 4094009387) (lf 4094009387)) (lf 14832771277) (lf 2007237) (lf 9482770506747171700928))) (node (node (node (lf 1450129) (lf 3391797) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 16644571256) (lf 136352328261814) (lf 136352328261814)) (lf 117112149942421) (lf 69826572574799)) (node (node (lf 119307817394325) (lf 3277149) (lf 119307817394325) (lf 119307817394325)) (lf 140200551866527) (lf 9224362949183415074970) (lf 16980582645)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 44535120453641) (lf 140202833862875) (lf 9335178535360133824700)) (node (node (lf 7449600047) (lf 100065759117336) (lf 7449600047) (lf 7449600047)) (lf 7449862223) (lf 7584161833) (lf 3514795)))) (node (node (node (node (lf 73733) (lf 3522835) (lf 73733) (lf 73733)) (node (lf 3691405331) (lf 15704342568) (lf 3691405331) (lf 3691405331)) (lf 62128917192781) (lf 61030076801099)) (node (node (lf 46732801187861) (lf 3211583) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705688218) (lf 131956025983066) (lf 137451705688218) (lf 137451705688218)) (lf 188022797156374) (lf 1144045712696787118)) (node (node (lf 102815008792731) (lf 3441003) (lf 102815008792731) (lf 102815008792731)) (lf 141300197728433) (lf 105181121531399715726983196) (lf 136905775456473)) (node (node (lf 123705863938201) (lf 12214255623) (lf 123705863938201) (lf 123705863938201)) (lf 58829174300739) (lf 1585320401457250336) (lf 140203773386943))) (node (node (node (lf 368669) (lf 3522841) (lf 368669) (lf 368669)) (node (lf 11437260579666835947558) (lf 17046683700) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8855446076609906966672) (lf 62129722712141)) (node (node (lf 3691241495) (lf 3162443) (lf 3691241495) (lf 3691241495)) (node (lf 138551351550138) (lf 138555109113976) (lf 138551351550138) (lf 138551351550138)) (lf 1117015867454455960) (lf 141303419363561)) (node (node (lf 4093878293) (lf 3539315) (lf 4093878293) (lf 4093878293)) (lf 97322144410151951708749891) (lf 139103322218653) (lf 16980598971)) (node (node (lf 57728186064937) (lf 426001) (lf 57728186064937) (lf 57728186064937)) (lf 7315497035) (lf 9445746397716005191840) (lf 141304358772929))) (node (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 66524279136281) (lf 123157785346106) (lf 66524279136281) (lf 66524279136281)) (lf 51132995624981) (lf 16175177933)) (node (node (lf 10330428896601853558792) (lf 3359063) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691405487) (lf 138003676373211) (lf 9445818463007429755056)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 5302198343) (lf 6510338079) (lf 141304224768221)) (node (node (lf 7315365933) (lf 15704342545) (lf 7315365933) (lf 7315365933)) (lf 15906611405) (lf 7449894983) (lf 3162371))) (node (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 119860189937736) (lf 34638710399027) (lf 34638710399027)) (lf 119311307415701) (lf 7449960495)) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9371810785588751483038) (lf 53332555817037) (lf 16980549845)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 99135754491495030974873608) (lf 140202699612367) (lf 210015244632158)) (node (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 14966989007) (lf 66528037642313) (lf 3211529)))) (node (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 33538661834773) (lf 17046683688) (lf 33538661834773) (lf 33538661834773)) (lf 101553901350691461298487312) (lf 13355938164705535475754)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723570860085) (lf 128657893703776) (lf 68723570860085) (lf 68723570860085)) (lf 123709622493337) (lf 62129856913489)) (node (node (lf 102265185861787) (lf 3285391) (lf 102265185861787) (lf 102265185861787)) (lf 9445602264933595545776) (lf 123709890977997) (lf 141303956185273)) (node (node (lf 8265006124671624773776) (lf 14227767303) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12175328513094859710530) (lf 141302345490653) (lf 9445881521099197104318))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 11437260579116744491030) (lf 116560447045686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 696403) (lf 68727060930637)) (node (node (lf 12215058583) (lf 3293515) (lf 12215058583) (lf 12215058583)) (lf 34638576148527) (lf 51133398278219) (lf 141303419347177)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 46734412161093) (lf 8265136760400524181660) (lf 16846250203)) (node (node (lf 10920940896786378440712) (lf 12482723857) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 6241755205) (lf 876643) (lf 141304224686305))) (node (node (node (lf 113261375897744) (lf 3309867) (lf 113261375897744) (lf 113261375897744)) (node (lf 66524279021593) (lf 138550948364346) (lf 66524279021593) (lf 66524279021593)) (lf 1531270608053633044) (lf 1957999)) (node (node (lf 101715094462613) (lf 3490135) (lf 101715094462613) (lf 101715094462613)) (lf 106115691372703) (lf 122610245066955) (lf 203416228479026)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 647239) (lf 8523604059) (lf 141304224653533)) (node (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 5436465223) (lf 1612349146718289990) (lf 3227907))) (node (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487963) (lf 136352864600136) (lf 33539064487963) (lf 33539064487963)) (lf 8117540287063797563540) (lf 8523735087)) (node (node (lf 7969822190145161576584) (lf 3440993) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691421873) (lf 68725718605909) (lf 17114783927)) (node (node (lf 8191210140627843104918) (lf 14630469637) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107668906183) (lf 1144037465621479582) (lf 1720444884026638398)) (node (node (lf 62125695688745) (lf 131951596797976) (lf 62125695688745) (lf 62125695688745)) (lf 16040714443) (lf 16712081641) (lf 3244301)))) (node (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387139475112869908) (lf 13422362676) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 123709085573321) (lf 131407546245323)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (lf 136904298930377) (lf 13577312605488510992432)) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (lf 9445602263833815416992) (lf 139103053766869) (lf 9445854497302812360888)) (node (node (lf 3691323431) (lf 16107044871) (lf 3691323431) (lf 3691323431)) (lf 129207314800843) (lf 123710025113761) (lf 141304359002353))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 135252279746710) (lf 131953610063926) (lf 135252279746710) (lf 135252279746710)) (lf 745555) (lf 13429788193594314162220)) (node (node (lf 18143619768341) (lf 3178833) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705567) (lf 52232909840411) (lf 141303419314385)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 117111747322053) (lf 9298167940976408625308) (lf 68726792364093)) (node (node (lf 58827831894059) (lf 13422362641) (lf 58827831894059) (lf 58827831894059)) (lf 13758980293) (lf 1941737) (lf 141303956250817))) (node (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 136902151184567) (lf 14631305306) (lf 136902151184567) (lf 136902151184567)) (lf 119311307530437) (lf 62129856929839)) (node (node (lf 101715094462601) (lf 3440987) (lf 101715094462601) (lf 101715094462601)) (lf 105015911309487) (lf 9224371956933029675210) (lf 2056439)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 8523604047) (lf 9445872513900345131228)) (node (node (lf 4228243499) (lf 17046683665) (lf 4228243499) (lf 4228243499)) (lf 6375989323) (lf 1612349146315407398) (lf 3350935))) (node (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 123159530176596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9003002018649834291348) (lf 140203907735759)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 141300197744825) (lf 53332555767885) (lf 206716307046456)) (node (node (lf 10625473221738958618640) (lf 16643981317) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8560262142083443769540) (lf 1843297) (lf 141304358953151)) (node (node (lf 132504104607919) (lf 426024) (lf 132504104607919) (lf 132504104607919)) (lf 8781650092566125297862) (lf 136355549880520) (lf 3162383))))) (node (node (node (node (node (lf 548871) (lf 3326223) (lf 548871) (lf 548871)) (node (lf 3959857203) (lf 14227767336) (lf 3959857203) (lf 3959857203)) (lf 62128917192783) (lf 59930565173323)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 139652204838996) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 188022797254726) (lf 1144046262788374702)) (node (node (lf 10404224882845128286226) (lf 3539303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557171361) (lf 68725718556749) (lf 141303956300009)) (node (node (lf 123705863954585) (lf 10200743943) (lf 123705863954585) (lf 123705863954585)) (lf 8560262142083443753096) (lf 12986944728738600452128) (lf 140204310388959))) (node (node (node (lf 13422952585) (lf 3424537) (lf 13422952585) (lf 13422952585)) (node (lf 34638441930791) (lf 16107044916) (lf 34638441930791) (lf 34638441930791)) (lf 132506252353737) (lf 137454927306954)) (node (node (lf 3691192343) (lf 3457353) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (lf 1008925627771322520) (lf 141303419363565)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (lf 5033746499) (lf 139103322218709) (lf 17114833147)) (node (node (lf 31338833174537) (lf 10201735192) (lf 31338833174537) (lf 31338833174537)) (lf 5436448843) (lf 141302345441441) (lf 141304358969537))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 66524279136309) (lf 109963645616186) (lf 66524279136309) (lf 66524279136309)) (lf 14698586323) (lf 15906726093)) (node (node (lf 31337759301641) (lf 3424597) (lf 31337759301641) (lf 31337759301641)) (lf 11732696719070832476190) (lf 12765570287405265141786) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630279) (lf 53332690034719) (lf 1711436585126035516)) (node (node (lf 7315234859) (lf 14630920282) (lf 7315234859) (lf 7315234859)) (lf 15906513101) (lf 134156258181316) (lf 9482770506746634698944))) (node (node (node (lf 1712273) (lf 3424565) (lf 1712273) (lf 1712273)) (node (lf 136351858475160) (lf 16913006716) (lf 136351858475160) (lf 136351858475160)) (lf 121510599237829) (lf 69826572574767)) (node (node (lf 101715094446217) (lf 3342685) (lf 101715094446217) (lf 101715094446217)) (lf 140200551833775) (lf 9224371956382669815962) (lf 2040053)) (node (node (lf 14966595743) (lf 327685) (lf 14966595743) (lf 14966595743)) (lf 57729796874309) (lf 123710025195679) (lf 9445872510601273245884)) (node (node (lf 91277957943850287122169894) (lf 102264782405656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 100949364644900102929465414) (lf 8121032777) (lf 3547567)))) (node (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 3959840787) (lf 16107044904) (lf 3959840787) (lf 3959840787)) (lf 62128917192777) (lf 61030076801067)) (node (node (lf 83417800140907063963435012) (lf 3277119) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (lf 1540282755110715414) (lf 1974385)) (node (node (lf 120407194837147) (lf 3457387) (lf 120407194837147) (lf 120407194837147)) (lf 141300197728417) (lf 105181121531399715726917660) (lf 136905775456441)) (node (node (lf 123708011454621) (lf 12482723847) (lf 123708011454621) (lf 123708011454621)) (lf 58829979639883) (lf 1585320401323032608) (lf 9445881521099734106334))) (node (node (node (lf 630813) (lf 3162395) (lf 630813) (lf 630813)) (node (lf 11437260579666835947542) (lf 102266795671606) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8855446076609906933904) (lf 62129722712109)) (node (node (lf 84022336846697872777953286) (lf 3195211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 138551150198940) (lf 139654620758136) (lf 138551150198940) (lf 138551150198940)) (lf 1794139) (lf 132507192074449)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 1613893) (lf 139103053717709) (lf 17114816747)) (node (node (lf 10920724719606218145800) (lf 1187892) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5436448837) (lf 9445746397716005126304) (lf 141304224751857))) (node (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 31339638497305) (lf 128655343566906) (lf 31339638497305) (lf 31339638497305)) (lf 51132995510293) (lf 139104396091597)) (node (node (lf 10330428900450345598984) (lf 3408215) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115691405471) (lf 122610379350171) (lf 811091)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 5302198343) (lf 69825498701903) (lf 139105067180253)) (node (node (lf 11068532865974057410602) (lf 15704662122) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 8707854109071898132676) (lf 7449894951) (lf 3187075))) (node (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 34638710399019) (lf 123158724870216) (lf 34638710399019) (lf 34638710399019)) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 3342687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9371810785588483047582) (lf 68725987057755) (lf 2007253)) (node (node (lf 12819095703) (lf 1572869) (lf 12819095703) (lf 12819095703)) (lf 12101532526851584983048) (lf 140202699612319) (lf 210015244632126)) (node (node (lf 130854635831471) (lf 119856968712216) (lf 130854635831471) (lf 130854635831471)) (lf 16040730831) (lf 66528037642281) (lf 3227913)))) (node (node (node (node (lf 319495) (lf 3326229) (lf 319495) (lf 319495)) (node (lf 11363464596172608782356) (lf 12214255668) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 114912858317001) (lf 13355938164705535279146)) (node (node (lf 10470228117) (lf 3490115) (lf 10470228117) (lf 10470228117)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (lf 136903762026697) (lf 62129856716849)) (node (node (lf 119857371906203) (lf 3375473) (lf 119857371906203) (lf 119857371906203)) (lf 9445602264933595545760) (lf 139103322218715) (lf 141303956054201)) (node (node (lf 8265006124671624741008) (lf 14630469639) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 120410416455883) (lf 123710025179345) (lf 9445881518900173848766))) (node (node (node (lf 1679505) (lf 3490079) (lf 1679505) (lf 1679505)) (node (lf 104465954168982) (lf 119858981978166) (lf 104465954168982) (lf 104465954168982)) (lf 6107603027) (lf 68727060930605)) (node (node (lf 100066162573463) (lf 3342667) (lf 100066162573463) (lf 100066162573463)) (lf 34638576148511) (lf 51133398278171) (lf 141303419347153)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 97926090784102505085681668) (lf 9298167940976811344028) (lf 16846250171)) (node (node (lf 89464347826477860678582280) (lf 12483436602) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7315497029) (lf 811075) (lf 141304224686273))) (node (node (node (lf 1187857) (lf 3522861) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750364184) (lf 139650460008506) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 12544200348022960848916) (lf 7584211051)) (node (node (lf 119307280507029) (lf 3539287) (lf 119307280507029) (lf 119307280507029)) (lf 140200686117047) (lf 122610245066907) (lf 2023669)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 1638599) (lf 6376087583) (lf 141304224653501)) (node (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 6376005711) (lf 1612349146718289958) (lf 3260675))) (node (node (node (lf 3422773267) (lf 3506487) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 138551887888456) (lf 34638576115739) (lf 34638576115739)) (lf 9003002018649834406036) (lf 140203907735787)) (node (node (lf 7969822190145161560200) (lf 3473761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115691421857) (lf 51133398294557) (lf 139654621749430)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 119311039013061) (lf 9371954918371161129118) (lf 1720444884026638398)) (node (node (lf 62125695672361) (lf 136349643374616) (lf 62125695672361) (lf 62125695672361)) (lf 14966972615) (lf 16175145161) (lf 3260685)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1387141674136125460) (lf 14227767348) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 132506252353743) (lf 1126030764565946570)) (node (node (lf 30238247673875) (lf 3342661) (lf 30238247673875) (lf 30238247673875)) (node (lf 11658617006051033448476) (lf 131957099724906) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 123709622395033) (lf 13577312605488510795824)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (lf 4765294659) (lf 121510733455517) (lf 9445854497302812229816)) (node (node (lf 3691372583) (lf 16643981319) (lf 3691372583) (lf 3691372583)) (lf 119860593524939) (lf 123709890961617) (lf 141304359002337))) (node (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (node (lf 135252682399894) (lf 136351656640566) (lf 135252682399894) (lf 135252682399894)) (lf 680003) (lf 16175177963)) (node (node (lf 13745439023113) (lf 3211601) (lf 13745439023113) (lf 13745439023113)) (lf 69823216672815) (lf 12765570287955625001034) (lf 141303419314353)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 13758963909) (lf 1826911) (lf 208915598770268)) (node (node (lf 1342104577880981547) (lf 13422960712) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14832738507) (lf 2007273) (lf 141303956119745))) (node (node (node (lf 663569) (lf 3309873) (lf 663569) (lf 663569)) (node (lf 136901614297241) (lf 15033958496) (lf 136901614297241) (lf 136901614297241)) (lf 119311307530389) (lf 8523751535)) (node (node (lf 119309428007063) (lf 3490139) (lf 119309428007063) (lf 119309428007063)) (lf 105015911309471) (lf 8191345281055680184474) (lf 2023635)) (node (node (lf 86441664369572614550798358) (lf 57349) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 57729259987013) (lf 8523603999) (lf 9445872513900345131196)) (node (node (lf 7449468971) (lf 17046839422) (lf 7449468971) (lf 7449468971)) (lf 7449731147) (lf 1908841) (lf 3416479))) (node (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 11584834533905444192282) (lf 128657088397396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6376022087) (lf 140203907735727)) (node (node (lf 32437673615379) (lf 3408231) (lf 32437673615379) (lf 32437673615379)) (lf 106115691323553) (lf 68725987057749) (lf 25233924152)) (node (node (lf 10625756950164884652048) (lf 16912449541) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7969930299079227113608) (lf 53332690051153) (lf 141304358887647)) (node (node (lf 105564995960976) (lf 12214255656) (lf 105564995960976) (lf 105564995960976)) (lf 1712209) (lf 1925227) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3358995) (lf 548883) (lf 548883)) (node (lf 3557187603) (lf 14630469672) (lf 3557187603) (lf 3557187603)) (lf 53331750395977) (lf 59930565173291)) (node (node (lf 46731190542357) (lf 3277117) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004373065261210) (lf 123159932829786) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 188022797254678) (lf 1080995317913600174)) (node (node (lf 10404368998033204142098) (lf 3359083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 141300197728441) (lf 68725718556701) (lf 141303956299993)) (node (node (lf 123708011454623) (lf 327687) (lf 123708011454623) (lf 123708011454623)) (lf 1663051) (lf 1585320401457348640) (lf 140204310388927))) (node (node (node (lf 237585) (lf 3473689) (lf 237585) (lf 237585)) (node (lf 30239992635415) (lf 16643981364) (lf 30239992635415) (lf 30239992635415)) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 2080563219) (lf 3490121) (lf 2080563219) (lf 2080563219)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (lf 1117015867454554264) (lf 132507192107217)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (lf 6644359235) (lf 123709890928797) (lf 16980599019)) (node (node (lf 57727112241161) (lf 327697) (lf 57727112241161) (lf 57727112241161)) (lf 5167996997) (lf 9445746397716005191888) (lf 141304358904033))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 31339772715033) (lf 116560715481146) (lf 31339772715033) (lf 31339772715033)) (lf 14631469267) (lf 139104127639757)) (node (node (lf 10330320810210796666888) (lf 3490133) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11732696719070564040734) (lf 122610379350227) (lf 9445818464107209818288)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 4899528771) (lf 6510338127) (lf 1711436585126035516)) (node (node (lf 4094042157) (lf 15033171985) (lf 4094042157) (lf 4094042157)) (lf 14832738501) (lf 7449944163) (lf 9482770504547611443392))) (node (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 17047224446) (lf 136352328261784) (lf 136352328261784)) (lf 134705007239381) (lf 8523735147)) (node (node (lf 119309428007061) (lf 3162463) (lf 119309428007061) (lf 119309428007061)) (lf 140200551833759) (lf 1810525) (lf 16712114389)) (node (node (lf 10671579287) (lf 425989) (lf 10671579287) (lf 10671579287)) (lf 12101532530700077023300) (lf 140202833862863) (lf 2089087)) (node (node (lf 12819243183) (lf 12886147096) (lf 12819243183) (lf 12819243183)) (lf 14027448523) (lf 8121032745) (lf 3383707)))) (node (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 11289668611578937106450) (lf 16643981352) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 101553310987325458780586000) (lf 58830516477995)) (node (node (lf 83418980732527781374738436) (lf 3309887) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (lf 123709622493385) (lf 62129856946281)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 106115288670369) (lf 105181121517887267174711324) (lf 136905775325369)) (node (node (lf 123708011454617) (lf 1572871) (lf 123708011454617) (lf 123708011454617)) (lf 58829979607107) (lf 123710025212121) (lf 9445881521099734106302))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (node (lf 11437233557518980268054) (lf 12886392886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8855446076609772716176) (lf 68726792478797)) (node (node (lf 100615985504407) (lf 3244363) (lf 100615985504407) (lf 100615985504407)) (node (lf 138551351550108) (lf 139654889193596) (lf 138551351550108) (lf 138551351550108)) (lf 52233044189259) (lf 132507192074417)) (node (node (lf 6241624093) (lf 3375481) (lf 6241624093) (lf 6241624093)) (lf 46734143692867) (lf 139103053717661) (lf 17114816731)) (node (node (lf 10920940896786848227366) (lf 12214255633) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 6241787981) (lf 9445746397715736690848) (lf 141304224751841))) (node (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545771588) (lf 16980484301)) (node (node (lf 10330428900450345582600) (lf 3424599) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 140200686117051) (lf 121510733439179) (lf 811059)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 598087) (lf 69825498701855) (lf 139105067180221)) (node (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 1695823) (lf 6644359207) (lf 3195139))) (node (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 128656283091016) (lf 34638710399003) (lf 34638710399003)) (lf 134704470204565) (lf 69826438324271)) (node (node (lf 7969822190145161576596) (lf 3375457) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9371806279240076607646) (lf 53332555816989) (lf 17114800375)) (node (node (lf 14966579351) (lf 13422362629) (lf 14966579351) (lf 14966579351)) (lf 12101532530700077023240) (lf 1144037465621479630) (lf 210015244501054)) (node (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (lf 13893198023) (lf 62129453998121) (lf 3178765)))) (node (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 1387141674337476658) (lf 12482723892) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 123709085573325) (lf 13355929156955920744490)) (node (node (lf 14228324501) (lf 3178821) (lf 14228324501) (lf 14228324501)) (node (lf 68723570860061) (lf 136354475212896) (lf 68723570860061) (lf 68723570860061)) (lf 119311307448473) (lf 62129722695761)) (node (node (lf 981886983952629915) (lf 3408241) (lf 981886983952629915) (lf 981886983952629915)) (lf 9445602264933595480224) (lf 123709890977949) (lf 136904835801273)) (node (node (lf 30239724216359) (lf 15033171975) (lf 30239724216359) (lf 30239724216359)) (lf 129206509478091) (lf 141302345490649) (lf 9408965512754617893054))) (node (node (node (lf 1679517) (lf 3522847) (lf 1679517) (lf 1679517)) (node (lf 135252682408119) (lf 123157516910646) (lf 135252682408119) (lf 135252682408119)) (lf 5704933443) (lf 13429734148749316948012)) (node (node (lf 12215107735) (lf 3440975) (lf 12215107735) (lf 12215107735)) (lf 69823216705591) (lf 51133398212635) (lf 141303419347121)) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (lf 11953832472922519257092) (lf 9298167940976811278492) (lf 16846119099)) (node (node (lf 10920940896786848227336) (lf 1572881) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 7315628109) (lf 7181459523) (lf 141304224555201))) (node (node (node (lf 139273) (lf 3457327) (lf 139273) (lf 139273)) (node (lf 11511308765289750265880) (lf 13423345736) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1531274456545656852) (lf 69826572574827)) (node (node (lf 101715631349911) (lf 3359067) (lf 101715631349911) (lf 101715631349911)) (lf 140200686117039) (lf 122610245001371) (lf 2056437)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 1687751) (lf 69825364451407) (lf 141304224522429)) (node (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 7449747535) (lf 1612345847780524070) (lf 3293443))) (node (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (node (lf 11584834534455804051498) (lf 139651399532616) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9002984002601856041108) (lf 132507192090831)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 106115691389105) (lf 68725718605901) (lf 2039929)) (node (node (lf 53328528793625) (lf 15704342533) (lf 53328528793625) (lf 53328528793625)) (lf 128107132035269) (lf 1144037465621381278) (lf 141304358953199)) (node (node (lf 11215841098488869093392) (lf 138548666662936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16040714439) (lf 16712016073) (lf 3293453)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3293463) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387141674337476628) (lf 14630469684) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 123709085556937) (lf 137454927315179)) (node (node (lf 1677910035) (lf 3375433) (lf 1677910035) (lf 1677910035)) (node (lf 11658900734476825231388) (lf 136355146301546) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 136904298930329) (lf 13577312605488242360368)) (node (node (lf 1946378261) (lf 3506545) (lf 1946378261) (lf 1946378261)) (lf 5033730115) (lf 139103053766861) (lf 9187586568371679461560)) (node (node (lf 10846928735012546469894) (lf 16912449543) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 128656686547147) (lf 141302345474265) (lf 141304359002305))) (node (node (node (lf 385055) (lf 3293473) (lf 385055) (lf 385055)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (lf 679955) (lf 139104396091627)) (node (node (lf 31337759301653) (lf 3342673) (lf 31337759301653) (lf 31337759301653)) (lf 69823216672799) (lf 12765570287955625000986) (lf 132506789224625)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 14295834821) (lf 6510338139) (lf 208915598770236)) (node (node (lf 1342130966160048171) (lf 14227767313) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 15906480331) (lf 1908933) (lf 141303419248833))) (node (node (node (lf 1187977) (lf 3309875) (lf 1187977) (lf 1187977)) (node (lf 136902151184537) (lf 15705047146) (lf 136902151184537) (lf 136902151184537)) (lf 121510330785989) (lf 7584211023)) (node (node (lf 88520954912905) (lf 3178845) (lf 88520954912905) (lf 88520954912905)) (lf 140200551866551) (lf 9224371956933029675162) (lf 2056403)) (node (node (lf 10805829787) (lf 139269) (lf 10805829787) (lf 10805829787)) (lf 40136939708425) (lf 105785658228184424664121374) (lf 9445872513900345000124)) (node (node (lf 4228243495) (lf 10200875032) (lf 4228243495) (lf 4228243495)) (lf 6375989319) (lf 8121098345) (lf 3449251))) (node (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 105016045559963) (lf 131955623329876) (lf 105016045559963) (lf 105016045559963)) (lf 6376022039) (lf 140203773485263)) (node (node (lf 50029859659795) (lf 3424615) (lf 50029859659795) (lf 50029859659795)) (lf 141300197744817) (lf 53332555767837) (lf 206716307046456)) (node (node (lf 106113677910173) (lf 17046683653) (lf 106113677910173) (lf 106113677910173)) (lf 8560226109437932765320) (lf 53332690051105) (lf 141304358887615)) (node (node (lf 131953275027600) (lf 12482723880) (lf 131953275027600) (lf 131953275027600)) (lf 62127843434573) (lf 61030211084387) (lf 3244303))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3490067) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 3959873587) (lf 15033172008) (lf 3959873587) (lf 3959873587)) (lf 62127843418185) (lf 59930564976683)) (node (node (lf 46732801155093) (lf 3162431) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451571470490) (lf 128657491050586) (lf 137451571470490) (lf 137451571470490)) (lf 188021991850006) (lf 1144046262788145326)) (node (node (lf 10404369013426501156891) (lf 3391851) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115557105825) (lf 105180088500219139439820828) (lf 141303956299961)) (node (node (lf 106113677893785) (lf 425991) (lf 106113677893785) (lf 106113677893785)) (lf 58829979623499) (lf 12986944728738600452128) (lf 140204310257855))) (node (node (node (lf 237573) (lf 3490073) (lf 237573) (lf 237573)) (node (lf 34638307581975) (lf 16912449588) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 68727060930667)) (node (node (lf 3691175955) (lf 3539273) (lf 3691175955) (lf 3691175955)) (node (lf 105565801365660) (lf 139654083887216) (lf 105565801365660) (lf 105565801365660)) (lf 1117012018828214424) (lf 132507192107185)) (node (node (lf 6241394717) (lf 3506547) (lf 6241394717) (lf 6241394717)) (lf 6644392003) (lf 139103322218701) (lf 16980599003)) (node (node (lf 31339370061833) (lf 1187880) (lf 31339370061833) (lf 31339370061833)) (lf 6241755211) (lf 8302034753247350751392) (lf 141304358904001))) (node (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 66524279136297) (lf 119859250413626) (lf 66524279136297) (lf 66524279136297)) (lf 1744981) (lf 16980517101)) (node (node (lf 10330428900450345598996) (lf 3539285) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115691405495) (lf 122610379350219) (lf 9445818464106941382832)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 4899528771) (lf 8523620447) (lf 141304224768237)) (node (node (lf 7315267629) (lf 15033573472) (lf 7315267629) (lf 7315267629)) (lf 15906480325) (lf 7449944135) (lf 9482761497348356702400))) (node (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (lf 121510599237781) (lf 7449960527)) (node (node (lf 101715631349897) (lf 3244383) (lf 101715631349897) (lf 101715631349897)) (lf 7084410014100092207262) (lf 53332555817045) (lf 2072821)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 12101424440460528091144) (lf 140202833862815) (lf 69826438225983)) (node (node (lf 16040468655) (lf 109961363914776) (lf 16040468655) (lf 16040468655)) (lf 14027448519) (lf 7047028777) (lf 3178761)))) (node (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 33538930286643) (lf 16912449576) (lf 33538930286643) (lf 33538930286643)) (lf 101553901283135817486237712) (lf 13355938164705535475786)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 139652607492186) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930389) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 7121298999747529801888) (lf 123709890978005) (lf 141303956185305)) (node (node (lf 7084274890716363292816) (lf 13422362631) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12175256455500821782594) (lf 123710025212113) (lf 9445881521099733975230))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11437260579666835849238) (lf 109963377180726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1728595) (lf 68726792478765)) (node (node (lf 10604445847) (lf 3260747) (lf 10604445847) (lf 10604445847)) (lf 1564735) (lf 52233044189211) (lf 132507191877809)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 46734412128323) (lf 9298167940976811344076) (lf 17114816699)) (node (node (lf 10920940892388331929608) (lf 12215001142) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7315529805) (lf 9445746396616225063072) (lf 141304224751809))) (node (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 66524279119897) (lf 136351925076026) (lf 66524279119897) (lf 66524279119897)) (lf 1531274456545771540) (lf 1135039063399416012)) (node (node (lf 84122774184073) (lf 3473751) (lf 84122774184073) (lf 84122774184073)) (lf 106115691372719) (lf 121510733439131) (lf 679987)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 581699) (lf 6376087631) (lf 139105067049149)) (node (node (lf 3288719403) (lf 16107315312) (lf 3288719403) (lf 3288719403)) (lf 5436465227) (lf 7449665575) (lf 3219847))) (node (node (node (lf 3422740499) (lf 3424567) (lf 3422740499) (lf 3422740499)) (node (lf 33539064487979) (lf 131954818023496) (lf 33539064487979) (lf 33539064487979)) (lf 9003002018649834406084) (lf 8523735119)) (node (node (lf 7969822186296669536392) (lf 3408225) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115691421881) (lf 51133398294605) (lf 16712130743)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 12101532530700077006856) (lf 1008928926708908190) (lf 1720444884026638398)) (node (node (lf 26941189365801) (lf 128653061865496) (lf 26941189365801) (lf 26941189365801)) (lf 14966972619) (lf 66527500509225) (lf 3195149)))) (node (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 11363464596172608782356) (lf 1572916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 132505178595533) (lf 13355938164155175485482)) (node (node (lf 14228357269) (lf 3195205) (lf 14228357269) (lf 14228357269)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (lf 136903762026649) (lf 13577312605488510992464)) (node (node (lf 119859250970779) (lf 3441009) (lf 119859250970779) (lf 119859250970779)) (lf 9445602264933327044768) (lf 121510733455565) (lf 9445854497302812360920)) (node (node (lf 3154452519) (lf 15704342535) (lf 3154452519) (lf 3154452519)) (lf 129207314784459) (lf 141302345490641) (lf 141304359002361))) (node (node (node (lf 13691486352) (lf 3178785) (lf 13691486352) (lf 13691486352)) (node (lf 1107989974287310998) (lf 128655075131446) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 5704933395) (lf 13429788191944845393964)) (node (node (lf 1253401) (lf 3457359) (lf 1253401) (lf 1253401)) (lf 69823216705583) (lf 52232909905995) (lf 132507057660081)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 11953868503918561476612) (lf 9298154428528259072156) (lf 2072701)) (node (node (lf 58827831877675) (lf 1573009) (lf 58827831877675) (lf 58827831877675)) (lf 14027432139) (lf 15906709701) (lf 141303956250849))) (node (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 106115288719513) (lf 14228652116) (lf 106115288719513) (lf 106115288719513)) (lf 121510599237843) (lf 62129856929871)) (node (node (lf 119307817394327) (lf 3391835) (lf 119307817394327) (lf 119307817394327)) (lf 140200686117023) (lf 120410684874907) (lf 2007251)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 1646665) (lf 69825364451359) (lf 139104127525053)) (node (node (lf 3154468903) (lf 16912621692) (lf 3154468903) (lf 3154468903)) (lf 5302214727) (lf 1612349146718060582) (lf 3326211))) (node (node (node (lf 82814444134824463330082835) (lf 3211577) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11584834534455804051482) (lf 119860995244116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 9003002017000365523092) (lf 132507192090799)) (node (node (lf 32437539397651) (lf 3514795) (lf 32437539397651) (lf 32437539397651)) (lf 106115691389089) (lf 68725718605853) (lf 25233924200)) (node (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (lf 128107668971721) (lf 1144036915530023070) (lf 141304358953183)) (node (node (lf 11216124826914795126800) (lf 139648178307096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040845519) (lf 136905372803273) (lf 3326221)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3375385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (lf 132505178579145) (lf 130857723322570)) (node (node (lf 30238650343447) (lf 3408201) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115557187741) (lf 138554169589866) (lf 106115557187741) (lf 106115557187741)) (lf 136903761928345) (lf 13577312604388730732592)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (lf 5570601027) (lf 139103053766813) (lf 9445854497302006923448)) (node (node (lf 31339370061863) (lf 17046683655) (lf 31339370061863) (lf 31339370061863)) (lf 128657491869899) (lf 123709890961569) (lf 141304358969585))) (node (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (node (lf 31339772813353) (lf 139650191573046) (lf 31339772813353) (lf 31339772813353)) (lf 6107586627) (lf 132507057873101)) (node (node (lf 18143619768329) (lf 3375445) (lf 18143619768329) (lf 18143619768329)) (lf 11732412989545260630046) (lf 12765570287955624935450) (lf 9445818464107210014928)) (node (node (lf 14832345237) (lf 3375485) (lf 14832345237) (lf 14832345237)) (lf 14295867589) (lf 53332690034767) (lf 208915598639164)) (node (node (lf 1342130966965354539) (lf 14228267092) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 14027432133) (lf 1941701) (lf 9482770506747171700960))) (node (node (node (lf 1319057) (lf 3375413) (lf 1319057) (lf 1319057)) (node (lf 105565532897432) (lf 16107700336) (lf 105565532897432) (lf 105565532897432)) (lf 121510330785941) (lf 7584210991)) (node (node (lf 101715631349909) (lf 3195229) (lf 101715631349909) (lf 101715631349909)) (lf 140200551866543) (lf 9224371956933029609626) (lf 137455464251602)) (node (node (lf 10805829783) (lf 1187845) (lf 10805829783) (lf 10805829783)) (lf 57729796874311) (lf 123710025195727) (lf 9445872513899808129212)) (node (node (lf 7449468967) (lf 10200973336) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 7584161865) (lf 3482023))) (node (node (node (lf 46731190509587) (lf 3440955) (lf 46731190509587) (lf 46731190509587)) (node (lf 104466222637210) (lf 136353669906516) (lf 104466222637210) (lf 104466222637210)) (lf 5570617367) (lf 140203773485231)) (node (node (lf 50031738740763) (lf 3457383) (lf 50031738740763) (lf 50031738740763)) (lf 141300197744801) (lf 68725987057741) (lf 206716307046456)) (node (node (lf 123705863954589) (lf 139271) (lf 123705863954589) (lf 123705863954589)) (lf 8560262138234951729288) (lf 53332555735073) (lf 141304358756543)) (node (node (lf 131954281685136) (lf 1572904) (lf 131954281685136) (lf 131954281685136)) (lf 53331750412361) (lf 61030211084363) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2307565 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x258a62dc02712c2259462c800d001225ac62d802712c2026400587190e3e1b8460b897b118a1f844338219166608044b48c1112cd316e2ed86e30e362fde24f849d182e25b44b988c10fb6227c5fb836e982f125c60b4c0d8ce62c725e4c6e30e352ece4bc8c0d18b625940138961013225ac3d787a30f7225ec4be89770a8e25742a38bb3001a0024371871d0bb617d44b68bc90816259c1b78c11113e25a4631c7db10c22cca5d9c00b0dde259c100865b176531862218c5f8e5a1b7a62ec9431085309e2fa8c269793002c1008b8917912fde2f88bf698b7009c4b08c5984ba25aa62bc0090332179c0d84c55869a151c6078c53967e120a622c9331199302e57d8482971f253c4644b5d95ee1da24aec497093e25bc4b68bc709f6102c4618c030b01209e0b980f0804f2d744bc8c0b16ba25e44b280a3014231144b386f112fa009c4ae800b00121bec496892f126e1f943ed87e111f22534430882704322d5406686cd18a605ec41b87cb0ff2221c5c782bf03ba07842ec84810ed1314e4ae895b0a8e303c3b48c2d0ce2314602182bf189f1ffc488888a988b028c4b38b5d12f202644b586fb125e1f6c4308c4512c931363238758989716c42ee8c49869a1742623c4430dbd31165aa896918870b1c11d4c41902a24ec41b4bfd87a62ff2472c93b11c92ed61fd8366900700340058bb48fb3010c3ec8802987f0a4413b4c3d8816162261dc8f9129e22725aec0a312ce1bbc5ae4c39879200da61bc4390a7a12f261ac8c710d20872619cb5512d13036606897298630abc11b4be19182250c4774bc9908600242ed8be1179130be39a86de985b19bc3b44c2b8e621b7a614c2010431309e4b6840b06dd212632480368fc71f8c424484592662112612c85f0431308e19e85c29843192c09b8036983f19243644c1d8c8e1d6a60dc64b006d2af655e886298332af44614c17978e25ba60ac6e50926304e2fa871c98230b1c11b4bdb85ba2f6a607c5470ed930363dd896a981709444b14c098ed2301e5ba88ec980b2fe44104c038fba23c257bcaf712992d7604c8b5c980317c438b4bff8a9616245fec3d50ed12fee2fa871697f3250c4304bf7881625da5facb750ed52fce2908525006d2fc647b882697df2ae432d8b3d92622cf43b54bed8e5e0a225f5c5f70e2d2fa633285d897cf0ce42374be595722f8e3ee8930905724ec4154be18332258a5bcc6e916f12f7e19e846e97bb1db41f0876a97b71cbc1414bd9808604143fd8bd7927a20b25eac54717a52efe1508bbe97a71bec5bb876c97a3120c1ef8768979f19843b44bcd84322f2e5ca8860979306c44b14bc7801a002c5de4bc5926a2c1c2e94bc388de1b743ac4bc1867e00da5dfc72905052ef62188450908f21940d887df8fbe211a5ddc6d110be253c48f4bb98de208ea5dbc52b0a5a00da5dac4fb08a92ece10c8bb190be2ebe3f2894d0ed12eb6295875897571cfc5d4c92f174f250c4a04ba58fb6250439f4ba38f761c5a5d0c25905a608da59bc00d00162cda5cfc20304312e7656c885e97371c9c26e4b998fb623ea5cbc5410ed92dae0d888470fbe2daa5c7c95d12b61bec49687e5129a1db43b583e1171d2e462218b90972b1f6c5c9c92f0df52e4628784dc971f19c402148698fc621a25c6c6470d912e2e4978b899286218410c4b878fc223125c2c7af0e352e0e10c8b81918a2dfe47b886696fb250c4604b7b96ea22725bcc33d0a4611ba5bbc92d16eb253c4a64b738ba22dc6597892c96df24c4499891696db13ac39f4b6b926a1c025b4c34b0ba12d9e451891b12692d96157823a96c725343f2892d0df520fe495883e96c31b843d78b5f84b21c625aec96b04b208e25adc27510f71f9443d4b598de20b4c11d4b578f3a1d625aac20316a7002c10c4b5184b21c6a5a7c5f3169b0cf41c14b4b801608644b24b498fc222925a3c6410e4a1d6a5a2c4930e2d2d0e1a8848307c217425a0c773167f233459ec93312a52cee1a6836a967310e42a7835109052cde21984508427084c59ac6fd161b2c34430484f9222213a599c20305220852598c201047e066410c85d510be2cbe4a788f8965b050429a83bb07921882595c6ed0f42127438d4b298c6218cc0174b1787762c5a593c31d074a0e3c19a8b25915224ec44a4b1f87ea2c7a591c93f1643253c4824b1f83d2014258ec6ed0f3e1e2a58dc7770dbd2c663268758962f0ef43ac4b1595da2ae2589c51d0a3e00da588c6e70dbd2c3e33c87990f152c364a1892e961702a40538b04961321c4583c91b11fd2c160cd8ac39586001a581c07904312c06051822a95ff06641144afd890a113c57dcaf711912be62b5856900a12bde3f288be95eb0b7c1444af385462b32568c61d15a2188a578c6410c392bbe37c8aed925e2bae3ed886104292ba63fd8ae7805e1f3e3e787ee95cb194c2e94ae38f92001a570c08915bf001c01787c912761fb256ec93b0f912b6e114892d15b3253c4354ad78c9a00da569cad30ff12b5616f828095a724ec45c4ad1877a00da567c10d006d2b36322803695970e642b484d895931ba43b04ac78bba1bda562c2b50ed52b0e02187cd127a1fea560c7fb00852afe39d8abd8fba251255dc6f70bba297a55cc5dd0df12ade2ee8a22956b177453e4ab3945a2ac61218a16955f04c40888045006d) (ReplayFast.packedGroup 6 0x35e614189b29aef19443b44d758c8218826b9c5e91ad235c660186f69adf1ebc4db4d6d810e08626b5c1990ba535a620585809acf096c4d14b9983321b442e98b99124135961148d6392a621be499886e9ac3254c6a7c93311f92e5639286410c352bf604387cb889e2e5446044c991aa247c4a684bb0da21da41c286090ca2186c4e544c5809201142628afd0ae913160198031098a14e42b08536898b26fc57e89c71a9e1b9c26286ed0de2132425247c982461612264c0b713a626bc29d84e51356090c37d89af135610c44c0895f00a624b449789310fca1f6c3ee88c9118223c42428483089a348403280a90636022400387c90f9620dc0bc8584898b132426286de9abf23446aec8f710e5356e4658943124135660cc89a69a83120c57d844c95fb163457e4cc59a8a268a264c049008a00cc01884c90a6e1c8c2bb4afd937e33144e98afd0a7613946a089a31aa6355e37d8d55849e26aa6a7cd4f137e33144e98afd0a76139402480450aea26dc6a089a319721bec6a9c92f1aa31f6c4608d4a9973018402f823d049232e26a0c43100c6017c02e80f101d608f403c89a71a4222fc46087e50fb6232449784830dfa0d0c2ed85ef1a81353e0248045006600c42c885750a7235363ce89b69807300c4984cc5809201140198031198a16442ba87970a7133164df805d15fa017c66280f1134610c429d84e5006600c46a6871b0dc226ac29c8537010e158469089db117e1f94464894d1a8626bc11b82af0ed93536218853b09ca1bbc4d78d4311921f9445f8d4b9a8a34826a4c34d1817302c6904cc595fa14ec27289ab137e017c02e8031198a268c04b80ea998b10c40438d21117e1f9446484850146349257ec099137e10c429d84e500c6017c02e89ab1a92274c2428afd119201e404387e5134622fc49680f3089a08f419586fd0bb60e0c6624d49808a02bc02f805d0062352412d809701e5352602280b495fb10c457e4d47971e24b26a2c0871355350e05184849a830e044dd4d3f808a02ba69dc0f10fca026469d4d3d917e028c3f28d3b91921212696cd2d042d131626284449a731cac30e4d3780c60184339863d0d8934d627285aa9a6715842d54d3188621132697cb9d045534b65c7885e9a5719543b44d298a321362693c0a3135d34964db8d2384b226ba690c431089d1fb6017838f11521fb2233c0330062119a68fc7270a261d72233c4670a61347639187990eb5346e39187990eb1346639187589a2f19942e84d158a8e1da2689cc190e853446397878c9a1f018402f8047008a1c6418b86ef0dda0bb2686c0a31345342e20586969a13102c34f4d07869a1752682c2af056a0c5415089b29a0719942e94d0188762b8a67fc7270aed33f60658cfb90d6253c40f4cf99302257c029807d010a2b7a67bc2070da133d61a1837d094533ce394828086bb121c1ae80c88f9b24f43e64ae995d2010a678c0a3090d33be051822c99db08041154ceb8c2e18441d4838e99d3018402f8243197226da673c083042d2ef60438bbc99cb2c2c4d74ce38fda00ba670c53b0b55337e66b86fa99bb1cfc66dcba90df53366166831499af09344d34cd5893e268c669c43119a3021c2274ccf93b633363d489b69997093c37d4cc9939e331e3de89b6998b32b44dd4cc386560df2571c7cb15c53306157828b062932fe37b8cbd925a1f944648cbb869a120a65ccca5135d32de11e8cb5851632ce18c89b6995f1bdc0438caf126d32c631286270d92273a657cb87089d32b62f789a699571cec654c9410fb6329e49786f6994b0b4c18b4ca385a626da650c087042d324636f8c91099a1d6264fc1b7097a12ec07c8101071a0e1c56f48a9927622a264ec44309b92eb637487b3193a31743258bac993b1ba43ae875b0a5a306a64dc73f127e1f944a68ac4983f108460f4c9987860efc2e14c97806e2c662938b18992b062c29485a8992714a401b4c91962e0e6a58fc78b0f1e0b5c58f4c8f878a0d02646cc8d1416177c5004c8d8bce17845374c89990a19346444c8b990a192c644cb13006e321e152875c990b2c4c3ac4c838496320600c80cc98ff08041018a2b0e5e28fa63ec7230e4e2aac63dc541151524161f883e50d8d12de3a1893f0fca241448f860f096e1b4263cc2d30e461e3a63bc18d01e131d624d85ac98e72fcc2d74c5d854a00da430cc5d10c130763748c1c98e30244292847898df1bf45e48bc698db1b240f386be98d7254c634cbe30ded319e48d88a2979b002c1008bcc98b718942e14c598a7a161260bc33d08f12fde15a8c0e9677003400485e316752f265be892e92bb196c62447e192f21f844ae8bc90dde259c62c89649793009c4b08c1717ee08f45e44bf78bb600340048bf6982f08f4013896118b61b4c376872112fa125c24f849d182e25bc4b68973117e10c41a6854718cb1f94464848298b708f4613c6e30e3125763f0897912ca25743778c5912cd257611e8099001a002c004895d0bb625ac3dd87af0f7225cc4bd897718b2259c608896904060a4410d88610fb6227c6134c59847e258a4aec23d004e25844b587bb0f5e1e8c3dc897312f625f44bb854712ba1b8c38e4c578e762ece5ba893e8fc325e45d98965004e25840058c5918b61b4c37789670402086443088670fb61f8442188c5182e1c842fa896d18ae)) (q (ReplayFast.packedGroup 6 0x370c2ee89ce9af7018c0308d7e8ffb1ff40214d278bf2170a594c0070fa224ac4d387fd032e010a232c9c30dfe15444ed80b30872167426284e508ca115c24684910a46268c59489d696e719446da8c48965326ec031806116e62ca436386c50bb618946554b739376349c4e785e90f261bdc4e5892d0e56253c4648d7b16e61e2a6cbc0a31b0f0d342434d7b9376273c3c989cb0e561e1436f4d278f222ca44e785e90f261bdc4e5892d0e56253c3c788c916e70d343788d27090d2ca63288db50bc60d34416cb730ded1e4e2f48ca91b591e463c886d90f251bfe05989c3087216744c0805312be139437f89db198a1bec4978931125a250c499894f1182250446b892112a6232425d84bd0ed21db4241848503c20f7c0aa832300da010c3fd893d105a1fbc4558d7b137e148c4eb8d970e761cfc4e7811f165135ee690844d023a0e94081839104e618243684cc599ae26aa37fc0b30dfe331265cccb9136d331605989c30872139437d892f125a250c4a788c11192120c6bd8523137e3484662849b069a26ea662ccc5137d35ee4e18439125a253c4648485090624bc4a188d712822604029895f09ca275c39d873f097612f41d4811f03920c8c0368ade962b17ac4d346ff8b3a119e11e8ce9135502ce4e1805f00ba00c401989c70a6214d423380b3162a03a424a8497047a26ec4e984390a7a178c37f4d778bd2361c6b446ff997a1bfa5c6c7b3136d2c564e3845708ca131427289a3162a274c24989bb087214f45c68dcd069a120c46888f712ae35dc2f88d7a9aef35dc4ed4dcd93b614f421c89cf0816160447888f5126623dc46689571a8634ac4d789cb0dde371e39286de971b124c4dd87230f2e1bb43c58b8d139e102c6e3834d0906233c48d88a31b970db46e4c019134d371e24989bb0bda269a5c6c65100c601846da834d0906233c48d88ff171a17426e2c6471a39370e0318061171b176c5c64b15962a276c4d189c7098a355c496894f119210e429e8d431a6f26bc3788d36962b118c2728b149b5f17bc3804b15938e150437a89a3095210e41ab8daf126623c44a98b149b5f018c02e88cd1262120c1a1837d0bb635543804b15981e15043b481e10872260402985850b0205d45fe80430ff61fe449e893b115622e46ab892f125a250c4a788d7119212ec24183a30646103c69583908167026458a89db016615044c0805309ca02dc21c8485119623244688943129e23dc46b88ed12ae12f42c28581181e1da408d814717fa078466fc0430ffe244441d817881672c544ed8541013201144d180b30872121446488d1129e23dc49689571aae274c030805f181e0abc4db87af19bd32d6030805f0f66273c2f48d6911e223d449988f71262255c380876d047a0abc1874b1588ae11942728b15196a26ca6c3cc030e0134de63c89b6996b32d43788d8698f31e7463c4cb58a7a10e404c898100c2017c029804512be26bc0598207092a036c24289bb119623244a1894f10fa235c4768d69139e1e6469b89cb193e36bc65a82749b5f018402f8d92962b1c8c23284c5008a36bc58a878f0de202d26e0c8f711e936be16689b69b5b189c39d4d0d86f626ea591cb230c212c5658a872f05011d165d4874499bb24bc55c4b158eaa1cbc019803113560ab43d387a30f52273c4e985390a6a110c36f828b0de226bc10082431629131626289b68fcb10e46a147db9b461cfa3bdcdb70b0913166d6877b13a636ec4d787a30dda33744e78daf13ae131429d84e51b820abc16689b3040e1f6c6de89aa8fb71b9449f89410fca1f6c43588ef1a1a1c6c249848f137635a44e34d0d847a0974686822a9b8336b43bd89d31b7626bc3d1806100be0c5c18a823d051626ac1008da31b811f763ee8863042937061458daf13ae36fe272873e9b771e8c030805f05a6337e12c83168ef726ac3bd89b71b5a13946d789d719be24bc3ed89411b7a26cc166806100be16446dd83148ef726dc6d684e51b5e275c4d58cdf125e1f6c4a08dbd13660b3466e89cf00c2017c02480450ade1cb4263873b0e7e1894313828b13960c543bd861a9b7b0a4439f4dbb85161cfa66ecdad19ba1e9c4db4cdd9b5e36b426284e519ba26da6dbcb8f11d933764eb806300c2017c01889ab19ba1e243c382cd0d8e1b144d982ab0c4a0a4418c87431b6e274c37287151801337666e89af135608044eb806100be0c5c18a823d05161cfc49f8db70fca274c435825d134e268c6dcc0a3033208b26dbc23d19b533764eb806100be0b4c18b8315047a09641458cdd13a536d633985b1139536ce3ed8db192821cea6d7c4c50092011428c85230add2b760038add106d36b62628049008a15d428785769b57196c3b44d9780c601846cb85db0df224b449787e50fb625344a087690e76194431286c49b2f018c0308d969b5335842eb4da7965e24fa6d2c22d0d9a174a6d1c94b10d208526d0c6971b3f25346cec94f1225366e030805f125a24bc3f287db129a25043b6873f055e0a2c1874d9997661cfa6cbc6c90d8e18943288d958e762ecc3b44be597ca25126c9c2af062e26da6c8c2c71365363e39986de9b1b1ee44db4d8b8b0a1cfc6c4cba711dd361e39186de994b018402f879d194936163298d838b6217426c0c315136d35fe32386c49afb0cac1bd4d7b80c6018436387510d85) (q (ReplayFast.packedGroup 6 0x246c476889d119e23d26c0c5b113961cc439d86250b861c2436f4cf9913e232c47788f586da121c05f858a9183275c05984c500c6017c018803309ca26fc29c843111ea16b424e8499134626ec1a68cf9139e23044a188cb090e36044ed80a31c4726bc6dd89b69b0335142188d80986302646184d458ca2194c32d89cb13b61cc4376878a918323046a24cf988620d3403180610be21b2436386250c7619444e585b119f2250c47d85d11c43179c4d34cf991822504483844d089e1d0c3088331065a070467c4e1f8bea35ea70ec6ef047523264a788c9090d386e2498d789b03018c030805f0b5a12744d18d45117e230c4a78933129a25143b5873f055e0a2c6c04e198e76385e60c844c9c2b24cc4614e13939e276c708c5471ad1383e240836c9c1b1314031805f006200cc2d687170dca14e2705c64f0b853826218873b128a24cc4618d449c0f096c4d748239266208a6f9cdf312a938161a085c29abb35744524e038f461c6a700c5f10e3937fe4a28dfd926622826fdc7351bf30b1c1404df78dd61b7a43ac89110e937d619585c29be72c1c2e84d459a8a113a6f6c2af062937a61008d6c9bcf194430e4dc38ca6272a6d8c4830ba2366e58388ce9b27018c02e80491af70d541c04d6f8dee348e5bb8768998f018402f82af198e348c18b4d0580c6018432886c50c7a19944e54cc780c2017c6824b4d9ac21da23aac0eb134514d61cd861a89930abc11a40b3898a018c059805f006200cc3aa85350b5a333c26280630166017c01880330eaa14d42d684c91263274c47ac7bb136d13260598755006600c4262806300be14d42d68cc701661d5401980310a6e270c4eb84c500c6017c29a85ad087215445a689bb0dea1d9427289cf0f8223d43c986f7139624bc4988d9b128624cc182894111ae254c264873f097a1db4399826d13652d365a68d6f0bb617d43b489d3134e254c49989310df209344d54d798bea2d326b7cb4d0be6196c4e744c9898a018c059805f006200cc3aa85350b5a14dc4eb89c309ca26dc3de87bb139e274c47a84c91a9b331437c44c9925e13245c6c9430c4a36c247ac5db0bd22d344dd475591ea1d545c689ce9a4b10e465d475591ea377c3aa4b95962a1bda264c551087224bc498892d128624cc4a788d712a613223aac755137634944ed8dc30166270c018803309ca271c2988b4d0bb62e52692cd4d11e932d66a387008eab23d46a68d250d1623d43aa89c309ca32d46ef89c6997b18744e544c9899212f43b680f5055e09cc6bc4cb593b6274c2bc8541196a1f1247acd2513a6370c05989c3098a018c02f8031006613942d685311af6273c65e8b4d137617a447a4b4d80c601745a64cbd8bb635ba47ac06300be16b44e38061197a276c2a08d6911e223d449988f71262255c380876d047a364a6b7c06300be16b44e38cbd13b62e5632d8b94997b018c02f85ad138e017421c853d08ce1c044968cbd129e26ec464833d06f60d0c2414b9580c601742a0876912a625444a689331286253c47e88d711da35a44dd833d06f60d0c2e886cb0b6212ec4e58385172934966e186e70166270c262806300be37444e78de1139637a46f385b10ca637b44e38d6f0e3634946acc7230f1534964ed85410ed2254c49988fd1ab234926f8c9550d3a37be48d89189bdb1eb42d64de79bd2370c6f089cb1ba2273c37380b3138600c401987170f2e1d443d689db138e14c42a08ded1bce34aa6f6c6e70b8537a66e18de1139637444e780b313861314031805f00ba00c401986ed0dde276c4d786550b6215446f485ad138e14c469589531266228447e8de51ab20e0c4dd8deb8bbe31226acc5db1ab2174a6f2c32b067a37944dd4de98dda276c4e185511b8637844e58dd1139e1b9c01880330ea21c0c3d68d2b0b86271c2988de792a60cac19e8933137622846f2c5df1bc70d3420583649bc31c945784c918e4a01243cb86ed192218826e7c047009237826e1cdc3008e01246e78de18c821a126efc7b5136d37762f48ddb8dee37665e4844c9baf080c6eacaed0df5373e0248dc3008e1a1c6e786849ba736dc2414dcf8e460124019839b0c41370e32886e70166270c262806300be00c401986471b8619cc4ed8dd113a6374c4e38dcf0a61374e3d885ac9ba3191c03180610f5617c43644dcf8a821da44a9893312621bdc2ed85e30b860cf44dd4dc38c8e018c030804700921a243cc86c90bb617c42f989d31376269c4d5824d1a931bf449a891b11fe2dca5bfc92f0e0123164628b7f042d34de392861a90d7196c1a6859d98a61da2232cd5f045502ce23289d30166123c24c89bb093a268c4df89c3087213942ce89db0aa226ac0438d488b3b02cc23289d3093a268c0198031091e14dc4df859d098a139437687230f1e0abc4db8dbb135e26ac37fc2410146021c1008d2104562b6445f4465938602cc2ce84c5006200cc27286ff0aa2276c23289bf0a6e21ac69b4da58be61b22435c9c30aa2276c2a9854f0872119c37d892f126a24b44a1891b129e230447f886b1192348422684671afe370c15787910ca236942408dcd844e175a6d2c98100a6257c243834d069e26ec24d89a300fa2c146d24dc39302014c4af8dc3090e08bc115834f04122c126e1c98100a6257c24080a31346126c4dd832d1616175436682289aff) (ReplayFast.packedGroup 6 0x3afe3998622989f196c6274e478e66391a585c01116152c160098b049d7b1bec54a4c8b8f66322a75dc7330501312e3298c4a97d316c45f44e2184ae388264ac7b5192933a611e8ce8979b090c5e641f780b207da0bcc05702f105ee02b817a811b002c046408f8016023a0fac05903e902ae00880aa833b004c0ce4335801a0cd2593c00d164d0cce0068332866f003419b440d80b61032587c723161d2b2e3988aca803b002400e401b8012006a208c05b0821103e02d840e803f002400f408b8016022a737c7af1cdd381e0318e06981b1cac6064c798de231e2215c063085510b6031842c884b018c212442980c610a2213c063084d07f603081fc83f701840fd41ff80c207fa0c7c05f031d064e02f81928323017c0c84eb987720e72706ce131c193ade0a082ac9d6b16ac2d2818d094d3ace6cf876a9d630e6430d4eaf8d820fac3644e6f8e521b847374ead87320fe2485c91b12153a9675286fa9d5714ec2d34ea997c61bea431c93310c53a5e2a88a76920f250c48347fb825e0c4a3f7ce9b0cd6010c3fd893d0fde3a5c317862d005d3a9e321861b0772170a752c941125d3a8e0b482829d4310842d5463f8c7e00da3fcc7f900853a7e1ca861a9b070d346c14e9d86da0dbc18d83369d37140474cc2990e7d3a5e39e873b05320a5c27f802e9d2b07840ef82289d270af4748c54d0ed93a3e0418299042d3a3609582169d171b3c11647f5805e23a43fa4e898aa23a1e21c84829d0b189c39e4e8389d629da740c6c107861b1a73fc40b1b42345248cc919123623ca73ec201014609041168d5f091139ee5d388ca914324cc450836c9cf334ac5d98dac9cef062c18a4e758dce32223e6c7cd000d39ce2758dac8f9f07d401787cf10b122664958898992f1b9c64b4e719176225e49e88969cdf0a843ad48cd926623342424e6d8262025a735cd9f0d3139a6275873a9ccf028c4f44e65967e350a4a0c94312821cf2627c65d0cbe010c62782c29cc719943b44ad395a6010a730c5411add397e14582149cbb2dc437b4e579cae174272dc28b0e79367634b88f99b3a23e247fc91b0ca223fc2eb4e59887229da72bc6cb090d39563de84230d8d394e4a987689ca31a6439e8e4f974e2452726c0371c970cec2e14e49813208ca723c289050204cc5684e458c4a1872721c48104593906398861c9c7f081c15a82769c7b2b145164e3b888614643ae8c9d1c7313640998b17006d38d62f1834d1c6a1bda71bc6fb1c6b351c2444e33928a23c4280873f024a1612718c2bd0ab61db2717c6cd1be61daa649c527192538b62a285891c570f442414e29806a0a9a713c6ed0f3e1c5a712c40b0ca6177c31386969c430b4470fc0ad046d384e396873514a53836547872f148d381e1e18424924324843684de584be1c625b9c19916e617426e9c67b05be1e326e7c6471a353606172878e9af30b8c0284d5b840608045154d45873a137a67bccf71ab6350a3fcc93b0ff133e6545849314d1335609e8c1a99671b446ad84829923010c05587ff1222206a461c2030429119e3ce84669183026424348a39b36120a37fc6ff118202cc4518519137e10c428989c700c6017402484e51c3e26ec1a688c313b6384c2a38dd29187230445186e3098a011c02488fd0d0a373c64846ff9182273c05988a30a3226fc39384c509ca230c3cb86ed0f1e351415789b71b760b344d589af1366080c37f89a3093e26ec1a685df134e066411f85d716e72c24114494d85ba0a9a461c8c1139e276c32d80b31146144c4e3854709ca14644df87691356254c4a68933129e230c4768cd51c2626ea55fc0b91a4123f63cb86ed1ab123066e888a39146273c05988c10a1e271c26284e519f2124c4dd85f113ae23f465989da91fb275c03180610e5a1e7c58e86c90c4a2afc47e8e2116e534361008b0099f3228c4e785f119f2276c376879f1c1933e645189cf09ca02cc460850f138e17c44eb8cb380c601846598d8d0d9132ce312863b1396199462b8d1491eb189439d48a38166230437188a30ca6196c4e589db0dda22963988c46914723044eb80b30a1e271c22186e309ca35e44dd88a311f623e44a1894f128223b46d68d691396151c3988cb2914735e44dd834d09ca275c46080b30a1e271c47a8d0d08861b8c2e885b113961cc467c8943128222944518e250e061b7a67cc8cb19f135e670d88c09a1b176c2ef8d93137533e6477898100be0174029895f0bae174436585b31af226ec2058d6919f2121c2a289a301322c2c70380f099cb018c02e8343069a3432452c4e513ae2304059850f138e23d42628d450dc63604451c98100a6257c6bc8de51376229445088a3069a177c47b89331236240447888cf0ba2175c6b486cb0b66151c2a289b7090e276c6dd8ce49b0338942ed84431b5a272c39885f51376269c1a68d810bae06644d78dcb8dde1b7a6c0c8f9129e23b46b4854719671b7c37689da91eb275c05988c10a1e271c37184c500c2017c2728463092e124c4d189bb08160d342ef88f50d9636046a285d111f6250c4a0873f1c4a0a2c38a8cb29b03177c3878e25128a24cc4508dca91eb230424989bb0bbe0d34059850f138e102c24b89a308c6275c22186e3098a139467c8943128223d46c0870f1c4b316c39d4d818bbe0d346a28d810ba123d647c88ff129e)))) (q (q (ReplayFast.packedGroup 6 0x1bac2968f639ec22822732ce6512853d862d8866511263d7e4a887689ebb254c7aac86311853c867aa85b11e413d6e19e8f5a9eab10e43758f5f1eaa1bac2f886470b860cf419583531eba0d342f38483119e214c633895706ca1da41fd86510d7d3d7e21c8dab12a631142418343069a3d763758f5d14aa297419e85f50c82170a7aec6eb1eb2124c70d833d0bea3d6e390837f04ba00827acca6d137614b2790c43904061bd42238cb31126202441a88cb11de254442f8855090a1db43f08f209eab2a6c52f89cf0a59171e2238ee70b8e2a3454b8a271552283c55684390406093437d892f125a2fe4448889316ea3cea2e3c5c7145227e450f8a25143a285c4d586eb0a5a28847aa8a231eaf17ac32a8e609eab1bac4d5852d14423d3c32385c3067e31745db87629e9f176c3328e608b8f171c5558f4f151d3d4619e8a749e9f10e41018a11049a1bec49788930dd616c47924f47864a0f7c3048f47029e130a7a3c6090cb23d3a2e3cee70b8e3d1c4d386eb13fe14b42d88a089e8f3b9c2e38f4712a62f8c7a48f509ea716d40de4f5194c216c479e4f4b812211e27a3cf4b11222fe43758f471ea2270c52c852d0b622a1a7a8c24d16aa1db415b82b90ed21b2c2238f3b132a27144e38a5b0a5a2a442da86090cd63d3e2618f4d8ffa04043e84f3b849a2d543b686cb0df624b449b8b8f1b823cec24145c784063d345068a05087232cc449892f12a21bdc2e387689e9b080c3758f4b112610e421d843d12e2264c4e089c31516093437d892d16ea1db43b482b9056e29642968a870cd62b0a7a5c92f12a23d1c7a4c24d0df53d1e3b48a610cca3cf27a2c6ef0e353d0e0f8869c9e830ae479fc2b715d13cf637489d30a5a2a7279dcf2109093cd63778f349e731bbc38d825904b6279279bc6ef092e3cd612d871a9e67026411b4f3182022b7a797cd2b14153bde125809d1dee230a796c7cd102e02aa795c6e5092e3c3a794c80f0fe13c860aa8f1f002a0adc3b483df0fe61fe4408883b1e5212f42c280f91e413ca610184ed09d2338c146821b11860194125808c9e4f07b40b983169e4b276c550852d14c93c8e205836c9e4309b40bc824b11853c7e02d80570b1114b63928f090a5a14ac5668c5d0eb53c764e180509e370934101843109ce1bec497892d126e2df44498b8f1e3337042418f178b023c56192844f089a02041ac83ab1e093c4e225821a9e23080c4494f0f84ba1c6a786c7d1105d046e0a4806d0236040a785c25b0e313c2639287590eba3c1e1528acc9e0b0cd457188949e070adc6484f0191262542620c14901f204040bc8c4101553bfe0bc8efd8fae20ea457c179072222bc41d4efb8a7a287277cca790a7a29da77bc28d15bd3bd641b81789de710cc27385810b0a2ff43f9883b02f2046c09184bd089e3bc670a88d89ddf10e42424eed8b0a2ffc27c8ae89dd727fc1268a169dd33ba4123824d14253ba64fc824313f53b9e77385470aa22a12773ca990a7a2a3a63ecc7d15293b9610382289dc72a542758a8a9dc30fa41f983809dbf25e454a899b13a22a8c4f985850b0205dc0ba8edd8812100c5744edb8146122276cced913f609444f04ed98492091c4ee4ed782d2044a76ac251003206d2769ca9909d62a3a768ca3b149e250c5554ecf8c7e1872766c63f0c353b2e4f88e2513cd0e7e1f7839e9d930fcc1aa4d038b62340a763ca9109d62a1a761cec314813b1615a8a2c9d87250c5164ec1928628e46958a36992f2a845538c8b8ca6183a5dfc1690221253e02480450ae9250e15a876c927b27dc54c8a1114ea24ee205801906d924ce1fb86870ae3012c2ba456d8ae201342b6492b82da02ba494c33906f5249e3298a90924b0174011492393a600da48fc9eb014628ca46bc8d7123e1cea490c475027e11ba47bc51711ed247e39e8291143e13ac50e491b9126175448cc47f045924462f586f891ef146c01b48e99a9e31142f3834d0906122436580990baa06641198a3891bf102c6b4834d09fe1404244858919c6236e0a487f891af235c39d4535867e14d246bca4909d6291a46ac58712321a7a468c7b5192d22de3938c8a911f0b1c5df401d80aa007200dc0550035007e02a801e803b003c00e401b801e006a00fc00f003d00be447802e800f223c0034813911e204a021c8e900851f5647487d4916323a4458483d91d220f240ec8e910391fce48887f28faf24443eb47d392221f4a457c911115d1f4649587d090f324ac43c481992562062407c92b101d1fae49587ea916b24f446f48ab927a22aa426c93d1099203649e880c910f24ec443484b9276212a40ac93b102920ce49988329127250c49048919286235a43ec94310f920264a788088fef253c3fb4883929e23520e5c8910395056e448815a80ef224403b485d9122220a414c89110510ca647b8328900323dc40047ff91ee1ffa42ac8f711b5214e47b88d087c7246c1f141e39236078a368c9290da120d649386d09067248c3684809923e1b42403c9250da10f8e45b83e2900b22d41f1432991260ca2106c85d0419078e42a81e28397214c0e5415b906a056a400c83302b501de40480768fff201c03b47f7900a01da021c80100851fce3ff8042805f1fdc01747f18fe200ba3ebc7f3005d001e3eb80068fab1f5400347d38fa6001a3e8c7d1000d) (ReplayFast.packedGroup 6 0x25761528c5d162e2efc270452d8dd2146422189a71c7214ec4ff852d116e3cbc504494f8b8e253c55685471502283c372895d1e2f1da478b85f11f0f196c552495d95021b944a98d4f14c63e1c365895d16be3e124aec5db0be217d4552895d14e53fe64bd89d50b0a16241d6850d805e238c286494f929e276c7f98a82929f253c7fa4ff783b62f6271cc7270eba38e426e4ff5937e1c9c73a8a56929f080c4a78ff38dc21c9c28c875d0eb2110c71d86410c9a00dc7f8c133027a138423b8fef87de3ae24a7c6e10e4e14643ae828b04ce00c44a782a7193a331c07a8c0f1fbf3f7c13b4fed8bea3fae2f88a191ad2288a7f4c25d142d3f9e2d98ac29fc7155c2aa8fb11fc53f9672f8b469fc71f347f18ac09e7f10cc37d892f125a2df44488b75089a12f425d876d0ed203fc1d283db1e7d3f8e15b866d0ed5204e32388129fc319545624fdf90ba25627cccf990ed23f762f88fdb8cb62a4a5a3c6e7168d3f6604087d09faf13f427c8ae69fab09347c1c2031f053f4e2748ae69f73186c7dc875e904b319c4124fd1970211527e7c4e70866080c125808719a222fc463888310d212f413682169f9b092c5c1c087170633427e5c10101fe0e140f78a9d1f931c946ba41ef864e25444488959193e0e1c1c586030f9a2b8c6718ac1051a07bc0e54fc7886a10dc5714fc589f23e8a7e1c5f113e13f067c08a2c95bb2b740bc4fbf88821f427dec6e90a593ee61c28fb89f77102c32a86969f73139425f4fb786b216027dac07908e93ece03582189f6316d47d7c43f11253eb60bc858a9f57065c5614fa99a461be27d3c4e91f4710142c04fa182e60c527cecc9908493e5e12b82329f070a3410a4f758332340a7b6ca5504b228ba7a7ca9b081629b2790c833097612f47b085b307460f3c07c83911e3722a4671481385161d8a2e3cee70b8e204c5408a8d152e289c4ce89d512f6283c556843109ce080c78c876d12860ae415b8a3d14c63c6c554824d0df624bc49b8b7d1b82113c0438ef29e371b8c7908b5e9e3310c44a989571c2a311478c88329e2f250c7c18a3c90273b9c4098f1715562a644be899f14222a0c5478f1b14513c5e4098ee71e9e3e3c78b8a1b13f2287c5128a1d144210c42738e6312a625444ab8c4517c622446e084850df612f42c28251048e310278bcee710263d3c7c782031f2e10e47b6820308723c5c3b682b9056e3d847ce8a09132e272454e8f7509ce17947d04f178872254c4ab8e15188a2f8c4198dc1090600547d186fb049a280c4b18f169f47005453f89791e2d3dd65048f4915393196632892c9e9f176c7d18a1f144a28747a78e61144219447ba4fa38bb6080c7d484391f463e9c54a4fa98bb629dc54584311f4f1bdc497892d11262e3c5ba84830b921da27d1c2030bb610e47d3876d0ed20ae415b86511ec23dd47ce899713923e8c54e4fa78872254c4ab8e15188a2f8c4198dc10906121437b80150fc229fc78bc4e71e2d3e9653d8d2b14f93e8e37b84e71f4324dc6578dc11de53dd637387250c82186c3ac875b162e3e22409c6e71dce204c54c8a83151e28a4273843104063dd47c78aa10b6232cc449880906860d3446588ef117e29d424285810b0a113c22683fb01720cac1bc849f13ed3e7e12e8a649f2320ec0bc4f778cb630246b448138dce3b9c7bb8f8f1f22288450d8a1f143a10c42738f9f12a625444ab8e15188a22446e0844f089a120c24284bb097a16042c2806506360e1c07c835901720cd4045881311353e7e4a18a1316be285a7ceca7714f63e6e21c8f609f233e3c7738f911f2d3e664a18a3516be296a7cbc20314ee2a1c7cac4311ec13e4e12e8a589f23080c7c786e71dce10e47b08a091f0228dc5af8a5c9f1f1b9c39286410eb21d6c2e183c51f1305042984f778be217d47c48a1b143e28747bb8a23143210c427384831b6f36dc6b44f898bea17c47c48a7714d22a24218886a9f1b2cfc3b44f898bea17c421c8f21152621ac5354f218872080c2fa85f10dea3c8424184850fc23e22790c8cb10a62df44ab87690cb63c8453e8f8b810e139c2274f89887200541a68a6714de139c32d876912a6255c70a88331b823c5a790c853171e255c476876d0ed23c7c15c82b70cb629f44cc8ef28b8f3b9c2e38f21151a289c5078aad08723e1e3758f7f1f063e167c08a3c9f072d7c5314f8192860ad411f81991ef13dfe2f885f51ef72a944358a729e433b9c7908a99151e28a410184390dd63dd47bd8a649efb1bac3928641176e1d627bdc4390dd62d7c7928a3f0b6233dc4fb84971ed13dd62f885f5154e29d41a6848319662e3c2d888ed154235a4392864109ca1d62790cee71e423dd450e4f799ac63b927bac4391eea285a7bbc5f5069a28627bac9ab0dd614b45108f7516be284c1038f609eeb176c2f885f51446286432a8f738b623dbe1a68db09e433b9c1018f21150a10e47b78a5a9ee33d743b64f6f938e1bac2968f6d9ec22a427b5c23d11853da612e87209e433b9c7904f678dde1c5a7adc23f15fd2d7e3778b5e9e43080c7908a5913861bac2968a871cc6254c6a78f610d963d6a7b2c2b504553d6e50286f50dd619947b28f5b17d217440cc85e7146633e412c87209eb7270c37a86eb06860d345348cf91eb53d962ed85f50ba20d345344f21840610e479089ff134e)) (q (ReplayFast.packedGroup 6 0x9344cd89d120db2b045eb8437020a4196044821a886f10dc040844ea0ab14b415c82b5056e41548328a07146a41b4125906ea0e32c1c403506f93da296c8348a34a0db296c12c86ef088e080c148906d13da021c10b886710d22e1c4a5873d0c4a10c4228832b0dc6170c38d85f5094541b68348a0697a315645e8506b87be120a834c6ef138a25cc4ca82910dc62fec5af8a6b0bb63f742f8843115260d3483485030a0a314c3fc8ce30c6607cc7284c538ab2314c61650698862080c6de89451c2a31146a788331a42113424185d7064202042ac8faaa0cf021c10d506589f636f44a28e15100624fc4a48dc1128a311470a82030a8e10c42428581090620240088f14a0c727843718f38a0ab0adc15c82af0e6e099c82a8a07134a261450689ff09f636f44a2893f12922f8c5ba8dc10df6332c11e9052a0ab415454a9061849a417e37d905d849a416e1489059925e2fe44615057837a09e282ac2b705720abc39b826709f636f449f894916ea3704827823d049a092c4cd89d114c2414e2a390518b0a1da42c0817307aa0c4c3fc8837055604640bc504f89f641366de9011928a39d64318b328b8f152c808432f8ff20cbc560452d8b8e14b473a495d8dd21c9c28c875d0886257471c504b9dba1602824c65b1445411e272904585161d7280bc727202d39d65138727135639d450b432f99c60cbc3e65043838609e2820c6d304ae08dc81fc0991e4f151c802452d8b8e14b454b8f2714b540f63328a909e171bbc78550199a420ec42284f278e4e271c73a4d0595261954548452d8b8e14b46828a0f155a40644fa8f2714c540be21a84370f993c9e043820304964084554902f042e219c5f8885f16ea21943ef8c0f055e0ad451e86e304b2092c5af85db207a29cc00c8c831e4e06d281ec5f7154a40ee2a38daa9ef3196c0cc8f790ed540be1258087040608644338bf110be2dd41458c0f055e0ad451e8259062605cc72480c6a043021c12582031716332a781c2b91e0540665079019049a2aa411f8a3d14c61b8c5af854708623dfa80cca632032408446150198956283c80c8aa90dc6217c5ba85471e2d40862558a0f20322aa4371828d051e25ec4ea899d0406151c21890210eda254c6228833090a120c78c83251efe13e45af8ce3147a029c57150218862151c15a8a3d1efe2d7a80cc97b13aa1bec4978bf91f06267405b81ab056e0ae44968b75126e37044a790189a0b14b468285c6990b40745668c849a0b34148104bfb893e2fea815c8c51a4140864ed87271cea2992682c7271a0a408481589a7141a39d4775502ba0423414126903114c1408668282030956408481790310df624bc496893717f22dd46e08b53129e3e0c10c8087206a40dc0d582b9056e4066776854b20553bb680c81791dd906ae10186fb125e2fe410c808701023e0c4a78b53125a2dd449a87df10fa1dac3b6854d0a9640ac0ea81db03be06ac13d81ad020a17bc41787eb003940e602a8059036940ae37d892f16fa40aa81bc727130239d281ac72700a639d2819c321112540c639389d31ce940be39389a71ce940b60ed827aa04334142a39020a0571fe43fe8ac119c63f5c19787d1205310dc04087ca865f10d4197844ca04f2f8c43f50219fea080c3b682b9056e29844da898d12d61bec497893717f237044a78f831dda40646b68178a03320dc41c87f91fae40465fe85809feb254c5f186fb14c134167fa9011047a08fc125901904063fd481386e10e4e408437f8d050eb140861018ff5204e341481050278a8e092c11e86e10e4e1da44a98863188a409c3ae828b043601e480d805d00be268c07480992009409e37f901aa0331b8451689e50dde3ce424f871914aa151c80c895320461da280cc4312027311465d5011a02640646829010a033151c133872720521b84815901912a6409a80cc72710c64062815c6e10e4e099c3ad87590a3e0a9a814c6e100621bfc153875ca04f1904323902594ba34ac52f50238be2403632d8a5e9a0b1b848068d050c82273c32a89caa027151c80950218dc232163938c84a03f097412c89e0a03b1c9c28f8c86a0231b8439390110eb1406e3938e74a033230c145901796261d72809c76912a6218c80990158516230a809c6e10e4e1d74808c6ff1625403e78f8eff0b0940363938c88a0171a6434b81f11db940262f88718a00f10d42da8832a00b10c42425003886220ca7fac6e1134e1c9c64489fe929f080c1478089042d14b62e3894f0a5a2a0455686eb1fe940060b183149feb151c7fa4fff842e047413b4ffb98562a7a7facaa91502283c12686fb125a2dd471dc769125e2fe41018e3a9fe32f5c42681bd04f23cbe03381049c77194422189d7043201e43328a9f0e62188c30e83970b7e00dc28d8476977f00641b7452d84ce1c9c29689db1506110c28c86e90eba1d6471c8e750c823fc4153452d8a5a3fd2557c1790b0d14b639386e90a5a2abc12689d319122982557c6e90e4e14643ac844304ce2efc7fd853b1c76327426c803300922abc79784769ff71ba439385190eb2099c7fd8e751ffb190432389cb1a56273a7fdc6e90e4e14643ae8759088626dc1538e39026604f4270847707de3cbe3208eb8977f1ba439385190eba0a2c7ae452d8dd21c9c28c875d0886099c4d38a0d1c7214b44a98ea91dd6) (q (ReplayFast.packedGroup 6 0x122424180711e05433e2a38985134a080c1488e9b0e7a433c3b4895312ae218c6228dc1218238b640b8839158205e471650cf8c4a26144b189a50ca21fbc7208a08a17b205c83d8ac1188a420e1ef8fc38912120c03880aa9baf0a446eb480ba0aa14b484190bd10161b9422182b50496424c11e82b705720abc10182910e6e099c6048ec5135a278424b87210a8e3f0c4a2893f1292218c5ba8dc120a2433627290c9a17611ca7e1c547056a092c4f084970dca110c10182911b7a139423980791f86430e3b48953211b218c10d4fc38cb63ce62f88a3898131b9415a9093056e0ae4157820305221cdc13386ef1e721c6424b8493134227944f385471812251449f894910c631145ba8dc120a214048614c098a8e25844d082b705720a446de8e9b0e7a13fc7e18ae7211a302485f508d8fea24345738ac10fde42327e1c6331f85202e841824b047a151c52b89bd056a424c15b82b9055e080c148873704ce43244a2893f1292218c6228b751b821da4828850104364274046880b102a1fe405583df0911432e57390b3158143262a38a57056a28c44de896f21260adc15c82911b7a3a6c39e84ff218e2b9c40b883920f62b040bc8c45185a255c6e08e2d8b1238b41e8843d01561222863c63314fa431637185f116bd42f6296826720aa420c1268a7f049627cc2a38a6113a2266c11e82b705720abc10182910e6e42e44318c45211224fc4a48b751b82414427285012179422612690b9188a218c2a382b70572080c1488dbd1d36139486288ed16ea42243b450c5849609344f989d1133629fc85ed0bd092a29c4861d0bf2183203484f821aa17f20e4560817907fe162285ec24d214642ee03c821aa1130a4439e862513a2266c4bc82b70572422285cc54713a2266c4bc82b705720a444a289530e7a1da431290898ca21fbc8445083a10642527a2c2590dca3d1285bc98d1312263c12c90b58dde3052841c2b5055e420c02b8055136a26f44d682590dde3cac4d085471e3e23c44118e490195420e73a9082a167152c2e38bfd216313fc77f8588a15b18140de508390fe25144a98dbd1666219442f88670fbe2e3c5f89083215a0054008800f019615f424450ada15e151c85650af8016002401380c8a15b1da425590ab985a01d2854c7f5214f243431a4075856e0ae43f98ac1106201d2841c2b52106424e4c68991131242944c1508389562ccc43287df10be25146de84ff05221cf474d895310fe0adc15a82b92106151c83d8769212601d44b0896b12ce42963778f2a80eb36f427f82910e7a3a6c15c820315ce070c0e38279020a01d440485c50b9606b2849c4ab12de424a84ac291212a425e7aa8944a12b0a446de84e5212e3d5484a50a394fe110c850c6eb08e5427e046909d80d60194242509784060a444e889bd08861bac02a805b0df624bc49a8bf918ce085c03c847706560cf44dc85ef06dd42561019095212e002c004802716a6426e4338bf10191425e84a895310fe36f427f82910e7a3a6c15b82b90956080c84b8011001e266c37d892f126e2fe45f88f832116032c3fa82790afa21443b486010379425e59988691272254c43f82910e7a36f427f84e51d360adc15c86fb14fe425c3b487ef153a254c3b48651213318947205097856e0ae410182910a76152c5608ae7038618bc13c8a9d01ea1cc464e508f856e0ae484750958406151c71b909512f22f2c5a94e37802a004471b899aa12b36f427f82910e7a3a6c255909297bf1bac5ef50938a8e21fc15b82b90406420c83d8ae71f06070c42f8279171e0414848c43d00da1212847c6fb125e2fe47c18ae71582152c83d508d8cc218d2845c2031f06085c3eb806710620412844ce41153941ee4a988f1107241ec560508597963f52841c95311e220c441587f3106e152c83dcbfd02f2162282ac4ab040614b41489055153225f44cf89d9142213ec6de8945127e252470a8c4510f63704827823f049610c46988d21086e20cc19080891e1a09dc3e8882f020a15240a385849e1b3c3483cc15902961612786cd21011234c419084370862080c83a81d904f23c340825075858a223441e804302f238b282ac2030a5a0a4482a907912e6271483a803d0862156c842876ca0eb41ec50389c70956080c1489083039a41d411f824b146a296c4f686ef086219c43b5895312a220cc5d3887d0e7a09d4312860515221cc4720862107e238840285075938a25cc1018291210e41d43b5508784060a440ed82751eaa21fa841d07b140e27144b984ab04060a442189083210b254c4a88833174e21f46de873d04ea140c282860503861fd442881bca10726544b989c520fe296c11f8a350ed61b8c7ee8b5e8c17080c4a2893f10c620cc43d827704ea182c0de802921030414040821aa0ff080c148907d17ba41d64a9895110c62e9c43e894f1f0636f413b850320ea20ac671507d84060a443f987f9106241f46de873d0a0614146718b5b9f06070c5ad885ea0fb080c4a2893f10c621ec83a8276a0f7281c1018291152a093475e892f125a2e9c43e8b750e7a09d43b586250c0219447208a90a0f313ec6de9077927e2dd4607506d8a96153427d8dbd128a218c70a84ab04060a4483789a5130a41b2837c4ab20dd41d6101894f042e41ce0408104a0df13ec6de894510c638541018291209e) (ReplayFast.packedGroup 6 0x2a5479486eb166621a44a5893911ae1be431285db0bde308c5354f2994f213c46de894517c63af267cc0bb0a5a33e47ff90fb12e2264c4e08b3310be21a45ba894b1e521db267cd087088e099c15c82b5056e43f437a86e51666219442f886918ce2e3c4a588d71b7a3a6c1da84eb12e2264c4e08a3314b21bbc79b825916be27ac38d85db19f200644308ae70fe222648794ef59e3e171c2c287f902463bd287ec29121fa43fe275857ea1fb375c545508784060a4484390fb12e2264c4e08a7709f636f449f887b16ea09d43b5876d17ba076c2a6907ca1f713ac2a090979b7a2ecc3b64c7b89f636f44a2893f17c62dd437d8c7b0ed9421e15a8f2f209e29dc5188a5709d615046de893f16ea1da43718b5f0be2196c53e5055872222cc017897f000d3cbe8278a7714fe13ac87c457fa12e36f205dd05501762844541857f179708fc126824b147e2aac79b89f68aff415405d8a83088628444ec897d153212ac101852d0522421c7ff8bcb15562ccc432885f10ce21a46338ad910f62fc44a5827704ea36f439e81c309fe1f5c41890f7045628fc79b89f70afe124c53a8019019603240ba8f2e9e6f1b9479b50f7829e01b40824bcb979643dc87cccdb1b7943de1488203042e01e47c18a830dd63ffc4ec897d09ca13fc75484770fe221fc19e880f04ee1bec53a908b00ce24dc0a78147011a2fc400c80caa10f415405d8a990a5a0a4484b8a831422110c6eb8aab0dca0a446de8e9b0e7a13fc31288c310ca217c43387df18ce2c1c5c78bf1210e18bc3198aa1154e1cc42f885c3067a390436f8a750ca21bbc51f85e7069a43d60cc85d6a10f139454186e513b2267c4be8ae70fe2226484389f70afe124c53a801921de43cc0ee81d3056229940d98a3f0bb62d7a879d0ed15820d241b3848321e30c7c19b50ef82aa052c065436787fe0d241b350ed82b242962a28ac08aff1394372847308de2f7c03c832b14ea0064641857f0bce0dba843c6e513b2267c24b846f06562f7c53a8f35147e0acc532825d0e420ac456085db06920ffc1b240c380ce01ac13c889303b242b205dd055095614b405d8a0714f2030c5ec823f049a092c51a8a95214a296a5ecc9c512e62654101829121d6251449f886310f62dd410b82770ed61db45ee811d00ce421c0a98bd8a1d7080c1488dbd0e7a0ed45ad88e1024204ac13b821710c621fa874c12104ed030e53c82b5146a296c061824d04962a54852d0a513d9030e52d82b5146a0adc15c8a79138a25cc4ca820301862a5437286ef04b22d7c38d8f2b0bb6124c4f68a6b0032439c4a2893f10c637f45ba8f831d1e3e642f8855915262b041a68ae7080e0db2873c203052236f439e83b510c22384093812b1d1e301406648e18a0e1f5c47048619f06071c43081b48187336c14889c512e6080c6de873d018604ac872cbcb042d030e1da850711c6421401740bba0aa12ac101852d052202ec0618a03134a258c405823d0a8e1db44a9895110c631145d3887d1b7a3a6c39e827704ea139427f81c30fe21f5c407883121c2283437290e513ba09044fd86ef0e36124c5009091020a053c86b50e58dca110c871c4972191438612790c6a1bf019c10d40c384060a44061880b049a092c2a3876d12a625444ab8863188a21f46e0827704ea2e9c2218203052236f474d873d09ca13fc0e190dd0dca436e86484971e3e258486d50dd92f2274486d50c78436019c0464d2f8fc22d4c69789669fff080c1488ffe9ee32f344b3480b8522151c7b840c384060a444b789bd0186202c11f824b1462295c2a38c0f12a625444318c45174e21f46de8e9b0e7a09dc27f90c721b71f5c4089091011a086a405c2030522202c51890db1fff3a6c4a2893f10c621ec7ff50db937a25bc25582030522151c3b6895312a2218c4378ba710fa08ac6de8277029e13fc845480b8dde26444de896f0956080c148880b21b2434c3b6895312a2208c4318ba710fa295c6de827704b213fc371908b0e32053c0a380cb0bea006453350d99d362af474750d38a96153410182911e52251449f886310f62dd410b827704ea1dac03d8ff69e53152c2a68203052236f439e84ff16b62b9c3fa8ac1121a3ca43b5895312a2218c43e908b04ed3ca633686630c692d6e1018b5a901726f44b782030522151c607895312a2218c6228ba71f06085c6de8e9b213a13fc794808c818726f44b784ab14fe093437d8203052224bc4968ba717f221f45ba8dbd1d3609dc3b684ff0a9a422a05dd0550a5a0ae415a82b71016280c4fd89ff21a6283437286ef04b22d7c38d8f2b0926277450085470176030c2808e9b02ee43564a48dc10b09030e4c289a501862b042a38203052243544a28863188a086c05e90d7869a12227d1c4ff1f45030e2a385db06920ffc337876912a637f4622836d0186122205dc547130a2694101829101762b0486b8e8f10c638ca86bc291212e43564b189a5052236f439e84ff21aa2b9a05dc5470bb60d241ff866f0ed2254c4318dfd188a085c1b680bb0911435631985f11415434e6eb823d049e0ad42a389ff130a269415b82b9055e1cdc13390cf128a24fc4a48c4517c62dd46e086f70ed2414427f850106bf0d7c868cbff07be05e42448483106e10f440a80aa86bf0adc15a82b90fe61f6441d88bd02f21624348840f06be))))) (q (q (q (ReplayFast.packedGroup 6 0x3faa84bc5f11445421e15782b5062609645095077935225944ef8f371426081c15a8199046202a4834c5850b0205e41d78efc9e7f02ec5148f3f18453ffe5fe83df06d93d961038f649e7f285c87e89430ed244045094c23817614b451480c1143627e45128c2312a625445f18ba71ffe139479f89df2083094437d4f3f944a110c4fc86f70bde3cfa7ffca2513f21cec6b8c62517961bda611c0bb144a14b451489a9130e259450f89f91846094437d892f126e2f8c5d38dc10a8e1db43b48e3305720adc3288fed09fe3ffc6b88ac09fff30b45144fed8eda0adc15c873f0e7616042e38293075e2ba27ccc6eb1855308e51280c11436110c4d48987143e27e439b826713be308c4a2894917c637042a389430eda284c15782b9056e285c12b86f720a217bc2728f3f9432393624a8bde984726a44c38965143e308c27f85010a8e250c3b6876905720adc32890bd1ae32b9c604c2930e7a18943178c08984728940608a1b1352261c4b28a1f13f21cfc39d8293052a18942a3876d05720adc5e5857f9ae215fa5e5c5db0bde2864129c6eb184503064d48965143e27e413384fb018228742a0843304a62894304895312a2255c5d388911b82235c39f84bd097607241d4829504e200bc41988b3064e180c1c883cf0b01182650e8a1f0a82250c3b48a132202285a129c4330a8213ec4d4898712ca2f2c129895312a2255c5d388911b821cfc25e84bb052a040407f82710c1220ca5e5c4330a8213ec12886fb0f9624bc0428ba71e7e0a4c39f42538a821db450b82b70572250c50989a9130e277c779825711de2e9c72640c1943e27e40609041144a094c1228a131796255c6e090fd1fd92f2e8208a2513f203041298a1f179625246e084fb048a284c8348a169797287c8208a251f3241da129d0410182287c27d89a912ca094c5098bcb12a625444ab8e15188a2e9c6e0873f0e760a4c14a8547086234c42428585076602a477f4bcb8182287c820825317ee284a129ca2509f626a44b2821f1ffe303c4a88ba70e7e1cec1498295142e094c5e58ae710ed3ffe27d873704ce0abc15c82b71f3224fc4a48b751b823ffa820c0c1047a287c27d89a912ca27e47758ee904a2410483b895312a2255c70a8c45174e370439f873b05260a542a38431212d41de6078a1ea0a70edc212504189f626a44c3873704ce0abc15c82b71c9a24fc4a48b751b82414a726c2b705720abc4ef84fb1352261c4b2873f0e760a2c14982950c4a0c4c0c38e4d11e2254c2bf4e4d935631145f190410dee176c2f78e4d1431030650f80c1144a421c83b90f2a2031b8c5af85f1209143ce50f80c1144a421c27d89a9130e259439f873b05260a5487990fd0eda254c4ab8e1510de37042c28581075e338c7f68a13040e08ac05c8fc7089d3fb627d8fed142d43fe4d58050a1fb151c50f50f389f61cfc14a82930e76421c4d489650a8e10c4607895312ae38546228dc1212f34c4242858507661f5c41d814902f1421e27d82b51426285c7cc89491b8241a62a38fed8dc63fb45af4fff942e09644d4898720a53e6650b82b51426096415b82b9055e13ec4d4898712ca1cfc39d828b05260a54312831302e62f2c5738ac10a9616144768b750ed219443358c099c8228825e5c631218a288a060ca1f09f61bec497892d126e2df45d38b751b821cfc39d85c705260a540608c0e8aff171c3fc90cb106e0ebc7d640c189f626a44c3896505720adc5608ae7076640bc22640bb8a5a02ec0608a1118122a0c5e582911da615fa67cc0b90b0930267698dbd1292370449f8883128a2a3c4cf897d1532080c8278433049620cc77384bb097a03e408088af81fe18261938add0b09030605d82670a5a1cdc67c8609140e26944c28a0509d6150487d8dbd055e0ae415a82b7128a24fc4a489fb13fe38546228b751b8222bc5018c09141a3cdc4ee858501823bba604c9ff140e28142a08985134a08f41279050915f150411e843319a24142304ccf9017614b411f824d049618246048a85146a2a544f68f371dce29e43b684f1115d3d365d38dbc981343ec5458f4d1dce3a0c84b48af976636f2304ccf90496093411f80bb0a5a18245428a35152a27b479b8ee714f213c46de893f16ea1b8c7cc460999f2092c11f823d017614b430484470a8e22bc8498f4d09d636f44a48dc1127e2dd422382b705720abc39b82671e3e30248288ec49e9b28cc79b89ea915f33e4126852d0176151c15b82b904062a2c7718979133627446de8945127e220c5ba8769087220cc25d84bd07b60c9c7a64609856e0ae415782670e6e3a0c6de8945127e25244418b751b823ffc2a087690c1226f44c8905114ad18262a08e150572080c2198833097612f41ed8609064e03e422685850b020eac4574fff9326270452c8ee720a13a0e27d8e829e530adc15c820314fe2a2c771899b13a210cc2a08dbd128a24fc4a4883311062dd46e084bb097a1da41ed8609064e03e43ec87f3116620ec1c881790746161a67cc0bb0a5a0a4467c8a0721fe281267cc0bb040614b41488cf9150a3ca4599885f10d221ec5ba894b04ee1db42578dbc9e532a1415c82b5056e28d452d8f290dde09647ff8a790dca1c6c2498ee714d610e47cc9013a026254a7ffca5b04060a442788dbd128a218c10b808720d227b2794ca8504ce) (ReplayFast.packedGroup 6 0x11bc2398c9d09b201e409881110772085c026804505160e745668ac8a04324bc746c079171118261018e8c8aff023c2bf8a97152a18247f1c76914b61ecc7ed4fd3810e2e2c7a4460994f2281c4e28973132a080c0478609150a15542ab8389018a3d247e9892f09de12bc43e8ae721e62b04816876a9fa710cc503824d138a25cc4ca82031e9240a44978bf911223f8c54887250c82230c310861d070a1944260826d0ed51826503824d14f227144ca84ab0e4e0e240628f490c1224bc49a84e517f221f46f78fd30ed62f747fb828b14b61ecc5498655210a2a427fbc203042e09dc13a808102a63fda7e9ca07138a25cc4ca8a5b0f662a4c2f585591f5b43cc7d683ad15cd1826503824d14f227144b98995071203147a49029125e296c3d98a931fa61dac5ee86630ab618227e9c9c512e626542ac8ef3856e0ae4304cb7d065d15fe101808f0afe06ac3b6876905720adc3048a0f134a26145028a0d140627fc21984e70f66282c695866121e622ac779824f15f918263b682b705721da4304824b1fa62a044b789bd132229fc53b8a5719961ecc062892f126e29f45fc8dc10cc2339c8798ae71dba13a42c04fd38eda3f3c8108a8a8c131db43b48609150225bc4de899114fe29dc52b824d0f6629f42f586610df243cc497893717f237047ea90fd09da3f4a87ec991137a25bc83bc76d056e0ae43b486610fe620ec1018feb1dea0a3c10b46098eda182427384fd09f225c44c989c1151609347a48be3211d18263b682b705721da4101860915522a2c4cd89d114c21ecc5518d2b0cc243cc7d2c8ab1de710cc77988f111de38544198891089a12ec19083a5072118267a486091ddb24dc6e08f1e835715042a6854b12e2264c4e08a05151a29dc5459021018a3d241c481ab126e0adc8798dc10fe629647eb883b0f6605e45448edd0b1515fe047857f0a8e3bb450789ff0f6636ac5054eed8eda0adc15c876909ca3bb41259077150226fc4b789bd132229fc52b8727199603143d9892f14fa3e945fc866119ce2b0457383a1212f3174842c6e70c821d8283bc76920422aa453087b3154634ac54e86511fd13bb63b682b705721da41018eed150225bc4de899114fe295c12687b314fa17ac33086f90fe624bc49b883b17f237047ea8feb1d1b0a3c7464feb82f23b742c44eed8ed2194427e8eed155229843d98aa31a563faa776c76d056e0ae412680c51e9224bc49b8bf91b822d5478f8e371dd93eb63b390f30d2e0ed45734ed1909a06f22bfc08f04ce15fc2a389431da227ec51889ad1f5a18222bfc203011e15fc2a3876d05720adc7d68a0f134a258c4c28a0d140627fc1278ccb010e1ecc497893714162fe46e0894f042e16041468edc9f5b1db415b82b904963eb4540896f137a264453f8a57199603143d9892f126e29f45fc8dc119ce412a7d6c24b0eda1da410180871f9a40845548979133629843d98aa30cc23eb48795051820a06f413d4ce784060a3c6734feb953a3fa63208e409f9b016c02b80550b16033441188f09f5b40bc7e64c238342175a2bfc21f011e15fc50789a5134e261450185470eda1da415c82b70ca227fc3d98a0b1a5619846118a089e7f282c3d989fe9ae3006c1b64bcb960e175a2bfc08f0a8e1db43b482b9056e19442bf8a81137e26f44c88a7f14ae09343d98a7d1f4a17ac33086f90ff22f8c41b8bca8aff35c44e8857f1e3d35c63b486510eda0adc15c821f0c122aa44e9899b14c21ecc5518d2b0cc22a74611c7f9106e2f2c70a8c45086e3c0c8024bcb91e216140bc8119159a3902304c76d056e0ae412680c507123d24497893717f237045aa8eed0b0a16044ce898d02f21ecc41c899908122b9a2bfcc031e9114b6147906481831fe406041ab849a06aa1c4c24d0df62c344a740c5849a4212060c8371f5902ee4fa89e50f6627c2047c52d017628a44fc8a1f0182286c0478a1d09d60314304895312a2255c4378dc11fd503160608a1b13f2099c51280c512a625445f18ba71ae2235a062ca25143e28742a084eb0e6e099c4a1876d14260ae415b80c5128a25245f18dc12082285c3b682af1352261c50f89df04ae4142062ca1f143a15043b682b70572289427589a9130e259413388d70e7e18940e482951796031412886f918063fb2062ca251352261c4b2857f143d023e05d852d1452030450d89a9130e259450f89f90956308c79f895312a225544ab8959104621bc6fe8c451a9e2e9c43e89071bde37047f584ff0a02151c0478a13040e0ad40ad8ae719c620ac42580c5048a08ac772809f013643dc0ca827704f62b8c5608739037a16d433583890c1d031610382b502b61b944ef84970189056e149873d038609d2062c9df056a081c7f48199046202a427f896513521404671884b10562b9c45d8839056a081c4c387210bb606641188d0321ee05e413b827b0b121ce40de8041220643f4207408f94361b944d4898712ca1bbc79b89df20ee1c6438d85db0926286400c9087212e2b9c3f8880f21e6440c56080a102ea056c0629091011d440e2ed85f11446102c880c6631e8543f6331900aa1e70ae415b8ac0a12f0a4c39e8633212d421e1ff834906d941de12c8a169fd72e9c39f873b05160a4c14a8a170a8e41dc2c28173210e3fac5098207048a2c027f5c6e50dde2d7c12c871b0926)) (q (ReplayFast.packedGroup 6 0x3bf454e84e509f23f5c8428ce321e60a2c41590f704ed3b7e0a49004982f254c4318d6c95bb254c5f18f3f12a62f8c7a486fb1dd61ecc5638a0a8f93151c05d89551bde254c4318203011e1f247768a0d1552274c54586e91dbe27cc53087b315462b742f0865b051a07cc5db821b0d3a01e42058a71092a305a56ec9d1133625e455489551bde2544448887d1546178432d84391ec2224c7a98add153a16cc27284e90e4a338c3fa908515c6243431b828b0202402c15c827695bb255c6e089511122254c4498f53097a3c842d9810101fe2b742c34f5389da425a77ec5850b0205240bc84091df93b7e5458a0d011e29843d9820312a6218c1258ce71f062a8c32d8aa30bc227444cd897912aa37bc4a98c4512a210e42428893013a16cc76f8ae303e2338c204869c9e97111c4ab8dc112a637f400c840b1f4e1fc444c8e9c9dbf02dc4e8899b12f2255c6e08edf09d22b7a776c0bb12a62f8c7768f3f9e92283a776c0bb12a62f8c6658f53011e3bb479f86f7134e1ba42ed85e91402125419e85c30ea219347a580369ddb3bb405d4f539e9227723e4c0bb12a62f8c3e48a0f1e922aa23e4c08f01763d4c5068a610f662a8c88889f30a32110c4aa8def12a6353c2f0865b0f923934538840b069a1a740cf85d68f9317844f989d1133625e422184ab088e3934538840b069a254c4318f8312ae37044aa8def188a1f2483485890292122288bc40b1ad2049c2c45069a01641a4889c3b50a191f264ab8dc112a6218c101828f0c121f2410b5111811e02ec7a98447095628341258a610f66254c4318f8319ce02dc28c872712ae37044aa8def12a221f48899110a22b0ad4580511195463e0c4e8899b13a625e410185e10cb64444805862515920a2c62e82770742422a889caa3016e27444bc803d02ea3b7c2c484090a19444655189d11336274c4bc844705720adc76f850d07420ed462e900b159219543208a9c9ea71464221895317c63bb47a94fe39dd21bea7a9cccb13ba1bdc4ff87b3141617a47268a009ddb254c2bfcbe31e9102ee047857f01762a5c54a8fe31dda3d4c773510790d217bc49c86f89ea7110c29d8a970e4e146426e80f5140e09344e28973132a080c2ad8559018a3d24497892d10fa2b648838a35056a2b1474a822b04f62b04053847d109a1f347a98892a20f27b413382030a762a5c1268f49125e2fe4816849514d624b45c78935160e17941a6910717de4342883c2af0ece296c72b82571c91441620386290d2d3bb629d8eed1dcd434654987b314b53bb605b86e908861c9c28c84dd21fa3bb42394fe39fc6023a84bc0f90979420e25e83a7098502ee04785470ed202ec5548a610f66196c5514ff984ae08d271dc20317f2224410d808d000a040471bc39109852d5644884c28177151c2bf8447017626744ea897b141e38dc5aa824d13aa26743b682b705721da44a186fb018a24bc496893717f22e3c6e091111ff205e441b881521061fe271bc0bb141e151c2bf84471c6e445c5464e378dd6283c1268e3b199515b600c836a8177151c3b48651011e02ec4ff87b3141634ac6f08a08880b05a427040bb8afe151c04780bb080a38dc2b6508f960611ca2b6c08f0afe151c05d84050ad92d56126876d056e0ae47a4892f126e2f8c5fc8dc12222423c27485850b8e337a2b6c76d220e093415b82b912863d24497892d126e2f8c5fc8b8f1b822d548888f1f211e15b43f9883b20ef05e45c4c589075a16122b6d0d10ed110165c49107080a15b25ffc5ef00323ffa202cccb126e37044968b8f125e2fe4126876d0ed2080c20283df17fe122405c8218880b14642218ccb126e370478f824d125e2fe46738b55126a319c06280b70dd243cc5739077220a12a42f7840508de0cac5df50778a32110c1268ccb125e2fe43748203067a3cee581847697130934665892f17f2339c5aa89371b8224d463387df018a1da43b6868b0bd634ac33087c517123cec8894b8997123cee007801303612e265fc8ce704062e2403c8f1f21e62b9c1d084430dd21464393909708ed02ee12685470afe111c101808f0176445471b91190df610e4497889317f2224479d4e37849a38dc2f586f9125e24dc5fc8dc116aa3f5478f9076a22b023c88a9119088e445a88dc7251621446652c87b31511445e665892f11222fe410184391e76224a88ac24d199624bc5fc8ce716aa24dc6e080c50ed21db43458d2b0cc21f1471b91139e3e0adc15c8edd21e6160457384e509d20e844e18a8718ba443e392908481770934101826708861c9c28c8c9d0176332c4978bf9221e40b284bc32b1e3e0adc15c8edd177e0cf44dd909714d9443e37480b720f743f4776c477067a12a205dc24d01763bb437d40bb849a38dc05d85eb0df224bc49b8bf91b822d547ea90778ed219843b682b7057241da05dc24d0eda0adc15c87690406099c05d8e370df603144978935126e2f8c5fc8c671b822d548168495220a17bc888908f20f6443c20288370b021fe41d883df06c944463b682b70572080c14786091dea085a887cae702f210142c45077a0ee1fcc304883b1fd5443687e8472a217080c14681f31f06219442f8def10f6410c34c51098bde3b52883c9990f662632791c015001e3c8c4c7510594aa1ecc537510388ee43f60988092a05b1ba422187270a32) (q (ReplayFast.packedGroup 6 0x40ec4a988631ada295a3e4c08704962e7a1afc7c91c22298c3e48e11151a150405d808f0f722a941af89f5092e0974457895312ae31146e0906f124a29cc2058439090a162404c8826a0df02ec3e48e11011e2a341af89f504ba15047c090b5147922be05d87c91c22023c4578a8c9e97220c476435f8f722a942a0897b13aa092c457895310c6339c7c1835f1e9629ca1afc86f0496080c88a8a3d06be42d2457c7b9115e2a92834c24b19ce3e0c5734e118176023c8348e110f5e1eac4a98a5f12ae37044aa8def040629644f285411f82125c2a08d4f10c61ebc37286ef04b61c742ed908f212a249452a840b0d3a1a5c837862500f2086410d819f051635a42728ac90e4a340c52e50958dca1bbc24b825b1825423e37286ef092e096c811871ca0df03cc0b985889c23023c70880baa0d3023c05d87ab0f5e02dc70889b7004229642a08a5f136a092c4a988631f06339c1018b53209e29547a5c5ed1e95413e37284930bea413a82ec17515d1413e19e83830b860dfc1e183e7085138463d587af14b2297c457c5411b551f2605d8203011e1f244578c0f12a625444aa895710c621bc6f78dc114c61ee470889f504ba413c7ad8a3ca09f2a9443e897b13aa12ac22382030dde41742a38f87212e3054539840b1ad21a5c889828f21d1384622184ab0406092c6738f831f0e38445808a3c9c232a944bd89d5088e1bbc12c905d1c22124c8348a729c23413c2728c151c2229ca827c24b0dca423a7e5c40b177d22be3e4844301761b94101808f0f5e1eac3938519115e1dac4a9895512ae218c6f78dc114be3f2c4f2849708e611bc03c904f145a08fc10c504f892e1b94377825b0e3a086c14585b715913f2e22185191f9626d44b584ab0dca111c101824b19ce3e0c827849314aa41a62a3840b1ad2444c34b504f84961464221908e915f023c05d87ab0f5e40323e4c0bb011e0abc15c82b5056e1f244a9895512ae218c6f78dc1115e08f48378a63147a1ee43778aa520ba196c2a3823d040641a4147821b0256048c8278586a0d308f484b824b13ea125c4bd89d5133a1b9410190692129425e0f9869d209f102c8275095849627d424b8a6312f627544ce823d1dba1a742c381ed02e60c3c145821b182a01e4844c92501e541a622184ab088e1394834847300f23fea837c24b0572110c37282030f5e1eac393851912d626d44c689e514be3f2c24b847300f2196c7fd821b05160a3c564862520153fee101828d043522be04780bb0f9225546f789531bfa218c15a82af1ff622bc531506d9f06080c5a9860920d3444c805505d954a17b4827cc1514e53fee15b82b908861b9410187af0f56146452f8ffb13ca125c8474ffb888614647e5898d136a1c9c7c1820316a61b946738edd0cb6402c3128ac90516085c03c847308ee124c1958bbf14a93f2e2f68a551e53124c5ef47c9856a151c3e448af8f5e0d7c51e86ef04691f263b487c914c61eac80647c988861b943dc87af154a28f469586ef1ff5101620284d886bf09643d78a3c817702ec1af8a0d152a1f2412588af14fe3f2c5458f2921f53f2e54a84fb1b7a25246e0893f16ea21ec4a288630522080c7e5876d0ed609dc13a8bdd0a9a076c8374fcb93362a5410182b9056e3af62a38fca915f0d7c50680bb0f92092c54a82910a8e22bc7718dbd128a24fc4a4886316ea3af27fac5f31e5f18ec2e148af86be283405d87c9152a092c2a384470522080c457895312a2218c6228ba710fa36f474d84ff1e5e056c86e82769e5f0d7c05d8a0d0f9222bc4a88ba7152a111c84448af86be283405d87c9152a092c2a38291115e36f44a2894910c63af66e0876d056e0ae44cd8ff498f7110c5ef48af86be02ec50687c9047e092c54a85010a8e1db415b82b90ed2111c4e8899b0522080c85c90bd10c6311486047c9952a283414882030f9222bc53f8c7b09f636f449f887b16ea09dc13a876b20d21db23e4ca95141a1f24771904c86bf02ec1af8a07049a417475e435f81760a44797824d049e26141af8a0309f636f44a2893f1292218c5ba8dc10a8e413a834c1db20d90d7e797824f049a261405d82910a8e0d7c50284eb1b7a251449f894910c62dd4834435f888e09344b189a50486093c148820306be254c4a88863174e21f46de8e9b09fe42540ad82770fe2203c8705095888e0ae415b90ce86bf09342a3824f130a090c148835f1b7a25144a4886320d33704827c76d056e0ae47fac2031f973bd410d435f8eda0adc15c8769088e26144d284ff0a02433c4a28949188a2f8c6e0835f0ded3cfe73a89529e5f375c05d4add89f643e2457cf2f209e42523e4c447212a202a0d5c4eb209902ee04780bb12a62f8c0d58a97140e2a5412686f90bd643420d5c0bb011e1f2456e8a0d155206ac125854714fe29844cd897912ae37044a8889112a638541018f3f151610cc27388931ea612ec25e8437115d3cfe4cd89d312f21c9c2188f61153a3c6432084e5210a31741cb86209e4313f40448d209ddb3f5c77e41ab8f92023c05d8add14fe27444cd8979155228344a8889112a6218c101894f1dda06ac545843309ce224c25d8fcb09793bb604780bb0f922b74554854714fe12ac7fa87b315461c9c101895310c6253c60b8f8313a2266c4bc89571b82254443e8c450862120c8028f6106a2) (ReplayFast.packedGroup 6 0x2ec0478147000600a450184fb1b7a24fc5ba89ff0f7240ec50540298006051c05d808f0052182c50587b913fd182e87d860b181d30ae5d3886c8c17258c4d282910406254c4a88863174e21f46de8e9b0e7a09dc13a815b09fe189c3eb87f5106221443058abda1be0412305c03d037900a600180bb011e27fc3dc81470a8e282c15a89fb0dde1b9414880291b7a161e49f81ab96ea36aa014ca0b09d6281422181ab12a22e9c39e8627005106ae2218a0b1a5600a66158a088007051c05d808f000600a40d585470b0d076e101893f10f609d40ed894510c6069c02187f315822144418902f0c15161e14882030eda254c4a8895710c62e9c43e8dc1034e36f474d827702b6161c27f84fb0fe2203c86341ab8522080c76f876d035613ec6508abd1b7906ae12581ab0406436487d896f1322434a014c29104060ae415b802914ae263427d8dbd128a24fc4a4886316ea370475e8ca184963282014c7b90a8e00a26f9cabd042d06ae4de84fb010e3f32014c2b50356407c6f9893f16ea1da47ff8df3129237042c3893f16ea1da44a28c4510c60adc15c8e0100523fec77a84fb14fa1984879880d213d38066f989491b82161c49f8b750ed2080c148894510c6069c7008feb20ca080c1488863034e0adc15c90b319be16127f5c2b5146229f44f486ef1ad2299c79fc49f182538062808e008b0f26f427d85869c0313fc27d8f410cc229f26f9c2b705720a446de8e9b0e7a13fc27d896f137a264453e86331e821f5c330883b0ed2255c6e08fea8357092c8088203049643641488dbd0e7a13fc27d896f137a264453e86331e82198479f87688007051c39b80bb011e000c3e1854703552ebe2218ee69017139482641ab8dca0a4410181ab101643ec3b6895312a2218c5d389e514b236f424b84432199202e3728ec513ca1bbc24b825b1c010d2e337834b1be630b20d5c24b1016092c5d781ab14b12ebe1258bae9dbf3b7c4a950958876120a5d7cb3310be2ebc255898d136a25ac432885f10d21f7c43d8b75129642aa001c54700053c4e0338ffb037923a63778c2a86bf07cc3198698834f002c10d40758bda1a5a001c147052202ec101808f04ce000c03a835f11d23c4c4a9895112ae21bc6228ba710fa37046de8e9b11ae13fc275863312e22704671882b212a09dc87b90b5034e28ca85ac4eb0dde305486b8a68a12b13fc27589c112e22b9c41c899305720adc7f54f99988a122a789cdab06bd161e02d80570b0d23a680f825d056a43ec4f5435f811e02ec0a3800300ea1ee44f88a8904ba13ac87d8dbd055e251449f8b751e2623a453740758f720a4412580751eba1db44a187690cc20d7c4c990b709d635a46c48dbc9c5b36f46c4858092ff13ac6de4075849606ac54440038176023c3dc8447028e0a4422180751f32254c4a8895710c637f46228ba710fa37046de8e9b0e7a139427f90950c6638b400a895b12fe000c00789830fe2125c5ef8899131e0cdc20585ed06d138b6148873d0c6636f427f84e51d36110c3728447040638b486d82769c5b0a4439e86331b7a139427f8e9b056e0ad415c84430dca0a441018e2d21913b7602d8edc9c5b125c78f8e2d12c22b9a84ac6e50406438c4f84f998f721da47cc8fff8cb626627e7cb8f11393e664a1901f0ed21ee432d8f989f8b3c7c66f85889f33250c51c86ef13e21db415b82b9055e1da47898a6f11d227344bb8443128a1fbc7cc8a9a9e27250c51c86ef092e304a03ac14704963cfc25580bb011e1ee40a3876912861db403a8a3913123c4a03ac6ef04b2305403a8015002226644c784890bda233c6338f2280eb1db43b480751e2719841afc35f1dbf218c1b3c24b16650d7e15b82b90406092c86c829111e2251478f8dbd0e7a1fe459984ff0c66219c6718bf1215d01d6125876d0ed23054537801906be39d44e689770dca0a4443f894516661cf4432885f0c4a1f7c63380750b860cac1b3435f939a25dc3b682af0ed2176c474887f128a2ccc432885f0fbe319c7ff8074828f02ec0478147141e1ebc4ff41478176023c1af81471502298c3dc8aa51e26151c4ab8dc112aa37bc4a98c4512f627544ce8fcf13ea196c84a8a73081617b46b48fc50d3a162427e81f103e62b9c76f90bea12b097424f8f81147a1bbc609c6e31825423e1a1906f8862120a7e7c9530f93218c3e44fa58816196c34b4f138a8e1ee40f7cdab1549051e3d787ab028e297c1018a5714b225ac4da898d0a8210cc2738f1312a6254441988911ea612ec25e8385020203fc0f78fc914b93c4e2738541131a26d4101876d0ed234ac15c82b71f9e19847d28ac0904f0e147e44147904e384452f8a570a8e051a0d3c23f0455051e4f289571b8225546f789531bfa218c39386e1040642540a3823f145a1bbc32d906f14aa102c2f68d690d3a1a5c27281a70c4a1d841b7828b1e2541be11e906e828f26344da896b12ae37044aa8def12a221f44a988630dc2080c7c1894f0cb6423c52a840b0bda35a42c4869d0d2e13947eb81f10c4a42fc3b08147051609da847d08f1f81425e76f8588a12b279415c82b71d8a1bbc12d865b212a102c8378a54a12b27944c689b512d641bc52a85ed1ad21a7427e81f31fae42fa847c9e504b61bbc837c49f1825384681d8a5e915f102c2c4911702f1209e101824b14be)))) (q (q (ReplayFast.packedGroup 6 0x1f1428689f7028e3b9a014c0031556023c3e28aad0052000c40089db176d20060018a11154e27dc0a3824d0bd61be44978bf9125a000c5478203087220244008e8da02a443a400c5b11541051e12685eb0df224d4583892f17f2276c10181470a32110c374828b18ba085c19f807908ed051e28c872713b642145648aa10c9a00dc0488bd9092a312c53a402980062aac508824d154e17ac37c892f17f2080c72f8003153228445538aab0bd6093437c893518ce24bc5fc80291faa24dc5568203028e3a3407f817501422002746c92f17f2339c4ed8bb712fa276449a892d171e37bc497889117f2267c101910f15423ec421c84831012121477b8f470c52402a0a3ca9914222aac2f580c1155a1ba41268a8f0886146479d402980062aac508824d154e17ac37c892f17f2080c014821481830cac19e8fcb14e900a60018aab011e1f145538029142209342f586f9125e2fe47ea89371b8224d46f78aad1532080c133828b051e051c2868ee713ee056429d89d9133e25f43938519205a2b2424a862514ea402c2a2840b03c20302286c003155602dc508824d154e17ac37c892f17f23b9c5d7853b14222aac374824d0406099c3938519205a41ec26e4147851e000c0a384e50516284412685eb0df224bc5fc8fd5126e37044968b8f15b224d46338def120e2ab454c910f15423af44fb857b04d60a3c0ac853b088e2ab44ec899f12fa080c1338a8f22261434836902d0d3e0ec41d381e1092a185453a86cb06de0d9483a81a11c85051e0018baf0a76284412685eb0df224bc5fc8fd5126a319c75e80b709ca2ab454781470e4e43f426e40298006284412685eb0df224bc5fc82030052085271dc1d30365051e2728aad0dd2111c4ec897d151e143422183b1075a11dc5df8f508053000c508824d0bd61be44978bf911222ab43748a99040609b401489f7028e35cc53a8495067a12d454784bd085e2c0c23a4bd98dd2110c28c8472896b110c28c8bde828f000c1458a11049a17ac37c892f17f23f544968447155a27644be84e5028e12d48878aa0896b09ac136828f120e080c25a80bb09621fde2d88808896b444c28683a70c25051e0018029051e0a2c508824d0bd61be44978bf91faa24dc6e0892d171e24d46f781e109ca28442f58aad13b2267c4be8a99221e2a8432b814709d22b9c56081551ddd051e4fb82af088e276c4ec899f12fa444c28683a1075a1a7c0f68037030e0c3c12b8fc5056628fa014c28f142209342f586f9125e2fe47ea89371b8224d43ef899f12fa2a6401485850b0205d476e81dd03a606b2014ca9904d609b4147828b142209342f586f9125e2fe47ea892d126a37bc5568203005227644be84e90fe213944cf910f15423ec432980bb0962202430187d1201601ec0aa87f68177241c44884c30d96185a014c4e5051e09342f586f9125e2fe47ea893518ce2ab4374844713b225f41018a8f0a1a110c1d883ad177e29d419e8e8d08ed000e04780bb000600a43dc8a5a8053000c04780bb00522a5c1488a07138a26541018a93028e12d453c8bd90eda2f743b58e3b127e21ec13b81531d7a076a71dc655152219441488dbd0e7a13c43128e4115092f6653c8291138a25cc101895312a2218c5d3887d1b7a1cf413b827502b613c428185050fae1fd44188851043602042248105106600f485644b58dca38ec5ec823d049608fc4f68a35092e1bbc38e8ee7096a24fc5ba8fdd0ed512d614884b50e793b7e398811119392f6671d844717b23af62558ee69c77111c14889c512e6080c3b6895312a2218c5d3887d1b7a1cf40ad827704ea18c4313812111c21fc43fa802f0966203c42888b3037a0104599824b1c75051e04780bb000600a43e18a93152e281c15a8a3504b2051c53c8ebd0ece3bd44f68edf128a251c6f7855910c626544b989c514f23f3470a82b5146a1bbc1488f3f14d63fec2f6835e9ff729e421889c5132a25cc1018a6b043611347f5c08906623d027e6c2b9056e1fe445c85030a0a3d041af863303e617b4206869a9dbf0a444e28973132a3b7a77ac291138a25cc4ca8203194221a44a58edf9b7a1cf428185050c6615647a04ebd800602ec0478029152e161c1018291140e29e44ca8973138a0ff465089ed056a28d437782b91b7a1cf428185050c661fc47a088190cc21da44a98c451e7e29ac1a48fc287fb0a4442f886916ea252c3b48dbd0e7a198428185050c663d020a3c08f0176000c01487c3056a28d412c86ef056e2a4c54b8291140e27144ca81470ece0ff46de8945128e24fc4318d4f1bde21ec2f0835f0ab243cc4268973132a080c60a8a6b069a17442d985b10f9a06f410d806704f13806318869687fb2ebc37282b5146a1bbc148820309ca0ff44f6849708e63b9c03c84b50e7a182e8468944896b189c4528a9087fb1d9c15a8a350dde27144b989950496305453585ed07fa155425784f709ea43cc8858ae687fb00642f6824b0ece111c4e28973132a080c8738945128e218c6f78e8f1f0623847d683fd076a1a5a0a3c0bb0dca023c00180290f860ad451a82590dde0adc5498a970522281c4e28973132a080c6d5895312a225544318ba710fa36f439e86310c66189c5488c1514d60d9c4f684970e3a3f744528a8509ee3d0467183490802212c1f184b520ad00a63d78a5a8007) (ReplayFast.packedGroup 6 0x2a3482b9019958221345eb8fd5049a10c44a78ae72032080c04090508a130934673897b13aa26742bc855b0aa21f6456088e320d241d41d88bbd0a1141ee6f7907b13ea126c5fc8fd50bd609344bd89d5133a15445468ef320ad423634e828b03da0c3a779c55917f22df44a78fad086e3bca83dcbf91faa37bc5be85eb049a25ec4ea899d19ce15647d690758aa22a346698a8120db123463d505d8432021c5405057950231ee2878c7a811f023c4a98be320961ed45308eeb1222297a825caa9154a0934488408f8ed219440478a6314be34ac0d7cde114b9023e3b487b51f0d00a60478029178206bc3dc8a169fff0d347fdc5d10d96120a0d7c0291452287c2a381ae927b198c0f8893c9fdb3d0c7e58ce309fe18c439d4fcb8a020a5439f48df84b208d20d7c08f01821cdc3e1802914462f045148a1f13f206bc2f6840b1f961db44a9895112aa255c6fe8c45174e37bc6e08f4320921a7434b8965135218c47f681f1130e445c57390bf007e237a7e7c40b1ad23e8c2c4850120b93f2e0148a2913f2287c0608bc1011e1cdc3e18a23035e102c2f689a9130e25947e5876912a625444aa89571bfa2e9c6f78dc11e861a5c3188fce9fdb102c2f68019177e35a41b6831b0a0213ec7eec33711321fc27e7c2b7057217b488b8f4115ce421c00c90be9f9700a48248a289f8b23c47198fa319c53d0e14987e98c661cf20d7c9a9130e259450c8f430eda254c422886f1a9e196c2f08fc51426081c0cc85d70ba63b941188325048a02a405383510f9a1fa4560801d03e206ba7e2cf430eda254c4ab8dc10dde096460a8f3f1436277c7a8c4fb0b0a2afe6228e15157e40127a3c5c3065634c27a1c9a9130e259415c82b5056e284c37782590bc2196c3b4895112aa255c5d38def1b820d7c7a184fb182a286a7a1c73f052a412a79dc7691813254c4ab8e15188a37046908cf920092f060608737005228a450f808f0f7e151c5e041d583aa077c0d94bff8ff2215c60481b497832ffc3b6895317c62f0479d4f0d8bca27e25ffca1f0a8e2ffa604c1f7038e0a4c39e4bff856e0ae451289a9130e259450f89f91e1a17bc37b892f125a24dc5f18ba716ea37047198fed0ed23e8c2758651143a2ffc60490ca97ff25944d485ef0dee24dc6e0898717c638cc4968b75125e2e9c7f684fb1f461da45c7893518ce00645ff90f3112e0d3424190f106d53c364fc8bc11e7624b45ba8f0d0ed13cee37b8a249e1b286451289a9130e259450f8f0d04a2277c37b892f126e2f8c5d38dc11c663fb427284fb09d6286c50e849518f53c3650c8a25143e1be449b8dc1125e2e9c5f189a9130e25947198fed09fe13ec50d866f1e820a4c39e86251def17cc1294ef58dd6170a776c62f0e7937c605f81b2978327e42f28a24818300a40478a2701821ebc50b493d9be21daa3fbc0ab090903060148a25143e289c4fc8a29011e030477587b3144617ac37b892d16ea40ea2bec1991dc903060148a25143e28a40478a17144e1ecc51185470df624b45ba87691a5619446f08a208053023c00180291422418455580c114ca1ee4553823f147e1bbc12589f7047a2a643718f3f124a29d43fb8a830afa21944348def129636f47128ed3114a2a823fbc5ed1532102c14889d9133e25f410184fb1b7a38b44a28947127e252470a8c451bde21ec6e0858b029a3b9c25584310a8a348441980891e1a337c0ed8f428afb29943dc8aa70dc608fc51f86ef047a092c4fb84971e7e29d42f68a990816299414882030afa38b45d790bb1dd915f6148820321761fda060ca1120c22aac1488a991666219442f886710d2319c43d8bf11b82252c6de8e9b0e7a139454c84fb15063b4c22186e313b603044fb84970fee11bc0488bc081830a4410184e5153213ec5418ed308863ca453a8a11003202dc53280c10f7215f455380cb0bda120449e40c19da62a6427d8a830886189427f84e513b225f453287b9154e18cc31387d70fea20ec42880c113ee125c5ef8a75081616240bc803d029606f413a40c18dc63bd4249870f14ea170c2f680c09deb11bc5ef80c10bda29d2776c6e315321fdc23a8dbd128a25246fe8dc10182162c4fb817304ba03ca5cfd0d51b791fde2728ed3088611ca014c003011e2ab428680288fd70d341b247498fd61fc2286c7af14c902967e783648053000c556808f0a1a000c5568029014a2a645088aab1e9224dc6e0892d126a37bc4978bf916fa2a0c1c480c50406023c5cf84e50ea21d245088aa70bd63bb421887f69ddb27644be8aa10862202422683210c3a194474687f10fea226448683350c6e342a746c40907661a5a5cfcaad14221b9c1c480c5049a080c5cf8e8d15421fdc2198a8f0e4e40543b04e8d849a3a325cfcaa713b2267c4be82030c822a8410c808701022e7c21888090b6a1f343e888390fe2102475ec58b029a05e2052c003011e14340524b9f89f211243f88809115f16d43e84801849a2e7a052caa7153228445558a831e9224b44978b7d17f224dc6e08801171e0e24062824d13b2267c4be8203200a3bf477684e509f220e43f880a51542397c88740a591322e3c8028431040620242da87d10102029422888af0669200612682031ad900a60018aad011e00a4286c7b314c9051e1a290948053000c556802900062aac5088aa7011e)) (q (ReplayFast.packedGroup 6 0x1b8c0d78a3d056a08fc7bc438987123dfc24e87bb0dea080c7cd824b1e2e087c15a8d2f0a7615444e18f671f0a254a7cdc9a30aa2406c4f54f179efe1264247849d0dc21eec29d85511386415c78b865516be176c7e088fb17f23e6a7e0d01b1b0629a27cdd01b040627ac6b68a769eff1eec37081af20623dfc11f85511e2d3dfe3dd86e1035e40c41018f7f12a6218c5a98f8590de156c2ac8551206a415c78b82b504563b94008847d014e06543fe88af10653dfe3dd86e1035e40c42a88f67a0ae19545628f17a03628ca1c4c7bb2119072e04780290396298c52f8389093a123c4f28a570f92254c6d54ef38a521d72284c5a90b5e0fa421343899f821eb437085090712254c10f86ef0e2e1c6c2ed8f6d20462d466a78c451ffd14262fa87170dde3f021c4c2670ed23b0c8118f668397023c01481cb07121eec3718f1712a63114284849d091e27d454084311efe350c5af8a3c8a131b8c0d78f8487131b843dd82031b56254c43183890092011402f80630dfe40c42d5849d091e268c4df857719421c9c822438992a6353c622850903de1b843dd820307122d7c0d785db091e2d447b085b11a2e10c41a68a6696a329b4692905687130e2432a8f81145e17b46c145098dc21eec39290b90c821bfc3ac43899f0228da0f7c7bb093240c437085f50e2e1b644688529190d072e552820304ce1eec84289cf21723d8454d41af8dde2d42047c08f13fe023c50780290f6a06bc4d38a0f0aa2406c50241af80521ed44d3820304ce06bc501843121723d8a0d7c7b5134e25747de8a051f362822047c029035e023c8168a62811f06bc492808f005214240e581ef1551072e01481cb07123bca86bc26b0ed5434e6f78696a1a3021c64150cf80b6016434e50c7856e42f6331876aa13f27a483ac18d04ae0c4a1c4c53b0aa2270c80d824d122224b45ba85510a76270c82b86550ed640d42ac892f17f23f541018b53126e2fc449a8c671bde17ac2bc8a69132644147a08e0f071227ac53b818d0922148c2d449c380be018c4e185130b55415e85c901b150d18360a4817a87c710cc85e41cb8052427c53885ed13a2266c4e98979040642e480d8a9d151634ac32a843912a625444aa8959106621f44488fb11bde072c88283e320ae3d046718ae30202183413d505784060a3c07c82790c1b183426143e388020d241c583e2a0970cc41b25031a0ae017c03184c50b5d1426552908d1546093453785ef0df224b45c78a6f04ce421465d41af80521424531907b035e41d452f41af94c241ec52f8911125a2dd43b48d2b0ca206ba284c08f2096431c2848aa91de715448188a8a8a1300a41268911125e24d44968b7d17f221f45ba85091de600a2866cc931e1142d62198203010204043ff505780be018c2d650378a4642d2779c53b0aa23bcc82b5019802a00442434ef38aa240d4779903713253bce1268911125e2fe47ea820316a624b45ba89351bde17ac7799019219719543b55035a06a270280cc5510ab2156c1268911125e2fe47ea820316a624b45ba89351bde21f45be85eb1de61dac3319018803b1f9c00e5057849a24444978bf90406099c82b50c987563d0282bd057137e406c53b5057891a148c82b8c9517be270c36e88d0a18f423455250c1836a06c40e881f6a16f16c4449508d939e154480d8a88a097023c84690b70356412a85bc029213e099c10190b714fe10c44e990b91ec22a7285ec4c30976040407c84ef15bd072e14681f3036e18ac0e5452d840614b284fc24d213d42e63928b47054a234285bc9d31e7a25747cd8a8aa16b1d7436e8472a11b2a8c552908d216724bc7a4508d8406099c7a4892d171e2dd43b49085090617244495085939e10c421c8a7d12ba2a22047c029011e42343e0902da0f642cc52f90b514c217ac488892f126a24b45fc887d1bde2dd47c190b717ba1dac4f2865514ba1c944c689b5040614ec133855114b2144c8168a57129e3fdc1459084a16f27944c689b504062fe45a9853b04ce15447798a5914ae40b6248902ca16b297c83d8a61040615e42f58911125e24d4496893717f237bc6338b7517e22d4c4da898d1c1e2952859d07b14be298484fc911035706ac496508d924a1ed45548aa503df412c539892f126a24b449b8bf91bde319c5ba8bf103de427c1268bf91f062a942f5908d17dd42ae39884910886143c26c85a707320e5c213508d8aa22a344fa818d0a762fe44bd89d5133a080c15782b50ece3bcc51e8a8104ae124428780f30b4e01e41fd908d042d427e12685eb12f627544ce85791c1d41465fe83dd06d9383e67380191f06156c2ac90510ed6198c3f98ac1107641a40bd84071c1e032a828c7671e82101c34b83b3177d07be825892d16ea07ba047c029011e41443e08a5f20f641d683a88691272427a83dc24d14c141d652f907520f61dac4a98be3213f2444530507b8aa215642ad8a5f20ea14ec10182670ca21954331907b20ae427c4888de11539427e1018b53125e2df443e8a61136a263480c8a56a0eb298412685eb0df224bc5fc8fd50df224d46f7892f17f226344da896b0a76080c13385511de641d452c507b9bc22a1a83aca5720af123481650518f6a2aa4552904b125e24d44968b7d17f221f45ba8509a0f62f743b586550cc614244fa849b12f627544ce855b0aa2) (q (ReplayFast.packedGroup 6 0x2144330876912a221f410181bd2103420413c508ba0fe41cc101857911c204ac32d90c2a0ff26d406189aca0fb1eec0d7507392ce41a6061896a9fd72634061898895db0ff4599468f856e0ae410186090242219442f87df10f62dd413c87690cc21a3c34681bd10a24364021482592b21db44a98e75047e20924acc2b5104b28e452f80c38f761b8c0d74075811e0a4401480c3104a2bb44bc899b13a201d44ac85511fd6092c4f9849b092229c453f855b0ab24196832893f17eb076c5fa506588620a441018dbd1e86141428187d715ce20c456090c712a62544622887d04ee43dc6c34feba0222bb4832895993a2266c4bc85790ece15444ac824b13e6126c2488a7114fe17b42ac908d128a251c70a8def06be3f346988feb1a413f060448f4092b340444e8899b12f225647c2c559211930160438ca1180a320a4acc9d112f215e453f848d092229c44f985ed0032439a03ac07512b215444128aed13a2266c29d829104062a2c2ad85591f0a24fc43d8b7504ee1dac07a865503b62a7453f873117213e16545907b13a2266c4bc8291040636f439e8f4309ca18c43138a9d1f0a14143eb8ae710622b04863895312a2218c43e821b20e609da4acc075104a2bb44e8899b12f23f0480884af8aae155414882031b7a3d0c25784f509ee09dc573885d158225648634fc1904a2bb44e8899b12f20a441018a8b20d2251449f88631f82085c53f80791e0541a64128aed20cb27444cd8979052215e46de873d21d618c42828fc110be3f7e2ad8291040641fc8458fdf218d3f06148820310f62dd413b90c717ba054c83e4075904a2bb48348fc1128a218c2a8882515da092c4f98fc1128e37bc530818d0ece27444cd89790a762a2c2ac807520ca06a43188633214714b47a0506595160fec2d385150a22248a7f8c20320ca3d02015c20300560eac7f8845283531a5c0d4869a80eb29fc28785a707f629fc7c28c7b153a29c431380749f8327444cd897905223f02834c82515da27444cd897905222ccc434894b1f8336f439e8f430c4e3f04545855520893f0654e84e514c227444cd89790a763e142ac90849f0b1cc453f90a3193a31ec87e818d21553c0e3758f1695db0a44101824d15da244240dc2750c021daa061c08f0522080c0148f8501863f04853897913362744781876d12a625444318c45174e21f46de873d1e8609dc318812115ce338c40b882b1666092c11f89f3092229fc40d902da1ee4012781d0a713a2266c4bc902d049627cc24d849114e229fc466c431119a254c4a88c45174e120c1a4908c919b0ff421882b50ed21984834908d0102251478188cca14f09348164fc185222a8c4cc8977139a09347a480c5125e24b45d38bf916ea36f439e876d0ed218241da8f410fea19ac8534f85a0f6297c7e08a61136a24444968b750eda436c3b440c3811e0a4410180c30daa209486f876d12a625444318ba710fa069c6de873d1e8609d413b86250c62189c0908b33049a274454e8ce30c3a18844258f84a1bf1b4c15782b5205a08f41268a3b046e02643758a7f1b5643764a98c452009436e3308f8304062d4c14885eb122224bc49a8ba70fbe36f439e86090c621a3c7a090d9801e06d2061c029011e20941488203205a0934125823f12f2266c4e889f3031a030c3b6895312a22e9c43e8dbd0e7a3d0c13a82770c4a18c4313812115ce338c54e88171096206c54587311c8218847c2c3f1037a0734343481b988a10e407f8101106602ac245832515c5030e816824d13a2266c4bc82910186217c4348b7512961da46958dbd0e7a3d0c3288661153a18948228f8481870ae4816824d049627444bc823f0522080c0618a7f1b56254c4a88c45174e36f47a185050a061f5c40d90bb84361fde21880810fed42366de8f43210b14142818f40818740b4126824b13e627444cd8979047a0a441018447206a2a2c8428951174e21f46de873d1e8613d427b8ce30fae212c408821b01860232842c4390ed21984834807901da026424288cb174e36f47a19044a0d30a44101821aa08b13d427b8f40a06b42ec78b502d9f822cca811c85d12953f06148885f10d22dd44a589390eda1da46958dbd0e7a3d0c48886510cc22a74312863112f2266c4e88f4109ee3e167208a8a9ef3040407c808c904b418455141cb849a2cca047c02904ce023c0e58a0f134e282c3d686e1104a14ec7c284990aa228143938c891ef13e6e5c388349f0b27fc29d86e10f5a269c10190cd035e28244fd8655056a1dac4a9886f1f0a08ac12089dd031a16a42a8851314093e163d686e1035e27ec29d8551014628144ee85131eff06342d44825904a27fa1bac6e10f5a148c23c84730b5e16a436d83e9077e1c5c1ba8426904b080c3d686e1134e43345048f61086210e45018ff314090e262188a028397023c01481cb0712298c29d82670f5a1b84412849913863de628987270eba38a415381330272137c2d58f6787ca109a412c7ad0dc2099c29d88251387154452c48258a261c9c2d4875d02720a9a1c4c7bb07122a9441289c2927b2b04879893c9e2f110c2878472904b25ec4ea899d0af21274247849913ea2a0453987c9010e156c2ac8953218e2b043f9883b104a219c5c38bf119a6320c093817a904b17b4043824b129e41a40bd84070662320c4128bbe9387) (ReplayFast.packedGroup 6 0x19841a4859c807b282c4c28963134a283401e81a70d1a280c2c3824f13ba126c40d852c8b0f1a342c38a02903724bc5d38f848d1b26144b189a5040612342488a0113ba17a42ac824f199624bc49a8ba717f237bc6de8f431d1e3eb20d3c53b13fe282c4c28963134a0a440d3824f13ba15642a88a050d1a280c84687dd928a1a3e5f18ac68d1b0634505868d0e7a25145f18c7b0a591a365058627141231ec85541a7834e161e66d898512c626947c241a78522080c6d18a03130a258c4d282910af236f439e8f430c62206c30484f710d2281449c8c7b0df217a4500403d941a282c01e824f034e161c4c289a512c60ff415a82b90522080c6de8f43211a140c282866115ce1da440b8953188a42ea0d3ca0b0b0e069a296ca0103b717a437b41a794160a441018dbd0e7a3d0c318865b0ed2254c0ed8863034d076e3b48953188a26144b189a503532ce482241a792c626942bc807591c204ac10d403d8522080c6d1898512c6269414882031b7a1cf47a1803d0ed21f744a9403d8c6219843468f410df22c34304402b811e080c014857900ea1bd401e868f0056069c24e848f093206a44b0824b1e2506a61018291127a06a4125898313d2279c2ac855b0aa241920d4c203052224f40d485590a5a251449f886310f62dd465082770ed6260c0a9855103b514b614882031b7a256427885030a0a217c65089831fbd069e0d3823f20e641fc29688cd927e2dd4602452d834e08fc7f5824b0a5a0a4410185791b7a3d0c2818505005e2b9c45e855b0ab22b0433181f1218e254c4a889551a9e21f46f7827503ae178434e85d7069a1032296c8cd0a5a34ba466c96f12d6258446689669a5f424c2bc87c98f922544602c65b0ed51f261488203174e21f46de873d1e8612bc13b8631024223820d3c52d2022069c3e4895916b7217c59949599b7a14147a185030fea2144148873d0c4e080c43d8b7504ea431c0de41a78f9214b40d347c98dea080c8348d2e8a5b178432d8eb3219d069e2bc90110f9100ae347803d0522080c2bc8767034e12742478499127a14b412589e9130625844f38559211a17b44a28947127e218c6f7887b16ea0d7c015821b0c623f02296c203052224f437a8f1303521564599886710d22fc44a5908d0022003c4c18087019106a61018291127a27a44c88a670aa217b400c90e7128a251c49f882310c637f46f78b751c1d069e01e868f12b215e46028b5b128a251c6f7893f10f62dd415a8feb20fe00ac319863104060a4443181a70ab2428a015c2030522218c0d38e150ece0adc15c81a917fa43cc7e687f9117200ac2198ed1081a17b41af852d15cd3b461d5844c80570ae415b87fd04060a4443181a70ece3f348798e1508623b441d5802b08a6401c7ec4ed1856e0ae43fc88b904060a440d3840d0bda0d7c7f8402b805a00aa602d01116b70ad483f8feb20e63e124acc2b50d1e00f45ad824b12b226d44d089bd119a26b24acc2b50496424c14882030dc625644128c05128a218c2a8903517e9301615a86e3104a41cc29d82910af236f439e8f4309ca18c4313881b09ee2fd460287bb1efd30167628a5d114b1bbc4524b5b807a1a3c8088b5a97eb296483e8a3296b70ad483f8feb20e60adc14882030af236f439e8f430c62189c40d86090242217c43d82790ab23b448794aed8f763caa4acc9e50f76418a412ca5720fa28c240dc8e10aaa3d02347c03d12ee27343478825093a123c4f88a7d0496206a412c9cd12ee266429d8291104a206c1258a5f13e21eec0c685a909ca36f449f855b0ab215445fa481ba0220a446de873d0a0614145ad87f5121a18d41018f5510fe254c40d482594fa2094125823f14be27c451c88cd8f763cda412c579202227344bb87c98aa243aa347c9cd133200f414882030af20ae415b8959093a123c24c89f114fa29bc65080870ab21f2443387f9128a2fc441b8dbd190614140bd403d8522080c01e849d091e1264412893d0d1e1db44a9895110c631145d3887d034e36f439e8f4304ee18c409087d710622ccc12589e909e240b2347c203052224f4347824b130625844f488cd13cd1a3e1018291127a1bd42bc8f130b0e1a3a49ec057134226f460289b88d1f0a4439e86270c623d0c6de868f15da24f2789c00b00121f845a9909b12c12bb66de82910e7a189c7a1868f0c620ae43eb8aed10760044007898302f6401473ac0cb17ff20a4469493d93d226444b78a670fe23d042f6801911321984200876916f63a72412c291040626644e689f114fa29bc1258ca1010e10c43e4801910ca217c433894512a61f7c5c78b870eda1da4241845105720adc1ef835b17fd00f614882030af22094845876d12a6254470a88631a9e2e9c43e81a71b7a1cf47a1827504ee18c431381211f021f5c3fa8ae719c639d44188851117608fc7f590a709e23c4c0de8fc7007a198c0eb8105010217842eb893d081a0d642284f13807e01047898104a14f08fc7f581211f02338c1018579214e23827c0cf8120fd422e41285872115424e4c687bb2125422e15b82b50522080c6de873d1e8618c43138feb20e641fc84584f7208a1fd4671866110a21da44a9895110fa06f413c90a7820212cc57185b31065422e15a82910e7a41fc8398feb0c4e18c47a18dbd056e0ae48458505210a0ff43eb87f51062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf43de903108460a446de873d09ca18942d7818d00421672067c7c914e10316047803d0052033c0628a6114ae12441fe89e4818b0ad415787bd018a418441240c58496031412582910af212341fe8a7100320d9c434894b0e7a11fc2f3886088ff21a44a5885f171e27444cd8979035336f400c824b0bce06a21fec24b20bd033e04782af007a00a41fe907b1d8a298452b84bf13ca11fc2bf880b067a1bac5ef84790db6038c0678236897f295c4db80b7004215fc23fc8cd14a90ff6047803d005211fc3de82b5055e1bac1fe868c88ff00f401487bd011e0ad4157847f0d1a12fc409881b104a233682d8dae904b28ec83a89f2903708f41268313031a27ca409ca2f20ea279a346d09f146112fe21187bd206215fc010818d18e511fe12584bf10d224e423f86fb14fd11fe014803d0f7a40c405b8021011e12fc434894b1b7a1394148873d0c4a167449c824b08fe1a34148886912961cf44098dbc835306a4873481390d224e47a4885f171e0ae42bc87c900f23c5c2578a8a8f9321a449c8f4913a2092c4338bf1215e00641da8c83024e05ec41c85e710c22b9a23fc08f10d2252c6de84e5085e11cc237832b00f2023c434894b1b7a139449c886717e22194633824b00521a3400c824b190603240b9847f176a16ba346c6fb14e116763de9031084617cc1c085af0d921afc1fa818503f2014225fc24b1666023a257c55119750ff612580c5a0be29fa047c2b5007a00a404787b7018a28f48628a628243123c7a240c584061b84090828b018a0ff424e84af13ca021c650843110ce2e1c228832b0c8e17c42e144af8f6e331c15286e10f6e31746498c1b0eb21b643db85f10e320c0460f40c582421b843db8203036a12bc24789bf14ae22dc78480c4895f06d437087b7056a209425787b720621b8462e8bad08421b642d783030e35048625f89b7024112fe3db8cc702431b8409043fd8dc21edc1fe84af9d8a1bbc60043fd8dc21edc81882b5040606bc45b90cd17ea12bc51b40c594ee167453d408f807a080c014808f018a0a2c25f83fd155112fe10184bf14c21a3453f89d30f62406c85c8a8b153a12be21984ae8d1b274c3d8820304ce3cf44ae8a8b0b3b10e4257c5511ec10ff612684ae836b148c29385130166317452b40c5856a0abc345820307fa2aa42ce824d1e9203144978935125a2fe43ef8c6716ea339c82e897b13aa267415b82b9091a29cc2f780190d1a0d24021885b03ee06d2346c36d06d62ff486443fd8dce0ff2305c5130166324a1fec7b10c8e1d8c28980b30f91023e01e82030052023c1fe89d3155229843d8860b0516317429384210c9616942d7853b060e063436289f30ca22ec4650460b8dce274c09043fd897e0ff2011c18d04ae0aac0a0813d0b5e03cc21180228b0f10842d744bf8406093414584af95d642ca1fec24d056a0abc10183fd1fa616721fec6e70f6240c4090c6470f91030e21984bc811f0abc01e8029011e274c5548a7f14c21ec43748523175a1b7423980c318ba0a9421085af031a024a061c7b10ec612bc60d408f807a00a4061853b011e2a044df8a570f62325460d88d102421d3c62e84210b4904863d889bf0dce1a32047c53b049a080c25f86eb011e0ff42c386f90bde15440904587849a080c4978bf9042e01e4781852d8aa22a321fec24d0f62148c8188c4d0b4a1b74211842108e6317403c8a55220e085a047c24d097e1bac29d82b5055e080c1fe89d70b3a02dc010857f14e617bc37c892f17f2085c03c8551011d12fe15b82b505720abc146828b097e14ec126868b0dd60ff44ea89d70b3a02dc010857f14e617bc00c86f9126a24b43ef8c6716ea4144021885b03ee3b521fec7b10a4614b481885a918421d8a061c24d007a080c01480c313aa26f43d886e90a46161c30583fc8b0f1ba440940c3807a00a4061858690030c0c11a47c98f621a3664987628c171ec42919031189a1b743a68ea908e6254c03c813d0ed2085c328886912721be42ed86bf084200da2ceca3d14c627d43de90748b0f3d2412690588aff108c5a7452d8f6240da061c2af051612fc296857f018514b64bd896f0f621ba429183fc897f26044ce8991131a1ec437485230eba1d8c36e8c1b08e612be09b83150d6e16ba061cf4911b209b4146828f125e2fe406184af21e63d048418441087e1f32257c9530ed2194446c826d051619ac1ed84c3097e10bc272880100f242845408a7b0f621c9431e8fb887fb191c3b14121951a31ec53940c3851609341018b8b00f2023c54089bf14ae29dc37388b6811f023c3758f1708e62a3436e87b10eb9023e291850f151900f6014808f0056282c01e80c3024223344c28963134a0a441018dbd1e8612bc28185050fae2b9c41883fd10c6156c2ac8ac1218e254443e8abd04ed0ff643f895304ee431c5ee815315810c960438ccb161a085a090c0c312c6269414882030eda254c4a88c45174e21f46de8f4304ee13c428185050fae20c481640c3930a258c4d285790f9226144b189a50522080c3b6895312a2218c6228ba710fa36f439e8f4304ee048431888e10fae1fc42598101102220cc3e88b3304360c947bc80bd091100f6505898512c626941488203056a27ec4ff803d0186127424789dd1406021c1fe85590c1642321fec0870522080c1fe821a834f) (ReplayFast.packedGroup 6 0x4863dd8120a2bb1e643c6515b82ca02ba8acc1650225455e2a88d2aa2ab1a942d551538dd21b7a8a8c4390a7a120a041c299010608728a7c5591859453621c85510909452e3288e40a2930b7468851478dca123c3d0871aa28b15443b651438e461e643c75141887214f4242513f89f634c289ec49906fd44ee36a878ea27310c424351378b661f4289ac4d907ee186a899c67d0ad21e52898c14b029a1db2897c7950d521e3a896c087222544ae11d912984ae02ba893c257031a0c3a892c7a705a61e32891c6530d3144861968adea23f05cc670511d89ca169288cc4f10e7d444e21984f1089d44460408076a21713ec6de51078ce61f1a882c3dd0ba143e60f482eaa1e315641a48482a1d71ca43b050e98a761e2a873c0ef01e6057c05a50e38b6220d21aec431010e2e2c10b885f10ce2e3c5f8835c918b021c4628cd2a1c3097c38d50df8e521d7269ec43319a6154469e50db8e7e0a2c84d4cfb819233ec1164ae583322b9286cc19921930d3473e50c58f7217dc04750c39be61cf2225c44b06c919ae33587f8a1772ff420650b3857a08ac0ab876ca157019c08147e9852e1fa2853c2bd013e08aa851c6fb2143351c243509f888611da84dc5410eda12f415780f50505424e281873a9fef3fdc4704b9d973a085a1fec49d07f942361218adca1170c741c7508390ea08b283fc6ed0f19417e219905e9657097459550758db61b743c5507381521212834cad904590a6e3eb8885053541960878288a0c7159c3c7505f810e1a3282ec6f920b720244964bc58332091c5e28910a0a32c2477250438ca616c45cc503783ce07f2748c2b91d2140d63cd8d58a05b0eac1d68d309fe304b40948d20834f15640d3460d819218340664feb8e42121a7b3c18d0b5216ac24d8f669fbf15843c74fd98a7a35a27e9c2911d493f3615d8e950ed53a8e0b78ea29f8315945874fb98cb639425ffcbff0191320e1a680190bb6021c218886510be219c6338b8f170e2fc41b68cbb089e320c1fd853b09ca05cc7cfc5ab0e1e169a7c5c8351f0b214c6784f81869a3612696c431010e34b46a1419182be06427bcc4311eab36dc65d4f45859a1e8c3c74f3d8baa02847d54f03901224fa76ac4311da3350c57d8cd09d6716c46d84ea987de1382747c643006d383e0cc85b3045a029c3e84daf890e366c2ea4da398760db26aec5f707050f9e1f383549a5f0d3c1a88ac298f71d6c3ac8c73828200da626c8fb0ba930861518bb7006e0f1c3ac4bb188663e2a49ec93d06561bbc51f8201047a3e7c4fb80a304be2ec45088a7503320cf41168a8310da10c40438b7d08a12fd608684e0976b18ec30e4bb1869a24f419586ef147e080411e825d13ee284405181990bce00641168d5d06d52e2e2188087118a11425c0c42307012d3e21185ae961b151476d493d9f3e24f2575c13305592b9647d85d292970d0c1a6894a92b304d4143493d8da61b6c38689f7127a1bbc51f80a3040208f44ac885f15b208b40cc8a10957b1b6414449598dde28fc100823d0431252e1bf8a74927b01e40438475150523761148155189d233634b8b6f0df121863728478904b075c0dd481b8d9a08521bac5230dca1d643ae8375006e0f0c2d285af0606204e0b1818e86eb04e409e837490171cbc16e828086670e9419947c9938e0142390c01515ce141a38fcad9101208ac11485b30136027c582468d852213c42cec2171702113a283c3dd08ff056456043678456077411641cb88760d1424341a980f6081410b40cf8f724312062c5b115c9023e38f86d30e41008e047803d0052031401182670e6e0aa43de82b5055e41844e98a3b019e27cc24d8491031a095c4928a7f062e07e41558141027a03a404c80ad035224fc6de84f11516014420d855f1d6906a653f843114e22e3c6c340cf93a225e414882b9040615e412580cf010e328442f886710d221ec5c38bf1129636f439e84f10a061414312868d14e2006464180c902f620dc41c882b15ce43dc82140cf849615e453f848d14e2404400c824b13a2266c4bc8291056e0ae41018dbd0e7a0ed41b3885f10ce21ec5c78bf1019e320c0658083095e0ed428388e111ba070c41590f704f1033e093817b106e20e43fc88b50ab20d247438506804700f40148267011e1cdc06282a90f7a40c415a80cf035228ec01189f2835309340678029011e03140d4892503950ff60c680f283970934133873705520ad40e58869127236bc51789e704ae0634079813d055506a6133873708fe0aa2067c03d0052099c0478737018a0aa43de903105220adc15c82030af202dc125802103520c940438ca11336274442f886710d22e3c5f8894b1b7a033c272850514e2320c0b9817b0b5220dc29d87f9069241ba0d4c03d0052023c062824b07fa40440d4457f8aaa30b2257c439095d06a61b3885f171e0a4439e82670e6e0aa43de9031016e008453f857f14e200644e8899b12f2092c2bc85e710c206a21fec3fd011d12fe09e8092819f0a4401e80291b7a1cf427286250b390316047803d0052031406782b5055e418425f40cf85220ae4101857904960c940438ca110be219c4348b87129636f439e85030c4a033c346cb7514c21ef44e8899b06ae108c2f986bf0862194422888090ed20c8419a8559112e43ca25fca610f7a209223fd0110052)) (q (ReplayFast.packedGroup 6 0x2c5637882d30f1d24c631d8688817b02f44ed893113462c5465b89d319721bea65bc0bd13b624c421889a30ec6275c031805f0dfe16ac29d91b91aa2232c6a18e2299471bc4651878e962b24bc5be89311346018c02f8b150b5613946a54b1596fa02f44ed89a30ec6275c8dc8d4a817b24c4818844700c6018402f8b15139e32dc2d5853b017a1da432886c70be217cc25340bd80c6017c4988cb70b5614ec58a89cf206210c44d189531c2a31145f18d43090a120c4d78343017a033c4db40bd8862268c223806300ba274c25386fb0dee02f42ed8cc308a132de3b189d71262018402f84e50dfe274c6f6895312a22f8c5d386fb196e1cfa6f6c6ff09ca268c0238045009237b44978b7d235537b622389312062129c4e98b15139e018402f86fb0dee26dc11e85db062e39546c8c2af172b19443b54b159356268c218876313ae2c544e98d57125a2e3c6ef8bd116ea24bc5d38b7d12622604031805f00a6257c66987e909ca14142818ae70b562b0429d86630ed12c5634589312062268c031805f0dfe12642d589bb0a7626dc218806100be011c022804921fe2c544d780a31a86080412088d306ba21d41458ded16012c560248047008a43fc3b2806100be096401e8d91062d24c649889b70f7a2c545ca89ce9aa7198c664c2bb0ed523ae3ec88eb0ab92c564968b8f16ea24d46f7892f174e1bd43b189d71992140c28284311346111c2bc898100a6257c3de87a9139e276c6c98bd1094e0d5c58a8d530cc6377c56087f915ce22e431990bb0e7a071434f4ddf8142156c2424d53925a2dd449a8def125e2e9c3b189d70af21da42ad8d530c661cf40e286989aa724b45ba89351bde2604029895f005e2b9c45e8ac12176074c34e4ccf87c241aa5e8cb8f16ea2f42664cccf19913506338876a999f333c6a98ddf137635042ed86f70bea274a6a0c4311346018c02e8d5713a61bfc24c91a707060e0419583431a81377e6a9843113461d8c4eb844706ae076c4e986e31bbe382401986251c09377e37f870f234e21aa6a9cd5313453746399861a9aff254c4a88e15174e11346aac73b18b70cac62d4d339832444a491c3d307c21a5a3b1cddf2386018c02f90310b5614ec3b18dd113a6248c4ed8d331aaa268c24d89bb1afe076c32389ce9aff24b45ba8ffc9a6737444e9892313b61d8c031805f238616ac29d86470c82273c4e58b631a55248e3b18045008e01248e18d331e3a10e46e889d300c6017c2d5853b206235fc3238641139e272c2d886531ede26ec246849b137e248c4d54dd1a38640c42478dd11a661c8c376844516213746818848f137e10c424c876300c6017c8e185ab0a76276c4dd8dd10c82273c4e5865519ff177c7b947638ec6470c3738d188ec7470c031805f0b56011402486e719fe1d623afc7630daa1d7a8e1c513016547062f486f8a37f2dd43b651bd82ea16128ddc79b0eb9397628c80b29897397462551b9808e011402484fb09e2271c2b08f1c9c33189c70c51b7960e255468a51b588623dba8d9c4fb1b5946c62ef8d0aa35f389427d8915174e36b266cc06100be3362780c4391e0245128d6c05f00ba01148d451ab99a643fa3aac05f00ba10c42288079010e1d528d4c0b501e135366568d4ca34f018c02f853b0a8e169c4e34d9380c601748d491a7235624d44968b0716ea2e3c59489bb1b2626fc218848306860e042f98dab139d2ca65c78b751302014c4af834d197612247fd86cb087a10ec337876d0baa05545944d939b2617cc19e89cf19ca196c7fd51aba3521bda8d3d1a90dee469c49651a980c6017402485db0bc635ec4dd51a7965e2dd42a389c7008a011c02485511e3a017c29d80630b4e143c4df84310a26275c27285590ab62604029895f0dee376c497832b16fa2e9c672844f0e761cfc09483b303922b9c56086710bae07743b551a582aa1ff28d1c1e11a5d21060218841033924663678918a34328ac5298f75149546363998620a17b42f426c84dd0732043c8c6828103d2390285ec28709aa18820e9c1d32179467e39d873f0c620a546714f3d965e2e3c7fd8483091219bc365843b087a3cf27fdcb2f171e3fea8cec85512ad3b5e0998ed698e70f246394fbf887e3efa8cdcc9323331ca43ae87590546306a8cbc43320b94656211848d0b49464e1488297057e221c67151919f4616042c283ff024a2ba28c7c2d70f1d46364d78050a317108c3de85ae9d53110c7548c9ca313102427c9168a30f1b6c1f3c235047205ac057437f87060f9c1bf51859432288c2ef834d1b62460e3298a20929b00c4169894c9a671e6c699509586364252699c06300be34ca491c447006600c44919185009201140238f1d08721314674806300ba129c4d18087230e0df4195845116fa24bc8c15187810e33a439185db0dfa24bc5fc821d05161b9c3ae5185809201140238f1d087214ec67483430906214c49b9183962a1bf28c0c141026a0a12869d0d3126945fe2a88768a2fb1254049517b892a03aa8bcc3b9073545de0998110a2eb148c8b9c7b10eb145be391916ea2e304dc18a516f8e520bb28b6c135022545ae121820115dd11fe1e9847ea2d3151c2c04d198f3634628b3c48707ba1212063c0a1090a0534063511f890a447c06350cd8f6a43328b2c5f722c7126438b5161979211428afc4992189) (q (ReplayFast.packedGroup 6 0x8f43288199014643fc2eb820119cb420c48149318be2018c030804700921bb438289308e17269c3858ce5139e17c46c6808e99cb02cc4e38e1b137641ac4d1801908163f3c6fe8bbf06da0cac6724fcf8166271c20588f1122e342434b89b703e207cc32880b3138e2604029895f1c4a196c32e89cb13b63f3c39586ed0f4643a2385c9a720d6268c70d89bb0166271c4c0805312be08f481885f10e221c2c4e7840b136e09644d790bb11e2245c68486971c4a07c40f986510cb619744e58fcf13b61cac87450bb8332006442281b0a06326dc37590310dda1e8c38b5031a176273c4ed8e1b137602cc81889c6a1771bac0318061008e012471389b70f7224c636489310d8d41ae375849720d6273c2f88f69136d328e651871c9ed31ee47b4506b9c3626ec05989c7136e3ff44ed90318cb639fa7fec6ed0f463caa7d6c6e10eb13dce24a8472999b02cc4e38047008a012427d84eb199a26fa76fc6730e561e9c73dc2cd0f19396e1aa837a9c0b08041164ded912212ea6e4c0b3138e151c5c78b751302014c4af86cf040a303c3b48bd1090a1f440f091a49b2713ec39d4d918a8e10c427d84831cf61cea6b8cbf90439355e1da83af0b1533362218f1c841b1c2423740bd8c7a1d62059c0bd137e02cc4dd820d1c36274a106c0bd137e02cc4dd848d041a364c4ed420d999a08326a8c28b05011d8e3288bb4835713dc27a8ae6816708344db87bd139e1ea44ed87bb13a6076c4968b75180a02f44df8045008e012410689b70f52276c0d585511e3a156c2ac87bb13a6364c24889a30b2a1ef44e781db125a2e3c5ba892f17f217a44c08053055e1d9c05989b30ec6028c1248d5303962b0439a8981008e01144af80490f9a0a0414581a921fd1e4e1a68e568ec724b45ba89351bde08344db87a913b61d8c4eb87bd139e011c0248d4b03a61a6431286270f26272a6a5c98100a63142059c0bd137e24d46f7892f174e1d8c4eb89db139e02cc4c08053008a00c44af8267056e3d0c3fc919f1f5a04b439e86271dbe272a3c9c6871c8106ae10689b70f76274c3de89cf03b608343d489db0f7a06ac4e7420d816602f44df876313ae018c030805f206216ac247848d0a76274c4dd820d0ac2276c3c989cf136e3534497892d174e2dd43b4876d0ca20abc36283150c4a396a3c9c793136d3306057823a8f271d8c4eb806300be02cc2d5820d0ac2276c05e89bf2062123c4e9853b0922268c6ab892d16ea1db4157893717e224bc5d384ab091a26ec2bc806100a6257c6608317062a08f4145873d0c6218cc470812b024e3724066420d817a26fc818806300be02cc2d58049008a12444d180471e3a10e429d848f13a6355c4968b8f091a32ec4dd40b3817a26fc28780b2817b10c405e8d51093a126c4e989bb1a9a24bc5be8793041a276c05e8d51093a274c3b189d7136e126c4dd8d4d125a2f445c78b75126a1f7c6f7892f174e352c223898100a6011c022895f009235c427285051b22273c2f48ded1c0a338c87f87f90cc6074c3b5869d03ba3dcc2438361134e09340d94f7380be01740188099012e03a23c9c0bd1aa212744e9849b137608344ed8d4d125a2e3c5ba87931c471db4704c155090938163f489aa9bdb26040298047008a257c0248257135e43fc7188d531bbb1fa45744d91936e02f46a8849d13a6126c4dd8d4d125a2e3c22380630f7a3ad429d8cba9ae308344ed80bd1aa212744e9849b137626dc3b189d71ae215642ad8ddd139e1ef46a6806300c2017c497892d174e2dd439d873f0c4a0a2c3628d910629377610689db017a12744e9849b1376352c4db876313ae2604030805312be076c497892d174e2dd439d873f03920a2c7f88ce30ff2354c86389af13660b1c8934d718ec6275c05e8d51093626ec10689db093a274c6a5898100a6257c6b889cf03b6069c497892d174e2dd45c7873b0e7e1da43b6848503923fc4331815515d135c610689db017a12744e9849b137626dc3b189d70f7a3534660c06100be24bc4968ba716ea1cfc660876c9aa326dc1068d5113b5352e3b189d70a06352c39d89451c2a26dc10689db017a1d8c4eb8431196e26ec24d8d519b2640c43dd89d29a971d8c4eb8503136e02f403180610c4a18c41d989cf0f7a40c4364849d0bb6274c661c4311bb532e6282873e996f140c198844c99471bbc8d648b184b61c723c9c20d0ab6276a106cccd041908864968b8f125e2df402f805d19ca34842438079013203aa106c0bd016e1d8c4eb898100a6257c818849d093610c44e989bb196e08344e785e90f26377437b89cb06560cb44978935125a1cac5be8ba718ce2c1c5c7844f069a32ec243853b02ae019465189af044219442eb8199160a2b8c20087e71ae1088629d878b0da623d4693420d841a08844584cb78ec6275c031805f09ca46e42d548b180c2018c2dc86c4844302f4818849b13760d3410685db093a274c218806300be01743288db51b62174429d88fb12022c1c2d58b7d10a624d427284870df2113c04c823d00f203a2106c0bd206212744e9849b137610c43b189d700c6018402f86c90d8e189432886731b6a272c1a685e31b62174429d88fb12022c1c2d58b7d174e241c85b8853126a1394059844d0c22183c24386f9089e1d0c2558331065a09bc1ec838f00ca33a411088b10419) (ReplayFast.packedGroup 6 0x2b6467740c1818226aa656c4430a692ca6394875a88cf150427585808183274c59489d708ce276c65680c1139e370c0ed40c193ae02cc0318061008e01243d986c501821a244d982a1168d370e4968b7513ae119c4ed8cad1b863f3c3928de69f9f02cc4e389d708ce276c2a38d229b8702cc4e38d1d139532b605989c70c4a471c66289cf1396102c2f481db0caa434a233c6e704420cac2f184671a922d5c8e38cad139e33146e14d4989ca397437d89bf125e33a65be8d30995b02cc4e38625238e273c20588cc9653274c03180610e1618945948cad139e1e9c2f18ce91a921b126a6c935160e3122656c70b0c4a189c4e5872b1bce17a405989c708160884195870b1a9a24d46338def125e2fe4319863100a6257c7e78d730e72140427d87f50fae1a7442d8811195a07d41268bbf042a0874102808c9f9f1c2c2f486330c6202cc4e3840b1a9a24bc49a8ba71bde319c34e8e9b0bd202cc4e3840b04420cac1b283dd1302014c4af8ce3195a36d62a487f8995b07c44d34b2993a632b44e989db134e09345944da193963676399861c9acf1a1c30e4c23939e02cc4e389db0caa368468e4771855a0a02110c357008e011402490ff0ee21b8c4e985e304421bda3b8c7710166271c2e18625238e33144e789cb129b102c2ef86531b3a3e023b8c94d13a60124023804521fe176c2f889cf134e1dc44ed86ed069a1b8c05989c71302014c4af85b91b6a308c5978b8f1f02120c24389cb0a8a152404c872b0c3a19442e885d70b6606647d589af013a359c11c4c238166271c371834d0bb617c44e789a70ee2276c3768049008e011487f8db50b72102c02f805d006222741b680191346308c48088530906121c29e80991e3a1cb436f8443012e03a438a80ea984702cc4e3834d081622741b689130ee2276c7c089cb0e5618743288c230d3936d62178fcf0dbd1dc61a680b3138e102c4c0805312be151c32d8ffb11da244c44e91170b121a7434b836d06ca07c40f983b30032068457385d7217e2c1c0a589550ee134762a38d2a929b1bd41ab894d0bf133163128641238932f637891ac929b0d342ed89a7129a26bc1238b2913b6269c1238199238e011c022804921fe1bf449a8b070baa36d47e785b1197925368e385db06ae011c0228049198a2ca44ed86f121fe1bf44978ba717f208848e489d70f321c8c68d8d1d098a25343c751c98de22ccc4d9872f10161b7c1458ccd0e7d08864978b7d0dea02cc4e386e70dd6275c4df84a109f610c4669822113452ca605989c70a8e1c0449a892d160e2ca28e3c6250c8e47126dac6511b6a174a423c019108e35b28e2c70b13ad470e37387589b23152c5e74b578e462d5a190c049008e011487f892f16fa10dc4968b8f0e16275c6698d31134636444e791c30642276a8e1c8f10166271c4c0895f22d246242a3840b234f425478243218e16275c0248047008a43fc4788321136d4296328861d1b8536464978b7d016634c41958431088e1bd437386470b8617cc250822086431c8c05989c7125e2df469080891a62334c4d18431086e24b456c8bf90dce2604030805f00a6257c3ce8cd71366080c449832111860a2c146875b06320c543238257055e273c4d389af1dca08ac3e681950152429477e4cd78f3a0a8466c470b8166271c38589bf1b221b8c4e98cd723453eee2f68fbaa34b2b9c23f4d919b2226dc38589bf0166271c27d873b19ae0124023804521fe1c2c4df91a5135e08fc4d351a5928a311411e80b3138e1bbc6dd89db005237264d9903f1821335e0248047008a43fc66b89d29b23364470a89451b91364638589bf0166271c27d8d912023251439d4dc98e1626fc0598d93138d364680889b3234a274c0248047008a43fc38589bf0166271c27d898112be31142188cd31a42268c03c8dc9234e1b7c37786ed135e276c10085471b2220cc78c91b98b9234528d3c9bf0166271c02f805d0db6469c81880e901323c9c4ed91ad85ba08d28d5c4450dbd372638589bf0166271c27d8d31086226044af872f13b6151c39d8d91212a24fc4a48dc91012370478a9168a34f09744db50118092011c02290ff0e1626fc05989c709f60a448088742a34b1c2c4df80b3138e468e27d90e999b61cea85dc291218541ae0438241042d40c6018809700be017402280b501d13f3e05989c7008e0114024872d0e5e1cac78e89b3139610e429e82030b6232ca6c6c54b18592286148873c8e17269c38585e50bce274c70d89ba8e17269c05989c71302014c4af870b13a622844d78199048e1be44978935125a2e9c3ef8b0715b23f3c2ea873d0e761b346c684ff0a023fd670787f09f9f22844d782470df224b45c78ad9126a2c1c0cc8caa9b1b07140d64cab868602cc4e3898100c60174029895f12320d344dd833d06f612544d18d4301461524116822f0d9a08248d185d2914336344508caa9b1b02cc4e386eb0de2276c2a386f7126a24b45838b75165234544dd865b0cca0cf44e78ff5139532ae37586df135602cc4e38047008a012412686f9125e2e9c39e873b052213ac4d987351e3922866668caa8e17269c450870a926324646a148a18166271c70d89bb20d6268c00c834d1262273c20588a11f9d24c670d89bb069a41ac4d186eb00c601840238045009217c449889b70f72033c38c86c7135e)))) (q (q (ReplayFast.packedGroup 6 0x7a434249d7840210c4051808704822c04436887316fa2fc4429844f09ca447a4e9cb9d1601273e01882e51af1272e741873a938f1b2c78a49bf8bc2410a346c4330d190c961278324807b1d9401e4829840220a2341c2411a191a060188131006d14ce340804f0d0514be29780350a6526ee78f8efc936f0a648c947f7810e1fda015c765005526ce2f28bc4935f0054697468d84061a32001c7650005269e0098faa9347178c7b749818ca633fa4afc5e3189524f6101905e90530904696470b80ae337a37fc5b11a2d17063748f588a0f1ba479244c58bbe3e0223fc6650ed51166398913286671ccc57a432180b611fa177c0150a0d08e63718bfa84431cbc6e940c18dda451a059c31d0665018e376893c80c3070c856405f86560de2028c03100a1017651e86e11475012637886de808f20a446340458dde00ce12d8f3e80630124023804521fe03044dd89b70062274c37185f5006601744d18241135e2d7c02f87af13ad017e4db803113a60124023804521fe00cc02e89a3048226bc6dd89db0dde03044dd823d1c3626fc2fa86e30166271c27d8459117e38545c789451b7a372202ec033047a03044dd803113a617d4371849f194500ce0248047008a43fc06089bb0062274c70d89bf0bea1b8c4db80b3138e00cc12c825d135e268c100808700ba275c38584fb0c4a170c1958fd11ad901760248047008a43fc01889d3136e00cc12c89af040209744d180c11376386c4df86e30dfe1ebc02989b300ba0a2c177805f0dda1c8c3c7853b1a59017e059802880bb00c44e989b70f5e1b8c37f806100be011c022875d22de0c52029c2a121bd00ce06089bb0062274c2fa86e3136e018402f803300a6275c3d78d0f05420c62029c049008e011487f89af040203044dd8e1b137e17d43718459118e21a46b69031134500ce4db803113a603044dd89a70092011c02290ff019e36ec37789db00563cfc4d98d3f182100c64d380310066275c02980c11376018c02e80490b820d541be405380a624bc5be845880a7012402380451e9243fa019c0310092011c02290ff049a26dc3738221139e17ac02989b304721e7439180331cba1d74380828b20b100ce0248047008a43fc1268221139e08e401986250e461e742f586e7137e1c044978bf9064240543ae432197c6139419040338dce170c0198b5684731bd40598bc08443018c03091c70f661b22029c9b719ae1ca4133868b13b6011c024868700a6196c0248047008a43fc2f5824d0df224b45ba8935160e02cc4e385b11a561dac6818bc51b2215340cb8d4a80630124023804521fe093437a80c1137602cc2f989cf122224b45ba803113b61a1c5e089b30472275c394822084731c2c65886251b41088606089bb0166271c2f989cf1a3a014e4e58cc50c3900c601880c1137617cc4e78049008e011487f824d122224b456c85db136e018402f84c5135e06641008229055e014c4eb879d04420c52029c0c1137617cc4e78049008e011487f824d0166271c488892d15b226dc01884c5135e08040cc822d045205544978bf9174e176c4c0805312be1c2c31982390c62313c5e28e9b1fe9131606089bb0be6273c0248047008a43fc12680b3138e24444978bf9174e014c4af82d30de2095c4d184c513ae1c2c65886331d3608e431889cb13661fc43958add060a0a0256ec0c1137617cc4e78049008e011487f824d122224d4583892f17f2176c4c0895f19b21e34145865103521f443aac5b3069e1742262c6f105a603044dd85f3008e012463c879d0e4613148e1878d198a1a1211cc049008e011487f8203018226ec05989c7052236f456e821709ca33344df80790dd60cf423b4031818226ec2f989cf0092011c02290ff049a02cc4e38911125a2e3c56c8b75126a2c1c2ed89b700621d544df80af1afa32ac4d78239139632c468e89d7194a276a11cc0c1137617cc0238049198a08e436c86f11acd35f606089bb0be6273c329865b1396276c662872b21491d5606089bb0be6273c0248047008a43fc1268911125e2df43aa4cc78d9e08623aac44701660124023804521fe1bd406089bb00c601741aa84a5015e35f43aa4031808a02cc4e3805f00ba00c466389bf012e03a404c80b51e4e276c6e1c2d31a931bc411a4cc7818226ec031805d00920cf424a8e5a995b081c1164cab833232ac2eb4033818226ec19e832b016600c40198d490a71308e10390b696f70ad477244598e16189406089bb0b86116419e89be9357176c2e144598166271c38584fb0c4a3d1a110c28b22d503064db80b3138e11640608625238e33144e789cb0816177c61140c18182018c03082210be21ee43644221844200cc1ab834108b2276c06086ff065602cc4e38047008a01244e7840b195a272c32a8cb113ae1ebc66389ab0db21c9c7958f1d134e268c2a085ed0ede2dec5df4cb18c4e1c2a656c2210182116401983570682012402386871962276c4e7865b0166271c20586e3008a32b439887251e3a275c2a0876912ae37042334cad809232b436f4cb18db218724d5c7af23851166110803306ae0d0406087a30dda1b8c031806113561c5c22c86df0e461cac4eb89cb19621c2a4d5c0c11b7626bc0248047008a08840198357068243fc10089a71ffa268c12280b3138e0cac2ed85f1139e102c0cc8bbf113a) (ReplayFast.packedGroup 6 0x17ac46651e98cca2d3468151e78f5e3ef2600c7b7180141161378610835724bc4968ba716ea431c0d590450cc215543b4504585723d0c82287f9233d06ae4968b75218e24bc5d38f430eda2f742ab87f9158206ac8cf51e585a608d28edc67900a1418e3d386dd0db6476c33d867900a20b5c83151e380420dea8f0c5231a31477e3ae91dd854a2b5a8edc6dd0db641d43c691d982de15948ebc2d500a1437e2d890dea3ab159c02851d38d7216a28e8c1670225473e14f8036a39b0a8c01b51cb8eba1d641518ad6a3931b7457851c7870e2ba28c1c7992305464e3d89192a38b0a0414491ad826645628cdc1650511466616382349e0f0d342a88a68806300c47834c73806231ca8c9c0312335460e0189198a19b00c48664c218062308256bc03115ad415e01890569d1f00c47474fbd80623ef285cc031217131ee0188c7a86eb00c41ba4e39806238e280bc031202d3fce0188ff2990b00c4642495d80622572784c0311e113df60188f7c9d9f00c47674ecd80623b325dbc031176d21260188848a03700c480d463f806218fa66ac03119a9306e0188c1a975b00c45d64c8980623222468c03111a12c7e0188b1e98bb00c462e48b7806222da01bc031006d2b460188ad0959b00c45664af380622bca8b7c1c90535455637386e31551416e218905b0df52b6e2f2819915b61be28a3ca8d228a2ab247bc03111ed44ce21c853d1975437e82d8ab8a1a71c8c3938a8ea17f1cc430d4af980622be2856cb2f15b23c54366822ca157066451a50a58db630e282fc5a90b5a0f0421350439b0a2c2411546a38d46455281dc2e300a140c6171823a9c9f393c34b501594762b1c51c40a5814a121a5f9c03117e53f4628b84e09f5700c43238e4b18f530e6018833d17be170c4908c389e8f2c1c4aa903a9c071bb47014f158332179c2ea4e83869a13146a5cd9b091103de1f6839a80ff00c41cb80370a2a042c26e407795ce1f3403f80f700ed1ace2d486b30b4d30163138a20853b301414e488582de352a14ece83143a0a7451482af110a24b45ba876b0ca2390423f8a209d0722144968b75053a28a415791449c8f13c439d4d4b82ce2e6a696c6d5180f04341434b1380622c4a602c29d145222144968b75055e11fc510863b180a288a5fac66514412ac62f589f8910b221432886e3144a0a7451486f7055e26a44b285dd0bc61bac3738a1b144e10c43b5895312a22e9c4838bf509f62ac450f4bf59a9e385439d844f089a1cfc1d981c90252338c3f8802f1096226448783350c6a16d4803831b063a185c2ec826f10492ac63738a270dd6286c0f486d70daa13942788a1d1562352c26c4ab182de34b2442c0310dc6289414e8a290dee0abc36b86d5110a2ac431286eb0dce18ec4248a1b144e2884218847f0cca16c44a9895110662e9c483873b0e7a183c30884e509e20e141378a1d17ea2852558c6e3144a0a7451486f7110a0abc55883fb1c8e287c2a386eb0dce286c51384fb0b02301c6074e4788463c52558c6e3144a1bec37b85db0d7e1b0c17e8eea910b1b8c55b8a24853b1b8c5128ab10f121dfc78e83e91c8e0a7437b85db0d7e2ada14ecab11e3a15a450e8f47144210e42b28a1f0a760abc4b28987125e24b443e8891171e121450b82d3059a284c50a8fab014e081c7a988931f62180c30287d3097609d444286eb1d06072414e4e4795623c742b48a1d0aca287c3128fd11c8e24ba7e8c6251f56284c16986e3144a3f3e77586fa9f572ac478e8569143a1b8c5128565143e087c723892f1fc5391e5d38e691c8d3d1e5588f1d07de1e2436a86229e3b396c50b4ab18dce2ac2722c4030d2d2ac655882d3142d34be77586f895633c745098d2f1e8e24bc5d389071562285417082df21fe1bac5118a2714363eac6d68a210daa391439d4fab94461b5c36a84e509e2287426c8acb070a288466286270b62183a558cab114263d1c49b8dc1125a2b644978ba70da61b54697878b1e3a288c51382af135225944c382071e863b941158a1703361ea416b82d5143e43fc7f68fcb079a1fe43758157013e286c27d89ba9563284c7a3892f0da61b54697878b0dc6289478e8a23144e2ac43d48a1f0dd6286c5d386d509f636b439d8e4514413d660a9827a9e8f3c7451186e3158e2892697c6e3144a3c745118a270ca207a450b82d7059a43fc50a867d07e2081c5108ab7194e16c431386d70daa2e9c48390b71b5a183c25884e51a5d3c960c685ac9e3b3c740f4867921fe0b5c50b4f1d8daa1b4c3c587a7142d3c564fc85ef14313bf626084bb02a642aa72ec6790f15396e16b82d521fd391e3738a269c3710c4103905a9ba72f2437e4c9380621afc2108c9318ba1d7a010c0310041372615a8207046136ee21385a49b431b4c0b6816f046d0e8e1d1840e9afb01cc0814d799126359e4a887729a970fc426e816721fd34fe3dd8a1e9a5f136450e4acf80620e5c5674d2d8abe43fa63bc49d04ba31da68bc5f709320de2687ca15040e284a686c3bb073933fe29e858099bf10c466ccf030e75335e36b86d5199b138c26c8135022133168c18a2299633a0c53c84f1150932ae2a489a6994b328c27184d9026a0f0429c4ca387ca0edc2144c4b878a14e25fdd0711b092f160188e46978304f41564b9d85c62b7257ac67d0f152b7633f878c93b7)) (q (ReplayFast.packedGroup 6 0x28e44a18a4ca6b32a045138bbd13e94d5e0258686a6ab29346de8a22a6a71e549a784d8a6a3228450f534f87e23ae29a6c29104f14d2e15a8adaa693042c01b534789b24cfc2705345997629ca9a1c279260a298a7e2cae31f89343e6ad8d0ea6830ad4518533f82d24a8299eca51056a28f299dca51153e28f43328ac4a67307e436253378cb6199454d4b7396e628a299ac55f07f12dce53a8aa7147e2a8450885b1069a194c1008b72a66724b45ba92cca663189c52f532f89c604d429c532d8a8e2a4297ec16f25f94a9e51f8a2904024a9a995cda709894ca65138a3d0d0627d2756c5690cfa3ab297ccaab153a283455192f914754c9e51b862714714c963bc86dea193292451589fd14a6285452189e30332151c86444c7898e42fc1fb8686a647293c6de8a24a643091c56d4c898f5e322298fca11145232844fb53198a2a00da96ad31925aa1cea98ec43115014c6e5228a83007a286a98ccdbd262f288c6d68a20a62b080c19252ff809a4bfa989c0a313c54c4694c8a22a61f2a7c53984c51549410e0519042a60307a43c5457d8afa4c02986c2f705f216b2985c72d0f3a3222984cdd31a613c963d48f24a60f081c4df457d8e7e15f44a253058522285a981ceeb14c14c065288a3d1552283c1038ada8afb21bc5f186f9149e28342be8a3aa43307a490c52ff809e0bb297ec04d02ce3ae427152fb8f5e06ba97cd2c525ef358423f52f58db2491a913ca4f153a2aa4551922714494bce5508a7512be2a9a978ca9f147a3dd450752ef8e7e13ec53d8e8514f92dce11f8b72a5db294c5508a83154e28445148a3f04064af2975d2bf1ab600f4974ca4b250a28ac4fe89bf14994afe5118a151426288450d92bf13f1408e1019022a34346844fe52e7949e2aac955d2ab14194b961dc8340a5c729445568a0f0056289a970c92f125a2e9c5ba876b14a62a84553922714514b7e5498a91146a4b1450352dd954229d4553834d086216c43298db0a5b72aac54e8a7125b311fc1a68d610dfd4b5e8578960a5ab292c3138a4ca5a72a843138aa6a57329ec5188a6713d24ae453e52d194aa131452f52cf8052294a966c47f14b94b2e02782e6a59319943b952b5809a4ad2963c665153d4b160cc80c4a5872acc53052c1a346292295fc207257b10c44df526794fe2aa42189266a577254c5f192a8a1b3282c5378a3921b227c295cc0a31d054ade5398a9f12be2a9295ac16f02ce327426d87311d714ace16f82e100a14ac66b08f74a55f1db43b5865b24f14ab60f4861ca55700ac51252a99dd21be2953ca11155628a41268a1115562b6c51f52a58f7a1b12951c16f02ce136e26d86dd09bd4a860988110a53f176c2f880291486294c5258a49149a0d347a386fea53b287c5148a231e8e4a62683cd0714e930fe1018c3ea537131447cc8f91c494a6651084c514314a5e3138e50a2c3458437b52958b62174a949c43114f94a462d88a7aa51f2aa45528a9f141e28f4946c653251716c44d950aba156281a944c6f105a6168a943c72718ba1d82942c43114894a0e396856909bd4a061a686fea4ff199454e527d8f4a169293dcaad0a8e2a5a93ccaa70a8e2a4a759caa7153649cc3328eb2a4ef2a6453a8a8309f63de293acaa723d22a6a765cecb13dd49ce1a68a6ea4cf499c551527196ee3472933ca9d14fe499c54a526fa31a14cc1fc526d8a8e2a52935cc6b0ed949a63b0875905421f12933c4fb1c3149961008228a4c728bc51c8a371c4a28d2930c4fb14b5497e1b983bf06813f9e086813d050d1c7e38f880905763f9a92ecb050451496e1e490bea33705ac8cd525982ca02d292bc03505553b3e3998ecea4ab1ef4792525385620acc5604ef3920e23ea468c7b51de62342928c24f249f178c37e524d832e19a42e945878f7a161a925c3bf078a16ba5fdc5b117f5492616783169263232c4368930a48f110c7548eb909c1439623b807921c9491628c84430dd6405c8e1864115ae04cc09e8ea909c23ae423b52438cea19dc02852418ba248fe5b886fc98eb108c63a523d8416202291dcdef18ce1a5c62dcc5b06c948e60ac892300862234162412382461c2a798c0f91e6144ae8958cbca46f0b942b38794a46b08d40568264a46715940285231928a2f8c380522f940e17ac5495023852222848118276a45b043c028522ba2862c3c914c2e500a1477e415810296af477c5ab515d8e4619ec8ae522785223a12069c47701a611ba2c8c5950b2211ba8a9c72322a5489605682328d1b021c520868d14c5488e16c82db00a148860fc81eaa43f0b441678050a43b0b1c141521b98ba1d7a90cc1e50d89485e1c284baa42b0fdc0b781e900a1484e0fd86c6a4231f9c00f520f80420e02906c72b0cfa1e52905c037067e11ba904c035026e109c2d35207974e39a25b5c25100322daa902c49117e611ca2d1c7c70f15128649280ef01d2168c250520385ba1cbc3ca407f8ac601fa61cc6eb187148062188cb2a30304ec01b474b87921d2c8c080368cd719b4335504ba05a412a8ffc2571821268e33285b1134547f621890a1a1421bda8fdc22123b61e328fcc4f1098147de0488036959f2b3c26e51f588863274567cacf09b147ce1cb8036a3e3096c01051bb8a461ba439191baa3df27941248a2c902716bc40985a4a3db124c2fb8e26a3d7) (q (ReplayFast.packedGroup 6 0x2e3c7fd81471976199c21e89a7014227dc5328f97858e3e5a5a6c2c9286d215e06a853b0be6176c42b8a71153a19945a68d8290af176c29d86f7126a24b45838b75171e1da43b68c2d0cca27244ba8a6d1412051c1a68e3510ae32ea776c2971dd9353614b873e81ab17cc2de85db01aa35349d993790dd6110c47b846f08ee12a407280d304660b1c53253b39a9a17cc2ed93b314e22a7454a94078cca4ee6a0f8d14a767176c37b892d171e2dd449a8b07289e27244ba8a6d14122a446078547069a453c71a8cbb028e215e0aa86cb087a4ee20fbc7f910ae07da851c8f71939353606a86eb088616f42878b9108de11dc24890fc81ab17cc2ed80d5280e35349d98a8315564de454c8a1114ea28a49cf84fb058e09341a690a3195e02647cb89f6a76751449d954538cca36c2a28c6f7125a2e3ca278a910a8e5092a27c6f7125a2dd4332944ea89b0a2c6fc5429940e2a447ba8a34a80f03542f985db280d4ece53f8a71153a49b49d9540794ca5134a148a9d24da1994a0354299a5e24b45ba944f0ece1994a14544f9a2a4902999d3331a5d035698c85f301aa4fec210841b28123512a19cb0716ea222e445847e908f29fc5068a71144a28ec4f9823f04020664423542f80a24fe61c98036a3a7282451b81992865035698c85f30bb6513c2ed944d055e03548e98a6081ab176c06a9378a3a7176c9fc40d5846a08ec13280db01aa474a9fccd2f125a2dd477592cd126a2c1ca17876727f22972a27c6db09ba04341568281055e513696d8eeb0df224b45ba92cd14c94c662889318a8971bfc54e54498e121c0c82f4ec59d8a29929bbc92526ed511e7108050a57b29e45038a91257a28d2a22caa114524e7ca015443940606645185441a52a175c1a68a6ca87f028c4f7543d8b621752a17d42f14b949d65058a39033249d2142d1cf0509352e6c1834d1a9550ee5368a911ef229eaa15ca4314923de45224c898dc232229ded267277a50ac37b892f16fa2e9c6d693aea8734bbc54893311d0a4fda968d2d114b94fce9f98a90a86f07e418a5435805229428d2c1d3038a4692a19ca6d14122dac4f751d3a3a6169aa18c43114fd33be5188cef13d14eb69d68768a307503c8c15425a84a29b2a17c6651f5150b60518e04a85729f49fb8cc2a85329b4a1294279a8e1bdaa12ca7b284710c465d542187d20fdc3625407a80e1da454e8a71283f254c2d88d4f18915076376878ea837288c53e93f714723b544f854198dda1e7c1105417946e20a44f754158dc21d82567c735159d504e3328a08a8234cdc3b4540f8da6457299cc67b0f4e4ce2a06c7670bad502e39a84d909ba0ee4a04c10d006d501e7758fa898431ba461054059a5619547355403954e284451f9401840226fa591c62716463a1261dd3c318764c3a9ffc20117f54ff645787fc98df31bc4b753fb8f7a3ad29fccd8314a94fde9e78a7ca7eb241c3084d4d95522ab454f8a730dee16c46a653f389f629ea9f8cd1515214fbe087856309b549f62b0927ca6ff4dfc51d53ed82ca02ba2b8c04f0ae14b7696e8a829b4f369c6d653eb9a1e29445528a0f144e28f499e81990cb62b1411f8d64a7d30aec39053e7807a288c4fc89df1426066432d8245056a359456253e5a59e00a452189fd14922934515834d1e8e066432d85d6a7c7436451153e193f235ac50953df942229d45148a3f13ee066400c823f014633ea9eec443268e491c75c93db809a4a829ecc7310c414f5e641829119414f565898758a7a729b49628a00a7a319fc02853cf954a13ec5494fdf8dda1cb43d08fdea79b197c3fc53cb9986295a920ca6b1522281c50f85b124814f265d39322a78f060413153c5a7821cfa9e1caa5152e378c53953c1a60a29029dfc0ad00a14ef66618a80a6631cec9988a5ca77740343b453b9934e175299dca4125e300f450b4d61a5e2358499d537995562a845088a75147e16c4123834d26f14d2e5258a09269628da9bcd3790df14906126834d24814ede35e8316911719942d886ff1a061da400a81dd07ba05643f9888b057e3124500802314314ed611a80d1047535363328d4ca76719949d8c5b123694ebe54f8a91227e29ea9d6c66514b94eae5b38bbea737189c34c4ec19d824e6c525528d954e2aac5508a11251a28fa9d4ca4d007a288a9d3ca4b007a2882602cc0514454e965a4891ca7471bdc9734d0795562a8437b85b1126a2c1c68353a194a2292427d8a4482cb05b40b2526da4da2aaa0b2c16509b54e7e2188a82a733158c9cc84daa73b4d6c3b4539b9a5629329cbc03d272d4e660ae85aaa72f2b1450951358e6244d29cac091240944d61cc9134a697081c123934aa727151c52453918e620e642af84d8a2531b6c11a912926d94e3e52b8a63227e296a9c6cc4914d54e2e6a189eea71326fc4ee538793e228e49398cf0838f1a740e38696a70b29e450f8bbd13d94e0e13c827703b206f29c0c34d0bad4dfe5178a3912be28da9bec5610f4a4d949bdc6730f214dc65178a3508164dc23fdc1330ff54de649a8b071e294dde13080e8a6eb0d3478a5373997628ba9b8c7eb145d4dbe51892c514054db636d823aa6d732ec5335369818a2a428b8c13d22e14d9e78f89c4a6cb3ae49a785690f214d8e8b0812b1bb54d861038a3aa6bf029c4d7535d8486093c4f0535b8cb6) (ReplayFast.packedGroup 6 0x24b45ba876b20923e1c4978ba717c62284312922c9b9b0d346e68792a5c3211c3048aeea34328641218a2ea297286c1218a3095df4cdc2ed85f927524b8c9d391a1043e2bbc014906d26364b8c9d18431125e4b8485b8ba704d23a12577d3a72752189c99b8969136227f450a85b1049a2ae44668fa9125e24d49708ba7160e05647428dad249a0eb44db4609908e1824420caad14a628a4101829115562844514824d0bb62bba304c8470c1218ec345884122962aa2910c7d9117a4882996cc6310d9452e5128a4f141a17ec011922d10c6452c5128a4f04060a444e889790ed625445d3887d04364c8c0ad873d02560ed4854522d92a6452c3b54841908e182431d85f30bb6210259ec07b134d2106996922d0dee24b45ba821f269626144d28a01229e452c1a68935160e2cf42eb82b7057221029a5c6f722964d2a9f6c291040609d29a5c935125a2cf45838b75171e0abc15c80231352259450c8a17069a31248a787930bae16cc04c89a704660274999c25713bd48b6954892d16ea48b2996c98b1362290c4fe8a15049a1be449a892d160e2dd456c932d043e452c12686f9125a2dd48a78b8f126a2c1c1a687930ed63ea42eb8157032e3142996d14f069a285412689b1131625a46878a2b15b642cc78a82bb264b383c3fe52db849a09444ef4e3b832e38ea916d14b0ed62b144fd802314251bf6128801901421bf44968937171e2fc4244814d019548861b5836d075610427fbc55b0ee518262ed88470be612ac7fb89d912fa2aac52992cf155a2a845088a2904060a442bc824d04261be44978ba717f242dc6de88a11faa112430483b511c13fde91089d51552358654f8a0f144e3584126821f1fee1be2910c88b141a289452791d380464b6a445d1a1043e222c4d48a210dee3fde49a94331259222e37b91a1043e12ac4978935125a2e9c5fc887d160e2dd48e980291b7a22842bc83b51fee26944458a089fef0a4410180231faa093423f876b0eda2f745a986091392265c7fb51d3926a2c1c5219281149546869548935125a2c1c5ba91a123a628845098f7513f1474e9a5866508fe2b1401189fa908f16e406a44cba39e4872250c23b046a095c9f6426184c229ca20bc34d197617542189442839f16ec0e7426194ce13ec53541cf882e17cc06a85db039e132c3d382ad021a3f9c14487790efe0b7417086df193a098421780b50942211c8e986f7125e24d458385b1216e28b435cc20114324dd44fc44cb89960b7c166827d256607ec941867907ca1b12265c289021a043c15686b900a215a426546b98cf648820e7c5bd039e0a0414386b90ef2043436f803709ae0f2a20bc5bb082d39762b48e5c882f03549168416a54f0d34539522d8f4e3adc1438281099e4c928edc6790d89132e33c8790882f03540e781411d6e00dc16683c105124ce4265810f23b61e420e7c2870502043416f82cd256600dc0fd8679082e1b1206ac0d5039e2c4c88782a3006e46fe1cb918c992f1aa472042ef9626470a0e7c1cf01aa1b9c17791bf0a26470c3da8a64839f073c06a86e705de325c8dfcb1324d1325e28991c30f6a29820e7c0d50b7a1b9c17785330bb617e458991c324d21d843da82a31dd607fc01b86f9083a24b41e58b750726073c15792cc85df035437385bd0bb60bbc5148aab1626470c3b086b90d521aec14582a322d600dc51f83cb0726488c0e742ef81aa1b9c45b8a610b7a03543739193116e176c58991c30ec21ae435486bb054600dc1e58393039e0abc697892d16ea46fc23f932c839f0a240f5922c81ab03540e7918d072e0e6472080370d0e04349568288839f035413382ef15562ab45148aa1154e194c2d892d312fa27642ed92a7174e241c6d68e850fd2325c308812d074e1fd4428885b104a03145838d4f126a245c37c8699049a073c0fa52a78bb624bc37c824d142149be62b876a8827104c3074b2389ca1cea209c4e5070a1362177c5db01aa104c2fc85bd05de419420982890502043426584d5055a473c1e583e9083a15c4028484d847a08d2177c5db01aa104c83282ee88274cdc953926f14c10bbe2ed85bd01aa17e42dd933704ce0a04144828b02660ab401b93f1082627445068aa315522a7474286270b62251449f8e511646353c5ba81f303e206eca2594110ed621341774413851617e4299841300a207ac184830725f24cca9f8c44311ee11dc8be846ea6674cdc2ed9333141e289c126927b1f514cce2ed86f7125e2e9c39f92ef27ee3a1454852f9a6324aea209c5bd0bb6104a937c2af058e4be2185c5a50616169a209d33708260e4c1e5926f26320d0c37b8935125a2c1c5ba86ff27e14aee2d583770b514a9e15793330ed60b1c95d40d581aa515c9bc945100a2043c14482af05b64a9aa2bd45701aa51449bc945ca8bf4c749a2545d8c421354028816f0511515e06a85f30bb6515c9bc945100a2043c3108397006e51741448fe723ea466c16d82cb02c24ddc423545d806e0504143545b8862361aa2bc0d528a24de42ed9456a8b34c6426e54578dee39043288b3d055e51568328050a8a319dc720544fa55a0a02a0fc2cb00a14ece91690a2a6f30e6433a90be9a0f390431083f10cee01fc0284857a1fa0a2206ac8570be629d45088aab154225f44ec80d50a76176c9bc8d07069a38d437b8099125a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc68d9241925e2e9c77593c52956343c272873921ca285a68dc0d50c7e15842f985db0dd616f43d3877f01a71bdc4978ba708864f14272909f08de12a406980e5046518fe06a863f0d571b9c3238d1a8c7f17cc2de80d50e5a176ca6f912f0da61b6c37894b50f22194435586ad0ce618fc95087910cf219cc33d86510de21b6c396924129eb4c64a72c4dd0b56538e0ae812f02214906a7186f7125e2fe45d38d0f1dd249049e3873f042a13ec50d53c785164f1c02854e394aa1bdc49a8b071b06297231fc63f25431bdc5288a9f29ca283a31fd4e311ee327484f846f254243f40ae863ea78f0c549e38310a9c71bdc52a8935160e24bc5fc8ba71a1e3ba49e284e5213e01e410c8d83144152d606a87a7296a538c53154b581aa1cb4a6f912f0f4e298c06a86f10b7a1b4c7748d0f0f4e176c37b892f17f252d4272909f00f253b610c8a16a9cb16c448d8a3ca9bf0354a7294df29d953ce2d8891aa9e3108420d839ca9db1cb4a7382af0bb61bdca768b151a1e3ba4a7554ed9dd6176c37b82af0e5a539ca4e8d0f29d724b456c892f29d653b4a77c431216d53b652294431dca28c2a75ce1b141228dc3668ada9a1b137468684e2a9d3510c67754e78ce62ed2a72c0d50f4e298ca6f94e381aa1e942ed86f7125e1e9c77594b529c34e846318a1b09f6287aa6fc0d50b7a1cb437588f729b552d606a87a7296a53765d493c4a9b7327484f81672541535664e92a1213d18fe07283168667514431f810d06654d2e396839929aa4d2c56554a38f3219cc31e94a31ab1536653f84311126232c41988f113362a5427d8cb31c660d442c290051a86052438554d7887a152458254d58c7e4de2a4ec72d0de25272a69ce5d00a1386e53d86f71496386c51b54d1840e224aa67c67b00a1246e4968ad9126a2c1c49782470332081c48d51258de24492a66cb150f2228f43288d6aa8e351c44dc54cb8412532a8fdc2dd0de247eaa65c0a9135d52de16e94b6a9932c142ea54c78baa089440453f3a7e62a7a901c6f12405531621e8b04961f2c3c37894bca987299c50c94c1886251faa5fca43250a32eaa5ec04d009e19e41738790a9770b8c3c654b98cf648a2a5bc6f1225d52d62ed8d2ea967158428a94b1831616aaa57c2df178952b63788b9ca95724bc5d394a99482529e982873ca94b110c396878b09ba1b4c9508476a9471b4c68dcb131a3552862c0946aa93f1cb4378878d293b39744e7549b85ae15ac3c8549993764012a4bcacd0a3e1c9c5798d2d0eb9525687e9246a62b27bc53d93151495524e651842907d6186aa48c6cf1ad9523e50a824f13c552367888f5ea9171b3c2274f7388863dcaa44c0911e2d238e01788e30a1533b61218ceca90f13fc39d54858a2210742d2523d9f8e48f457154838cee1872800c16f20015206a0f8282a8ff080c404547d8222137a117c875045d33563938c1d8a321ba460e80bd0eb2306c66a8133248e427a6b8cd71125d51ee8e782c9062951e67318a6ca8e7110ca3954779492080c50f547580b6015c2c554738dd211baa38c05b00aa0d341b6546f858e51868e79460a8db1cec45093a0a8cf4de4a33546b949236f450f5469827e00da8fac73123e9519ea288050a8cb42dc47d54638e6246341408397239d507e164941ea3eb23dc8fa441f883e0f2aa30c731050122e645c840ea8af005400985d4a2230e5c1e5410790562b8c083911099730a6465c54338a0a3fc439f52ab8f7a474e0c68c74a0370a843af4d618f621d7a577c15d111704bc0c74481a13e125487e40d58902284406a8727155a2aac2558e0d0bb650ca240c0d50e6a120452792ab01aa1cd42408a4f0e62176c2f98a0d23a62892240c48101aa1c9c39a873115dd12062f980d50e4e1cd439885db111627546b042ef8cca292a06ac2ef0902518480d87b501aa1904a2b528d872e4a1a06ac2ef0902518480d87b5259e0bbc24086e728c222dc06a8ad7021a223c946546185de2992a2bc0d5259d211e1968caa85df1204a2b82ef108e4cec37386410c420e5c5899286a8af515c177884725cd515e17788470902176c6359456a8bb4b6c4fc5457a676406c3da93a7275200a4a25cd1d14913ece5268ac51471325e02685631a890bbe24088410c8e035437388b70be6176c177802912d2262c4d88a4f142a27f45218a4b14923bac69786650b6224bc49a892d1f522fe4583854d0a961bfc9268ac1068e1f341028fb310110bbe3238c9705dd210632385130f62470a240c481108e2102a19ca29274709349cbc29120b3416437c52e18a0a140c671460997f22ccc51444818902182442392ab149d4a2e99382471416189c504508592460f7448b8d4f0dfd3e1e52689fd14964a2c5154481908e18242ed92e128664b8c240802920da4c6c01e898712ca26a497193a9274624bc4968f8708622e9c15b82b917a23d0c3fc9085233d12062ed93a913fa285432d824d1f521be44968b750ed605649d4865b13fa285412686f9125a2dd43b589351bde24bc5d389b1131625a4240821f1a2a453c524906d26364e5c312873d0e761a6428181f1136d4e5e720862107321a1c0e68c5089034ea46878ee9255224d44968b0716ea2b64240803d20924e5a240c9fd1456196c0cc8769045a12042eb54338c1217e29f8c9211d1d4d2e09a84e29f0f) (ReplayFast.packedGroup 6 0x5fe06a92a10cfe02c406985f906e21cb40bf86db04d33334028417f81aa4a8433f80b101a617e41b8826900a2317c0bf8adb9d1e186428a8ada82ff1cb42ed862126320e5c26b803702fe4be43d4877d1dd634bc154892f02862fe403c8095276a343ca7643718cfa0e6498c83709d631cb433e8eb0999b4c6403f84d895b7042c26d4269a0da17e2058c5bb016105f62d8947e816302c413480d301aa176c0be89db0d0a333437b892d15b61bdc49a8b07125e2e9c025872d1fea1b6c3c792d50f8e44a49b74ff58dee24bc4838ba70e5a4b5427293f727e613643138ff4999b09a406980b102fa1a1402585bd01aa1cb468d417d81a602c413480d50e5a176c02683f102fa1bdc497892d09422b6e5288a81153e16c421884a5a8fe289a250c907174e0fc40268651094210bc96a93f727424fcc74285b1216e189c82244a18e5a33320bec5bd08865354271851b022102c62dd80b081a312948f140b184d2035433f867d0ca21cb42ed80b112f626744ea8a5100a21bdc5078145126a24b45838ad901a21bc43ba8785147a298ca668207048e066456d8e0f0bae0ac41a887fc81a309a432880b1225e283c2ed93bd0dee24d4583892d15b2035433e867f00a2051452889d512f616f406984a1147a081c123819915b608b42eb82b126bd02c69de826901aa19fc33e80d30bb602c437887750f0a1bdc49781fd174e3ba4a70928a81634ef4897826901aa19fc33e85bd01a61cb42ed86f7125e2e9c02884a106ee07f431083970dbe133426b80371dd253849e2873f05ae05f41458171061e050c06880b089431cb4172878f0f8e38841aa84a500420dec6518429078212829dec26901aa19fc33e86510e5a176c22186eb277a25ec4ce89d514a22a5c0288a0f028a1b7c3788a3d040e06641238701126a24b45838ad9171e35ac1168ee50d96029c1588e1aa77b03542de82690cfa19fc89780d30e5a176c91f86f10eea1e1437b892f174e07f4375844325161394240528ba78a4f1c39f523f8e5a1bac62343778c4a3a3c30c873b0216139426d426981a603543968c1d04d228f45528377153e16c432989b3141d3fd61c28c8a86ef16f406980d50e5a17e47fa86eb06ed3fd613480d50e5a034c60e8a3d141e091c0cc8a51040e2a5c4ea899d12f6176c54086f715b624d449682b305622c1c56c8b8f086208b40538e1b135e175270dc5b30f9a26bc876848286ef23dc1bb94d484d3035439680d3183a176c91f92a11f0e1bdc4978935125a2e9c5838ad925be4dbc9778fcb277a1cec9e48293001a0ecc945932704d2475c6d689c9132e28247fa8e1aa6df4b7c9fb93f309f64dba9e4cf870e764a2c993820729d53e1e7c38a4d0ca6292a9a5c5b91c814a8606a872d0b721872944c72d24b70e64311523f81aa1cb489786eb088616f447b848197be120464e4c8b8b62322a8ebca9b147253cc5054377888623dc5ef8c9d06ee4442897c0d30bf144460858e8f22224d2268dc8f729a9307637892890f29104e209873a971b04bca3e4b238de21e3c0f492288eff0d3c58546bba2ce1572358d29329a228e2350c39724b518fe16a83f985ae01421b8c419009a1cb41fc928328fa0dc409785a6882f29445408a3d0862081c4044333806a0f24a3e41cf9502334c51340d381aa1cb42f980d314e21aec3558aa9082e14ec2b08af90d422a541998a7f284613ec0e78b8d1195105e06a86bb0d561cb420b86b1296a18fa358c5f301a629c406a86bb082e0d34355872d296e28ec5548a0d0cf241d49a58a9d039e16c431288491e2a043447d84dd174e2c8a20bc0d50d561cb435886a90c3a105a35dc0d50d5617cc0698a7101aa30741a68af90cf607342b0856b0ad214ec5278a0d0b7a2aa435d94b5153a16c4a4f8a3b040e3c5453088fb12022e9c6e094d90dd6475a35dc77f0d762be433d81ea989b1b9c9858a60983b034c60e8a7f149e17cc5388a0d01aa1cb42ed8d1b069a10c4626912f1476081c0cc8a6124820144a4d86510ce65104a328a9c989b293c3968e5d0de2539c51d8a9d040e06642d890b71899307606a872d247e1e6460e523f81a60354a5a8a9d0b62293c2f98a71141a1cb4554923f225e28ec1a68f1511f62fe4512823f1665490633d82d50f2144be3789241245244ba920c6f105c644ba91fc0d3155203542de94b5153a16c42f98a71141a1cb402686791a363974a5286f109ca0d3451d8f15279223ea68dc0d501a61e9c53040d381aa1aac06946a181aa158435585f30b7a1cb422186eb296a073c42488f71242427c04884a88c7f073c35092b30f21034e06a80d30e5a52d42dc81ce882f035439686b1039d034e06a86ab01aa18fc2b085f30ad615a429d85bd0bb6346c06986f7125a2e3ca2f94b50e5a4a8437b892d171e509449b8dc1126a2c1c4978ba7299e4904892841704c1034e2b585690e5a52d40698a9f141e29cc02885b1069a19ec5319125147a3c54123923e81a71bac2b0856b0ad214ec37b892f126e2e9c6e080d323af110c8eb924109ca427c23784a901ca038404894a185560c4a920c73b2942014431283fb2671034e2b086eb0ad215ac37b8443248240ec06954b58e5a539a68dc0d50c7e17cc29d85db0f4e298c68d92a0882f16c420b52a18dee24b45c78a552846295a68dc6eb0886176c06a85bd0f4e)) (q (ReplayFast.packedGroup 6 0x1cb437687952512273a5cec6ed283a1e2c5ce82e529b123a60148a14899302c437185f50b7a53342ed84c908864f4c94f88e927c91326a6692e3016217d449294cd2a1a1324a888c832a25544668785db27ae435ca8b95112635545e5298a430cb6536a86bcd0f142a4f9c5144c838f7612740c6825d20be01348d444c9a99a02c42fa950d0dc6544c3dd8259190652dc39893d729f64f5c86b86ef0bb64c6c21884c92a22290c52595158b6238ba86bca1514522864510862721ad4f5e9eb8a22aa27285c520950f807a2992641c0b12a1e17d437187bb296e4f5c12c86ef0bb64c6c264951113fa290c4f180871906092c10c5511852200f498f8a751422320c4fb44c98406294c521865b069a13229ebca4d14fa282c53793d713e1543e05886e30f7652dc12c86ef0bea176c5148a23209227e450d8a1913be0d34218801909922fec9d3950f0c4a3a3c98c818b1f3e0fec34b93a506d9543e3108e4107321a1c838c2cf046938be8388c4889931324717550da59e00a4a838a492742151ca15550b8f9a21640fa5509974e1d0aa83d3a9154d5416552865b15594d5e0269356aa07073c4fa550194fa23144f854ff8dda50743c58ca313b553f68f18794a9f74cdc3298aa0a7a7110c2879263891e11ba250c0b10bea53342ed84a10f46211a250c0b10bea176ca66872d0dda1e2c32886b1283a276c25088fb122a5104931819927a6131450454f994f6538453354f7869a10c4a79c199045d40ee1a684311ef240ec2a285b3178e121c58585d6a9db297ca75c72d1c35211e4238a5d14aa53848d78a5aa9c34a6c53c4847949a2a6c4bb89cd14fa4a4c5058a6f27ee49cc54985b12662251470a8c451a9e20cc89f8cbb1686175410588469b47368c2e854df8b4a0f941db84268d63293454d85b10d61435e2d884c511f62c1c5d3890712aa3a1486b8610a9b74a144fe8a2b13c60d340cc8cf11b37366c2eb4e4f8e6200d41cb8511199a51f2572ce4f0e751ac65058a390d622b9270dc6ed0f46507470d878aa9b319f402854cf8f462c52a66c5f101614f5e10193d6a983320c650422f99e2028c122822f11a552de24e8f349f17081c7c5549f90a620d29dbc7b70bee249412e818d093a03c42d691a902d64edaa32c18d093a03c48d4816b06254d069a08a44a6972fd4514532f94da199453a528b94f61994541503b900e2c1c6248a549c3719fc33e83f89ba7374c6904ca5888614643748e3895c3193428e91c28b771cb43c587910da616ea350d1e3293513361a68bfa86e308fc51240d1a0e23c52058c0d30162034426685bd01aa176c35091e315461cb41b886eb1a350dc65068a9d1552194c5278a7f14c210c4570837114fd1a860588a0d01a617e406884cd01aa176c5308a9d149e2a8c39686a120da307451d92c511f62e9c9134c4d8146091411646a195462aa431385b114fe10c43508ae1a31e4c1c51d46a194fe2aa454a8c1d207515f61018bfa899b02c462680d481a302c406a8c4d01a602c455180d50e5a176c55480d10db6110c53f8a0d099a194433e867f00a229848948371952a13ec1b844cd81622834068844314fe1b6c55480d31546035439685db251641d43ca87a905a62a5427d83710cbe15f2068c0d50e5a034456584dd09b20e5c9a5867f26920142068d28b01622aa452780d301aa1cb42ed84e501a22834266918f1476289411f904c899b2aa450688f714fe19442728aa3152a0dc652789d1133625e45129323040625144a38e15200637bc69884371a4216cc1af8e8d15c1034694585bd0162034c06a872d0bb61a8447b85f906e2133402881fd05ae526c3d48ca50a72050409d813506aa0c3c0b880d101b2036c1bd44cd8e5a133447b8a7f09ca073416a87910f522a542beca4f1476081c2188a0d155227444cd8979144a4c8c148823f128a40ac2be8c45106602041598e1a86e31cb41cc8371265d509626e84d92793042c8f9528b8162298281dca3b040e337e27d8cde899b1bc460e923720761e52058c0d5251602c4266842f0dce4c2c2ed86f7125a290452e85b1278f51fc50b417da5262a6c0be8a22a77b28242d88a03298227e29b7c3f107394a2e05880d525161b9c3968b9b26164c5409985b90ec14c563738ad7054e1d82965cb0113dd3e065268a431f02292a95dc51929a945de396879b0a263e1c8f192bb0dae1b6c68f878f22ee4b2c4ed52bb9f0e144c3cd872d25754b2e1f884daa577136471c83f10da6276c3c74ca3809a4b2a266c0b101aa1b9c32084cd0a263462266c0b101a6190406a872d0b7a1b9c31083971c8219fc9858eeb1d6217e42ed8ca32576110c26b84cd06aa443c3ac8d2f01a20a2c3be892f006e2fe4028813902e202b468792f9842a285a95dc0b10c8203543968621072e4a2c954d10f17364a860998036a5172c4c05850358dae186468c4f878a261e6c81a90750da638e20bfca31142633444f040b181a6035439680b102fe3e1c94791d7a31e298a7c3c0b101a617e4836817f01aa1cb42ed8f8723ae3bac697892f174e318c60294a6a3af176c3968f870f52463c95491d7125e2e9c96a84e5257e4aec148818d1d0a4a2a7c3cf87231e2902945d3151441478e026804b0d09463e3d48b14a25f2934521895f149516ee28794da82ff16ec0bf51298f52463a7fac6db1999) (q (ReplayFast.packedGroup 6 0x2a0451e843124c22a94a1a8c9b8e5a386c54f89bf141d2c7e37180b124c22c7c64d8a4514924d6c5294c9b963e00a256dc65b056a1dac4a8887d174e254c1488c9b0a0a140c56d535b886213ec2a38d7f26b63452974ca9925a62a842d88cde963f498401686e301621bb439687a3283a1e2c38b8719163e0b5416b825d0946536412e80211a1e1a1495f83eb06fa0caca49829125d1524e12e823d292610c45c5901f13ba27bc4df89f0a92729e4a748c2b25dd498601680b11f164984a2ccd0f0dc634349c2802913c629149d09285142a28ac1208b82a8732a0c5148a3f2a2227da9c2c49f1ed149860168d0f1f164984524928514a6292c2a38f60a4c300b40148f8b8f721bb4396941d248239741fc4f2d94ae28b44f28a5529ee27fa225caa10b623e2a016ca41005a112c6e4d50f142d22c6377849d11612b6e3f488a119c620ac4258dc8805b112c01686e301621bb43968fdf0f421e2c38b81e909322b6c1728c8d1482297c52b8a55142e0144218834d040619f45fd8a5c911716ac44584da95b71b8c05887a10dda1c5c24c8fdf0e5a1e2c0f494ff05ce2b6c5ce444b805a1b8c058844b163a34345208a5714aa285c5328a5d13fe10c42f382030b6219947174d0d8e6218ec5ce4c5f8db21b6ca2c4b1d893253aa225c7b70dc602c4376872d1fbe389c38c8e5d093a273c12f402d805a298a199c8631bfa112c10d402d805a0ccc0148a492742294c9e28547128a3114a5f402d948200b452d47d5869a10c44318c451066086ca1184870b6602040ab8f2c805b02c43718333163a317c52b84fb270a02dc27d93c5129237044a28c451c2a24fc4a39305043e02c42558d0d0bf613ec218913f20320cac2e18e8f023250e4016834d24c2508a016c80310f613ec50c94c3040610dc2d987d3000e1f54418889b10a20cd401683ab270638b40a98104a87310c480c913f100613ec5118a6f24e610dca11832d090e15247964d0d89f634349e2538581621b8c19986ed09461c746f2c23d209a285a62fce270f3e3c2c2514b1d9482295c19986e30162317c05b8b1d1bca296c27d93c5128a38544a48dc1188a251c218913f20320cac2e18e8f0232297c52a8d69069a498620585df0a8a15242c5923b0cbe1c2a6f2d305287234364a28c0d9a9e4b4258ed3051a1e1cb437180b1181a2c743cf867b0cf2507417381671a1a10bc7ce81fb0d9218943248d4509ca546c3a14c5f94ae1bb43718c5e973b170c9728620866741445208de50e5a1bb437180b124c24c1452b80330dbe0ccc8c391f1173a1c4c1bf833b0b7e524c7588d7a86671cb40589439128a38549c2832b0b86193c1de83c906664a8ca7e5385a27e4e12930c6ed14ae5474609823d142e49848264e179c2e4f12a8ec6ed14ae1b8c24f8c5f98be10bc4f28d0f142e296c27d8b83277e27faa8dc945106654662d88a5c9bcb1b8c0588e27093e1cb43cf941d163a19e44e7879f0dda1b8c0588de4aa2f1bbc38e55138f76127412e808eaa23081c14882411715372643782071c7e20cc13a90f700c2066c6e454ed86860fec1bc54eb8f6e108ca6dd3190b49533e36d8e4e9f174e7c53a89f7147e0d347c5536f8482279266bc6d719ae4dbc01a83bb02221372a66cf1112a151f631286bea7af092c4fb44a1a4f64d12058c4a101624f5c2f8947d29831c9c3cb8ae10dc2405ca0e88fd1f5a190456b936f13b604cc941547d962612829f2c2030862231471789e6a7af02c425086e10e4e4f5c3d685131a3e2b847d6864115ae137e09981391a8a137c1f285aaa7af128405893998e4e3224828c0291481407668f85130e4e407462e8b1707864e64a3e503b893e3cd278ec6e10f5e321247ccf9b08991ac639686e50d61211e5118a1f14324c4447c8a20899323dc23744a181621b8c25084c90e5a1ac63768c468943533405885f509921cb437686e30bb612847ef87a1055e1e2c32888470d6229445398a0f144e28f41a6823f033241442eb46b1a99a02c42fa84c90dc612844238d0f1fbe1cb437687a10f1607a432882af0bb63c74a7f868523c61ac494f8b2b07e20faca59947d09ca4afc81d82912513536c521503ba77e176c82188c52076279a821ca6713d228c453d834d20853c7605885f51fbe1cb437687a10f1607a432885db0cfa3c74521805129b6058424e905e9e3b3f7c39686ed0f421e2c33e8f1d03d20abc2fa928905ce2b6c0b0905f093a18841cb84270b56139452b93d713f6275c4ee53d7a09a4efe11f824b13c14a26376912900a1211e3d0872d299e52dc531872d299e1bb43d0878b0ca24f5c4238a171482176c52b820325124a7e1c48a012a2a2822944c2910406295481dc5db086253041a68bfb13dd211e39687a117391286a6680b10bea132439685db108e343c2508aa5150229cc218834d14c6386c94444a1a99a02c42fa84c9108e343c25094ed253e53ac52082910e5a02c42ed94eb14b6295c27d8dbd128a252470a88631bfa31146a78dc114aa51c4205858b02e627fc65089e5124a176c81d87110e1e03cc03c8d20a0771bb43c58651207628b294fc0b129d6285a944cbfb153d211e05884c90e5a533c53194cd016217d4264872d299e176c42380b109921cb437686e3173a4a2438891870dbd4a2605886ed04b64a2433f877d0cfa4efc11b52898162) (ReplayFast.packedGroup 6 0x453c91685031e8243cc15c81c317ae42026dfc02d14fe293c10184311066254c404893f133627444bc8a9d1b7e2aac148873d197211fc8a7862f0c5a3d026dfd4c3203a1ef40168a7f149e080c2188807160e202442f893f0522527451d906b13e636fc3de949d147653ec538834d1e2a2832a86c90b100d540619d8036a9ff0f841e9869aa93b1cb4378949d0f1d53f644988cb069a121c0ab8807160e2d0c71785d503be23aaa7dc423093649f2a61c02d14fe293c25594c3203a53dc9858028a9ef2a544cd89d112f22aa427d82910b66080c218873f10e2251449f89491c2a311443d8dc1227e53ac21b8ae30fa21f3441b8895105e3af41d589c7066a121c3ea83ff21ee494c61f54c3805a29fc52794c3203953ae04484fd089d534e11f8a0ca9872a5421894b9a7d22aa4a5c930b155649b4a46c65b29195306044844ea9732a5421893e915522a8c8aa88b68fdf19b43f7519f9e86467a6e6c5e31b994abe3b292ae86eb1eb41ba49d38402274a5b5c5ef16d552b62bc80028e971d2c7374fab8be63eaa962c5e1258947e621991f8a4bb1a2ca7d4b198e5652b2468c6e70f6a234458c8c5ca32308ac05480a724b93c7e78f919080ef40bc03b500ba19e402a85ec7312179246e2f2891a938f00544e346fd8bde1bf235cc6cd0d71513e3998286a4d31ca493450e18dc64382011c76500450dd6247837498a70d4462953b7a76e544a0fbc05903ed482609f9208a1133cfc8444fab8dce3eaa856c199215931ee3738c7aa3f71cbc8fd53dd8e66513a235c46b27b949362d8924c80ff1cc403f4cff89ce33fa649c7bd192542ee10190ba9f1f3df47c7548989225222a59c7a9296552be33f94aea253159c8944e5d8e5a39728c1c2df23054d36101934ca46f1bc491b48d18dce234205ec72501793f9e39a8fe69fa3110c7e850a58da6429268bc4231a2d30863948c20a0af1ed482b52418f4e49027c3c5611f0d51ce28c9472a7a71b949e94ae18e4e2b82420c727108132263938c88a8731ccc144530b8dce4c2a922c727248947b637291eca1170e9484550b98f6a42e280bc6e7202d4fa610184fb1e073c0c6de4ebd8862334475e8580a7cb3a3419a535b8cba2b02975d07b141940760168a609f1719a40cd92949e3b151c7314b0f8f321bc45878d592972450a6a2c6e71f1533063cc86f1293a450a5cec63b26f1137e78193c485d3416c530402d816200b49ad82e909be3c7437087270f5a144c68f8fad1c7238a456686db026604e438b84db0b5612641cc84268eaf19045ce44df8eae00b41748f1d20a10ba601682e90f5e2904174802d0f5a1d5c01442e98eae00b437087270162137c97586ef16be3c2c589875d1c520a9c0998d45009a013c1748cc089bf1b8439385131a3e3eb480e8e2909be0a9a975c75726b64bac967535b805a4a2637087ab1f151d5e01687970e4e1b84944901715c253043ab8c7aa5db085c95fd47f10bd4a2601686e10f2e3e2e3938ae10c8e31ea79dcb090bad395e37186de9a6b0ef42e14d018bc2281a64dc43d1a012d767a184fb0a8e200c7e5949888971734118405f8686017a019c6ed0f461c62016c02d0dc602c42258b5f0f461eeca1a802d01621b8c2258b5f0f761e8c06786ef16ba00cca864b5d805a02c4371844b16be1e8c3dd80cf16ba286c50f8a2913be412427d85471e752d7601680b10dc6112c5af87a30f76033c64d8a4514924e849428a53149a278c2a38cd10cb62d7264dc02d01621b8c2258b5f0f462c7e3dd802890e336f460c8cd2889700b405884ab1a1e2c7c2bc9513089629444bd89d51502289c51e89f5086209040518871155a4cf47b289d310da0a341478b7d19a64d641d888e290e33e2c64d8aa48897112c05895131a6a4a2495f843125da25a44d88a53142a293451589e30cb6090405189fd0bc20664702886d10e221cc4378b7d174e2c1c429895319a61fa465c8e571a861dac28193e8820f028c120865b0862177c435834d06ba38bc2ad8cf1052e0a642d988cb11a6041c5be8cb719c54bb6058951321ae02c4a8992bf1a1e4f9c14895130f761b8c51f943913ee0cac04382410146170c815835d1d1e139453a818b093216a295fca83143628c453e934113d2196c3418d630ed54a2669a844b25124bac52952899a6a112c97680b12a26447668793e6a08744745414d35889602c4a8987bb0dc61bb43968fdf22521e2c38b871905aa0bdc24c823d191a53643289289055e343c4ed92bf07d634d41489501208623144f785b127c9112e058844b24c3544c371863b1a1a4de4907c4990846429e1aa920e889702c493095130f76343c225935b136229144c59285142a28ac52589e3216e021c12080a3104221b446580c9214e0d9c702848722ce1fe40cc834d24214d6e058951324c21eec225911d0862343c9ad8a131442277c15a90b7014621b4465822b090e08f41a6808f093228629adc4310162544c148935b13c228dc04385b10da221a410d535b852210c405895130f760ad44e989ef0b6242dc43688fb26b612644f3834d1e2a27729adc08f047a2bfc4ee49d3810e09044e9532d8cca42dc4a8876aa23b286c518934113d21a0c120932c8897343c5298a83145228fc22589f7052212642118241223a2312930c7bb0dda1cb4894924129a52c7e687802d163e)))) (q (q (ReplayFast.packedGroup 6 0x38b46188944a1ab02cc54a8a4f14fe10c4a5c88e69fd3503c45b4f358cfe3fa2473ca610167006c29d80b30ac2239c3668f35148a294c2d88a4b0dc629043dd9043149a196c3b4895310de3114a118a43093217d483e9513011e28ac4fe89e3047a36e2821c5f124c13cd62b0855f0ac614ec86a8c890b62410c79a931f007a411c37180cf0be23434916531fa41e00f279acc8920861eec5568291299a29d4a1188cb17f21eeca6686e30d9a206c492931f047a063424e8f352351533637184990bea385aa15c641154143562b085b121aa543c37185f11a1a297286ac5610abe158ca8785b120e218ec52e507198da0142473c01b016615842af85630a76239c5298a41148a014486a8a43069a480468786ef04b241c286ad2850932483c526865b0dc61da483e89531ab620ca473c01b0166158429d88e719124a2452b942b0dc21eb486a803d273d385e70b8716a1ab1264101889312a22994a6694b71d8a435452f54cd8bea530e38b9459811e1bbc12f50d58cb61dca5a7c499169d239e101801b016615842af85630a76239c82190d5155a10c441a889310a62544a118a730932483ca828773267a1bbc12c8c12a41f411c2fb920ea74310c441a8cb310a60d3480289e7019e028c51750d58ac6157c2b0853b11ce410c86a93a10bea50aa9d0d513274150ae101843119660d34939948d14e94e861488203007a4e7c5dd931ea1ab239c8218203208e17c49078431112632cc4a8834d14ea4984a3c50478f76063412e849d218a24948d480f300a2025c0fc82cf22e1410e540931b019e17c4a89904291cf239c52b4e1780c6023a473c4310406298c41a880910a624fca1194a700a2189452a8c6d11ce2992636c7b70bee108c63640b3803602cc366853b0b62385c86a8c89208e262c4b48a451492294c52593a11e321da432d8a4d019e17c4a2c4f7b8d963dec55653999abe1a0a916ca9f0522505a86aca41208f00a470bc5b10a761bb439685690ad6385c3d1904721aa322491650d5a1aa292a916c6ed0f4648b42d8805105aa1e3433f8a9f15364fcc5488f7910e229b411c89eea45b4a4486ad49300a1385e2b585690e5a385c3cb86ed0b62014452e86410cfe4ab43c64e1794ae14ec5208a6314b6381e36584fb278a385c7168945001a30c670a8c45138e120a1f0c6c71c0e1b02059c01b07c202cc618853b21aa48b49cc8a4d1492294c32d843114a24e8468a942b0dc617d46bf522d816600a286ac0b318624c6a724c25923c902ce3d1856b0ad21cb43768c310a7602cc7248a4d00a20b543c681e70cfe48b412e831702e632245258a4914a24e8431390d50e7548b63d1872d0dda0b543c6867f13c632245258a512742189c6698c1998321cea724cc310ad215ac059853b1c921cb4644843104ba080c376922d1126232ca118f3f14d548b6218825d0f461bb491686e30c7e00cc701878d0bb6127c32892a71b61524e16a8adc9c9315a429d8c89040610c4a49863f13ea224c67b88cb147a401412c8e48a92710c410182910da221a491689ed21eb328450340b38f461cb43768a4500a20b543c6867f191229ec101899112de29e453e87a315020a44a7c862729c24bbc4a289471066242c64d8c8b112a02cc37185f500662d7ca494c31a1ea14eca619285148a29249d0904714a630c44f190c5297e232c0678d5b112530c66688ed5117e28ac5ba8b8f0dde09646078c312009530e8238028a18b097424f90c4a57f334c4fb522d88624fa2913c9f71a8628fa87ac6e1116d411e39685690ad6014480ec6ed05aa1e7c7f5c67b0f190f8652083e10051239ea6693ba87c3006c4738a5707c214ec7f5872d0dda10c45318a5b14be1e5c11c8a55191a0d347bc8db109ca194c7d6864114b93fae1f08a5714c61e5c80b828b040610c44f289ff257e3282414c829208e3b526dfc65314f5239e1f0928914c51f9e2fb849f1c4d1f5621786de87c30f8452045c5811e157611e8b3287c3295c21893e914b50cce21d834f1965006e01680b1298640746df8333095616c482b8aa9153a16cc9738aa3149e0a44398857914fe10c44cd897909561d943d4918f1476171405b818d299e25146fe8c451a9e4c642d485ab09360fec538834d0bbe508c243836d02ae029c3e88ae311ce1f9c2ae801b07c243d22e2c291040629fc21889d112f227cc043906b10e2028c120882913a6217c281850521860ac45c786331fd50cce2d88a9d0e62539c555863b149e0ccc431922d00462832199c5b1153a1cc4a738aab0c761ef452784ab20ae2aa414885b3040629fc218899b13a225e483389f3031a474c5388d0d069a1b5c62993190b5613741fd80f5244e086c99180810f9a43cc61f922d10fa1f5419989510b8a2b12913c203128a24fc43d8e3f0fa936fe80e94c31b7e420639388d09b7f00b480e94c3149e080c53f843115520a4440486d1106624fc42f885d1b7e489ca7d8aab0e7a189484054fb8e622a8c52782030862224c465880910be0a442bc899b13a212ac3b287a9231e28ec83589f3031a4c642d4849b14e2508c2ef94fca99f06343d487310e7a4c8c31284e51d6216a42d5863f0936109ca67878e9b7f00b453f8a4f040610c4368885d1012217c49f88331b7e1cc431d94e7155642064a98a4f0522080c4cd89d112f212ac39e93231972) (ReplayFast.packedGroup 6 0x1e8c37088e78e96014a44ac2011e31128637a867711ce4c8c44a88e7019e322437a8677173a128453c8a1b14f6280c5418a312886080478e823f0a8e254c7b0886f1a9e24645f444a1819e17c437184310942287c54c8a91140e42ac51a8201216e08fc43688fb1c0a50a405185e713da4e1453544a1819e128461880cf0be21b8c65590c51a2228a451089df0a8e028c86e4d11840213ec2188add1afe21b44658d110a8e28444fb823f1b7134469c58f1d244d32ae3718caa99bf09742514cab89f610c456e8d7f119623ec65585471542284453a85b126e932ae65d947914e930c606785f10dc64e8451f44a18862289c93d8a9f147a08042d8883510a612846a18c30973b2e7431d945100a20b2ca3148e7912a322437a86772a4e32ac376943b11ce28c450d8a7d14f6280ca7b8201047e4b14a94890310ea53a2473c6f50cee225465595270f461a8437682cd0e6a1e3c2b4943b19be287ca4688e699bf2254644952719561bb43d186f50cee0b3439a878f0a7634443288ddd09f610c4a1d92e90b62386466f90ff28360804a9492731965337e2d884fb0c4e36b466f89450402353c96289f89c3316c427d8431142628e44c4896713f64c9c8d78e190bc2337c5728db1040a10241a78f04a877096465e52e98dc6288454d943b0bea54a45af89ef1daa28da6eec4310dc6289c5528a9f141e16c42f091b514e617d45af9401147932aea9388950dea19dc6558a7914fa29ec5018a830bc2151c8f49521288532ae44a8c892a4e32ac50f8973132a27145498a9915222a5c6ee92e91469377631385b1086208049968f611066336415e82bb0ab2251428185051bb94ba644a86f52a4219da86ed0dd1cc532ae6558a29154e2a8455692d3235e4ba427d82010e7654444a289f72a5b38546694cab88624cdc2a3876912a6254470a8c45174e2f1c80c8f271976120c1a78cab09f64bbc98b8d2104223c62655cbc70a8e10c45138a9f1ec20804655928913e954ae0868e8eaa4f1bd433b9527112954a612e8f3eaa4f1cd4a9191cf2a4b502414355238c8646fa29cc4e3021a14e2a90c6ef11bf0b1c46f54cf8e6a533a605c4311815547ea5793d4aa3b192472554f9806a193aa7bca7d29f22a029d0c431147a28dc27d8d7f1e391fde2fa87f6a4b719f492d48958dea19dc44a94f70dda4c8c9d0951b94be53ee3298a5ca9ef194439a8a650cca40345da8a5ca6bf0b745e2489594ae1bd433b8895128a254c52d935f14c613ec68a8a650dda4e8452e93231b5a297a9d0d3a1256619f4a07c3991d7d4e86a57845988b24e829afca5b26be3454532538fa44650e2944ca3d008a29ca44aca5708621bd433b8e1510de31146a78a1714b622544ff85e10bce297c52a928914c64e3c27d832b19a653f44f28a5d008a16c4a078a2c912b296c4da898d12d6285c2188755112a29942a38f271976120c52a89ff195627940228a2d040208fc0548199014e08a415d89ae9957334c5de809d29f522563aa8a5b142e26d44c6896b26be298c9c784fb065610dc4ff94f714be2b8c41b88952a360d34a1185d70a8a32aaa8dc4370eaa10c4a758f0527ca102448e8dc11d79544653a8045147d24ee1a6893aa4c318943138a91295e3ac493087c8aa1f29b42f38a08a1ff1bb439a90fea9fb1b8c2f88f2ea9f713e478254f78dda1b8c2f8879f1cba1cd42e18849256653860868288a1ff288ca0c879f1cba43fca67c56b29730b843c7548d840228d2a07c20110654f5695993a1a45a01429afc797202f405c570cae123994c8e39a86ed28321e7c72e92b300a215aca0e531f89fa4af60bb85848c8b19148df528d8e6a4f52930c2e1245b043ca1c520f964e322a86bc67f178943563b6876921030abc3288bc4a08f17dc24f871ca08712642fa808ea03b02a49af4feb893a46a27a8ca17005a158429d86e3143628a47a890490ed2254c6229423143212642fa907d2a26435a7a8ca17143600b42af85630a76033c823920f2086343c51085b12741355624c8c128cef006c33b8a2495bb13ec5be8ba71aaa44fa45bc7a70e5a22dc72e8af90c7e3faa45bc72d0f4e1e3c72e863e8cef006c45b867691cf2a4c95e94930f9122de4738c890d9600b429d86e3142a286c50f88b7144e16c451184fb14423de450c85f51afe2b7451490491a292b7639886ed0ad215ac3d18e5b15ba43fa618d0c513e92d7647d8f1491cf00b429d8a15143e22dc51188e71452196c3b4895312a2255c5d38dc11912311470a8a1b144e3d445ae48e7805a285445b8a231436287c21886ed0e5a15a42b587a31cb643fc3c6867f1442239c6448a1b144e202427d893f1b59239e46f8d0e916f00a439685690ad6407487f47f7893e023a33bc01b142d15c64a98c451e4d131e4ff92c51459006e00d80b314fe293c26385630abe15840288aab01aa239c2b885b1153a00f43de81f90c7619dc36045718ac2035410190031212251484085611556158c2af8051086214ec5548571291a2a8a2b8c29108623c44465942314e2080c404885f12a227444bc87bd03f2108c72a86c90ca219dc3128773153a1d0c30882b50572140c28281b70fe220643fb821a898f02cc5278a7f003612ac86a85b1153a239c618857129ee1b9c32088b727b2131c9464c31952a10c452789790a764c2c55484fb2646)) (q (ReplayFast.packedGroup 6 0x1442af84190702169c1f68aef09b53cb64a98e15180a014420c838306563cb43138a7d177a27c2796ca7b177a27ba73bcaad154a2a7c0288a0f083217841c0834321b935961bf8051073216fc8c64d11808a025a409c73509321eb4289875d0546473420e88129a1b28b44f28c978862350a641c4a1266a2b3e2898ace985f538415641078332196c655409789421bd40598107012e1cd461782cb059212843db85f100a2106c2af8c8f07e2320c75788492632062c3514c8f8836157c36382fb263216aa617c097020e30bc0fc873509421edc2f88c1f18bd30be04b8107185e1cd425087b70be23434344841b0abe0fc46418c1f1d5e473c73b884899071edc98c85ab09b20c346884c2f812e041c39a84a10f6e17c4a898c2f0842317e8e78280985f1afc32488492632473c0c5810d012a050a495c76d11172ecc39e47078476164e8ad828889a3043c39a861d192d05962188e2e80c7018c51441078942025c08381650abe158c38380510ac617c43db825f29861c642c984d121f21c260f286c68e0f12840b285630abe041c04b85f10e6a1edc24e87171a1a1b6c02884d121f207943638c1f0d82163c42484d5821a0e7427044d1a3261cd43b88abc82cb041c04b84a10f6e059426a804f08360bac26893190e6a16ac577818f0b3704e414144d58942025c0b2810709a217c48c987350f6e097c02894c30e321b6c62f810d1092170c15692e5050213642cd921889a324942f891930e6a1edc24e87170db6317c08692591cda212407585c3055a4b9414084d921f20bac0f285a10d8d05962f884a10f6e0134025810f18be1c5c26881650d1214542cd88490d7d1346a7e922d25ca323c9514107812e128439a87b70dde52dc083855f0ac6014416c86df12564db2083c4a1012e1edca5b85f128a2041c027841b24260fc420ad3191115041e250809728a21edca5b92230dde1cd436f80af26d9025e25086f5012e02ce0598f50812f128498c84a10e0e1eec02980970ac6548429d84ab09a2135495c8709266e099c20a8c8d27c636ac4a98c451a9e4c44218810726e5274e2af805089ab09740c6849d124a46a2269c25d031a3faa268c707012e1344a9191cf0e6a1b6c6b284d5050d134625087072a46473c04b95210e6a24944e984d309a21b7a269d523239e35949ec809509a63a3c0c5814293a71eec12e94648e0f128498c80970a761c1c617470994ea2a9c2ef92dc8e0f1c2437786db09422b3c04b85630abe14ec39a95231aca109c26a9439055e0bac95682870c4a3a3c1458fe70272320c5418a3f14521c1c4e989f68e0f1bbc24e85af0e0e02d40764c83a776254c4a88c45174e1cf4a2f4709812e14ec3848c2f991a4b74570cf9f27592b3e39a87ad15c21d72384c4a1012e158c3848d8f09a6134475f90f928711c2625080970abe1cd46e584d3271d025e25080970f762b3c98c86db0e6a137426c810d25ca2dcc38494de96e7170c1de8036959f128404b8925159e4a3413384ab1e5a0abc1638c83185e10bc646841516e632347c28a2f25b228da796c4a1012e2b3c94687351e5a4a7c36f4ef39de6183a94fc4a1124a320c13384ab085e34d4086929f074200da94fc415253e4fbe550940314514a7e9f78f85a66e32347c28201020e4a447178a669f0b4c4450c89df12020d347c2410784024a7c0838a9b2a2a29ba083c201137e25d44cb89c914da041c4f753ef991a28e44d68967145e28dc9938a1313c227ec1a684c513024efc00c90dd11f6240c2ad8ba70fc61cf471d89b6882b28f45138201155a2a9454f92c70b621052796c7351e5a1b7a835c20120d52b3e250809726322b3c1cc9523283e5182606c34d29e52b3e8c6952b09b5025e250928d012e1b6c3778acf0e6a4ffc26c8c0d273e29d45538aa1147e4fbc5144c0d870a298c99b8a5f14ba16c4313860f181a24229ffd31909414fbe2ef834d27fd2b3e2509319159d025e2509319012d193e99b876a882b2a0453984310bbe38ba04bc097185e4fbc1578415191a51e45b944d78c4e297220ac4a106a614cc911864f021a135c20a5479a66e1dac7cfcc0d12a5193e946873509b64b941f28393006e193c2e18f9f02720a1a9f7c4a1251a4cd639a8d350ee304343b84f2d9e5a34d220ad335082a00da796c23526da096c8ad409789424c645678097021a135c747918c812f1284a9180970e6a136c1cc8427271e50e415782eb255a0a1c74781390b4e12747965209821e1cd4a4693ee812f12840878735012e48240b093192546325c0b283b71f3d025ea288097245a0abc7965209821e34d639a828882cb043c39a93ef192e4b9469a4097809a128424e818328f224940b2816b01d6482404b4165894212740c1810f0e6a05c498c8165291b169c1db8c96a8f30134a9184272632169aa28c10f0e6a0b6c144528d8e6a1eb42898d1f251a014c15191cd07862c5c2d585a527de12740c7543b859a1e3aa14c975132e272457453a18792193a9c5c2411ad9239e37087af11cd4e160cc89fea6471b2435f81e703f54bde28f8c1aa5d310d422a802f11360cd287fc8490b85437697b86fe9f371d841e591cc9c3319343b04df393fe29740cc91e89bbb36649dd4db9a92e4a326b2c73527b254ac2704d118db61c62655cd650ed530c66f9873e973b3e6c6684919859a) (q (ReplayFast.packedGroup 6 0x16c432986271de6131214ec72d08861094088850f09b20a74577ca550bc64b9437b49058e5a110c28784d9053b53c43d2872d1722143c93e85ab09222bba088c29d0d62289447b86b1053a109448292bf02221de452787a701a62aa4221872d09b2137461d80f526ca4d3c75c82af07ca51f481147798f4e490439682cd0f2219e49d9411191ee1ac414e8779120a4afc069842508861cb426c84dd21fe3ae402681110d620a74482877908861cb421284dd0dd64afc06990ff08d611cc254812f009249649bb477991ee0a743588905257e034c212877921fd241614e84250d621dc4530429d91ee0a72423ca63278a25145f182f58dee178c52a429d8d620a7406984430e5a109426e84d9194a211c3d38b1524b230ec2358eb926ca1bac482847305ea0bec2548cd5924a03a261dc7a708861cb421284dd1636059c66b94a496371e9c66a84430e5a13743c8878f0da6538c66b909f08de042c87e80e52941211e652872d19b6110c21284d90dd63ae414e8cd509ba03d442393530092328a423c6f11566343c37d892f126a2e9c43e8b0714c6211c50c8a151442178c9a194a70c02360a423cab317f22ccc52047eb8f1e1b4c5b947798886502a14ec29d08861cb421284dd01ea136435887790ee22c6c66d832b269e3ae460e83cd225e4dfc61d87eb139a26644bb8a9b154a2a4c813884709fe15240db81b90a022ba23bcc29d0e5a110c21284d90d621de43e38ca519b64d3c9b292fd183a0b9a66dc425194a02c4358872d247d329614e872d0886109426c84dd16370434087942e8ef31ac4221872d084a137426c86e90ef202c491f846b17b21b7c25483b90de2496401b812f26ed1de62128ca5053a110c39684dd09b2043c58d877922a52c6e14091cd0726014214ec4250e5a110c26c804f1d72012c14e86eb29a90a763968443084a13640278eb90d620a7492084dd021a1bac2fc8b728ee31e74652429d963619ec35880d319aa1cb4221842509b2013c8298eb90096137407a877129aa1b4c3ca82af03ca0a74361862523511dc639682df0ee12c6e3588b1b0f8e1cb4221842509b2013c75c804b0dd6535416f878f0de24c3258dc04f0e5a110c21284d91d72137435886e9221a04c456b8d26884b23dc21244d587c20142212ccdb0d62034c26a856108861cb4375923f067e15ac2b480510ac215a421285bf0cf61cb458d86bea47f1bac221909f08de4d1c254809116e543fe3758443213e11bc254809121fd0f8633d87a703f20f8226accdb0d62034c91f87830eee1b4c66d85610ad2110c7ce86bf0c9213544244f4f90261cb42b48f4e89ab15a439684d49f8b29b49ba8a089e9f4acc1404cdb91ee3d3a423c84725aa090c66d4f4f8d62158429d872d26a2491495f93310656491c07a923f0de244bc9bf8c3b840e1fac4e6899912ee29bc54d8aa51526409c2f18e350b621bdc0db80a706662f8c7e247eb840e4db461d85dd158e249c329893514da3d3c63387ea987717745638c3b125e24d44968ba710fa2c1c5c78e8504ee3734536502794de2a9451185e30dee409c9a6536d8bba30ec1488846a6631ac42b0924526624afa9a8c5610d621cb492292bf26a20cfca049246a57f2a745518aa90c4e4afa9a8c6b10ac24cc6221923f0de21e1c3bb86eb213e11bc25480e501c24c34189828b26fe323437b8935160e45ac988530d95661bec972c935160e4b42922c6eb08861cb458d924492bb1e744ae52d98dd230843ae52bf94e22a7454a894d1545335e66b94d4a53f1e2c16a87c6a51b1e6c6524cd58f32335290cd351149148265528a971ae629ca8d4ca6320462902886c4430a321ba423b50f985c61e52853c443214623dc8865071928a2e9c62289311db541962498c389fd716f42644fdf8be2389a7c2c9e514aa27fc6728a2c9ea31b946234b458dca17d45a24f45a2e2024a796cce5069a1b2c678493b8bc224ea5d0c6ed174133961a68199048a028c6728f149cef1b843d687169a1b343452b4d9985c241926b2c7b916bd34166cc8768990728a451f868313ed2c760738020959f4afc54149d394de19545364813806a0ab2384cb1309b513465358a6f1a3a29b2250c6e10f5e014a20acd05153100b625084d10ac200b47ef82e10dda1cb47a287a10f161c2424e92b307e20fac20a47098ac23f7c376872d0f421e2c95983eb29b51346371809685d7473c18940b3a2b608da04bc4a10dea02cc25082eb012e134416482cb0f76126482189d305920b2c986841900a1166e24c9513214d134625082eb012e126439a85f52a260084268855f1af6107462f44d189321eec39a948518bd0bae2508097093213443db85f708461c5c377859b05d6158c0b085ac8b37128404b84d10f6e1cd458e855f0ac641c44249319021a166c5a742eba1f21c2417544d78b621842268c81319060abc2508097093217d45678a6314ca13446b2864f09ca254452f8e77174e0bac02784d70e7a0a2c1aa8d11021a00dc20e833b06f11346157873509a24ab43128e8f021a3cb468844d1aa460abc175804d021e1a1c2688625289e3cb6145873d127e2dd4806876a9cef158c0b092089acb193c4a88ba72661344639a828689a34c6426848138942025c68888130932008464182d905b60abc2fa8d651cee2994010864f12a22e9c796873b09ca) (ReplayFast.packedGroup 6 0x427c5ef849521fa13842b4807107aa0e72216c6eb00e20cf439682df088611bc84f849510ad10ae1d883ab0b0110962528a5087c300841be43d5806a0ce408843779a5a00da088c44308de45f484f4071822252d403842e785aa19fc3c8407185ce143c1ea811108861cb4a1282e702220f5422183e11c9e143c56584270d6201c4028867f1c823a3ca598a6085cf0f5408884430e5a0b9c47b942485cf044422182e711ee2b2a173c6b100e229c45518a950816177c1a688f707aa0f8439681110dd61ac403880510cfe10945548a4f14e25354720832b0c4a0d945128dff114101c6088872d29ce04441ea80710e5a110c6668111088601c42878acb27a201c4396844307aa143c26c83e1251a04445658397084e0b9c69386f7125e2e9c2138e410c4a3a3ca5994a886a71bc487c42e79c823a3ca598a6280e301c4a5a8110858b0d4458640758886137487e909e80e30f8426a83d5016201c408884430e5a1d941a982e70ca201440a28d270dee24bc49a8ba710fa319ca38842d00ea25b45378a6b1432290c7f682911b7a221c27284dd01ea30fc9a6916b03b20b1203acd270dee24d4633892f174e1944058844709560ddc3758d270dee24d46339471125a2e3c583892f17f22e9c03a842b14464d549398fff114215ec62d442b8dee10ac49a407592e648645499477143e51ac39c86310c6601d21bbca49149a0d34205836506561bac1bb85c2885b2a5c5398aa50dd610ae1a6840b24750b9e1f0835305ce13541ea80710222110c3968d270dee24bc5d3805105ae1e543698771085628643f58a428857349c37b893518ce24bc5d3842b088610b43f58a23143e102c1a68365065623dc221911109b91fae4508dbd0c4a13943f590be885b349c37b893518ce2924526834d081610b41b247719a4e1bdc49a8c67278610b619588f70886136426e909f072e1a021a9c11108862b2c28b8353085a3ab2173c72d07aa0f840888d270dee24bc5d382e708861dc49e284e528491fae9e484dc8ee30f8426a8a6285cf01c408894d907c2135435887c700e20f54221872d183a1e4455982e70df6059c49784dd174e13949e28a6289ab0f5408884430e5a14643748b9b09b24f2421243e187aa47d40884071822252bc0e683d51a4e1bdc4978935174e319ca3883e10ee201c426a896d14de29cc4c78a6b148615242a285a38ff23fb226ac3d50e5a044433f83e105aa1e5436986b10ee2307469386f7126a319c4978ba7295e13542d18a4d1446329451c45a387aa1cb4088867f05aa1e5436988f7022219fca57804b07aa1cb4a6a832b1c8218946f1921889ab012c9e1832b1a3501c61ea872d022219fc1f086b10ee2307469386f7125e2fe4a5781cd15a201c450c8a4323422cca038c3e1039a0f543b88d2715a21cb4088867f05aa1e5436986f7125e2e9ca57804b00e25354272890528d50f863588d270dee24bc5d383d5022252bc33f804b0e5a0f8421287c70f224ab431294a914c51096221851925760cfc95443e18da61ba42d143d587aa15842b486b1084a2be426a8aa301a60f8226ac6b1084a29c42b08a950816177c0888af9295e293c1a681cd07aa1e1455489d1133625e429d84470fd6135451247eb913e22746338ba7171e3fec4798fed0912197446d858889ab080c199840b1c5a140427f85df069a0d941b684d5128a24fc4a48c451ff63704244865d0fd513567a18fdc866716cc199442587aa1ac42b0856b0ad2109406984d48f0b1e747de44259a4e15ac2b48051022219fc0e683d50ac21e144ae853b0dee24bc5d38ad11636286461d8a4280e30cac37b893518ce51c459d8e3500e202645dc8424987742644504b1b822214ec2b083d50f0a1bdc49a8c6728e225740e68ad1163624dc6e0892d171e2c1c6f7892f174e19fc59d834d19761b2c2ea90992432228439e8fa31f96288c149840b1a120db40d087ce96371bdc49b8dc1125a2e3c4978ba7149225a44c58a4d142a3e8c65d8147222e10f43f48ade95a31bdc49b8dc1125a2e3c49a8b0718ce267454b8a73154a3ffc1a68e35222e102c32e836d0fd716240a480bf0e150f5608894b50d6229842b092450a7604443c28a550bc61bdc4978ba707aa1fac272920914b624166b9935487ab1ac49228561022215a42b587c70f0a295429d832b07aa2c6402847eb8d62158422187eb09521bac23747eb822215a42b5872d27a21bac84f809115a11e162b4951e8ef32f6488785bb827a00da1eac5e30dee24d46339471125e2fe45598d0f16961094038c5e30dee24b45c78935160e319c1a68e35028e32ec1b28ffb00e202a436583d5299110969b88a38853b1ddc3748c6082231cb422184250222143c26c8385251a1ac414e87eb14e22a745548c3b1546034c45b87790b764d3c3c28b1a8fd7044414e87a90e5a110c212850f09b22e44358890501a61fac2dd934f29ca335c21093488b771ea439684430a1e13642dd8791191e3ae266dc4911efd1fae3d4872d059a04349be87ea920b04443968425053a463c94686b1120a4dfc95b8cdb1a4f17742f18a6e99b744bc37b8935160e4c44652c29122d524163d4872d0886143c26c82cd0f224d943c783f10da61a14237847703ce12447a2429d8e5a110c21281110a1e13641c2928d0d620a745388a9d155230ec4828aa29877))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c329895f1b0a1d543bf4e2d974e1cb46a88e2c8eff10c437b892d171e40644978b7d178e24d45838def219e32943bf84849c5b2a5c54992610e79381e60e80b9295e01c42558a7915021fb46ffd24114ad378e11285d498c3152483947ed94f626f44b78a7d156a2b1c3138653125e24d45d389071bde2c1c6d692ef19161a6434b875509fe14040e283cf0fd9307603880b918c210c42b48c1d0cee4c2c79a8a5f14ba2b1c2d888471259307605c856918c210c40e694af05be307452d89b5131a25ac5308a5f14ba2b1c2ee85b10ca6257c49a892d1bde2c1c5c78b431b0a1d5446d8db9994a401260ec2a109a915a6396867b01a61e642b4878b20ea3072696cb9b0ded346e038817d1259335e2ee8b9a994b15243ec8ac111364f94661857b038e3f5a630c0712616295a60ec1e50da61b0497b8e388ad319ec3cc8790817315a42b580b900a121362188ac70bba35cc497892d126e376c5be8b8f1b8242542158d21213a3c12088c011192102e65688c1d017232943788c61295e01c433b82d5039a14ec66b811107a2213437d4b0d958e2932088c53b017201c460e8111295e19dc6308ca50cfe1cb48928b0d1549335e33f872d224a2a4c586cb0d158d329663080b9295e01c433b8c1d022214ec65294b5039a33341e884258dee1bec80a8243156d0f4627d8431125e24b449b8be316fa2e3c6e08e331a4241bc80290190b0216141e88424999b2a944ea897b147a09845634ca598c202e4a5780710cee073429d8973138a28d41308ac7296a2a4a130c92d171e09848374c61817252bc0388677183a04440e6853b095625bc4de899114f22a045228ca514fa2b1c497892d17c62e9c43e8b8f1c663fb44158c6106a21fe464290f702aa30fc50d4c61932225bc6304ca5a96a02e262dcac7125e24b449b8be3174e2e3c6e08e331e863fb462d83510ff202a4642cc9b0909318664d848298b7122476d80a913763b7485841118e5a1e740888c84983b02e4a57853b183a1e1c52d8a4114c610c450b8e0727d130ee55986fa983b3cd405c4b0d925a2e3c5869004963705246484b0d813210b2130d01d200902e6038802d04c215a429d80710e5a12ac05c8677161a2b2c33d87a703f2034c74091cf28125202565ca9d155229fc54a8aa324ce189c8d991af128a251c622890b20de322c1a88b26817301c413082d5039a14ec39680b91fd219ec3d381f901a6449474086c10d8e18941fd8b1b167608f437d89371596370454893f30b012cee1888317239e04e41554acb886224bc496893716fa2e3c6e08bc7200a4064837936716762b2c51a94cb216d2cee2188a97147a0d442c085891a8602a427e870a963729e45408acb22961bea565c92f126e2e9c6e0873d0b120a2c7d040b980e2098416a81cd0a762b2c58d80b913322a4c54d93f7154a16c459d8b9b8bca282a59dc4310dee24bc49a892d126e2f8c5be8b07171e37047198d2116864014212858481732cec4cb8a9127e62b1c497892d126e2df45c78dc11a424014837858501720d440a4812296771774443c6f7125e24d44968937160e2e3c6e0900520de4d9c3bfc09916fa2f1c5d38431110e46cc2d88bb90efe28f258dd30b04c12c3616a8ad3854233ca565c071095625bc4de8a7914f64a4453e8ab50ca62b2c1a8834f26162a045638627125e24d45f18ba7120e37bc7198dad1d0a183c9cd84ff038a1fb2130c071005a0982212c14901721c2a130c0711636098433b8a5708623f3c1bbc92f125a2e9c1bb8a91149628848858a9e86ef16c4212837709f64f12479c6f12975211e9e38a4086ef287ca3f8a4884c329847e780710a7623cc3458a57086209841ab81cd125e24b449b8b7d171e3704837900520324d9c52d837709f644fc2c0858508560f44207814915a50dde4798b0d14c50986038853b06ee19dc52b8b1b14c6211c13093f309f610c41a685b128ee32ca58dc6ab11e50dde5308fcf11e601c4586853b14ae034c497892d171e1ac45d3853b08624d1427d8add0e7e3d3c1458376961b2c4c8c14af9882e24b2479cad111e52b561038cb295a301c4016477f96861dfc0624acb9ff624b456348f391e629824aec5e1141923ce52f85dd11e52416497889317f2206a479c8f300e2295c29d86f7125e24d4496893716fa2c1c5c78dc1178e41bc8029367013224145108cc50eaa4a541a88b0b085a284a482ca5d0a762e3c8028099086216c40628351069e51fc585842d145523ce2ee8a5d0a761e1c37b89371b824d9c4968b8f126a2c1c4978b7d05be2f1c837900511b702640628351069e2c2c5dc8a2c910f02649b48351069e2c2c5dc8a348f0f01c452b4777a8fe24b2358ca79284629aa240c8491ded10b6378903082231b4ca49407180e20cf447b811087ab27d45138a3d049e50b214ed29f0f290446038872d02221bac240411191ee1bac57c842d07aa0a7403886b10cfe31843bb86f10f0e427c221846f092a044425f81371c821894131831314c23ba453187eb942e3f4c520429d87aa1cb428c910d053a1e1498a813d221d0a76374829d1b710fb620c83ed0b4e03741bd43d580e20cf41ea80710e5a1bac3b8c8f70901059e8f181670f291206221848089ab1cb456a442d91ee10b457c43d591ee0f52252caa514460a4452643d58dd61cb42218071067a) (ReplayFast.packedGroup 6 0x28dc525908d1441036e7f184310d1624bc496893716fa2e9c4838ae9171e37045e3913f09f651d47798d210e761cfc316862f02522b9c01788bb116616c485b8c1d01b6356c8458ac122de06e433486168b932a7c51e8a510b62081c703905a884b01c49488a4500e228c48a586fb1236280a06cc4cf15f203644578a9281b32be42128a9115d224bc56340d3895601c405c80a505d2172439682cd01b238b46cc88af01a61e9c3c787910da61b6c33c8c4b1a6a170a625c0710e5a3ae427184d9021a312a457ca9b1472288c12188ae9b330b3414e80b90e5a2a4c3d3878f0f2219e46cc87c89c5b01c405282e9095602e42e480d9059a38b4212c68b084a13ec3458431125e24b449b8b7d174e2e3c6e088031a4246cc98b8cb90fd21cec7799475010228dc2ee8243040218c482e91370fe138b63458ac71c5a24ba06cc2cd053a02e4396899d152e2a7c06c8aa50f4e1e3c6dcc7910cf201446ccc10f157903662ee80d88b930b349488a31099e280c3d382470bca1e4437d86510b9133061268a0a915f13ec21886fb0f9624bc496893700162e9c5c78dc123664c5c39d8ef328ea28e41009029011218b4317905b115e1fc24aec2431efd1fb604082188f8f1fc467187d11d02029c1b3478795c61f44671882f036e0a34082827889bf1bec4978b7d1e4224dc6e090291a622b8c41b8ebd205a102c7824377a35e189c90742e994c23f3c3c3843105d202941bb42e985d21bc4052829d01721cb490182dd0f1e1f1c33c945485d301c405282e914ba295c2188a630b62296c5168a4109f6081c26f42e9945a02943c3826714b6298c52e85b109f62acc4da896b0df60ba4497820116fa2e9c39f873b1fe2393a384c72d1b320142355c10d27f1133e53c87ed1501036637b892f174e46cc6dc8a3c814b4c2c05c86ab01b23304551895d01b201c414e86ab0de219dc05c920319820b747d183eb07e22a8c53f8431152a1cb437386df0e1204342678ad71f361d8419591cd067629c411d834d0816026405240d98d560a7405c80d90de248ac52f40db925a2e3c2a48f352846103a06cc0b901b21aac038829d0e5a12ac2ee80db079a296c3c38431158e2b2c4978935125a2df44838def160e2f1c52e89b5148216c4329895f0eaa202410587d1000e2b8c456889b19d64f940db93cb26c613e467140db8d16036a46dc9cf0f29036e378868500a20b943ca40d980e20a7435582dd0d1602e49018685079a19442ee8ac7126a24b46f78b07171e433c3aa80d914ae26344b58a5d12be361446d9005194a49344ff40d9958e24d458385dd0d160a7405c92030d0a0fac1fa865105ba1bc454885b1271a32f411d826501b2036c1c085bd06f51aae3558a609f432acc7a7cd0f20b51aae7a786ab14bd3d3e7a78a5c983b0d4460e4db98dee24d46f78653219e10c42d8892d171e2c1c5a18755018a257c4978b7d178e36e2574c5b115d13d3e55986fb125e24d44968b7d1bde2c1c5c78f4f08622f1c7798fa1136a28b42ee895f0ca616c43aa80c5168636e60cd8b0b1b713e8e34280511e8b1cb47a24fa1946a287c2d88f7f8402416a7a7c07114624b145014f45821e0b8455e87949e6b24dc6e0892d171e152484b4ef3802a004489c4ead8c5607cc34c4e818ff22b8c0539166983b15148374b739126329a574ca49146a10c4a684acb802a00448fe477f86622ba214ec071005a0a722e4cb711ad514e65228a4914a2292c5268b0d175246ca14ec1cd017201c42558c1d053a19dca5784172482298220bcaa9153a29fc54a89d113362a8c56592672366189c2a28549128e1f6448588b32116322a14ec071183a02e439684ab0a721dfc14e867b24820d4c1e9ca6314b613eca6e8c3a853b12ac39680710172307429c877f01622dcc33f8353053a105c1e98a93149a28e48468a2287a71b4c0e68765158e24bc56e8431158e24b45c79019125e2df45e38ad9126a2c1c6f78ba70bba27145248a351e86081c13088930b660f4c2e48247140d0f4e80c865d07a60d448b3869d0bae029c0cc950a8b93081c8c882b311d5105e21881cd154a27544bd899d152e28f45638935125a37bc5c78c61199a151456085c9082d381e1238a0e9b6b47f42e7822c8b9315142ee85b30f9a029ca2d91fd0b9232925b9c72d00e202e460e8539016212ac3bf8431039a013c5b9865113b6221c6da8a93149a2a6c2d893e9144536d621885dd158e24bc49a8b7d174e37bc62d8a91275e292c7e583d11d1a3d0c7404c5b920e2e9c2d891b30c4e42dc74290451491221e54f8aa513aa25ec4ce8a9712be17745638935110e37bc58385450eaa32925b9c353053a1b4c57c8b73125e308e5638d2c96e710c456e8a491522308c51a4af9953e2a942d88af9158d1dfe53c8a81148a37fc4c889bd12de073453e87ed158e19fc4978353174e28c47f68c5b0a8a36d229cc071183a013c05c872d295e0b7c3bf867b01a61e5436986db16e634d42e18eb9078a14e269ac849021a2af25b9c04f1a6a13640868eb916e51dfe66b8071183a52bc16f8e07039a1bdc4978b7d174e38b43bf93f3153e2a6c39d873f07a218c43198ff11d0315242a294288eff1bdc4978ba716fa2f1c21882670efe273455293cf216e1cfc690873b1fe20844727c62d22dd1dfe21886f7125a2e3c49a8b070b62)) (q (ReplayFast.packedGroup 6 0x248c71586968b9317243abc0a50f522972384c6312125172626a85c9079a02943d487a500e212ac52b8a5f136a25ac31385b10bba194c563882d125e0d3c5d389071b5a3a1464584d70a0a140c1c781c11e3517260cd87088ad70b343c787570f21135626a856b00e202942b0872d0f92475c2e48a808f93066c26a856b014a158439687c91082014472e86db0d574c6426c86ab09b92106170810f157a533a3e4c0a50ac21cb453182cd0d421e3c3c880510eaf1b6c1f8931909b115ae0528561202e21048bb427d814a158439684cf0f1e144c7c383f109b24a0c36b827d1a3d1356052879b0f52298a1fcc203144d0ab62d880a50ac21cb414091cf0a22289426c8201070a20cc4848c8a837b02942b0872d1f0e133c0f4878e83371cb4052856107f215ac03882ad003602942b0819b037a2a6c9208a5c837b01c4052856107f20ab4058819b037a13549208a4d1a3634b226ac4170cf61e440f286c7084630ec51684310b6224bc49a892d216e2c1c5c782071486178c1a68de328b506f66ff8a7c833713541568071014a15841fc81cd0d16105c16a87910ca21d5c53d8975132e27245258a37040e1774563892f126a24b41308ba710fa2c1c56c8b8f1e86137c425819b037a0acc7ac475789aa0ab403885698bba189c68783d329de329a1e9ca451436452c5f288a0855b01c426a872d014a15841fc82df0f1e1e44378867b05020a2c1568a7f153a2a8c51d84311d0a16c449f880904022892156c3f9014a158416f87910e5a1e3c140828b0cf61bc436d84d500e20ab48e7851109b20edc1858eb509361d5c1e98a7d1472288c2b489f08eaf29ec51b8a2113de15a6100832487a7189c77483d2855b135416f872d05120a0409987370559135639680a50ac20fe426a8569155215ac3ab924114c51d5e0388af88ad7013c59183528ad302942b0856922ed13561fc80a50ac21cb416f878f0f221bc433d928f099f1b6c36980a50ac2144c71c43f980e202943cd87a90f4a0fe4267801b80362892267ca6314be297431384598bba52ac37b43f98e5a02941fc82e30f361ea4617880a87f302943d48a6100e202943d487a507f2105e52b8a2d0862297455d892f216e081c52043f985be02943cd87a926690f4e752828b09a90ba6a3f8b5a853b1bc4396856b1b01034e33d88f2814b01c401680a48173214c24340a580e2034c33b80a5017203661cc867d0e5a188a05cc07105d2034c052829d01721cb406c86f107a60b4c1bb87950ca20fe420b845909f61d5c02884fb0f9224bc37b8ac7156e21c426789f08f9313ec2188b7d174e2f1c2278dbd26aa2adc4d48987158e467c710893513be2c1c03e875515c51d5e0288b0d125e2df426789e30a73334c50a44cf84ae387a22cc7c9245e1bdc4978ba728d64864a3b8a1f0e720c9471089ec882f29440288aa5158e24bc5fc8a27040638844fa824f1ad90fe65408a4500a22ad437b892f17f2286c71089e9049e2cca1e9c0b9014a036437882e90e5a273c20b40d9853a0f4c1fc8071014a034c17483d3099e02e414e80b108b21cb41bb853909f603643ab9015125e2e9c6de8a128eaf0ddc8468ab709f610c437b8acb198624bc49a892d126e00345d38add160e2b645c78dc10e7e1b4c6309475094a1e547f68651033503661bb80b10e5a28ac5268b0d125e24d458380d90ca21e543698adc81b313ec2ee898b12d21d5406c8a148a7310c44b98995138a292451a87c9245e2a4c10381450dee24bc49a892d174e224c5838ad9171e16cc26f819b0cbe3a0226fcf4325c2467a267c0b9053a02c403884590e5a28f4028863f06ee137c3698e07099e19447538538899f2a5c5528ac7125a2e3c60e8ad9126a2c1c2ee8a51147a081c4bd89d50eaa133c8c84539954a2b1c4968ad90bba294451e82071b6a026405189f503024d240b844df8172294451e82070e5a1e5432884cf2642283a267caa5158e24d458385dd0eaa2a5c4968b8f183a37bc51e8a51133a25ec4ea82b11b9a3294666445992de26f44c88a79150229145188051028a0b5c1bb8ab514fa1bdc4978935125a2e9c5838ad9171e3fb40cd865d2799066e103875519363a04571819b0562029c11843d380e20ba406983d314ad105e3ca91070f1d0dde3d3937a85d3029417486411d610ba605280b92946034c038829d0e5a0ba405883770dce19043ab85c3067631ec3be8cd700e231e437380b114ae1cb432087570b860cec19586f119861394887803700a2042c09c923502e10dde05c86f10e5a236a174c0a50172034c03880b126161b9c32085c31a1e2acc19586fb125e2df45fc8a571a621394887828b25f105f60cc81b281b71bc416e845881b3090c26f40d3814a0a74069867d27a9034e05c829d1e8a503c02840a580e2034c33b80d305d2029414e80b900e212ac16680d9116e1e9c6dc40d995522a7453f8a951546499c20b91b30082251c485837681a70ba405280b90e5a034c58a87a701b2308c03880b90e5a2c543d385390956133c21882d30de21e54328892f126a24b45d38b0701b605f49f992d482fb316c0be40db895601c405c872d162a1e9c26782d30de21e543288a9f154a221c2ee924d141d036617480d301721cb458a87a705a61bc43ca91e305a61bc489540d381a6029403884ab01b210942e480db1522) (q (ReplayFast.packedGroup 6 0x4ec0c747458e8a1bda5c2c6e1170918d65d586f8899f270403889d8800b2e9c5be843322321cec22681c902520ecc67187d7005e204444d890f0c6a0014045821119ae133c4494005800a0cd231acb7d086611341d98891065a18d466b808b00d2019c449860323f1335e5be843715c50f66002806723f2030c1ec8390999b151c29e8a3f00e228ca661c72f2875329e35d893a994b196c2ef8c4b0a8e1b2c4354c9d8b7a4f4a647c16d01e1316e2f88f68989746dc6244c3b891e3c5a617c1b904e9308e5568541151930767698aac97d710c453c4be58a8e303c59f906e978315448374b8da73e01c457c4b5b855e0a04591cec514812c36278926e95f310c472c4ae994c613c452b4ad193c627f4942822e808f011c0664abb955a54143b447958ca2194c3ca872b153d2ad685d8a4092732f0414149238e52148c96c48f38e6a3272472ca350a8228ca46ece3d1481236e5248a431ad229320c8c0a3228103be24b80f301de218409d8190916f182c3ae48afa2662a3a443c5e1147e066411f820113b2267c39d8ae5128a21bc46e8851947e21060cc8e048e5b0abc13f46bb913a1aae5c791328d431b642de86e5091e1c5c342c7bb14c917263238ef68adf1ee45f544ed89da4af22b5ca931b562a622b4ccb1151a2a5c2738a8089ab1ca426a45618e521b843d684d58c161d62267c5b50c6911ae0b68372882f2a0c9cf845088271b9c01b8ad71c950f4e5408a8d09ce31621b9c56f00e215d206ac07101a90d4e218844f1962139c54642f5849e081403d821885cf1d641e185ae855b0fac1fb85ac853b17d424990a484fb0a6c2e1804f03ce09f435f429b8b863abc364827d86e63e72137c5791dce3de2134c433151d06f62de871c83373b0c5d993c481b701c452340d9948e228450e40b18f624652052c72708d501de0a58149045501c656880b101b201dc038801b2a3e02c203bc0b10e5a496c05880db00ee02942b082e70e5a01447fa912880ef02c403b872d29ce297a03bc72d0162036c038819b04fa1b6c0528561037a09bc03b82e704d109f63968071014a06f40cd826f00ee524c46d426f9632221a0ded4af115d066e05285610e5a133c0de878f00a202942898f87110a40d495140db8162036405287a90f4a036c52f40fb8406288a06dc0b103361cb4052856104de1e6c06d80710f52298c52089b514ae26344b580510bba48dc5638651125e24d44968ba7160e137c3aa80fb0d9a48f207dc07114ae2b1c4968b8f125e2e9c052898d136a17ec2bc876509564c1450b8cb9174e3d0c5be8431178e03ec26f426f8cfe0d4a06dd4af01b5066e05287a90f4a02c452f8071014a1ea43cd951f00ef298c03b8a2c81f72394425882b10fa224c2d98ae3270643dc84880fb0d7501de52089b514ae26344b58431040e1774563892f125a24e45d3889315b22e3c7a184df0e1216cc57180a723fa01dc8b38568816302942b0826f03360a6c13e8aa30cf252743c8829d0162323c651429d8536066c137827d0d562a8a13ec26f053601c405285610e5a09f43ab801a84fb09bc51d807104de29fc218819b05362a74345827d1552189c32985b1014a158414e8a4f040e20cc66c8909128a1394209841720e90a76038826f14fe10c40cd829b153a1a2c13e8aa90c4e02942b0872d14c20b343c786db055909f6052856104fa45da0ddc8510375066e137819b00a20a6c420807100350a6e13780a50f522982137c29b014a15842e4829d01620f3426a80710e5a09bc53d8a4b05ea463c51b83d3040e10c44e4899712ea2a6c2ee8ac7125e24b449c8ba711262b6426f8f430e1216cc57180a723fa01dc2b4c5cd24a608c2137c29b014a15842e4829d01620bd413783d38cf2323c3c8426f814a1cb42b082f5231e135414d83d3086215a45158a39264e194c563892f174e241c13790b68ad31354038829b05ea0f4c052872d0ac2463c2b582430ad2288a2b5c5b1014a1cb42b0918f1e9d0f4e052872d0ac2463c0388a7d0c4e0f4a17ac29b014a15842e4829d00e21cb417a86f10f164c6420bc3eb07e2013405285610e5a4a0c5c685aa85eb52f420b429d853617240cd82f500a20a7451b856b048e28222b5c051014a292c14e8a5d29361a143288a37040e158450481990bca1be449a892d160e2b64a20822d23a650fa17ac29b0336172417a442593c641ac50a42f58e5a01c40528561110e0bd436d80510ad6109416b86a1030a526c2d88f4f047a0c5c35794f48ad715ac52b42f58f1622dc342878f11b610c40288a41145a058410385b120b642dc8f7892f18ea0bd246dd12900a122de028912914ad221e14e80508ad716c47d0429b8b9221040cd80a50ac21cb414d805114ba0b342b5878e8d5739742b5c6db014a158439686aa8537066c26a85c9053602942b0872d116e221c2b58a5e916f066c2e488af90820142443c0a50ac21cb420d8e5d0db64c642d584d909ba04bc9fc48718c5a18bc3f84413814a1584396841285371cb405285610eae2104133807100a215ac3138a57136a25ac51684310ca62b1c4978ba7120e42dc6d68e850e12135c100812d03820a6a3abc6f105ba1e3a2e4c5c90ead09be26b826f1d0917262e480a50f521e9452f8871128a2f8c37b85eb13fd21c626a80a50f4a1ea452f8627295120b60f887f88f93) (ReplayFast.packedGroup 6 0x7940fe49218e4a19045a38fad028200da440c725162e35d23bcc855110102e605c88348d431b9424787b71c2d11a65568a99151e30747348d891fb108568e9906514ea294c10185fb0dca111c70b8a11042a1894a15863b1d1e2ab45538921052222842f6832b128a218c6fe846908e62fcc54c87c3081613245df89f688d301e404893d7042d085637285c3067e08545568725241614643bc4215888e08544fb84c914c9085652982910dca28448e9820304960854826886309ca2514239873d0dca170c63f86a108d2482a8e9ca5308861b7436d82030dc628448e98aad0522482c312923f128a218c10a823d04961c7424b89f6a47f1cf4556520b8b8618848bc83f10c39474e36e86410b8618848bc83f12391429e37180631b1e110c853863b154e189450882670e6e299412c91d3091e124c443ca99183a29d42058886a14f170c915917923192e46099943888db1afc20d91790c3d01fe03f840488d311a423684610956189485387310af20ed4272844713b225f419f920b0d0204645c888e10ac618cca338aa6a14f15e41da844713b225f4550862f11c204648834c7f8e72139439b8c1d18fe384e39a92ce98ff1894230846d08d201e491f9135248a384c098813d0122429c63f89f70406085c42f8bf915b22e3c4978ccb15561b7c29d8a9913b225f43778575147e05140518d431c0a0b1419994c4a48b16f42368469047a384c04889f7049e09045559517147d48fe923833f0d01384e230846d08d2482a63fca531c26513c9234afb8dd2464a413cc89151e10cc3d786e7104e2a6446890b903de13545508a7514a62bec2ed85f1154e0d342be8a2895f72d7ca898a2918fe27dc04393de904f2bec1528827244f17d4209482794ea2bec1508a531452080c6448a8f0a7a139c21991331196224485b84bb104e2a8257dcc89151e14f422387af168e2a8457d8a75142216c4899834d0bce233c96e8b07019e3c5451f4afb99122a3c29e84e70866111c3d786e70bea2bec5af8a110db228fc7d58aa7258a24044299227247b09743fb4afb8bea54a45af8afb145148ee2468b8ca46f27c451c80a3204d48d65bb86f8a4571b74907c61d07e21882904c61d0c460ef41cd51ef8906121c29e891ea3a7385c38e82f9060a3aea8dbc73305b20a22712c091028211ca264ca83092e1b94a898f6904ba2a64553871d1c0e2a0c24b86e514ea1b6c2648e2509ca46a623980912415132636d84970dca0d342ef840b1bfa31141b29151065613245474e25950629d448b8e25154223c42bc8fd91ad22a3c29d91f5259d2e1612e8b84a34300b4137c26f09ce2a3a6dbcdb72265467e37087ad0932385a5a0d2dd090a4cdc5a0518391222dd484d517d8cb645fa768ca1f1da227b2871c9e121c627ba8bbca391536438e10090e2a2a7508c50c514b8a82365289cc283026a00da89bc201271523ce28788f28b4715342d14bff97fe4012897cc451c2a2be4358835326d534ce6998e46a24310cc889844d196e021403e9120a25719c415b876aa2231ef4a584faf8b663eba0afd15b015e057c0a1510797e6482a87fc9f70caa27ba7d9cfb3154d43e62a08a789a27444c2788d12a17f28cc2738a34a16319545515099906e05ea732caab13e62a2c51d8a4f0aa210e4732509785163a8a849d1cf05960c5257dcb8d159e2bec913508d950613c4547508b94fe13c454550758b5616a421184a69fef43cc7fb8ac0a0e71ed462e831288e311c436b8478a0a72aa46828aaaa08b1e8c5af494396c6250a81ac93f16ea455a818c48d17bd3c7e2a08e931fd23c7a813d145167e4532811cf7516122dea80eca6500e2296280bc60309753fd600880131c0a26227f8c5230eb93fa63b481e10ed93f7627882af02a20c4c25e828b10aa252488c4ae5881613ac5724fd7887238ba7e5c6ed22521e84a498af580a2159457a4fa3945e00b45198e3d147d3e8621985511edd135639484d515ae14a4151875c9f3b1544a294f9ba2fe28fa7c6c6410e4a470c2e18f87878a31ea6dfcdbf14f93dfe651878d07ee1e3a7acc1170326050a7a7ca7714fa28c4733865b1c953d16316873a9e6b10ac2264f2d80324882790c19924c92dee123819916f53c6e616866f07ba175a769c6cd040a1f444d387fd0ce2174a762c6cf0d9617946b5876726410ac6123892d15b2066477282b10566081c5c78b39264a246a00ec92d15b206641238935160e17942e986cd045a08a40aa85b30bae2e3c3ef8dcd0146029c4d78ae3003a38ea72cce5909a93b0e5c78ad91602028c3678209135e121a75ecacd0ec13ad62e38eb18e161612753c72317593a0659c85dd087232ec1a68d870aa6366272ecd871a8e494272ccaf3116d393e395878a8353080c21c8101013a01ec0d487ff10cd228e45185d69c9745342a88f8c9c7b10e42a8886a9c7338545d84e2d85a608ca715c199047e08040518f2d1abe381270fc6e5092615ba5c0c499170102f629180bc9c0f0a7460a4b818bee2e026ffc091031203aa494c41d1251378e374852308e52de62468b789b732ddc78e4db5887616d44494d99814e2c2c2eb865f158536060a08536877f0efc1e285aa9a6b2a0c27d8aac9a5b07f41874d2380420e0a68fc65b1a462b1a68dc6ef2a2606349db84d3009a512266bcd7b009a3b845d5c5a50b5a)))) (q (q (ReplayFast.packedGroup 6 0x202e16e878d23c6202c14482a302254a8e37092a2a55327e44df8a20a5471eb426a4bbf942e08045df527d8af200a49679507148649f452352978536297a5dfc9ff137e2972575d43915d63aea3bfc1f10efe2efa8eec75d23ba1d6287dc2b521f5417e1c28620831f063c0b0c16120bd4a064f28a17049627fa0c7d05f06b6063a6c4cd892231497e52b8cd113c944e689c8a908d1b295c4f28a170d1a2962914ca35140e2a44a008a9283ff07fc0f552258cfa4f4289cd13914f547fe9c489eea39729f45018a7b137e28c28e3d36f142d46fe2a08e62a2bb1ca48e5513993de2a1c5d88a20a1f3291c52289e317622852839c38b238d0dd614d86e1091e0dd438d4fdda6963dba7e0ca050aa22842778cef109753e1e87c8a769cf729a42198a669bf71b3c365843914d228144f58ce5146536ee21c8a329a8b10e45474cd5a6822a0a642c04d00961a22069cfc1190a034c9144ca994124a045004c85a2ba2cf48a14425945610945224c418f1a05bc6ac4b9f85ae0c525c1ca53040628a2134c26915051eae15a92c888c73354251429b8c8e17c43d586e10b86118c36c829b0e2d118e7c391c285372e7c14d86e10be2191c2e1832b0f5635147c686d90e461ca438c823d03f6096412e83011a1e1d7c27284631dce2be46208c8511f22e0c2d88a20990b2914518929119ed31064f489ef0b6223e25cfc29b0dc217c432385c30f56123c30587590ebe1b6438c830124be4c8a14dc6470be21b843d586c90b86326463d86d90e2e0a6c247925e96371cbc37687a31cf50d6e82f8035027636ea184c5f32a390b460fc82d5062d010e16889f9049e090c7758ee9047a0d6c1848a05008627f401486f105a6281c58d8a0f18f21c8c9514b1b887214f42758b9f1b7a251449f8c451106450462084bc80870c2450282d1140e27e412782431dd63ba411e89a5130a099c163853d08722b4c50784eb103a232c47789512282161404c8043046e1bc4508481d974e224439f83df897a0a2c07a827e86130b440388ee91dd600a44fe82c70e6a0a0465482d1140e01c45088eeb13f200a44fe824f0a8e0d6c12186f505160a7c8e782a1141e2c6c1ef881d0e7a251449f894917c62dd46e086f71a2a16242ed865107f6212436183090d7d2076312881d077220f637580d50b85207631284430e6a01c426c84050aea0fa419f83ca87bf27e4127824305a2281c0388a111dd600a44fe82a1141e473c1d0854712c626944c2804312a625446228ba71d360f7c67187d7107605e40a48c8487bf0a2c39e86251dda46fc50440438a8e34546078fe922620afc446881d107a010c0bc83df1c6631147e14b1b8a8e26944c28a03071213ec39f8945127e2c6c4a44ca985a2281c0388a111dd627e401489fd049e151c12189a5130a13945898a0f19520a2c8e7873f0a2e251449f894914060e2458dce15188a2dd45e88dc1086e40147f48b1b0b0932a677582d100e200a44fe8dfb1dd10f261e48c732271300e0ed8c0318790d6e1688a07047a3ba477589f9049e27741ad80711422151c68f8a0a86b7281c50289f906b6282c3478ca9141e3d8c01489fd054226da7b1c79d0de21c8c63c8e211a9349443c64ca9928a13ac39f8dbd051626dc4fe42d193f2093c1218eeb1dd208f416887b50f7a1ea45078a0b06b6284401e89fd136e0a2c14f91cf1952281469bc5511a3d32a65058ca914120e5c74793d8995317746548e84936f08d436c828085a327740c689f905a20d6c18b831303da0d6c81b89b71a9228424dbc28b06b6282c01e89fd0542283c5e285dd0cb64a5c504435b85a60b1c508803d13f90b464ee835b17e627740c6835b0c16492450182d100a226dc04c860b141e4c645028d3706260a2c0a0911905562514622914d200a284429d8679240534de15782d3204e28424dbc9dd031a0d6c27289f9141e26dc18982af05a60b1c50889fd263236f4502893f16ea45124dbc9dd06b605041458a0f13ba06344fc89a5130a4c641558a0523fe10cc88c86f1127e28445ba89b70aa23f748a242d193ba0d6c0c689f9134a26140a282d1015a4aa41898a0f05160504155931923fe281437889b714210d6e0c6924913f234dc1ad805105a248924dbc551087213c488c8945127e38546228b7517a210dc8028fe919210d6e507818d12c6269420d929f0b5e16ac50084910a76157c2b283891406281450884f106b623644a28953097a12ec39f873b228a3fa41d48151136d0d6e70a8c4517c611345e0835b0ded34de0c692492552014420d85af0b56124429d856507de0fdc1c48a11256e0c4c83982a10c9627f469b82031ec54ade32382f18ebe0bc4a1052a9831a0b4483985270842192c2d58da10eb21b64710524983f24922919c6f1162a44a491952a3a24a19e42358236a53f063424d85ae9ac3148c6b04ebd8e4a3af23bcc27b0ef2130294ac245251f0664655528d8f6a1d7a77dcefb0a8e01c45144921814609146a18d5f1ec915c62b88d1c9103220449052838a7a3de28ced19d097949f62a08f76a4cf467425d4fad82de0dca7c4cfad1f121d6a8eac5411a5507ee14d827d03f52cf62b291d48197092c06580c902ea2cf2932c72311a14986391879724b750743c691e324a30fdc1b952458aa21dca91fc6ed0f421c5a8e9cd5f03214196189831918ff) (ReplayFast.packedGroup 6 0x1fae77587ea8c13012c0578609059e4a043f5460983d608cc0f6823d0df63a944978935094a17746f786990cb61824529492b93be00f44f146918862319437d4095812a1b8c3218681187600b204ac095088600b204ac6e326321cc474784dd0a762ad4016948918763a3c09b807926324e4425f80710c86190431d8625012a3ca42478c9d084e16bc3dd86911256285a55ac6e31b9524ae9ce8b2317ca254c55a886f26511a4610a8a28897f3a3c0868691005a1b8c8a59489187612fca274691a06e3a3c08680710c761a442b1855f00a234448db828b12562a9c5558a29147e428c8b5492ba06e3a3c08686431a22473c320853b238e298a348d0370a76190c312903d22961a4454a8a7f1b2624fc5ba807115561db4157946114c11a468a5903d00e2190431d90370a763a3c3128691202a24ac5538a991a6a1d14851c5eb1421405608690a28d233a3c08682af257618ec74790370a7601c481e914b24f2189439e8945127e25245f18b751b8240545118a29143e13ec37b86910ed1405631d86431d1e40dc29d8071207a452c93c8625202a2b1c55350158e7a24fc5ba8769202a1be48d1922ea02b090c806946f20291a463488580a4f3043403891c7150549d6a1c92151d7d471e398862505120a1c157828b1255452e81b8e8f021a1cc48a5503d8c823a3c321903ca29723dc7548fad0511428e145944ea07b0434a2791cf14c540de747810d289e1cc432090a3005a190c8e7828b0c4a4c0c5318ea514c13fae2188bd09bb310c46ec86fa9ec7063424d85a69e2b0b1c5694f098af214f496592789a970b4c7b143d1925a0f445ba8fe89683091c49a892d003a2c1c56c8b8f215a3c5405486cb0d9a383c6678e950ff906f653781231546282c2f78579016e27344cc897724e606f2595d037062d2abe04c8e2c87ff049409685848697193419f852b079506f637b892d171e44cc5448071154e49e42f185791976051c24486cb087a0d2c37b8935125a2c1c5ba85d5255e3fa458581551921048e05b8123037a2cac24e8a9314be282c6468a7d14de00b454484e7069a45444658b7d1a620cc41968c4511e2233c58388910a7a302c21989cd133225dc06184bb023a019c57187d1106e22b41ff8f09072205440a780ff0bf6352c5268b410ca22c6a1ffc03f07fe2aba784c8910866030c25d80670fa2269c45687fd0bae19a41c84b2b9656471c7848feb011d3c260de802d1512452c5538b2b0dc229f4219812314de176c81e86d9095e154475988cb188a22444a992751e12139425d83851ae949d69dd8aa6a07b2cac370903ca2972cac37086ed0f2e40f638d825d252d0896366834d0866232c47d94231672121c62485d50aa601bc11281df19212cae8a586e3207a2cac52f503d837a048c537802d151202dc549903d2265452e55281bd005a2a2453e812314de02dc55384f1139a26644bb834d0aa22f046058005119506f60de8a5e9fe729bc622913296bb0d3421c85b1216e2d72647c5a90b5e159421341bd991e125c372825d037a3fcc5528ffd154e323c511914b1472048c53786d925aa544c549833f25b22a2421c84eb226643ec4658c4524ea293296ccc8f092e0cfc36d86e5006e024428d8472a5ab16f46475275a39e22444a9909a89a709742694ff39ffa2a9c12e8497024629bc3d78fbd1fe6023c54d8a8921cf176c84b4c8f892e048c5378c8d191e2a94a398a8914be3ff43d78fbd154e2a6c84bc34d1f3b10e468dc5b11f39323e09189252296125c64780791a35323e8a58123124a125c6478d1b9fd6439a647c09125b2425a269c18d09a6323c68d50978dca125c96a914b1472288c5538a5f1e561b6c23784e50db2282c11f8123124a32341008a6f275249d461884d3212e346a96ac123124a32348a5849714de4b54388870325b2439c03c809124ea2bb452f527594722a9c9d48a0b0332288c93c834d24ea1ccc7478b310c3a1b2c32888a2a5ab4b5496ccffd14bd4b560918c8d2296125c3728a5f04ba1eec38e92790db649d49f885c2a59701c4544514b8dde096c8a58aa714be46649d4514b84b6125c3728e0314bd3e667cc89529e4f1ccc6e5435389d6452a091ca5f04ba048c5448e070059048e52f825d0fee297c12e849f016e011451c8a230dc6380c5538201095626644bb87af0f762a94549854109d617d47038a7d1e4e4a4c56e80a91e3223bc62985851d620d4c7f481229e4f2a4c53e8f27207b40f446552c989d61f6a95fc4bd0976047418e8adea38f1ebc52f4eb18a8e22fc5be8e1516ea2f444778e331c623fa4758510d87de3afa81eca7d15122a9454984eb139a26644bb8b7d000a0d4a7f5c25d14bd3e7e01686e508863fac38e4cf5a07a2a62666c6e518764f4c28787b721fa4bd438b40a5954202945534be5a38e28b25eccccd146925369e9850f292922165ba88dc80eb01d401645758af233d45f240a5929a29d203ac0751fe61eb43d7829b00e2297c52e8a6514b615d40528bd909263e7c68e45759fe6110c39386e128e61c1436f40758e4e4af43d6851908861b8403892c9092e4afc886807521fa3aa42ba8885097e09fa95fc7270a324afa964c7270a32110c370846f257f491c086833f15ae4734a0a52bd9fe600b28e9c9ef23a64b2a95dc28b04fd1d2e3cb8053059a1d2a95bcbb722b9)) (q (ReplayFast.packedGroup 6 0x45e3958e1a8183030400d872b0dda03de37191aa81df111402440c181ee0304371801b1d1e190431d862506b603bc24b815f0326045c38a9186822f0304371801b1d1e190c320863b0c4a4114940811708f1064e33e89cf055241140c9847885531bb438a823482bf1cac3768e5681df1cac37686e30dbe18ec06086410dc603dc46d835b0dda006c747862501de16dc22e84610e3a096c23c819326be0aa40af823b05ca3d62077c6e301ee236c1ad892501823a3c1f4809104b603ba1f4c0f706b616e41f448db8f4606ba0c9c67f0cfa273c02888db14b64f04940819291b70424a1c43e98c76030439586ed0dc6006c74786430c8218948228717250211e408b867f0cfa1df4028823b23364f0452d81938326288c50e89f913be329c50c41938e7a251443188c31481045e3958623073601341f7819324060aa408b83e909ca050c03c874109d6287c85d8a488e83287485d8a4688f32a945468a0f152e29cc65389f487d30fa44778ba70e810fa65318a17209a291c524853d11b50d6e022816b8bea124c19e816380420dfa07bc0c10e561bb4371801b1d1e190c31d81630f4605ac2fa8e0709260cf412f809108f231cc09a944f07d20de407b835507ea188a0b5c6411d1e006c06081630f460d6c04889250c4a37ac735809924b205ac1548f2902862514272874194c64f043a0416ba4b202d40b594389e53311452d914114b137ae3208e8f003603040b187a30c4a04e4097944f14c64f0439e8945188a295452d913314b10d6e52a8a1713ca27fc7158a2c82c7030439586ed00363a3c320863b0c4a2d144928c8d06b650743c6853b0ca219f4928846b02d2058c6f58e6b27c60a247a38dfb1e513d1e50c89e7148628bc5008291047e0664838873c9e530d347fd88a31226342c8554e6b8122125c0754deb951a28f45078a73069a066421c88a286b71bb4395835b29260b5c028867d0f160fbc3114c65a6e6121465d80a313cd0d6e3768b4506b6030400d86410c4a298c6f593c10e7a37ec63289449bd71cac37692b30cfa44343c5435b8dda1b8c24b85b90e2d030639586ed1d1e190c31d87a11f96303457a835b018214942478b4504be36ce0c48c8e95eb1cac58c82e515e90d6e6488c0d0e563f2c3d086ed00363a3c321863b1efe36cc24e823906b61e241cd86229b673034157872b1f961e8437690e10eca2e34214c499085134460a1925901d1324639586ed0f42303417082df15e931966228a5b14aa0d348f74c0d8f421cac376941d0f1a19fc59e442993ca27fc5168c0d14a90fa621483e91946483262bc65b0ed625445d38a6314b2391c52b4be5941e280c7238a048fbb1f745534bc9940e15045024acb9dce49da55acaad14a2283c4fa933d147a081ca829294929715a47738af9116a4e746bf8cd4916b4abc2b48c568fd71bbc09187dda46e2a222d1cd35153115ee1258a0c897f13ec66841eba5c611640f58029145511665298a8313ee2844514824b010e42ea0f5c029263624ac50a8d93128a218c89b407f9e9227f200dc0710c8218ec00d84bf1d1e190c312807f03d6541c08c862508b215ec5148a27143e168c50a457b958e24dc5f8892d16ea24d46f7892f174e1774a368aad133a2a5c5288a812a0a431c748869713ea080c12790af064a0a3476e44598c4a1774971845914a62a6469a8a2905221d1222cd2e30bba1bd43df862508b21a3c157857b047a00a4960931a8d1f196c3b586198d1e254a2bdc625030e2cec18981ed05163ee20f5c6eb11ee07ac2bd807125c515ee37580710c32294c50a8a490cb617743ee89e3291e332c4668fa9125e15ec6d947dd80e202447b981ce8c3301c430c8a29143e168e4c3896513522b1c68f892f125a152c5d38b75218e168a30cc7dd114107ae5528a4d144622844a28be3199627c40488f731a4e1bda03fc0710c76006c25f807f154e29340018a2280ff01fc038863b097e00b4973407f80e2190431d801b097e1cc431288f725ce01c496784431e5201c40f5807f039d182655681eb952e49eca828a731ef63d1c6f541cf94a6290c6528a4880ff196c2218f2900fe25444aa8ba71bde228490c91b1143101fe2218769158a2ad45ec401ba632006c221939100fe0144375873103d61b7a03fd3190e6201fa00dc0710c7612fca838095097e073c00d450ba18e07c473541cf8c8212fc74784ab0c4a177428581cf15962642285c07114a62ab430486f6839f17742bc81190c4a196c3ee87eb13aa2944540931d0dee314c68f892f126a24b430c855b16fa37bc5ba8b8f116a1a5c8638ac5205a1f6428588bd1a42073c513840d010232446c347eb8cb6177408c86250e7a1fac4b489b1148a1bdc3848935125a347c6f78b750d2e1a648d2876a8fd7189439d8f4311421fac2818a1a8fd7196c2ee81190c4a252c3f590cf16de1bda4a5c96f178e2f2437b47eb95ce1bdc30cc935125a37bc5ba8697218e1da4190876a8c1324bc5d388a1145107ae04a807101aa190431d9319097e1cc474786250da61b6c37985bf25c64b9c0f586510c3207a40f384d909c2541c29d8133025e1fac18a9127158e177468f8595004224b44a58ffa83d701c430494892636541c3f582cf04ae07ac11981ed01322b1c2ee8935125a47f46f78b8f069a1a7c34c900507f6196c29d8f6314e9) (q (ReplayFast.packedGroup 6 0x17744ea899d12f624d44968b07171e3a042d994c6845302640c48aa50bba27544ce897b08f2283c29780ed047a095c37c8a3d144e24b405481990402007456c82290562313a297ca0f154a1774513824d0df224d44968def16ea04fc8be8aad0f524a7c1fd84190d3e18fc0f6917088f3062455285dd14e60d344ea899d12f6283c49280f1047a095c37c8b4114790ff6320863b154a2aa42ee83fd0922126c5408a73069a47f222ccb1924650ff674781890c8218ec5528aa90bba006c54683fd08d22a0422c86f7125a2dd45c7917d200a2ab429d87a91e4a16a420c8c730c7e0c4a234c0910a4a118619e847088b308f412b86f9147a289c507892d0402066483443fd88722aa45398d8710a624dc5638aa487d315446ca43e59e9e2a0a1adca27150228f44eb89f485532a3429e8a96842b308c55d41eb89d6298a097ca89151e32945344107954a2ab45468e3d14e5030608381af06b607ac3208a630c76190c747801b0182041c0d78215025e07ac0c9862505521544182ca1d007a291a154d3c111164eea097c48f0a4a04bc15485a7084e0f941f58ebe85531ccc154813302120a042bb921522190aa6a1c927507de488a097c139025e513a10ac1eb0c76190406081070dde06bc0c986250f862d146468a5f201a295473f8a5a83d718ec32180c1020e06bc0c9812102c607ac01481cf275106be08386410182190c31d81af25c6298c0f5c259058e473c4db41af8326041c320801b0c8618ec31281af1446287482489f9143613c4723926f0bc2251c49f82af1bde2dd434c8769142e07b42a082591a7e2cea0d7c193020e030400d863b0c4a06bc02281eb042a27c41548a88842b1b8c00d86410c76189401e8215085e10cc7938a46842b196c022821504b2279452c82a9810e34ca10ac5f50dde1b8c6aa8ee70ad235fc3b441eb820e06bc02286ef0182190c31d931b0e66295c12c84cb22b630420d7c193020e006c0608e8f0c8618ec3128c8d035e29f498d8a7714ce196c5728a5714f209643dd818b239e41920d7c63b191a064c0838641003603043718e8f0c4a06bc0f582151c8e24fc5ba917d04df048c4f8421593d6127483e8a5883d7189400d81070dde1b8c0438d33140a092c3a08733235506be2b4873b128a251c70a8def035e021c88981eb151106be2b481af0e7507ae22c8a84835f15a408c89491b8224fc5ba8945188a4abc77386b11de61da40f083e90b8e41e43854193820e190400d80c10dc618ec3128aa7155a28a45478193035e2a0c27881eb0e76251470a9113010e27dc24e8aca83d729d455381eb04de2a620f5d07d14c906be514819314ea190431d801b0dc618940f58215035e299210ac6250c76190400d8aa70d0a11a20f5caa7091e11a20c9c01b151e190455686250bea064c7038493214e08520c9caad150613c40228c19159d041e320801b018218ec312819303d60c1415481630a5e189431d801b0c8203040c981eb060a0aa445a85f50dc61eec24c951320861c5c11e829d0fd611840838a3308f228c2083c20107fa041a23cc4f10cb649ba083c10714090ff68a2895312a221bc5d38e4729d10c160f581930182190400d8e8f0c8618ec312830508f20aa41fe852f94522a3c5088a3f150613c4100823f0e7630ac57f43fd855211e41fe8461943a41245868a1a87fb0aa41fe865b02461f721fec4790f761dac937895312a213944378ba708c22f9424e87dd277e3c847d1430583d60304320863b060a0aa65568a27147a283ca8282a8860b0304320863b191a07ac00d862500520c141fe876d12a625444aa886f174e37bc2978a1f146a281c1008f5a8a5f39a454484599f4a29a21fec01b1dcd0fa649f894916ea37042c2856a860b0fa455641eb83d616dc15781930182006c320863b0c4a0c1466a8ab5110a11620f5c63b03d6323449285b7055e064c060801b1d1e190c32086250246061c12e852f0e1e1c5459d831303da0a2c09e83fd259e3ee497147158f7615a4014927d14911c3e12e91cf20ca1c0c387827f0d024222297c19304ba3a3c0c381eb124a16dc15786410036030437186430c76544c29785691dce2be438a8733239e344473682848e2b335496792e31afe4e720f5c5b7055e064c06086e30036190431d86250bea0c140f59513259e252c97141eb8dc6064c15785f5060a16dc060801b0c8218ec31281eb09321c520f5c5f50b6e0abc0c980c10dc6006c320863b0c4a07ac1828cd50e2a1eec0478063267a221668793e7125628545158a470ecf13c469e47158e2a4b3a182c6430a1107ae2fa86e30c8218ec3128c130e2e0c143dd80291d7607ac524471592962ad22dbc1930b6e058e2fa829d09260cf4a9481628b6f064c060864100363a3c08c86430c76189464684790b6e4b3c9f588d7128e24fc6f78b75273a23940ac876717920ad47d9835f12d2262c8058a488b6f190c0c982af0a13473c75d44798f7614942478461831614221f4caa71452221c50841938182299431d801b0326323452f8a590cb627fc5168a55033245fc1a68da88553080411f928e832718ec52f863b0c82030474786250552064c1f48733055e2e445ad43e98c4a190400d8c5714c9064e0c9950685530cf4371829d1c0e2d14249825f18e21f0a0c9ca6514c64f0439e893f0cb622120afd4b900a1) (ReplayFast.packedGroup 6 0x383e27b8e989bd72fcc66d4de388724172699c41b1a652eee1008bbb20d5376e3d2872f04422cf43c54da9830a1ef43578421212536665b18d149ac71bec69fcb7722fd34ce3d391da9a231b04757868899ab42dc4654c719ac62fda62bcb3f1a29011e00c8046984717fc25d4c198936462a604c55b1c452f3e59e879097971b6c3699262973f06145cf4bc1a4aa4ce459e4ba9985a19bc88240bd8f6202f25d1c72517592e1637b8ba919712cee121820121652b468ec878a93170fbc7d64885893a39da0cdc6e5091e2e8a0b1c559179d036e37180db148a00b452381630bea066c27884e714a229243d68f8d093207bc91f8a4b0e2e294c2d886ef1646343c78046778bc22bfc3668d6a8337066c520453999a62bdc8be419b8a72066c34581630bea036c0168a450dc619dc24c81ef247e41f4528888514a519de29c80db005a292433b823d04b228ac68790f913fa22fc56c8c228cef036c522853913c629240cd81630bea00b452386e30066294c7738c0922f914e60b185f51482544c33b8a488337058c06d802d148e29143718a4d05362cec52884f10a7201143f390c50336294a29cc539019e290229cca2b01b629144f1802d148e0a6c52884f10dc6058c59d8ed514290ac69268c1882c7058c52041cf89ce4a0a0b1ca4301b629140168a470866058c526829b0be2033c5288a2b09e2073ca89931313c60d3424388cb16fa14e20e7c0db149219dc2518a490cee058c52680cf0be21b8c71390c882c7036c37182b1149219dc0e784a311b6058a158c6e30f760ac40b1825d093a2e1438d41639456036c522802d148e10cc0b142b194860d3406d8a45005a291c21986ef04b2262c5e084870562294a4c5c7bb1486177c34580db005a291c4678c45160e254c7c08af522fa294a0b1ca4313c627f400c834d0bbe26c44c58199048a4c4c8568cf115a2207c46790ef189e2f2a06dc9fd02c629040908259019e29247038a4d0cee278c06d8a42985f17d41294af58dde2bd46064c018dc6300206dc1cf194e036a0b1ca4102c630bc5248c57149a31c40e74c2f93fa28ac50a8a4119aa278c3dd8c2e99ab125c12e86771c0e292449284d315d931c64fe8a2b142a08fc6878071148e31c43cb87a30f42294452493c1259131c66388ffd148131c65a28a4313fa28ac50a8e2b13c5315e50a85f113fa28ac3718a410f7230ac4f18c2f9c56290c5a2c29d168930ae24b8f688ef713ac3bd4c2383324c4c116477b8a7a1dec8994c19869a10e444f88cb090e2ce4050922097cb123c8628f2b170b2494269488b893e2e1233bc25d0af21bd4371888b053617c48628a511ed200cc52184970cee3b9c522942315ba232a445ca4d17ca29140168a4709ce222c52986ed2a524a0c521488b948e139c12e865b0a823ddc3b48a4312a625443fb8e15174e22443d7888b14a12f96526825d1ffa381c0e7c579039d2f2637284970e39173636685cd04592e6e0c68257062d185637886149723146437492870f8a1d62445c43309ce113c39f844d0e760ecc4d881c9131612f4033888a881f0cd4738840e96b310cc25e84bb07b2040c01f8390967717dc29e8a490932389c2a88a5281a71c8c37880d28d371a6434d85e908192c3637d892f174e140c6ec83b30e752ba62a68ae5a262161256fc54d237900165be800522251fb604c91408caf08143f646158f362bd458c8b3d0f1d184e30986150cb2195c9fe4acb830a16aa55dc2070fa21f343fe9253185d2ad684a8334955f378c4ebc091220d273e45f893f089e1d0c540494b8f2e1c8c83f4047808e113a495ca9708162a9245ad45715bd222e00592be910f02a46cc480b80e2202a426c6cd1c1d1fae14d92608e8b13ec3a2416782d2059a3eec20722291e562f290228163148c058409780e2025a3a0ca0509e2280a38acae914b11c3e747922a8b6f005c915456b810e4582297cab917361be223cc43309de0cc46ed42299b3e342a00bc4790c820304554801713ea006c54684390c762a944ea897b045224b45ba917d155a2e3c2978a3d0492350c29d855314c61ea42b586510cbe1e441578ec28ad727544ce897b003a283a297c6410c762a9400d8a8d018208a44968b7522fa2ab4378872b08f210e429784850a76475a297c6410182006c31d8aa5045224b45ba852f055e451c1698a628a5f19040608aa90c762a945638641002e27d404e80a101320304554801b151a2ce423c863b154a17744ea899d12f624d44968b0716ea45f4556872b0a5e1d5456181cd167a475a297c795085a2cf223cc64114c6190400d82a9152e18ec060801713ea2a3421c8aa5045224b45ba8b8f042a45046a1809916b228f2114cac71551005e320863b154a0304554801b151a3a3c1148a97055211e429781870ad62b1c21c89d512f624b45c79151167245049a2834f01322c2c00b456b952e26744bd8a810ad2213200bc9371b8224d43ef85dd13aa26744bd8091092a0cf48bd80ed08e2283c00b823d09ca00740d986930b0114be3208a6288f3190451e864114c619040608aa9045218ec00d8257152e2a942ee8a8d0dee24b45ba8b8f042a0ff6557914085630b4c79942298c82006c54680c1155218ec5528e8f0c4a298c1fe8229093629cc1588a3d1c7a2ab422cc72b0f521162158caa50bba1bdc539834d0872))))) (q (q (q (ReplayFast.packedGroup 6 0x206e14b881a837b328c544807114de048c5518257141624940de85ef15261bdc0c68491125a03c4079950714462e3c04c8079058e26dc126848505161b3c1094ca394de048c55182570872282c49281bd0bde2a4c37b818d092234ec4964c999a4e32fa5bfc5e5216e2dfa648c2d30de23fe2606c5ef04a21be2584c729120e22441d08387239a183c1da828701ea130257ac53d0a8e407245bc6e7116d273e33085551f5121862ef834d1ff624b437b47a1869a3b6a387c34d14a9164e29e8cf9228116362758d4c899b1b9c8c9415f967a057a17bcb0915fd0b96544826f1762288a16fc70f0d0d063e52e8da7098d05866e480da81df058437187a1031e52dc37680ef0e36097491f85f500e2295452c89ff145a285c1008b5c82c31b8c3d0818f01de0584376871b04ba29720b0c6e30f42063ca5b86ed01de1c6c12e923f0bea30046488c0d0e5603047bf92ad02c1063e16f872f031e0b9407786e311b61bb491f85f50bb61e8438d8c0100e20bda258c9070962322a17bc2f704de282c5378a391c56288a17bcd0f099a194c2c642df831e1e8437680ef0dc61c6c17b8b3d0b260b7c4308303050121860c782f7167a164c58d81e705be1e84376912900e20c5414f81130511197e049886085ef0b943d086ed01de1b8c38d8c010f1650744ed82f70559164e07786e3031e236c37682e50f421c6c91f85f50bb6300429d8b3d27c60b543c686511a1e01c4266858d8b6237ec7178a01137e3db2266ca6d141227bc51b8e2b14410b963958fca831f03bc371923f0bea1e843768c0105ca32446068af50e56030465192ad167a063a172d51901de1b8c91f85f50bb61e843768c0100e2297c52a8a5925a229744f289ff0ca60d3421c8901003236c44298da30a7633c41fd8a2d1756012c8f182e5179d0fe632f935a82c32cf4028804d02c10fae51984f114610d6e5098a1913be33944fc40df81be0b9a171cc99084d03be07783eb05c62cf43d086ed07f23564328829b15ea0b4c1ad80db0eca123c5c68499191a2954a8c8e2f0406285a214ca6714ee4a4450d82031fad0fe607783eb05c60b9402887a115ea0b4c1ad848f093212741fc841b0cf217c490943f981b61d945c68071191a295c1fc8a73153e2a941a6857d144d0fe61fc8b7d178e29544f28a59131a29744da8e8087f323ec96843eb86b603bc1578765091e2e3424c849d0f420fac436889f119623ec1fc8765171a3a6406d82071e022bfa1fccc650a761bb40388a31145e28cc4f089ad12ce0d342a9854f090e02744fd85e700320dac19689a70baa175c2d886511c9e28da1f5c35b0eca123c5c683eb07f228dc3958fcb14590fe668790b687d70d6c06d80ef055e1d942478b8d093212741f58207112616c41fc89ef11a6028c43a822b048a28221f5c72b01de123c3b28b8d093a3f2c157842886b713343d0872f0dda03bc16f8b3d0f160b8402883eb05ba0abc247849d25460d6a266c0ef05c20b7c02887a10e5e1bb459e878b0cf2324416e82cd0eca123c5c68499093a01c42c6859311f624044298ba7270e241c1fc86271916273c53384cd14d1273e9c3834d090e247c2568dac8b2703bc17082df00a21e8439786ed167a1e2c33c82cd19221264968458da5a224044298c64899b13c46d640ef891e126424e87a1181a03bc3978e7f283a163407d8765171a1cbca0e853b18ca233c58384cd0dc6457498744cd8eca2e3463288cb16fa214c95c8071184e45dc8718cd309e2247c5438e8314d103ee3978593177103be6068765091e2e3424c849d00e2036c07d80ef099a273c4c38a21253225944d48a1b13be3ca450c49cf899a1cdc10182911b2e29b453389e70b62189c27880871012273a6cbcf21069a2fec6cb44cd943a29a41018f2109993ca674088fa9e431a2c64644cd899a2a1a780d3bf13be09145094ec393f22814501893d13b9365e5438a7b13de2884504824b12790fe653689ef1b2e28da077c0fb0d16036c6068765091e2e3424c80ef261e2a7c47d83f9216d03be37180fb0d1630343b2848f171a126424e87a10e46507429d858d0eba0a2c0778c652572232c6878c27112616c4a0b40ef8e4601c40774eaf8b623f5a613ca210b62461207dc0db184e303454d85b10932123c3b28b8d0f423abc07d90b69d5f29bc46588fb197614ec3c88651191a3122740c4f116fa2e9c89082930c5e1d0a613c0db181a127424787a10dda01c414d8c27153e2a1c53d89ef0dc617c438c823d127a2882613c29b091e126424e87a100e23a047578c269d7f27ac0438a76984f17c43d086ed184d3abe11e82590d193a062d88765171a3a04687883510a627ec74cc9dd1b2e2802740c29b0dda3a0437190089d0316c406d8765171a01c411e8e811a1e202441a88070da222fc4298b0710ea3194a74853b0f2219447218a3d1426407c8968a329c87066472185d89d0316c451682071f0939fe3d0872f28322cf4a0e4d9f9b3e45fa73bc94512a63a4c3f74e7184b21bbc8f242b1803223ec1584e6b8f6e123c0474e578cca312a66bc5f7084612640108cd69c4710e42a980a109090ffe278800483bf17540ef85d084e314f4275892f125a24dc5d38b8f1b821cfc0e48891087212141ff858528ea224c25e814900de338c13891de8e4318bc731847f0e421bfa70dcbf32329) (ReplayFast.packedGroup 6 0x23c11e8b450aa245fc4a9886f1a9e1c544ff8a2d1bba19dc1458b5a92b313c42a88d04910b367c34e418f8dc62c2424c808f01de1c5c03180ef06aa03043fb8a17254600f406d40e7a4460a02026c49901ce00846368bab009a0f1a073c35501ce03bc0c780c10fed063e24c808f0c1616942d78b1d177d039e24c8b4f01ce16948c085ac81cf2d3c24c808f18da008407385af23e2063c44286d918f5063e1aa80ef09ca048c24c8a6312b20fbc15682390db2186c0c7495994c6139429d808f12b21c5c36c8063277625445d393c50e7e063c14593dd19af3a8c02849598daa1b940b0802d1b02256429b4c6d89322efe77083c6969f1264047835501de0cec1c1802123e2039c09185af09ca149c1dd816114c646340c743c7893235ea1aac5f70f6e108c66b8355078e4c8a1aacbbf093217dc3db808f08460d545a785a501ce060c0c48ee100a22124636435586aa12642fb87b7177e108c14d80ef005a14dc0c493230b5a18ec5e49213055a1a2266bcd170f6e108c24c85f7011e2efc6ae80e71d9216b21aac7b70dca459436d85f7177e1264047842306aa2e0407192049793013c025857686ab0d5402783f524252efe3db8cd69613126437194c28fef2c2422387f7177e2c243fb80a51c92111c2fa9513005a2a142a38bc89c932c2422387f7005a29626d3d2f101b52efe0168a8c961317d45848da72a26295c24f81230bea544c0228a2d0bea30e42178bbe9b4f1f0c53c4b09814a048c11885790f8600b45408a7714f6189c1a947f7814a0d5c2198b090a821fdc5e49289153e08047b04bc98bea1b8ca088add12a12c26052812316122f246cbc4f1206a36b25e4c5f5152e544c5314b098bea2a44a898a5c8fef08c45138c0506a5134603a84d10f5e296426887af0fee22560228a548fef13443d78a5b014a15049d689531a9e131a268c07509a22a145358433008a48a2268c44700ea029411884d10bb617d44c78e7b14d246fc2d8854109ce49f44a989511c2a353c44886ff097a12ec58483231129134605280750dc21fdc2a084d1117e2dd469547f794d23e4c3fb44d19e16029411884330a82139c268808f047a1da44a9895110de22447fa84bd09760e1c1c688958ae234c45e3806d1e09134627380a50a82127c59b84d1131e225451740a5945202947248a750bea467c5e440a5814a25146a78aa1154e13146cb8a291b4e29d2724c0a5128a353c55084c5154d37265148da794ca1eeca664d9795422a9c5568627014a251c6f782311b2e29d466285ed1421365e51480a5128a38543e18d970dde51126cbc7c30b462994a948ace8f870a745a28b1b2a521f0a662caa71a162a625e4ccc51b2d02965e48a83014a123c3728a2914ca04843dd8e17193a35149f740a597922a0c6cb80a5163629d44fb8aa1154e2ab43138a9913b225f41188a290fd23a6c39d84ff005e226c508840b0bda006468593a51d3902965538bc91b2e2ab455086271b4e029454c4da79792365c5418b450bea0a7449387c29b2f2a0c5088aa10b6201d455382310bc235147738d971ede29d26cbca650f5e2d12674c0a1013a2b0a5b2c09916c92f265e48aad198b209c5324bc995422a9c31384470e7613c40168a8e96c3225c19a4b1b8042413a4a5d06f19d2232a493c25d179112966268a3e84633314252865324ba194458d8d9712960abc376823101de249c038951b16c239fa662c4a524ba2c6c37186ed0462365c3cb871701de249c0388497093e39646e44b1b894a49741188b1b2a36097437180329637129432989ef2a36129492e8071150e03bc4938da70462194458d8e4901b6331451b8dbd128a39d662281909b4f194c76344a584622a6c99b8aa70ca2369c5528071151203bc54984eb04de297c29e84391636036c2528e491472064467b88cb0bfa5422724c7a30dda0b4c82286d50f19369e4a582af01de01c45118e8105a6297a491c8bf171e4532443c735188d0dd673a914c81bf1b8424787ad0e36148c39489231fe20dd423880df239908c699b8e491b4e19446ac894b055e23f429d86ed01de01d4a8d8cc51d0208c4493865310e628dc4298075150e10e465d819114da222c4f742319ab2369c370951b0e96036c7248653146e081c03a8a87087227244ba899701de249c32886ed0f2e1c8c62088fd06e60f344a582af0a76176c34189ef111637241a6913319660ccc46785cb160e221c1184e8184de2a247408a929b9337245374e8194724e640c84e7f944228245438a37047e08048e94e499ab2369c3cb86e11c9240ec0918f371b4e03bc03a8dc9124e39663298dbf039e2a1a724cda70ca2252c16980ef00ea17d452f8dc9124e194c5048e49150d07ae0f58a589b4f369c92e807129f617d46d38dc90ca6497454380ef124e39640e78a7a9cb3497407789270ca628246e48ffd1c93329c4f74dc98ca629b26d3d3371b4e2a9c3768e4914bd369e51c8a5f0bea2a6c6cb8da70c5a18bc3008651266e2a9c58d80db01de2a4c0388a891536199c4e68977133233147f9887f27da4d3492980f915cd369e3289337154e2c6c0778a931b2e01c454484eb094a1d0c7f989449b2f2a943298a9e9ab349745534d4d88863c9a69dc7250dc21eb472c4cf98dc24bea65fca391b0a28da562ca35153210545624b25964a0e42651c02901b5)) (q (ReplayFast.packedGroup 6 0xc6600c8a1081c32a9c0708aad11822aaa0e2c05107324632070c8ff183a168c37580d51dea006c70585a30dd623fc2728c1d088611bc0708a75092a427c1de81c521fa3f420e2ce1318390396202837309b103862d188ff183a2a643df8a65154e2aac2f48aad0dd61394221846f0dee24d46f78d090816427c27f850109f607b45558aa70bd21bdc49a8c67125e2e9c55689d912fa1cf4508828b038a1fc444c8e9d003227dc07280e1063123fe5558aa711fe30742d1833d14ea17a437b89351bde3314328925d0036390247fcaad15562a9c460d01117c622be85186f690cb2edc413c7330eb22bcc3ae47f78dce4572390c5810806415425d4685983a1cfc556465f8cbe294a33bc62d0e410fa64e18d0c8327270c3b4417f805a05fc0c987f7004217d4052868502fe05841f487bb0ad2064c3fb867701491c561728a928cef3b9ca08895312a238545d39139262e36b41378cd314f90fa60bf81930fee0084052933702c217d43718b5f0d0a19dc50d8a1d180a13c41f446778cee1c5451889e1146613c429c471595f24cdc10091ff0402028c7258a050e0726fc543467784de29f454487671471064e01681610bea1b8c05280c107e21b64399952901b644742fa86e3163e2d7a0b0c193004205fc2fa80a502c200b434286771446286c50e8c051442455c350cbb31c8d1a165468aa5153e455c4a98e15188a540c9ac8e890ad20cac1a1913c8cef297c38a8a5914ae279452e8cd315ee455a268c0c107e10e0e54384f114f5064e0bf87f702c317d437180c1005a05842e18733032507be8e6828082ff029437185f5005a07bc3948685266e01340bf83571dce13441c1867712e626545428a7913da287c8bf8e4b09de254c04e8e15188a469c5de467794ae139c52c44d1805a013437185f503de1ca4342817f06ae19dc3508a570246139c54384d114391a860918a910d4229e233bc04d02fe1b8c2fa802d03de1ca4342812306ae19dc52b8a910d43134450f46858c82482a33bc49f005a0134773817f0bea0294812895312ae38546228dc114ae15d6698832b0b0253b4837450d92ae37044a98c451c2a34c45e39189212a10dc78243839dce2be40108383150a29e44f68a1f22fe2bdc66943838ed22bdc3b4895312ae31146e0858109060fec1a1837d0656113452b417f83de013401685f50dc602943d78e6f11ce0a842508f8d16be2b5c15784e502764cdc57c8ee70ee641944a9895704ba38544378dc102fe12942c083fb0706286c34189e887070084698832b0aea0e0a252ced114f107be651804d8bea1eb40f7804c88eb1c9432083f18b86064e19d818e814b129423a85f50dc602940c9850d1f19064e23a85f50dc6129405281930b860cec1f885ed14222ab42d18a290cee27dc125904d01b600b4399818e8cef02942f685f50dc6170c19d802d14ca063c36c9528832712940c980a48bdb17d43e1864104a51296514829b0dc611d41f88a65094a033c8628493147e27dc54185a31daa13260168ee6894b17dc3dc8e1688eb28a423a89f707e212945328b8d150629d454c8827155a12fc45f8b8f115d129625280a50992033c53244c9942211d44fb8a751c5628fa252c4a5155a479c53244a58dca284423a89f714ea0fc454c8677113e22745fc8b8f09922a9c2f69133094a4b3c6a68a8e8cef11d44fb83f1153229d45088677142229d423a89f700320d34a7e832b0bce0daa33bc93b154d13263728a1108ea27dc1258a750c7653f419f8b3301b61ccc0c784431e4e179c25244758d4211d437285f11856299223aca650d42111c55380a523ce2ab41f892cf08ea132453a86e515321a146c744c98e06132223ac0a507e219dc51f86a11452284411f92cf0e6629d455385ed0402125c3728e171e561b6c0c98199069a16f423a80790432187447f8864915f00b445746778cee1a8654180b714ea0fc454c86a123422a9a350ca7507e22a6414d8aad0d162a0c4ec897d133e00b4547913307fe232a33bca651e6e1ee4553849719f20fc454c8a750cee1a162178443175e30747aa46779e6e1ee405286e507e23c9c967465f9b7a28a21f8c107154e0fc451485f10d410fc61f88107154e1edc51486e30be2385a1f8ca83020e372453a8a11093a2e344fb802d0bce12945478a29154e0a6c556834d11822992083c685020d0e6e278904c820f1a2c052839b07e2123c33b8a290dc652dc3778717193a064c6e4865f031e16f4083465f891e00d419f85210cbd018e3998f27031e48ac03146779b9229d41f88a110bda249425289f714ca28fc2478a7509a619da252ca3f094a1b2c3678ce48cef3cac4fb8e2b14510fc65328b8d1b9229d454183f113ee284434580a507362ab433b802d069a2a3c51488c189e20964377824b127a334c06d88bf18222e3c4604677971a372453a83f113ee28442f684a5947e028c1a6819919e236bc46986cd10ea12921f8c6e31b92249424e94b714ca0974269871a87371b8c3d68880820f1b9436e86d90e6611bc38d80db09ca08f48268106831f187431083f10735018e40980e6809b1264026841d031e1b8c38b86d918f6018c5a2802c80c712643718717011e03bc031835514be0d5424c86e30e2e1b640c7804d083219dc32893370c3645e42e1467794b2298c077835509321b8c38b86ef0db2) (q (ReplayFast.packedGroup 6 0xd34051824115b22e3c7028cf103961e8416294d688931bac9ca884884374eac606415b891a462a082c491286101ae07480ed09362492012cbf904060a4410d800b118619f4012887d174e228439f83b5025601ac0ad87d7215220c44088449049e224c302827504f20544033897f02091126012867d174e0a4439f88a1076a2fe4101821b001604ac0ad90a900d6018401c887d155612cc51d8893056a1122259c03905222fe446184b30af627ca259c0b7043e018401c8aab174e0a4439f88a1076a2fe4101821b001604ac012815b15ce21dc33e90a900d6230c12a8ba7114200e443e82031126008c224c60527d9056e5fc82030522086c5d3873f025622844618061007221f40e1815b04f20544033844909e2419c082882f10f2100c55582b5096511265fc829111860dbc224480d8f7a2e6a224cbf904060a4410d887d174e22840e1827900ce056c39f812b1186018401c8aab056a1124046880d10ee12ce0118254889300e45fc82910af6230a035cbf904060a4410d8ba70e7e04ac45088c30072009443e844900d627240e1815b04f205442598105105e203c41e49c980d6112409583b500161f5c408883d907a02324e1d2430c3925fe88c808c914b19f403082672a0d20f6127857a8cfb100c133803900c21a2c973406197f2018433e8eeb166519f6631803900c24baa213c7a9292620f2030c03900c2100c2ae87a9174e0a4439b820304ce318c4528a9d0e56116451d824113e6109c16a863f167a19f469c86230c4a190c3a184e51ecd109e11e87a9031a0c4c92b82ab028225fc59e8bcf0b5616a433e849b084d25fe58c94d31475229603888a4907b1cac3d4883d22525362342c061174e0a447428cc118c501865fc8685174e0184148873f09ca1574038803917f2422c59987a5047a370c51d824113e6063466d82d1167901864bf8ba705221cfc45083b50c4a01c4012820312d6263452c88931386018469c8a5c80c318bc03049c38ce642dc52e497f80e223fe21c8a589183062c42448b5a2222122457c6d3227522963df8a8a909f266c4bc8ac2907b2b443c647bf887242da3bfc6f105a649043c88679288d1a161b78b3280c321f47d8860500c115760388ba705221cfc01c8ee30807318c1b7c24d008501867988278807300e41b78ba71b7a01842ae8a33052200e420180a501de2fe439b8569092e27ac12088c280c300e420180a501de15745fc87371e9a15a4275849700c1157601c80a508062e9c148873701de1574342873f0ad2125c9408c628d0b2e9c16987a301de1bbc39f8e851d8e045c39585c58f1a2e8433e846a8abb03bc37786e317f22e9c2e285f10f3e157438c45c5952625fc54444038dc62fe42e284030aba1c72201c68500722e9c1488737014a100c39f80ef03d6296a390c33f031d1a5657f81991e751a165fc86e3007202942ae8e028b8b00e437680a4807300f401c8003091e2fe43db85f10b89197e78089fb04822772030ca3500c227b201dca59019e28ca01cc02d004a2fe45d38291040600e453b8a590076197c4f58ca11409197e3dd86e312e229dca5b9513146617c457c8adb151100ee39b85691b7900e65fc82670072295c01d85f1019e28c487d8a792a2627a4030c241166500ee3b2931a80732e9c1489118804b26d401289bd007227445fc806100762cca030c03913a200944de8ba7139a01844d68bf9166608fc4d240618dca0a4409089c516da3a144e088a5139100ee01d89d900061ee409089ad17ca09044d0403b9ffa268412589a480732fe4599824d134900965d38dbd088e13c44e08025005a2742012c9a5174e13c426788a10dea00ec01c802510fa2fe41488203049a008c10b93ed187e02042248105112620c442780608b470c7c819453f8f6a3ef2280d2310e75101667e8e04880701c405280d487bb1794508436f80e20292164c0a51422093455542698422522a0e2c4030a7e16020a6c4ed013a22d2092c09b045903865558aa701c204940a68a11038a2f8c55c824d14510716312825301aa30745478aad15562a644be8ee71a8a38cc56388d9097a23c431986270c6224b45c782710b664244390414d824a2ab407092d3154e29945558a830b460d5c55686330c6227644be8a29038a053455686330c622a645558a831452168c4be89d906ae07141b788af125a24dc5c78dc1293107166658087049e24bc3e58b7d06324ba20a6ca2915322a0c2d18aad0c66189c318862513b225f41b78ce3105622a40a683dd16fa2e9c448865f1b7a101413481c50592518a134ca83155a2a3c13491130a7e3bf4226831d07211016165922d1dcd0f76477892f0b161a5437b436f863224bc4574319974e32e20a6c7d7029a3e42092caab153229d455381db126a319c20585e901c22ab41ee832b06de24dc6e086330c6227644be84050e7235cc2c5814d024a1f5c41d831902f110165538aad155629d40ed892f174e10142d1873e880b2ab407092d3154e2aac53a81db125e2e9c34283dd0bd20cfc5328aab14524b3c8b5946f147d0f7655686330c6218941ee8c1d107a168a1eeca99155629d40ed89371b8224d463387df125e2e9c20585e9155a27644be8d730b16053439f81250fe21f5c44c883b02f2101454185e913b225f44cf8a11003244241b683dd0efd10164be84471d3a) (ReplayFast.packedGroup 6 0x284c46a8a390f6e004437680a50da628bc1a685c306560cfc4fd85e7123a28dc3328d8311f6240401c8b4901b60ab435f83fb06c90ab636985c3067e24743db848f0dda1b6c6428bf3220e11cc7f381370559247636c86db1a0e063a47ec6ef1e7223563778a1300221bbc37680a5053a28bc6528a350cb61b6436d86d311aa28cc40f8c3b27a60cfc47e87690a761a0426e48fd8dde1bb4052868b00220a745178ca5146a235451993d3067e1b4c61d881f0bbe0d3436d895312a2353c01c8cbf01b602542dd90bc91ab004437786ed014a0a7471e8a2e80231bb43778011145e05fc3778011145e17dc0168a31146613c457c86d31afe1bbc37680a51466154436c917f1cc6194451b94fd01820cac30d8d31070a3bc2008c6ef0dda02940168a330aa228c42788af912ce0d34a1188c91296232c6228331174e22444a984bd023a01542a88e3d0e7e1cec731801091930d3460548a58bce3122442c6ef13f61cdc32886ed014a0a7451785e7110a28d45ec8d151896254c3658c4526e5221636c86db0da6123c5e58473067e1a0449c4695941e28f434a8a7290870fdc2bb42ad855a15dc2d44695a54e179c34a481f8a1e025a1ddc733231a0eec0c743e189360f823e4d361149d188e31183ef24110b463d382d088db013c97f8d2c86d7003c7f48e331d69041e6e98a8081ab063460c40158bd2342a009c675178900460e490a8801f041c4c984390022005406a88850916232c5be8013133e03bc4ca800f0dc626142f085e71332263c3f391ed130626445d8898681ab207c0074013801e207c08389930872004400a8551091631144a988cf160e03544ca8dab13320a6c4ce801317d2232c4488ba712b6229a06ac015020e264c21c80110aa2122c62289530f9200540098107132610e400885510916233c5838be9132e0354328865b13320da63db80c108da53f2007c107132610e406a8013001e00444ad801506d6266c421899d110a122c46588cf174e22446338b070baa175c2d886510dc6265c06085c3065622944cf865b1332229c4ca87b70d7e0fec2118369131d229e02a84eb1cd21cfc25d84bd03920ea408f90a8914b03bc39589950c3613ac90b48858aa214f405280ef1329210e1b5899b020e264c21c8013002200544428843132e16c46d748858536266408389930872004400a87ad0f2e267c77388459f3245f2421c0d5107b1b9c7c6482d86563cba244c6e923c10dae08389930872004400a90a0820f004400a8071133e041c4cd836b132a151c2448853126e1bdc083881f903e266a1b5c1071336004400a836b131e41b44c891fd103f17944c2436b8026004400a85e30dee24d44968b07171e17543658d86820f01c44cf80d50026003c00a802d0886041c24793d30a1e0cac40f89990cb620b42eb890116922f7c1b5898e905b177c5ef898e903f207ca89898c903f00b424786e50f6e1c5c37789891cd608f461d80790026003c0088015130633ec06486cf1192207a083c02d0dca01c44cf80d5132a151c0838c4512a636ac4cc882d130620f44c48d65131920f600980151cfa261a416c6e5092e3da44c6410780e2267c4ca85470022005424440d581aa266c2ed8013002a17c42fa8999020e2654791889d165e2e3c2ea86cb2031041e06a899b0be226642ed80130022005407781070cb6175c48088531de6264464e89930872154424540d5930e1bd406a89930872176c416824d130920b637c8d4720311d2625e826d0ed91aee9548a228d4748a450f469f9df6287a30fc7250c7a1ecc8e18b4718ba0eec6ba45ed886e029c491401f95120a6c545400980aa00243a4801e80ab01544d2458b8ca21a8c267c53b16c61da225ac64718ba3582202c5210b0d088624886eb155d057e39787a51bb6088433c815e82fb0a8436c86d300a6016e1e4875a80b32c5c8e640578db61b4c24889d7240901564d4805513a209342f2882c80ab01544ea8057138a1eb495e89c10536273407789d90cb6178402c805b1109015e02a89d500ae270464489b480af015c4dc805513aa0a6c4e685e10d7651c202bc05513aa10144ec87970e4601c4267817d138a0a6c4e685e10dc2016402b805b096a194411888fd0a76162c4de84e711aa18947c48b170c3d162e02a89d5080a27643cb8b44896b01544ea840513b21e5c267817d138a0a6c4e685e1219e24746e0805b168a33fc4de440582fa271402a89d5053627342f087650cb6433c4898b7502fe124c25a85ed13820fc62a0941082fb015402689d480ab26a40be89cd0bc2016402d805513720fc447889170d3a196c4ec84cf01de27142758fd887e305f44e685e100aa37f4a3840558e6e0154249849f0932162c4de802d134215a4a9688f080ab05f44e685f50dc6178402c805b00aa210c42288a5122e26c434f869d0c4a08c432d873313b201c41f8405580aa40e44d6823d2a2d05f637189b5135210144dc85e728e226d44d484051372179c45387e300aa033c4d6405580b2015411f817c880b015402b85f7218a35944d093bf135a028c0cc84048b17271439b805700b620f4249858b00e215a2450c647243521e63288d62907b27144ec854726cd20be3fd9158905b1be449a87df2071203e3b5876902b215643e48ac122fe27023e4d17f132507d60e981f48af71a643e4882c8967)))) (q (q (ReplayFast.packedGroup 6 0x254c06d82ad017229a4997924493533f044fc89dd14021a0c6af87a09083015450740d18dda0294008801b053a1bbc2bd87b717ca0ad406d82ad1082034446989a9017229b46fd85b10da126a650e84af1431210636686cf0402287450c89f9269615442f38f6e81a315ec00886ed014a0ad406d82ad0dde1edc5f2829d01a228842d8835a81a321d42bd86ef0f6e2f942f88e6b047a0a7400880d113ce2804051884081a315ec00886ed014a0ad406d82ad0dde1edc5f2829d003602e66fd834d017238ac06885b113dd02e61a689dd1412028c2d880b8855b15ec2f8801b06d20304156470f869a0664051824519e236bc46986cd21050f1e2fb8423170239541fa83c68af70a74646857b0dda006c00880a51352048c32d819312a6353c9c2870f0bad15ee2bd825d13531bb4052801b053a26bc00889a90cb641241378e2b14dd0156539805513e926a637680a500360a744d780110332323437789b1135126be5008a0b1c7a28122bdc57b0f76123c377829d124a134c14e808f0bb6006c00886ed014a1bbc0cc89af136337ec2a88f07151227ac678865b1b3526be14e80110dda029437789ad9352196c9f149a983321da44a98c451a9e174c3658c648af7123c00d80110dda02943778a0b140a3f048be8953053a31144928a010f42134c4ee40559c56289a007c00f00aa15ea259c0550965213e02a884e934f0154854414d80aa05324d2c0551dfd1436007850c87ff003c02a83fe9343003c02a8ce88cef015433b42b1801e015415843f9801e01541fc499f801e015473b499d801e015455d461380aa003c309499b80aa003c8394225801e01541124999801e01546284997801e3ac24cac00f00aa2d02002c00f00aa0012065c0550195264e0078f1e932301540078ff6803b003c02a801c931f01540078ed2931b003c02a8f2c8f0f0154007878684c3015413047c7801e01543e348eb801e015447544df80aa137a438c05510e1262602a9190822301540884987801e326a4c2c00f1e091f3e02a87ce91c7015447141f7801e07da4c1c055001e48824bfc00f00aa48e24adc055001e494a49cc00f00aa3cc2335c00f00aa19aa38fc00f00aa1c7a0d5c055001e06aa48ec05522dd23f60078fbe91ef01540078f3c8643003c190484d801e2132470c0551fd90f8e007805507c5235602a89ae910b003c817481f801e3f1a3fec00f00aa43ca3fcc055001e3d023fac05511c11c2e007870a865f003c02a832e8fe7003c76e47f1801e01548764007801e001a3e9c00f0fa51f3600787cc8fa3003c3e847ef801e2b8a3ecc00f00aa2b023ebc00f00aa1ff2386c055001e1fe2382c00f00aa1f62359c00f00aa1fca340c0550fad19d602a87f4805f0154017464580aa1fc22b0c05515cd14d602a8ce2877b003c78c42ed80aa269a13ec00f00aa313a106c055001e1fba098c00f00aa327a04bc0551615025602a8b0480371b4c04b86d900364f4c40f8095248e123c61d81310db61b4c883409580360834369881f0db64e4404b848f27a630ec37680a50dde1b6414e8095067e24942dd861d0d0e4f7406d8d0f007a4f9c2698a16841b1b4c04b93d3012a0cfc48e41fb95ea296a00dc01b0da6025c37680a50dde1b6436d88f7077a08342de9247067e00dc340810d021611cc06d8d0f0e0a1c3424b93e704fa07ec17687fa877b16fc00d86d3012e23dc36c86db213e11bc24b90fd09c23aa41de839c841b1b6c369820d0b85006e36980970db6006c47b91350db203941cb80370dda328c8fa810d1f5a50e2292c95312ae31146e08d690f4209ba008c6ef002228f42928c891459149637786ed014a28cc2a88525002228f414d8a39273a254c6228d4f0a6a28d43d68561145e0d342ef9423197e3df451845618dde1bb40528a330aa236ec2928011147a1b4c2fa8d0f08ea3d8451b45358dde28cc0088a3d05361bb405285510a4a4e744a98c452266191451745258dde004451e829b14721bb40528525254628d429a8a3322fa254c62285610dda1bbc0088a3d0536191614e817e8a6b0a8c36c8c068a4b1bbc0088a3d053628e437680a50db61b4c29284e50a6a34ec75e8827146a47343828645146642fc8be8a3112a611bc62283390ac344cc51745358dde004451e852509ca128437680a5053628e432d8075146e064c4a98d4f098a489c5174525801e1bbc0088a3d14260a6c51c86ed014a149429a8a330aa245f44a98d4f0cea28dc2628a2f15ae158451a829d0a1a28c233ac6ef002228f429286d9159a188229ac075159a4f62292c6ef002228f414d8a390dda02941c2852523e601d2292ca331b761544933917c80231bbc2928bd9146a235451c80110dda029436c829d145e1acc51b80c10a6a4de433a8a331b76186c25784eb070a37b446545358dde1acc51b80c111aa28e4a7e8011053a28bc2928a350dda029436c8885146614d4257865118ad221600888f70dde004446a8a390d6628dca7e833f01821bb429286d90db600a406d861d217a490c8e792b511091ace3778525146a004414e8a2f0dda02942d886651896179c4fd45258dde235451c80110dda029436c86db0da6123c3db88fd053a17c442480c1089228bc2928a37199a0d3423985b1146636ec09e81370aa21acc2d78cb31792106c66b8d0e91fb004461788fd0dde) (ReplayFast.packedGroup 6 0xa6414b83a90c890d5605a86ed0036001c77380110402029432484391ec21c841b4823f140e10e400882010dda029436c90fb01b60d5444988351066254442a894521b50d5621c86ed0036001c77380a506aa232c4a891b909150d5621c86ed0036001c7738011014a1b645d388910e7e12f414580f521360a0c4a982af10de31141aa4369816a1bb400d80071dce004410080a50c9210e47b087210db21d0487d80db0b9e2e9c5fc889111263a6c734873f0b1a2d2c25e84bb07520a2c29a80f521360a0c4a982af06d1173e43688cb12a208b424585cf1a291d0605a86ed0036001c77380110402029432484391ec21c842bd800712e61bb400d8ee70022080405284391ec20a74535834d0916232c6228ba717f2224444989530e761cfc40d84bb22fa0ea414c89a68e4315ec00d80070db21b6c36984e51d8e11bc06087208b9702d400882410146192410086ed0036001c77380a50872121472588cb11a6224c43a85cb04591c3e10084391ec2090405180b703223c4c72588cb0cb61bbe5d38891114d1ac627586b1119631145d388f112a61cfc2c689928d6313ac21c814721e2450463086b112a2255c5d38dc11d3616347d3900e8d63029c34acfe9074515ee05a864900221bb400d808f000e15a42bd869486d723c41b546959dce029434a843918a61ac453c936b14ce31143bd8c5512a638cc89882bb0e151ac621c85ed12e61ac453588cb10d600122f6c5ed0872314c1008333132e200c1de87d11c623fa43eb46958872029405b8d3d055915ee003801b011e15a405a86490872004410086ed1dce029436c86d30af617dc86284a51ec21a5476a84d114f51a56003801b011e15a43768011014a1b4c4cb89e913de20b46984649802202d410086ed0036023c0038ee7014a2a14546864915f215a453b8f611daa2a1c4f589971a620cac34a8357218a2a2432d850d0ed11a56a7e812e8c93006c0038a85016a1bb400886d3053a29a409785f1185627ac7158a04816b006c05a8a1c89a71f0c0bf43a38fa21f5a05ac4390dda006c04780071dce004405286d9144e287c27580b50746286465d8c551196311415a889112a6036c25d91bf1a2a426c1c28a210ca20a7c76643a38d1613ac21c8357218a277c051819111963114725902718a622444788671057a1c1425d8467117a0e8a05ac0070dda023c5138a1f014a1b4c8248a231a2a32944a88a190f8617d456e8a1a811f1bb400d80071dce004405286ef053602d436686cf0402287c8248a1d0ed2254c6228d4f1976064450c89df093e134c3d7825d011e176c9f044d3802202d41008a1687d31ebc44040b585361bb400d80071dce029437780b52776254c62284d307d21bd40528ee72776254c6228af9090a1f844ab8dc1024605849b586b10a4a139c7ec83bd1431149665d8a6889a70a6c05a86ed0036001c77380a52776254c47f8c451976112e14e8a5486d3311443785b30fde029c1aac44b091504ee3e98830816b006c3d780b502762be2186c439143902d636987af05360c3405a888104610c363d780110dda029415782b502fa036a05ac6ed0036001c7738011014a35e43b98953188a0c3464b80b4861b1ebc376801b000e3b9c09d936b252217d47c7413b976e034205ac7af01a2139405a40d18db21b4c8ee40b5888e0a6c13789531a9e31143d786ed0036001c7738011014a1b6436980b51f1200d458b92270c421ac498885250a1902d614d826f0f5e004456b80c1027602d412e91fe816b31cc83240078db202d4468801b01a22be400886ed014a001c269830d124a0d54420859b04021a542f3836909e2192234aca690ece279a2cdca19045e277a1b4c6ef0dda004400d8007061a24941aa80a501a2134c2cd83c703322be434a89e7069a02e42f888a30ca20da234ac01100362be437680a51a7a08bc53443c7878e02922cdcaf90d290f1e64689ac861b02d43dd923d016a0344376802102fe12643dd85f70846457c5c083c70b360fcc18685ac89a7001c376801b016a1eec0688af9002202943778e971436134c100823f247a399c01094e910e6214c2458343170205fa003c0d11406006c50280b50f76034400d80110dda029400389f9141e1d0469e923d13b9001e4fc8a010dda02942a880110402006c0688af9069a508c9008333119616c45078b7d178e22442a884f1004a444c65b85ed0112001c3e988b310622d6234ac5511f8229a4324c22f13d50d5605a86ef06a9134e06880b500362be400886ef124a0ab41aac49d09a502d605a80d106aa15ee376817e86831fbc29a40b593fe295400880d100362be405a822f13c90ab650189e914ce08be2f3870e83131c3429a40b580361bb405a8123014a2964075ce3d14a902d624e87b70be2023c11e86ed0536034405286ef0db203ac31280c10c9202d42dd80791cda2d6c1438d0f045e4f048618a1681d717c43db80d10da6170c9918421068102d624e87b70be2023c11e829b124a1bb405286ef0db20304424818901d602d40b6919b0b52036c6878b2309ca3794117d2c70d29034602b80d10af617c43db848f28b1034614e857b0f6e006c00886ed0dde2f9406889a903320ab44ef8a191bf60d3411742ad8dda004400d829d0dde15ec3db8be50536210406889a90be239ac11e80a504022bfc436886f0072)) (q (ReplayFast.packedGroup 6 0x7ec003853b022e3b9c3988f510a7607ec08b84c893b33c2454944ad8c4e24244a28c8b095a1cea4ebc08101120d024eac0071bed0b8600382e093a31c3424549b18e5e1d5a3c7c373140d1e2e54883738a8e14f40528071003d04be003812e85c31cbc3c7878b05c219e41b94929925e24b47d78ad9131118de2f2801d0df1071e0e386368b4b479c3c28ba30a7e1ba44d842e78f0a14fc8f386e90e4a19042e1833f1722063a06ec74d0ea61ba4291813d006e0b9c1e180930b4a04f401b80dd1d9224a24e6d04922fd272620f80790dba117c564828b138b35c437c49c18dd22f0a42dc67510b5206640c87d68a17198c28549b9856a2bfa417c00704b23044163882f2439262e0a489a4825f19447278230803f1edc00f8a590f721e8c0bf801f14b21e8c3dd8a850f7204ba48cc0071b1d1ede00f8a590f5e1eec54287b90f461f0c09741618f6e0584451c5f509260dfa031c6e30182018a00fc01f14b11c0e3f7848a8b8b0b748fd816d1c3908e6395878d1316186a00fc9b91146007c01d8239146500ee003872b01de0b4c2e2401f803e29a44dc80ef150a2a1c11c8a33007626f438148a3803e29a44dc80ef150a045c5438239146600ec63c870395124a6c5464239943a007c53489b9140a06642f382390e56030408b853b1c560d344f58ffd15f2379c4514239950e08e45468201043e007c53480070e063cac05c4703803e29a44dc80ef150a1b8c53b91af151217c47138cdf006508e64dc86f51231007e4dc8007140a1b8c37a8b45047217d457c89eb208a2874519865f0402270400f883d0e0527061008a7701de001c5468569118a3b54148853b1986036a4dcc6e3000e1bd44dc8a89003e00ec50e89c522ca27024e2c6e3000e26e454485f10e3209744f58a1d0076273450249b99372001c37a868b13a2271479589c893a32d140bf49c9943a28144f589c9146627367158a689393001c37a8259024235544e249b98d161b8c54289b914662d7c2fa812e93731bd4052868b150a26e450e89c1025d27165348a8b138a001c05286e304ba1c6c38c8af9093a17c4773886b1511271650e8a691516001c50289eb1c5628cc01d825923320c1405249c1800e2d1411c8a770ad227ac7738ed4937326e41824919803e2814545829b0dc203bc48c87231102036c5438203137a28cc11f82f7055e21d24dec72301de0a6c169887493732a2c370801f150a1d2c7378a1d014a189447382af058e28cc4dc8a872196254c4aa886f1bde26f45348fbb140926f6545800711161a0c4f549b98dc222024dad321140920fe5068a3b13e608bc538419d8fae20fc0ce40118d9e2cbc5c7801093632edc9344337806a0cda4d6c8911195265e62e928c8f574ac43d54993869a346a486c1b9036e266a47fc9eb0a7a27b2469c53b09b63b9a0e0c31d074a2c940e048b38f5e3caa1d1c195074522ae017889a86ff0cf41bf4875800e496a439c0c106e11c3e38783908c6f19d4486863685ef0bdc962482d94d214f453540e3867a381c2fa837f01c611c23b3c00701de1fac3cb829b06e6276c6204741870e0e3449c4229845246fa1b9c00706e60144980941c883f2edc23843398a56192c19c841e8e432a5429d854118fa34a4545470f91561f62347c007091e30021ebc5e714d5038e0718020879f0f5c1e7836c8c33027417643a7927209ea1b8c72b0c410cde19f809308ed088e048814283a306e44d041c1874a0cda000c5dd000204b62d8865b210a1da44a989511a9e241c2e883d7191500062ee86191a5600046348908800317740e8868f02b21f5c41f870511661f6432d8c8b09ae00044a289471a9e2f8c6f78d030df21a64111819f0339000639e873b025a07041d384ad0ac200041c741d18b62196c0e889552196074c0ec83712735074632d8def160e1a640e88d028ddb196c49a892d1bde2dd40e986988c9308c432446b1852e45aa34ac12d0fe919268588a9c80371bac221873500361b7a2e7d35d1ba9172e1338a4f0b96173c52745ed877a1db22e7c6e70e6a173c5898e188b9f1cd4a9245cb854229822bdc7a705a61e42245c62f0c5a14d2225ca9524da14f40388a8a86e34fd448a4355826e02441319064842b3ba45068371147505f63ce82cd02f902d6366892d15b2091c00e884d1d2a1f5a047c92d171e24d45838011a98e121a003c08f016a298c05a800714b6085405b80070dda023c05a801b1dce00440528a5903d60d5452b85ed142d0d5600d80b514b225ac10a80b7000e1bb47738011014a285c358844a842b001c37680b5011e298c00d8ee70022029437a821514b2296c14ec70f142d08564f280b58dda006c04780071dce004405280b5040219241aa8215053a27d42bd8840853b2a5c24b849f0ad22a0453992a71eee252c9008aa5065616c4a7e8a9e842b001c0478355152e192405a86ed00363b9c00886d3091629cc2bd89f5218a08544a989571c2a31146e0829d0bea15a42ba8a808af7001c0478a97002206444658b7d17620a74540448b952e0d5c8998c4512a6210454b8c5b04290d5632480b50dda006c0038ee7002202942bd85cb06aa0da6249849713ce27b44b086b086ab1bb400d8649087202946298011016a08040038ee706663d8437a872106aa1f8405480a70d2a25445d388911f5e1cec39f84bb0fa2) (q (ReplayFast.packedGroup 6 0xd7405284fb08661504002826708ce2dd4441876d0ed23fa474884bb097a0f6c08082730fb2202419387cc88cf0d7427d893f278900161ae80a50a8210cc08f821f09f60b9450b835d09f6029449f873b088e1cfc0e488ed117e1504219896b0dc609b4345811f000e2ec492f8e9b04b6411c52a8cb7000a16144a8913113490b965ba88830eda0b943b441518a822dd4441876d1fd2363425e815113310b967f484bb097a05441ed899884db047c1ae80a5088e13ec097802d003e2be4233826d12a625446518e15174e2244172873f236612f41b1828b01ea01141418733227109b61ae812f08ce029427d94110ed241242fb873f22160a2c13645f7888e00b44a28e150cb60b92233c35d09f60294223812f055e4abc01689531c2a0b940bf836392ae37046b4850d1431047e223860906ba13ec05285f712a22e9c39d85410866224425d83a90e7e072425e811f12ae37044a98d4f0f5a003418e802f11360cd46b48fb708ce229c1b186fe8f5b17dc4a98e1506ba10cc27d844c8bef0d740528541086612ac22384fb0bee113419587ad29fa4eb42b7825d1cc644e23d6c0a5282243549ce474980ce047408145f7814a150421984fb117e385444189450e761cfc268c1c9097a047c31284bb07520e143b687691fd21d240a886510bfe0f6c06d8dd1285110a604383fe87bf132412f435d888e0f7c1ae842902fd129603885f50dc61cac26844298852129452d442980e2007c219844719620f7c2148a5a86bb0f7c3d686e3088e00b4658812f07be17dc52d8beb0f722d7c1ae47ada18a296a2b7c6e3000e1eb21efca5b07be097400386e30ade1eb63dc90088adf0f7c52d84a50add0f7e50f83df088e18221efca5b07be27b40439113118e033c434913714690f7e4f68087088e296c00387ad0ade01c43d1801f1962444c45f88c7110621a441780db2a420b346618a350a760f7c835482f8522080c87a456f9526111c052856f0c111eb622384330c1300b400f43d98dc63f7a094c43316fa2e9c4488cb7089a1cfc6d6832d0252191429a87d111520f622b7ce3d14d51296003952914d6097405b84470dc601c4019801f19622be409785f1197609bc46588cf11222c1c25d84c5070a21cc54844298dc617d4822812f06bb129451a426d9d76036a135c2950ff1013602a92a3009902ee39492bd054220ba026c0550c12322400f843900aa013406d8609017603bc644801f05361b848668231014a15bc2a893e304da0ad43b9826b12a509b651b8981145d09ae07780a51912007c2a8856f188a319205dc055009a036c30480ef19121b84866856f0f5a0a6c12c8b5f0242176c00f8231014a15442148eb3184e080c05d896d14da279c2d88bfb216e0ccc6bc835111960adc4d09004817709ac05d899313dd02ee00386f50406092c78980ba84d7264c50440bb8aa202ec60b87728177021c2a882af056e0ae411b8099229a2ffc1ae88cb00320a34147826b04da28244cd80ba90832c8438bc60f0c220e341c381b70681182614d80db142e03bc2e2c03d014915be3d686e1000e127438d825d01de0a6c05284d51b4d01360268054832b198c0ca8caa8a5b2ff438688b8881b31c47b243d3881a0aa601788bc80ab298c1e986e30552001c29685c50ade033c3dc8a3d141e1c6412e80548a5b0aa455686090a5a0f4c0038a0f0e2e17c44208a8102422bb41e38a3c90830aa438b85f12a0a0f4c5398a0f0bce1eec9538609155a14b43719423119e311458389530ee6175c1578199147a0964a5b823313ea289c00c8087049602645ff4717941e1eec1e986e32a262d7c02a8a3c8c1300b400384d30b8a249c1e982a90ade033c42045c587a60aa42f8856f8c122a92269c007193a066a1e9c2a9155a17d4371800709a601144fa8a6304b2033c2318c152a0a2a5c93d802d15021da42e2895312ae2afc6e083d289a7001c269952914c5134e51e85f50dc60aa44fa8a6308c649ec2648493005a2a042e2892a89931b8c2fa8463000e15bc2694463800e1eec8b142a988c628f426482a88b8b13942b480e38926038a231c6e311fe411453142e181de171417042a980e223fc23180ef000e1b8c38b8493093e0aa42b48a8113ea24ae76a8a2691ff17d4231403b8076045a231c4630be2298c231879f000e1b8c38c8d6504ba21064208a3c88c723fc038801f14c63ff4540843314e603bc54b856904ba1e8c49580070dc6380c1549345119e31144648b0711e201e49878583022e03040b9823907ee11ac23148ff81de2a5c53989f5141e2a940388ca7003d13263d18a62825f04bc4bf84c8825f1b8c55789d912fe276c3c581fb000e14ec03887a31986007c6588ef901b61e3c6d6894510c61a7c1488203194204bc12e88fe955f25fc557876509912abe0fd87b912fe276c3c5853b014a2e3403882e11962036c2d880cf0d3e343c781497f8d3e07ec003853b155e3b9c3d18cc301b600e447d886d04063ff44ed878b0f1e25fc0678bd90cbe16c457f82af0f221944721497f83f62abc77387a30d3e001c29d8cc301b60a4400f86e513b61e2c4ec8e85128a218c7b5812f83f6001c29d87a31986036c14889db0f162764742893f10f6251c4858627025e1e3c01c891511f61d9401985db1ca24b1464581f112fe12e461f4aaf80e200a400d80da93b7) (ReplayFast.packedGroup 6 0x148c2d780b10dd202f40c58037073e0ce2172c42326722cf470d42e195ae024420f429d8be60cf424684231a4509ce1c384ef097508e649b8dc1125a2dd457441758472182c99b823904e605d43d9876500520bbc39486e70eb509ce3b28c5d05422fd429382ef295a33d211cd3370f6608e4450426d8c8e1d7a11cd3370f661d94325875f05422fd417794ad047233d212fcb7d0d964a44226844f0b460cc44eb42398c164cdc14d927f0f66194411c864b0ebe324c14582a10bb62fd41779413049a416211cd3370c8e265a0c0c30f0d6a0c4a0bac647266d04a67318a08823f13fc7a2403980c6001452b801b023e47b40528a5b06e600a406d803921aa4eb201cc00514ae25445d380e31dee139447a401b80c606046518039003e001400d8a56807306040528063000a295c094812f092e279452a8a5b0dea10e4899877b053a315462988cb188a05d401c895303d73fa44cc4181800a295c0948063092e295408f86e514b6001c038879f003e44cc465855d0be2036c38c82e104bd04a608f83d914aa047c345896b00c6296c0528129003e15040c085fb087244cc37788ca8303018c52d89ff0bce501c52e412980c6029400180db14aa27fc2f3800514ae1b9422187350252372c516416188862752094c063014a000c06d800514ae04a40a4c6e5123104a60528063025e37ca08fc73700c6296c08f8a6500e207ac00f8a5f000a295c0978db714aa038c61780c12741047e52f8737000a295c0318a5b0eca1f0c6528a5480c71cdc07780a501e2047c0948a5f007a036c00d87b700c629740a492d101de001c60a8b4523e205820a4cb071a9e2554256941082531a3c078411f81e21a3c51689ff047e066410080ef014a03c439b900d007a32ac06d82af00361edc08f80c10e663aec409818e823f29748068a5f0aa2189ca088f611b2a12c44a840f1800a295a075ca21010e27ba06bc7d1115902ce032822a800b1b8c002408b830602b407840058166035c00f84f10866022c00280ef014a001c0758c01093a154463288cb188a2e9c44889532232134439d40eb8166035c07540f7893a3c3a075c01f0116001407780a50aa203ac09193e281d7022c492801f09e2001407780a501d6196c29c8e3d1c96047c52a809918ed03ae71e8a188167035c00f808b000a03bc05280b30be203ac50c8e3d144503ae00280ef016617c406b801f011602942e280db01ee09bc08f849d20fa03aa08fce3d13cd03de10f801f09e210cc045800501de029400380b7010e26bc12580f704b2304404c8923089d02ce00280b31162087c06b9281142e03de00f84f10866001407780a501ee27942a88cd305ca22fa07bc4470e6e099c34640d7888e00b2059c7bb16bd022e223800501de001c24c8c0102fd01ce04587d31021019e5178a01260e29b2019c7a3000e045c060823924a21e240c08072800b02cc1ae8067016e04bc0028071003e13ec01988c90016035a019c6e3000a03dc09187e70be200cc52a40f7816e0014038801f06ba001c07b896b2a5225b207bc43309f603dc5be8ba711220c6422687e90e1212ec18e88ab066903de21984fb119623bc07b844f1c2a251471987e9293103de27d88ef11960224a4c829704d902ce033812f06ba02cc50b40d7a266073c1ff88ca816713ec003825d2a5215bc50c8f790245019e033812f000a01c400f843306ba13ec05980d71426259464b88cb16fa2244227844d097601f418e83a513f208bc4c240d78166019c0028071003e197c49e80db0e5e01c4223800701ed02ce0338447025e00141ae84fb0e6e02cc2d889ef094a128c4f383d91ef2506a059c071003e10cc4f0896113be08041998833101232cc47c88d9117e0d3425d8437074a2612019c25d006501ce12e8b2a80cf01cc08f8713000a035c22384a31ce20d5c0978071003e0d7427d800700ce44649e2828b05ba02cc5ed411f800a035c2238073094639c40388737025208f4252868d0e5e0b74080887480cf10cc27d8945127e38544418803089e113425d84bd00ce0e9408f41298dc6035c22380730946001c2fa871881af01cc002825b093e04a40a4828b14aa0b4c3d1831301ae2e820a4c073093e04a405b812f043e0014038801f08660d7427d84470e6e44646c58945127e3854622912f11061134802909d09760e9418e814901562d8440b4129825e0014038801f06ba04a413984fb1b1235a2094c073093e04bc0028071003e0d7427d84470e6e0f6c0918d6911e223bc70a912f174e200c4e581c902510f6e34582738dc6001c12d81230f3e4022136c43309f644644a2893f129238544418dc11006113c22684bb097a10ac6b48067023f0c744c2407380e6047c145800504da04bc038801f08660d7427d846711de09cc45f888307b5119e1458071003e22441edc4bd01ea2f6c9e04273825e0014038801f06ba13ec52f8d69142e2ec444a89e480e7047c002826d025e01c400f843306ba13ec88c8945127e252470a8c451106370425e8a5f1ad209cc4048073025e0d745e3913f212a10ac4c24273823e00141368071003e44644a48dc106ba04bc27d8a5f1ad225146228e1504e60c9e8378bc7138e33fa139ca190bea15d2136c00705a609643d188db115e1b546d08d48823f0f6400241018f3e0b82002c26d023e033c223860912d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad600f8bef15150bf600f8a8b083610645448a690bd21be44968b752196415a16ac1e5059a0b5c16a8a4700a249943d4801f151628745468403125e0bf434a86c70bb61be234ac01f151615d454442fd803e2a2c20d841915124704534421d91a21ca418241e5843a31fc0f28a1d003e2a2c20d84230d7a1adc502805114d2324c16585ef151a4e8c523421d843a31fa17dc201003e2a2c4b88d530eda14ec2d58bf30df629dc497892d174e2b643f48cb9216611b2136c60b04d9087610e81e5167a14ec1578a8f0eda2ddc306421d940a0bec17e801f151628742d5860b17e62a3453b86951e9224bc0128a47058e08745194695855e15ec1668a33148e356c012886d15fd023e04786f88d2728cc4f5891f1d16350a347c01f0bca2a2a346c41d253d137e863870d09bd197e00f8a8b143a19661268a048c2b178c37b460d803e2a2c502860d049a2872306c01f0df62a2a304c0a711a917de00f8a8b157224bc5d385dd12e2196c39d88cd075a1a522e2d1b7050246b411d45a38e521e6c3788615101516262f58a048aeb2444502456f8bde28122aec7d3107514e616e86f10cf211ac11d421d92e2007c5458a8f140a24b45ba8ad904023f3459d892f174e32e449a8b0716fa111c2f286b103323c6c3ec821d20520cba07dc0710eca383452382cd084e2a1c50e85391466324407d453980e2007c545895f14d2189c2d885dd0eca0804121895d0a02437c53b84e5085e48ec5ef44ed89da01c45428a5911a22a32276ca9914ca234455644d18df624b45e8846d961a06221aad0fd0b760a1a09bc53b1dce1cd43b840e584c604dc2dd90fd176e0d543a3828708da4b3c10a839d01ca234c7328b631d8112b637d8ea5125e0a2c5d3828111ad126649b8dc10472171c4cc436b97c608e41b541f38e6a1bac84f833f18bd06c602e8a3b036207cc24a848d13c2128c4968498894728d451b84a3147201c46dd89e1146628dc02e8a3b095a28f4739894517c61262256c4ad0f3a28b2256c4ad10121ba495b8d0e895b16c451b44a3894628f439187991f55128e51a805d147601c4519888317b236ec4f0896709d612ec1c383df093341044fd41f380e228cc0d88a3700ba28ec51781f30af212444f08dbb09321a2c25184ad171e388c2d8866909632e3c6678b2f0bc60d342ea819d181a2d9c4c644a383e6124425184ad925a2784517805d147630344fd44a3945e06c451b805d14762cbc24fc5e31b0512660d8805d26fd119e66786590fb107ce02e84a9036228dc5ec80711b7628d40f989fb145e01c451989371b823e9c4968b8f228228bc51686eb126e37044978bf9016e01c4519805d1476259c1ef8a3d0f3a3a9c95b8a39142628ac88b8c3d1faa262a1efc92f11222e9c2758e69202e09c20f9ca2f00ba28ec4fd85ef0ded06c64fd872b29ce01c4519805d147628e42f581b103e618943208a3d0dee24bc49a892d174e1f7c6338b07171e39a451a849113c236ec02e8a3b1c4628bc00c85eb12ce0d3459c8d8706da02745b5910905da1a4c3aa41f380e228cc51c81b1145e017451d85eb0dd607cc24889e11db21bec49a8c670bf20d342e1832b0ad907ce0388a33147206c451c805d147617ac5ec942700e236ec9b941b180ba28ec2f58967092a12344f08ed9146a2f643808935125a24dc3ef8b8f1b82388c8a0915109da027459c834f05da06b40d881f103e602fc3f9858883833dfc3b3405d80ba27ec23389e112ce12640e08a3f07be28bc2f3834d1426127c51a8bd9194a436447b889d0ada0caca7e9407146d127e509846700ba12640e083df145e28fc51e868f00c6134c51c8e3d14650f7e0038c1509260f7a0e0c05d08ce00840e088a3145d070624c8a3d01de28d40388a3309d6017422389fb08ce278400c85e71b762f641a691331196233c4488c670976421c2b681c10bce0d3489988cb174e16c46d885ff1cd1126602e8467004227ec4f087370536013451c8a35093e28bc24c8071194e28ca24fc737009a0a6c8274499853628e451f865b13f6178439b804d146a119c4f08a2f0032102c24c86cb069a368a24cc737009a28bc14d8a39147e2f64435405d9462001451e829b00ba05fc24f8a2e80bb28c40028a3d00ba28b43d78881146e16c423389e1009a00b485f8a3308661d2c5098d0f1739017637a86e500ba00145184467800e12645168aed146a128c3dc8a391ffa28fc2338711182a329451744678932125c372800708ce1c72251c499000e3cac516449988ce28c40028a3d000e3cfc51784990f2e127e51f8a31000a28f414d8a39009a28d401690bf11ca3dda24cc00708ce3cfc5178a31000a28f414d86f500ba013438c88810bb628dc1188bd92761119e12e8a2c87d71bc46a48b14806331740188e9e87b71ba45db8dce870729fc21990b6843b087427a84f112de158210ec97114ee140c2b04009803e2a2c53b808716fa11441278bf9089e141428184bf120e2e9c4b887e91996158449a893710722c1c5f88d6d226e08741ec86cd07d6296439c832d06360c741c180090c190e0e00f8a8b0bd61cdc2b485d11916196c1c1845921190f66127808705ea08743f782970a690e965fc8a77003e2a2c043824f198d0e7e497867d035628721aec6d302bd0ce63d281f90d4e2f3a187c20106cd02c6211848d0f62) (ReplayFast.packedGroup 6 0x2e3c0a38d830baa199c04b40b18d82165c361400981622a2400f8a8b01f62a3c06880090a76194450e876912a62f8c17d857481f700240588a8901a2007c5458a1d0af21d943c48b3d0f021e0c33f8a870bba16c40f286f9125e24b45d381e703ea2a3401280fa83eb46ec6798af928fe291a0f3c28b1d0a13b20f2c0d100122cf40f387890f52287400f8a8b047a093c16a83168013197c004415b887a224a06cc88d058500260688009151e287400f8a8b01622a2455c892f24ca2a340128a4712e219443d489b11466007450240ab84ae26da004c00903ca2a340ad80b11512197c3138a87060a0be4192892f174e0362004c1f503ca2a340ad8009031a02c45448627150e0c1410e84e5015612442d382fd031d02ae0fa81e5151a056c0588a890cbe189c543830505f20c940558508864b197c0588694815729dc28280d10ca224bc4968b75171e1dac3b4815901622a243198627150e087405583b70c41002600f8a8b143a02c4544865f060a18c4319857912e227ac1ec828b239e0e942098a7719960c9449786cf0011104e22386eb067e1fd42e185db166a020a1d2c65f003e2a2c1d286350dd60cfc4d543a593d6197c00f8a8b14ee3afc66587cb074a24ba1ecc0b11512197c3138a87060a3aec17cc01f05f22a2a17ec3b723190876399830483eb18940ad8a8d03cb02c410e415b81622a2400f8a8b01a2194450e85790b12197c00f8a8b0a021be44978935125a2e9c6f78b750fd21cf414c81f48163034405886a505fa2a340f284e5116a03440ad8a8f0cf62cf20adc0d101620bf454681e509ca197c00f8a8b02b6162a17ec6a50d4e1ef43258c1b18ba14a40c58315242a16aa0f2c65f0162189400f90e91515056e46080b1803e2a2c50285e50162139450e82fd125e2fe40f28bf302b5079600f8a8b143a07945348a05049a108c06886512556126c5e0853b1f522a3a0adca77003e2a2c502824d13d6524465740b1803e2a2c50e8a05049a100c37c840303ca29a421187bd253e02c45468a0501a20f64172815b232a061442143d993d6287475f801f151629dc49a8b07125e2fe450e824d01a219444b887551ba6140c28283d888071a3c50240b1803e2a2c50e81e514d2281412684230f7a182c3af929f05160a8415289eb0162291c53b820319422fe449786f90bb6104a136c7bd1d42265a0f2c01f151615bc0f2826d150d0e7e1008fcc84db197c00f8a8b0df203443288935160e360a0f2c7bd01a2194400f8a8b143a42e43399243151a2a3c0c2865f0bc61be47d4892f0a762e9c0128a47059636a42d584e501b31cfc1458eba81a3287400f8a8b03ca0344546826d140a036454385e505fa24bc0128ebb148d0366502801f1516179406c82fc85e7108c2f986be81b30bcc0f280d9151209b450280d1151a1ef450e801f151624bc49a892d004a2c1c5ba8a4706722a3c3c88bcf267216645a643398bca49342d88ba91eea11fc73182ff82b22662084c10904fd0bce502868f003e2a2c0688a8d03ca036454487bd04da21240c5831506722a3c35b86250cbe1be4280892d09ca2dd42d5853b1cc509b60688a8d01b22a2450e826d0842473c5238025125e0bcc17ec65f003e1be454542f381b22a24136842314d2007c2b78a8a84db0344546865f01b22a2400f8a8b143a09b43128849053e3f4c52342d5831a27aa136c28b01b22a240688a8d0cbe1ef40f2801f15161afc36285db060e07e45028bcf151e1be431a8935125a13945838b75171e16ac29d801f15161db42ed89710be629a42928e35028e30b41a686cb087a055417685d481a3036454487bd03ca234482b8647099a291c1368c5d0e9e1084362830101a2434c502801f15161e5411a8a3284db1ef413640d981b22a3416a82f285f7007c32c8a8a85e7291c06c8a8d0d16287401e9265151d036606c81e5003e2a2c50e82f3178a24bc2018a46815725c43188535102a15845fc865f143a15e427287f5088e0bec6a98fe90a7610c400489eb0cae3d8c3f780ab039629a217dc7d90cc2203a0fac01f1516197c4b887690ed60bec2b081f5117601040e9869a85f7197c28185f681b30bec06c41f582b214d42b0870d10b20c84a7f91eb03e903665438627003e2a2c0f28a1d05e624bc5d384031d0a03647068d5085f72a1c313801f00022a2a179c65f05f90b5639488d083cb007c5458a1d0cb2287400f8a8b05e62a340f282d51512106ca0f8dd7148d0b5600f8a8b05aa2a3c17cc2af17dd079617c82d505e62a3c0f28a8905f61a5217cc01f15160b5454782f3151a0abc50e897105f20bfc3de8a890d2a24bc496839f17f22b6452382c7146608046768099123e2c0c03542fd803e15d454542fb803e2a2c54682af143a25c4496839f16ea2b645238bdd058e28cc676891f031a0bea0f2c01f15160b5454782f3151a07941578a1d254a1b1c31285db0a021be4272892f125a2e9c5ba8ad901b21db4163853b146616ac676818d123d0bce0f282fd05e62a2432392a485e70bf416a8a8f055e007c54582f3003e2a2c35a892d0ae91ad65ba90cb0eda2a1c29d860b0f6a1d7c2d5818b15990bce3da82af18ba0bcc29385ab0a762f4a17ec2d5151e0abc17e921f14661ad435e8a888dab149c1e1875e8d7b2874100801f1516191c64985db0df224b456c8aff1409)) (q (ReplayFast.packedGroup 6 0x4063cb888081bf030401687330dc21022060c0c102ce19440a4842f088607d475d9439026603d406f815d23ce040456680a5175e46340c9838516aa25420aec0df01820524a1c84431d7604cc07a821d03ea10bc0b38aeb022e3a3c8c680a513b619441c284c311223d7a06fc0c1029250e42218ebb0266044c0ae8161043a001c24780df0b521eec575416781822f12071c439293e1212060c0e30dca1ccc00386df0886474401a80c1031d038e3728733000e038c36f944f0182063c30e92ad2456507c959881305361a1a0b0cc7307750406372879710c9038e372873301c502ee05d873502c2104a071c007188d02ee07180bb0e5e040416e952101de104c0038bb704b63adc5ed816722d9096e5968eba81c702ec16e952108062bac05d82dd000e08ec05d8101197a096c05791e302da480a05dc45f00aa02ec394829b009a104c0038bb716222ebc07184ed0b6e0b648e444ed80aa0a6c57080a489674354a08445f800e237c39b845f082613b43e184b289db104c25985f11c0e124c8f8837e8967006c50b44ad92a631148a0447d9cd2296a22fc413024211760318a1685b30b6434344138dc6104c02a80052a42295a16cc2d90b89115e38a8a7c88271ca40168409800e46aa201c6e10f2e209c20140bb8f5e02ea201c7290536001c3cb880a87b315e437387f707b20e1c2a080090b96001c0168075175e371a1ecc0d10f2e29821dbc0db149d0e1e0528aaa86830e341c38340871f1ba443243058dd20c121bbc5dd0cba39120adc8d5040a056a1b8ce33171214d2192cd57290d02ce03480b2862f2d843ec430595920a2c87240d781ae0e3a113c5cd090d078610287d08013002452c401f858e3aea004c01f151628740f08009055e0b1c5198201136900260048a8d15a607820bec7b305421ca4166817d22861e34751925083c30c5c0f08a4700122a341628227150d0b163ce87230dce19045a38c5d162e0dc2113c01f1516100c50e82030b622be45b941e1948e0024546830503772edc068c6e70e461e745ab4009943a00245238025125e1832030c1dd1331002600f8a8b001206ec54483b714ee0184306892d16ea034453485e3151e2a146c68b8f126a2c1c133865f064a3b9c6cc8e35069a0784292815513321b2c11385d481a31bac54780090be60cf47978a871dce398a030c1bb003e002432f8a8b143a2a144b886fb125e24b449b8ba715b22fc46e083d904020ddc74d80d1058a018405b84e50e761cfc2c28581052e01dc1d789a481a310f421d85450a9211f404a8e0480c30ddc21781bb07b2007c545865f0df624dc5f8892d076e29dc50e8971058a018454384090bc6034471a44099c9a29a2162c43d0876087c5c78ad900122a144b889eb0d261a0c16284b3033202544c3921121dd01861db806114ed0dde50e81bb07b2080400f8a8b0cbe1bec49783b706ee29da1ecca890e5e1e9c0048a33224a14e44d84377a16e0dda1dbc409003e2a2c0048a85143a197c37d892f16fa13ec5d383b7088e25c439f829715f20f62204c01f1516197c0048a850df624bc5d38b7d09f61cec1d98d308377007c32f8a8b157224bc5d381bb14ee1c2400f8a8b00122a1450e85dd037629dc204865f157224bc5be8ba70e6e15a41db8971063214d440f83d888130a5c319874487b32df4449844f0b66275a1dbc2690e7d0e962048e008377007c5458a1d0cbe002455c89351bde24bc4838ba70bba099c5428971140a0e940cb8061150e194c17d86271d5a135c74d867503750e9600f8a8b0cbe2ae449a8b070bba03141bbc061150d0bf615d8d4085f713fc316850085ab18bc1498ea483eb29640308a870db61b740fa8a8d05aa0bec29d801f1516002432f86fb125e28743428a47059a330c3d38a890c4e12b217dc2d5003e2a2c00481f5151a197c37d892d171e24bc03086db085e2a1c5428971090a026450e8685148e0bec6218a3285f71bec4968b8f090a2f8c71989371b822b644978bf918c2350c0538201101236d440d87cd0f8e20e483b42d5803e2a2c00481f5151a197c37d892d171e2dd44978ba700c210bc5438a8512e22a3c6cc8c09041a28720fac6dd00c22a1c16a8a8f05fa00245428a8924e207d216aca5905aa117c22b845d083d0b563ce86dd0dae2d5a0fac01f15162b1c544406185aa0bec00f8a8b0cbe1bec54682d503ea018452382cd14b1018649782d500c2287216ac1f5055e0b5400f8a8b151e197c5f78a890c1a24b45ba87630ed50c9632f8009150a007c5ea8a8a862f0c1452341f583ea0c5c1928a47143a007c5458a590f0a0ddc5468a890cbe0d7633e8cdc864b0c5c16a801f15162f1475d92250ce60a2c8cd8a890bba28748b58bb914650c5e0048a85003e2a2c5478305148e2f143288a1d140a09346cc4305801200a20fac009043a291c0fa872b005107d60fa821d9d763b5ca1c41f58c46002452381f5060a087417d8a8c843b007c10e8a8a860b0fdc9ab857283eb291c328853b0ce62a3c3b4895105fa07d454642fd975a296217dc78514b10be63288af085ab007c54587250e662a34523821d8cbe1bec49781f5804a28720f3c72305a61e74716816d07d500260048a5883cb05540ac900481f724b45ba8935160e03ea0cec35d232503ee32d8163069a06742eb40d1869a16c449a892d160e) (q (ReplayFast.packedGroup 6 0x2e601d803914ce001402a801b009a01747b681e718f101f6738801a808b018c06d8207003614ec08b80c08073006c02280ef00e200243b2803b00c6036c00386e32a5217d48228b8d00ba343c01c805501a2057427280b9018202ec4b289df144233dc64b85b511962df44488d31089e09cc03e40c1853603bc4ec878f137e1e2a05dc0ef00361d945c686e3208a017401c805500c6343c05c872305361e8c41491ff04dd02e600d80ef0eca2e34371904500ba00e402a829b00c6343c8e5403980c6036c002812f13d2286c01c8d42808b006c03180db0dc617d4231802880771b9400d806301b6001c01d804514d603bc02681210f762bb424780a500ba1c6c4f38d0f14320ad411e802510da2c02022c4930036011412e816a808b001c609403b8036001c0228259182a006c022837300c6036c01d8c8923ce1ebc2e080090872286410189bd1ec2029201dc0550036011412c8007019e29bc05c807100121e8c169803b14da189c903823711961fb205cc01b008a033c03180db014a00f450c404586e6006c03180db000e01740228ffd1166029402a82b50eda25440128a190036001ca94404582d6017403180db06e61bd450089e70146091402280090872450449088cb070e02ec05c8054817706ec00d40b980c6036c0128a18808b018c06d8071081a029201cc0251195006e0c780e30dc602e40b380bb00c6036c00d8a17040600b457c81af024600e477c80c1008a299a060c02d0012030405d86f5069a177c6db8bfb0ad221ac53d86e102020e1a01cc00500aa1b8400d802d001203040b381af0246073c0d78a55007240ea0d7c01b0176018c06d802d0012285c101816701821bd40d780a51dce295c9dd84e7095a1f841de41af8036285c52b800500aa1e5c03180db005a2be400480c109ce1b8c101888113ca29742d88b9c80fb01f44c24193869a10e4659401b80363cdc01cc0bb00c6036c50b803900aa1e5c014401b8042063c451801a831f018c06d80bb0051059e14d80e380aa00e450b40a18872038c41980a1121205220b0c071001105762fa847482931844486860e81e3220454840df80c6328a05cc7970171030605d8a5a8173220405c401b80e2002405d8a5b13fe295450b801b22660154467829b0f2e319c52f8f371276279205dc45d009902e603180070e461e5c0e040758e56539a031c14901e2037c3dc806300ea0154097815d000a02ec02e82010182001c0b08a091406258c70f8f2b1402277405c87a100e202946228953133e34520b0c15d0176017411f80df00ea015400280f1040203040cc8161005a2be40048a7b2522224c5ae886d14ce43146774161829203c406f87b902ba02ec02e82010182001c70f8f2b02c227bc4f385b10bce02e40388e570149058607880df0f72001c7958e1f017601740cc815d047e0524031807500aa04bc10080c1014639f4715822d126229b443790b712a637ec03880a5265e34520a4c0f101be1ee403a8055000a018c05d805d02ba08040608007152229e450385b11c3e3cac5358ce513d9037e031807500aa04bc07880bb01820524052941112a6353c06f81611a024b7a06fc06300ea015406080f102920294097941112a22e9c06f80bb02462c6c9f1416180c601d402a80f102920304052812f282225445d3815d01be25546f7895301760174003816709ca058427580090f8607cc03c818f1d96097424b8f9e831f218c100824104310586031807500aa03040788149014a04bca088951174e037c372895310de057405d805d000e0abc341816102ff221c004416780c601d402a80c101e20524052812f282225445d380df12ae37046b48e790f8629b20b0c06300ea015406080f102920294097941112a22e9c06f89571b82057405d805d1ce613ac1b484c91fb229b203ac0f100c602ec02e815d0402030400386e1053601d425087af0e96239c118800909ca029477382af1d021dcc4a989571c2a21bc6228dc108721a0c8ff8d7924523cac193929081e3018c05d805d02ba0804060800714ba00e452d89ff00aa08fc14d8a5f098e0bdc58382af12aa1fac68e80a480c7058406080f10dca123c0318735129a3c5a031c009000e01340ae806301e2066c0b087bb01de029405d805d0be22d144d78551078d05860ae804d000a018c07780bb00ba0804060800715da544c0168af925224a2c50185db1731057650b815d009a001407780a50dc6030405d805d000e03dc5108a1b091e066c2ed89f9033247a429d855100123c5c87e88f282bb057414d8055000a02ec060805d000e285c3dc8a21143627e42d88e1f1e56166c367835a82bb285c0608231017601740038149014a057403a8009143e4a748bf888b12a639d44ef415d8292057206fc005018200b453d80df14ed057602a80050182286c3e1929c8293030439787a3059a21d206fca7d1ce629e2060c0c101be03c602680050dc603bc01680bb00ba03c43dd814907ca03de3dd800701ed0526371804d000a001c6009165093a2be415640df81821ccc0d780df014a379c0ae40df8176017406f8055000a03040a4802d000e3b7c2528af900660ab20aec0df00aa0014060802d0bf63e1c3b4895312a231145d38891000a3e1c3b28a7912de002457c936b114e1a2c0bf414981be015400280c114ad04ce52b84e714b5) (ReplayFast.packedGroup 6 0x1a41c6800c806300c43ce87230dce034402d82d7144214565a3864118ba2c5c310405b9a1e0a8402d42d782c206ec50d8433216e24ba018c92f02c20b3472d8d0f0376286c2198031216e2882018c2d70f3a1c8c5a392250061144e4fc8215142624b456c8935160e036c4b292c50332007451086510cba2f1450a8cad1236144605480b48a1f036c775823d042a11ae16984ed08d608ca276c6f105a61e9c03a8a2101b625940b0804f0cf2138c3c68bcf0a761c8c50f8a2707be1bdc37d85e500850f7e21c892f07be18b490344e38cf215ea270c20325d9137634c83af0d390c9e29e832681731b3c05c40dd81ba1222008c6cd00210f462a383d087df0d344ca40ab858e02aa1f6c3ef07d900063138000895712ac2bb44db895614da26cc4ab0a61044e2558112888b12ac222411589560452004c4e10011135626c800889a7137400444c98a2e0022256c51b001112a628f80088217042c004410d821a0022087c10f0011129e28c8008894b147400444a18ac6002224ec55f0011125e28a80088927144c004448f8a22002223dc50f00110e661cc800887270e4c0044397872e0022221c443001111d6393800888d31cd400444658e620022193c4e7064d0e7e10187868563179c15842298ca608a2121c243073d065615d819481bb03748dd4247848e18da231c35719310fb624d83ec88bf4bcc1c3445d8dd246a2135c29304d50fae054860883a30b4c1f54027804e0742083c10701e10bc63d982f087ab0f54078440f8756103a139c43304e509461288c8088af002c4eb421b8bde086a1f0c3e106f1112e2f28386884f009c4d044138cb621820cec6eb220d0036006898482fb06740be440d833a168a204c7a70efd100e395842687d31ba48ba43e58f522e7a1ebc49508d10f1e37392b6877712446ff426398f2098a1d1c6e71b890e0e7b8815286e71b9c6e740bd8dd202f2069c79901a50da637384d486b731bc0a9430da45e057217bcbcd02a50b6655b80da8087010c0b342ad96ea0d442d88e6308fe156c23d947f13310a6e26d800884df138c00442658bc618541a6892d171e3fec7e1866f0ce22062131c7990e461d5c587425d8bba174a002c00524fd039600280e484b700141c14215800a085212cc005089508fe00287208463001441f40e1800a0382115c0050f910876002884e820b001408241f5800a41d20f9c00520a5079e00293fa839f001496141c1800a4b9a0d7c00524d1066e002907a80470014011418f800a09920b5c0050f81059e0028a0c82bb001454a4153800a25e2097c00514c1048e00287c48243001454e4117800a098a080c005147503de0028aa281e3001455440ef800a29c2074c0050951038e00284a681bf001453f40db800a2892067c00513e5030600286f2817700142fc40b9897613040a98d7c814b289c2758a1e811f3bbc21c806f212220d442a84bc80e310e466c4067869a023a01cc07100121d9421180390b5a1394246923b00ce292c5108a7b13de0dbc49e406780e200240338965142a277c50d85b113f209442f28b7f0df2374c1058935125a021458388410eaa1c0a033c06713fa278c522807d8bca32ba033c36f040601c45bf8ec280c72cf48c7405d883a0df202ac2dd0de208ec16e872f00e24712026c205068101160aa827c80771bc48a440398f4a16aa019c00512f2293c3a08a9c805b00145328a5f14c22acc5f7401b942e332c4f24007869a2b52002c00500e2029401c802d09a6006a002c005000e15e401d8a1b00c6036c101803300362be477c8cbb119642dc0128a7b00aa1b8c1f4403b80361bd401d83870376001c37a803b070e006c7fe805500fa0174004803306ae018c06d84392266232c012859b13f100ee00387650af2037a01cc76501bd001e00280090066006c0038039008a03bc052803b143628841868551033616c42ed8fdc808b00240228039000a00cc00d8063000e29e450f947715223cac21c834d13da01345fd803300c6036c549829b140e015401282b0809b00cc1ab83d7140d011600d806301b61ebc3dd87b90f46015450f8a93014a00944a8917c80730014004803306ae006c03180db007203bc052803b0dc6286c18680f70aa204844ef805d056a24844d4403b801203bc052806301b6013401288cb095e00ca01cc005001200cc00d806301b629e450f91e7087201540978025119632ea002c0090066006c03180db000a10cc02a804d0dc20a6c3d780391526287c2ef834d0afa03c201cc00500aa0a6c0268447001200cc01c84570d5622fa01cc0330816001402a80390e46006c3d7829b0dc20134004843306ae018c0038881191a08c44de805d1a1e1aec3b380450fd60f34157803b00ce08fc7578a0880cf006c12e84470866001402a829b00c6343c02e86bb00660d5c49284e701b6019c59b844f089a10dc03c832d017223b42c1817301d20264232900481732b645c793bd1dca31841d140678066018c06d88bf118e2b645c793bd10d208ac772814718c22d4c05383a28077017400d800500aa1ebc370882923fd00e6002804d01bd00ce03180db007200ec5338005009a00a401c803313ce02e401d8a67000a0154391804d00361ebc64486e1105a20a450c4033807600e4533800500aa013400d8c8900c6036c05c821f1cf60a6c537803300cd)))) (q (q (ReplayFast.packedGroup 6 0x14c228dc4bb1e961612207c15d01be139c2198259200623e419988f1196633fc1a68351081d0ed60dd812e86b3036c28d80df02421d943128003076e0d640be80f701e245540f5435980060edc28d8121028e1a2c06f815d02a6096421883b50afa22fc47685831a6215d41de858120f21da47f4852d06b217f465945838c4a139427d80f109da04ba2becb75101217f43b4457785422ca22bac15d02a609642f6457388d21fdc3ad84a5239915be12c8f948ad3059c0808199000a08546554563903e122a29cc5e702cd146e28d80f1028e057409082590a71157e0cc8c4c8a733c744a88ba702a6036c74d8f61130e122a298cef701dd146e09786eb0c4a14c4150851a8a630edc3b280288a4b22940b3451b976e43aa0f7c729074207ba289c4a90a250f9e0c783e6828f051c09742a38de2058437582dd176e43ac11d8bed054602b40894517a0263c7225fc201076e015408043b5875e0ed41d9916917c234c2131c62b0c5214d201dc79904c614e401d43c9805e243c31c41eb8d1609640ae8387035e34ac27283c8828f119c298814701be0574090862504b207ac0b08387097e03c427d8f1d0d9e254c4a88e15174e113c39f821101b512fe0b0838708d21b9c150875b0ec21ecc27280f71a56036c1e4c36306ae14320f5c1eb028e037c0ae862509ce0f2437387290542223c3ad8d4b01ea1ecc1c386490a2d0f260ae814701be139c0f58259043e02dc36786cd0242054c07880550c4e0e1c1ff88cb11de254404790051fd2171c6048110828f1b3c0ae812102a6189437584bf028e119c06d8201040a040412c83c921d603c402a817d0c5e13ac28d43c988ce036c100810104b2051c0ae828b054203c402a84eb070e00140f9414788ce05841c384bf0dd60574312846901b608142a383c912a625446228ba7028e03c41508760828f057409081530c4a05f474d8ef7091603bc0a387ee897f149423384e50d9e04840a9862501b60804102810104b212fc44780f100aa05f4317851b9dee146c077848b06821fbc25d89ad028d12fe06d8201020203d4272815d00aa12fc1c341eb83d614c6080851d8402036a28cc5db1ee912fe002851683d7147428c80f102ba036c10183b7058e12fc0f584eb09f6037c2a2828883d712fc28c80db04060edc02a8387058e1474078821f019e1b3c0ae812103d614c466880df0886151490e84d3051614ec0028d048a8b110c37590fd08ee11cc29bc33d01d114c61018531076d14a61c284d4897f146406d8203076e0154163851d01e2033c367815d0242139429480df097e14c670a89451aa21cfa294c4e501b6087c067815d03d61496264851f895a00da0f5c387040a080c078862f0d9e054c2a0851b068212ec44888ef12a22b7c2e381eb0ed9147628c80db024203c431780cf0d9e05740a98203040a0edc02a8469070e13ac2a0851b068212ec448885511de25444a4876915be083228dc0f10d9e383c14c893f03e6220c61145199e2a119e23383b68a2f1b3c2a0919d0ed1144e25280368a1f043c14144ed8f66406a242c4750eb61d642528c5c89030a3c29a446b8496033a12ac153110a207c43b8535263e09544a744678406036a231c4d5267e0022216cfef1d724f6c269442b892a2f9a1e4c15d1e3a0482191c0db053b066c0b341c58f4a2f3a0bec1210c4e03da05cc031142d02962d8866716d101ce14e83d7090101a644890b704120d0405c4063803a27e201cc43908c5001e2d88006806300c40318fe301b500c649b8dc1125a2e3c4978ba717c6018c5098039143e25940b0869f032245040348a230062289c0528e691c661cfc0e489ba80d3018c5098039143e05844968b8f2282029c0c884390d3e24bc4488b7d12ca01d451081c5144e3a9c0be8a1b142a343c2738d211ea63ec40394063807201a451180db00c61bec287803900d2288c06d840928b9018e0b0803900d2288c03a8a2100c6289c0e2ca1f12ca1a7c1ef4063926e37044968b8f125e2df401c80691446287c0b08ea718f2286c23584e71a42095c2c989de8073036c0e28459144200e45118055142a32444fc85eb25b6018c37c40398f52071416983c900962f3c32889f901b61bc471092db030a159c19180d3144e015422c8a210df200e449a8a19160e127a1e4c3230f52071416984ed13f2036c4b2816100a2073492081f9087214ec5cd89df25b61be44968b8f1c461214241809d11a907164fc80db042a17940e243239e1a036a16bc41909363c920e2c2d714261ea406d896502c227e40e2892f126a24b45838b8f0646343c39782cd003a1ae43288423179e1e4499c853b07921f9406a89de8647058403a87bf14410b5e0b08a1312ca288c0e28513055e0b3472d8d0f079a24a20e2c6f901b501a650f896502c21a7c21c8069125e24b449b8be300622e9c4488b8f1b82289c05284bb22a238cc7348e730e7e071419183a9123a0e4445488e080d3036c55886f680c700c4513892f174e3d0c4b281611d0a36b414a84e509e213d405285350ac2286c031893502c200c451380db143217a4313892d171e37bc21c8c9113f2277c7118467001d018e37890310dba32440319129015e10b2018c9371b8224bc4488b7d01b6058439188d101a206ec0188a1f09ca286c63c84330a761134215844f1ae60b1451082d70976) (ReplayFast.packedGroup 6 0x12ba082c0af021600da057c051010b106c8888036810700440908625058e13b407880550c5e18b41c38005010a11a4140846901b613b407882c70242473c0b38707019e092c34581530da60c2407785b10bce006445288fb12062fe43f1808310b64302042c625002201541c38005028e048404291cf015e1b4c18480f981de14e484b40afa39e01541c387bd024210e42a880af03f2307c04ac5db0be616c404a40afa39e108402a87bd01f216ac0c28303015e304207cd1cf058e1ef407c8301046903e621086c528421a2204acf6f01dd02160a38011058e1ef4042831503160614089827e810b051c008862509da03c402a8387000a04840a98085023221c404281f9058e04840a988fd012a042402840958f7a106c888853b07ee0bcc35f85b101de176c7b74085858e1ef401b842104fe044c0b48aca8023051c00881ed0202036c100801102c20e1c097814701f211a446880f1000a04840be809501be02141578209020a033c2d88431177504163de818d0482041402884a1044a16ac21091ce820b0354077818d0f7a07e4a3d8587183e04142ed95148483106c24e85aa844b11a42874209802205841c38101010a0af415d82af01b604bc0a380f908d22344078817d0f7a04840a9828b0532122c38683cd041206345a6850f00a108263de820900a20614112420983f2045c18840858022040406d820102c215a41c340698b6a115a008c011025d011e22b8218802303e400880f10e5223440a34011812a037c21980f904ce04040a3812102a605f431784f100220e1c0b3812f008e122c4158209010a062c0cc806911f6340c5f485e7068603bc211950107c10216090809501f2037c0be862f00220e1c0238153091620ac0978005028e1894042422b85761c32112c11706250216090810104ce10cc278838702ce08243de8153010a066403491cf11f62d346818be90bce03bc10a82f30d120fdc95580cf0aa224c2104c1530a3201a447d404780220e1c097800502fa051c0b3809501be13c409084330202189408c85b1006e011c04285db0a3a2e62042c421024216c43de8167070e1b2435f81f9190a01441fb83f5077e01761f080ef0bce3e82023c4210f7a059c06f8173030a06340678021048a021402385f306760bcc364805d03f20fd40284047819e037c02380ee823b02242ce4011824218bc0be809501be04040a381530c4a1e9411586510cce19a42ff82f301de059c1a685b109e210cc0cc8b5d0bce08bc1048daf0022089405488bf11220cbc889811d23f108ae0be8147012a0404090851d0b62037c278810104b623ec15240ff99a6036a07cc09501be04040a3812102a60edc11580ff01f203c4120816109e210cc2d8825b106a23ec42a8275054b037c0b0843302ce06645cc85d90bb6179c1a180ef08460f8419588f884eb199c33485ff0a6247e2120c241076e04041c382b5024208ac9964241812a10c406f41ed891e125c01b40f98e6e04bc0a380ff0f7a1a2c11583b7012a037c080812102a618948aa9265090a0e1c15a81cb0482033c0c6827503da03e213ac6250392070c305827504da21f429d8d6684830edc080812f028e49941c382b50c4a03fc3de873722aa1214345822b012a037c0908153048203e40e481c304ea21fc06d886320d509063128147025e07b61d081e98c16265a0e5d265000a0e1a07cc433079213cc07c81cb10fe236413d8607098103fe1db8101025e051c0be80f124ca0e1c15a8649012a037c468847508661ed409080f70c5218ac115815301b607a442f821501fd07a643d947f0b6a18141d340ff856a18a43158625129e098c07f828b0ebe13940e5887f1212254c3b985570aaa1c340dc827b0972185c2da8938839710cc80388330c0a180c49c877881ff085c04080ff200e1fba07fc87f12a603fa0d4c4750926470a07fc27704ea03fc07c8601037214d43b985550e19025609786eb028e189404a817d01e2148c46887b5132e1d7c15286dd067e11bc23b8491012502560d48625012a0d6437581210b6203bc08085c301b6059c2ed8201069a2d7459884431f6906a604a835901de04040a38491019e06a4375842f0d9e10e423d847700f2036c05180ef048208644338bf1019200640b341a9845e059a04ac35901de04040a381530c4a0cfc25a80f103da124406780a303d20a2c8e783b70456036c012824110da232c3ee8b01195a072c1c382b302c210e40d49167012907a60778491019e04040b381e9070e058421c822e83db0cfc0a387bd06b2189420781ed070e14b469983e500a216f433d86c08a5b1ef40fc8bf3006e2cf40c585a883db03bc0f4c5bd0eca1ef4080812102ce179c0cc8f7512061f8c0f686c11a2207a418a8311031a045a0f6c1ed042a06b2207c121028e0d64207833f0dd6110c23d85bb08e5103e19f91cf045603bc08083b596ba059a1acc147091a1894039833d02fa03c429189c10f6a04ba0a3c359070e103c0be80f1076a048420780f70c5218ac2d88359070e05840a3815d01be139c219815304b2400c47c833311b220240c980c3117e0d5c2278335023a22aa207c359070e14b4090814702c21a2c2d8840e8afb24f406d419384b2064c077452d86b20e1c0b084390a5914c607c80ff13a114b61ac83870242051c312816102ba16c441a88532266)) (q (ReplayFast.packedGroup 6 0x4dc0a680e1282249ec00089d8829b18940d092cf1532284455389f71ab206bc2f28ead0c5216c43aa84a7228214f40a641a1a66e50449c981af22fe129a09bcaa115224cdc6cc40cb812600d41b78021067a1234072837f0bb61be44968b7501962a8499b917f025b11ec221903081970dbc37c892d16ea24d458380210b62032c2e8834306f60fec09b836f0df224d458385b10ba237bc49686270d3a25ec5078aad03e2091c1564093806a008419e86eb012612341bf85db025a0dbc37c892d16ea24d45838def0b62032c2e8834306f60fec34b8137954e282c01e8338825b0dbc37c892d16ea25d45508a9b14124cdca08864f007a1564376824705fd024e0498aa115362a4499b85dd0a8e35ba08ac1f1084d024e1b78093019719946ac40938a5e24dc5f892d7126a2c1c6f785b10052024c54c8a11154e27dc1bb85e504ba1d5434c924d084e06840654093925a2dd409b4035867a1bac0a98121009e03dc0678167070e194c2f08035012603940ae8259025a3c748f4940512a6065c0d088231a9e1d5421380ca81270e1c02780f1022a11dc2388443091a0d4c0ae4035806a024a072cb790dba234201ac0e521fa04841c380f70ca6059c02786eb006a04fc09e81b501e207041aa827f0dba11a4163903106a610e435141b581ee17843298387019e265c0d78761076e11d4096850b1c963e741a7842681cb43f401085b906fe123422d8093006a53e4072888f038104dea0881372725051e16c8a211452287c6dc8700822b139409080f701e20e1c08a8e790aa211ea08ac12101ee03c412c8e7881f32a6c1ae8a4a815f28f402a8a50809f013c0be80f1028e03e405787290381044e1a787ee815f051c027817d015e03c2081c289021e07fc02840ff8aa20e2c1a4840121e2311440240f9a4ca04ba057c8d1025d025645280ee811f1b7436b91728107466c11d405d8aa2508a027c12f0023051c02e80df17e6051c04787bd00ba037c027919501de004409086250106034c37489970ebe0e1c2428421060e439c3644083824218940a385b100ba037c02787bd19b6020c1db801101f20e1c08a80da811f017406f804f028e1ef466d80830022048431285ab083602543de85ab0836487c2108cdb019e0c540fc80ae80bb013c0a387bd0022111c0da805d011e16ac20d921f0626095c0fa408f836a18940a3805d031a020c1db80db024216c40c680cf0f7a1d7c078829102ce10c40e2405d828e182c07881b5009e051c0088625011e03bc09085b109ca040c02e85db02ce072c32886ad114a23ec5be80ff058e044a07fc80d01fe033a0e5c57b070e425c0f641038f7a108420d85a1243e0c540b386af0bce00dc2bd8497212e0e1a02ec34d086204842d887bd0d921afc0fc865102ce179c452890110a6121c04c810309c60e1c02e9097092d040e90f8bb90d11023e07881b5009e051c3de80110242189421185f305e64aac36480cf004207e40e5859f011e487c344831302c226c411e857d076d023e95580cf0ca2189421185b101e218b431784e502a60f3427183f5070e0f8402e832b0232125c698848b0ac2154445f882b16ea2e3c44187731c46023c06187fd0205072e1c083f51af50716043824b09c106d6223804f028e18940da841b021218940a3804f036a071400884e3070e050400281cb00bb106c3de86bf07ea059c01b848f078a01720e5c4310bb617cc0b380ef114a3e8447d848f239e0edc78880da838b16c409041b5824202562d881b5086202520dac0df028e2fcc06d80df038a0edc3128121028e004402780f9070e06d44cb8114836b06d492b41c5809e051c3de91cf0a4237ac04141b5a43e06d41f4826d0db2200208ac005028e03c4039802501de23ec29240f98f7a1a2c2bc8161091226c420482e501e20edc06780db01de00941588166812b004402781470f7a03e44d883b7012a036a07cc0f901b504263de85ab03ce0c1c6d240f9870e0a2c0278147012a0edc8e7800502ce03e40678083010e092c2728c3519a503e621087bd031a31d42d580ef0bce3e8424740958516004490f804f028e1ef4133820328fe217c04a9067019e063412b924900a20aac05687fb02e1025614587bd18ba108429385ab031a033c6508166809f051c0088625012a013a058c6e7061207a204ac7bd0dce121421c81cb01a614ec09080951926042c64284aa809f051c34580110af2048407880b10bb617cc0b380ef01f20b3c0fc880d019e013c0b08055076e042406d404f81e202c42ed85f302ce03e41c3800501de051c00882cf03f22034025804f024216c429d84ab114a46d447d80df08f6020c089c3b7004a036a07cc12101de051c59e838701f2014484b849c81f3425c25040b1828e1ef400881210c4a042c90f80f90ca21994058838703f2071207cc0110c4a051c3de810b243e048407885b101f201440fc880d0d92108c2c780ef01b6020c1db8167004a23ec452410b88360fdc35f40f982421ef42b384a1190a0e1c17980f8820b03bc2f39096815f02bc042921e815f0edc0908105015e0a6c042839c815f1ef43af80f1015e1ef43458579030a16ac0b3842301b603bc084c025056104161db87bd020a042c0c28109062a16ac1c386af0389042e028811508364442084c7bd0ebe03c40c285ab0846036c07780251196) (q (ReplayFast.packedGroup 6 0x6c775800302c21c8c05c896b14b60f6c52f8ab90bba24bc49a8bf911222c1c06286411efa35d41c289ff0c3a19443ba92250efa063c516808303f6290421c875505c9063e4b5801c818b3bac00183db14be2ae449a8b07125a1c8c3748a5d0b62131c37880c50faa211a062ceeb00060f6c52f8ab9126a37bc52e85dd0ca627fc7568b07018a131c2d8892f120e25ac13382dd197a07bc0c7828905450b8619e849505c10c063208d9c8513189456b86110232209442585348007006c50b8a650512000c520428980360f1c091864705123bdc52a42898036296c5328eeb0bc618544968b75051204c45cb91bf0ca20abc5e28a5c8513006c1e3812314b618544968b75126a2c1c2f186470e52299450b896b1dd61ba42538443051243ac52e92cd239a36346818e630dfe07740ac833f0fae0d1c0f0830485f33494536414982a6013c090865302910b9626184bb1f0613a449c42b181ea50e2144c4a70e521ba41c781230c7a43ac8e6813d872e002409cc289021e490a05ec0e921fa0b94237408f821a0b9423b846f012203a200dc523011e006c06991bb081a1e6c7148037027a04e405e848d067a107a05ece290de2323c24883e68037006c57d80bd0c8e0fa423a812f1dd60ac416dca2914a62a8437d84390b621dda158c6fb125a2dd42a893ac82cb288450c84390aa2268a00dc08f0a46006c24682b10db61b7419e847102ca0f5c98a8037083a0d2c9da83ed244505960b282b196f2006e097801b0886299416d895317c60ac216dc55127750ac66938d2e82cb023c36d83e68037148c190816514ca006c4968b75056245fc156c72505f1059600d892d16ea299423a8aef0dd2148c7be8165221e4eec29d92a109a5091616d817081bb2734514408f8a46023c1b9808f0a46091424680dd08c10916097808f0f361ba42918d19048a124456b864d1b65091604780b90a4646ec145879b0fee343c2e7408f825e023c1568491042a1ba45bc833d07ae2b5c181408f848a0ab424885230c8e023c22e4245825e0ab424882150a461ba418885fb221e0a2c1808d0f069228a453a8aa70bd2084c03c824508e50d2629182ad09220c441808b23042a0884221832f96c64512190c49108b90c06320910f042a11748e6833f1a4e0c02188c2ad0922148c532845d042a110c5b182b0860726ac180c9c9142d0ab629183010f622bec0978b23042a1bec4968b7515b2320c3b6853b228a1ba422182ac860304bc181830114ca190410a86fb125a2dd43928311042a1bec4968b750aa24352181c301042a1bec4968b7505622992180c2150a4611d437d892d16ea0c0c887864106022994188cde711b90c0e10a86fb125a0c0c1808b2316ea299452f90cb14b90c0e22184750a461ba43ae8ac9060643f42df84768607110c26982e50b210c0622184750a461ba48e68165162e3084881800885ff082c3e642cf8dd2110c167847285cb00247f784d2859f1ba423a844308c610b423742b18aa2409212ac18d09221012122caa10dae4334532423f82b238220b2c44302ca43f400484d3077216420b2c44308e611dc2ca83b909a904c62a08fa88167170c2ed89c4811b02cc04640d78bf6013c0a987168197037c21985fb009e054c40388331af2242c46c82b90c220524279813080df01bc06584cd08cd032e07786650b62234423a81670bce3f5a037c647016100ae2fd81750196037c2d880f700561ed40c685270d1a03bc2ef806f0b5614ec8da406f8f6a149c34680ef0bbe037c2d886d50542036c1db820302c900ae39b815d00de15048aa802a80df05742fd81750196037c02781530ed22544448890709ae1b9c015843309ce04c425e83b701ea1ca41508286805705840ae80f7070e032c06f85fb009e16c40a983a1047e254c4a88c45120e322c015842f112609642b88c53090601bc1a780d68057036c23a84a501ee17ec0278161070e08fc4a8890719160e1400480f509aa14ec0ba84d712ae37044a9886302ba032c06f85b1074200ac1db864d035d00ae43e8153036e3c440158255103e120471f423f82c2057478e8386845300a41db40cb8bf6013c374852b0196057412280f70ca608a40b0844305620e1c48a8913120e2dd46458d2b070a08fa114c0cb02ba091407b852b0dd217ec02785b105ca0e1c1678951045203bc21582ff01b508a62ef822885ff10bc7888893076e080456982c702010b9629580d0859f05748df8386856303dc0ae8443085646c407742458a561ba45d686dd08561ca47538245170629d47538ba315422eb423a843919aa44ca122c52b0dd22eb436e842b08ea1ca45d18541048a292c52184390a2d09167538029019714ac24887b5031a032c1e18244855b11d43ae84d509a62c5c95042a58732135214dc465072e1882144c10d1d9d0a061cc941e84eb13e47468454848b124492589c084770efc2e142359aa61da4190876a844b46341cb91cf03d200da104c399231907fe232861b072e00da0f4c10d289d06064248187053e06020f3cfe10ed20f641db41cb83b62dbc00a41b58aa210e41a688448343119488784d5072e31720cec399093a13520a6c29f033904de4968b750a8213ac1b540cb8f6a182c2d740938bc217740b340358dd600d41b78093019600a437d8935125a24dc6f78b0716ea2e3c5f88dc125ae) (ReplayFast.packedGroup 6 0x5602980bd0106190400f819b00524c6c37d8a151492278c4fe8087125e24d449b85eb16fa37bc5f8801506ae196c13a80b3221e139422a8437195e0c7c00640b38dce000c1458c5d067602ca00ac9fd0bd6285404389690bf61cdc6f08a430ca24344205801504ea05dc0e340bd8342020c02980bd094e03a4167819b266e133c253844308ea1b9c26990fd0a6e11da074c4a70006151444740bd8342014c001819b01d2066c05e85410342020c10f80530df624b45ba8c0f1a5636440d48fe914da00f44cc9131180502f60d0805313da105450f824f1ac5020e04180bd147227c412486fb125e2fe453e91371445020e05e8053152627c437380031446332c4968b750436303c39482a1055e0644253876101062b5a0c8c9f11446332c4968b8f032228e20a3c00305ce176c9d4827b0602194409840bd817a3b6437d892d16ea24bc5fc8147061e151c12840c5818a28c2128cd2b04a229ea187c053017a0c3a0a3c0bd00a600a476c86fb125e2fe40a385130dce443c0f4828b0849051e32080bd00a600a476c86fb125a2dd437381470a820ab43b4414780a627b450f8a791492021c219834b035d02f676c80530006068407486fb16ee02f2074c035028d02f60d081b90e52014c76c86e70df603a44968b8f0636110c25380bd08e50c6e8bf84150caa43fc0c88a368343014c00187250c820b9c2ed86f7125a2dd430e8651126645fc22184a703410c3e10a86fb125e2fe451a89ed143e44dc53c42c99e2a000a153c0991f2d007e00182a1003d0a964fc9049136509ee37484a703d1098e711899884a308546958a3713de37a45104221854a134c087805083d3000c15081e91d7906e60298ec103722f645fb9392843728e4549820797ee29320e5ca3913b2250c52641b9958a29220cdd2db0085014e00187b500a6234485c836908ea066c5418aa71542294c21985dd0b6228a4a3f892d06de1be20cdc0032172234423a87b506d2014c0cd85dd0395066e53e8a9b149a288c505843304060dbc5bf417b8aa609cc19141338fde0d04131861280db1fbc13187cd0fa2081c4ce87d712b60a3418781b904f60d0403640c9814e42d203dc4311435014e00188d10dba04ec3da80e5026614fc374852300a615e4693819b039625f42838a53170628a453a89f714220b246068de3125e24b449b85b517f22e3c5f88ce71faa388c064807900f611dc3e8832b0c8a101c10d40c980320944064817b013a15720e5d3a70dee195469f419b9a4e2a9c54d8a4d144627c45378a0b0aa210e41b782031bc630342da892d16ea2e3c8a690f1084e19b415b8772828310e40518e5c8277000c46886dd044104ce001847511a1000e001812e81a7543430840598336010a01dcb7d054e10dc09d400380b202e40b080031dd604cc03a803b145a295c52e820108660c8201dc05907460dcc0a081610006034c26c803b1c5104ce02c80b91dd6058400183470af21bec497893516fa37bc583896b14ae04cc52f843329d640a42268327145a072c52e80590de2058400184452235072e2ee86531b0a3a3418d87ef001a098c0e543278006016405c8eeb068e295c37d892f02c22df449b8dc1125a2e3c100832720b50d1e02c80b91dd61c8c0b0800314ae296c52f84330f360da445b85dd14820a2c37c8203120901de2a180770b090c8e03482188247013c891812081cf3ebc3e840c5940629f49488dbf1365016609780c51dd60dac1aa8123068e18f439280030df624bc5be832315062a6421984e7089a0cac37385c3259e3f246f0920f0d520164073432380063bac37d8355068e17ec1918a5706ef139c2a08433125e24b449b823916fa22445ba8dc10692113425d8fe90afe0c74387436b825e299410a8355018a000c4b58a5714b604cc5168a170866150481486fb0402250c497823911260a9c2d9813a86bb24bc8c1892c86ab03140148123068e290431e813906aa0d661cb918c86ab4734a27434b89ca1f2a1a3c347025d0d2627c8f34854f10cc5be82a6868f297453280c51dd61bec4968b75068b3c7452d4323818a296a153c891089e1d240614123825e0c8c39280c5024629943738641168e20f43ac8eeb0282176c6f0865114b604c40c782a686530e0c4b24323825e3f3c0628a65024624b45ba8a5b07e2063c82841a99442475450f418f8dce1fdc2b984a915ad031609780c5031e06a200dc0a50b6210cc1a6801b284650f42a982ec8353031426687b10c8e06a40018a57086629745208a1704063bac190cb7f13fd0c4621984f329810c1625089c2831f1c9431e87b1031d07be32882f3265d063e30591c2829f043c25084d282070bb412e40c5818a0c8c77580c5825e299499d80c503de21e46f040c5a676063c52e8a5f0df624b45ba91570a66124c1b487290dce193c15780c5029e473420e833b02060e4c1e542dd883a0cec16e4303a1960abc062406182b201820fdc4dd03f50b96218876b1812257403042dd872e0f2a0edc53b211d063e0978a652676063c52a8a5f03b624b45ba81ef22fe42043208a5f14aa076c4968b750e4a0a8e6f3876a8513043401b4283a36e01420fdc3d30d3907be32086e7029e46341cb91cc829f11d4249876080db01b40a78612831f2bbc09740c58e522b5c3a98083821a0a0a00dc32d071a0d141944003825e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c522843301d1001e03b8049000601a40c687b506d2016c68782150c8e02c44688475217209b429d8439010601fc5048007140101fe001804911a211d421c90b9010649940a58975154205d412340778c16012202dc0490006191c05888d108ea1b643da8069031a095c71092490c16014413682f1021614ec11b85db0132016c1b786f9125a2e3c77740698092182c034405b8006012446884752172059402d40698092000c32380b111a211d493287b50ebe265c21080e30212161c0c28307284212aa025c0030f6a4a7c24d8419192a12ac02581fd2001016e05c8a288093000c03f81bb00fe01a400180490c3e190404781c0809301a41c3807f02ba059c02481010242016c07b864900ee34ac0f38541094d01de4a98d4f2589016e374816700ee016c1db85410b921eac2f380ee811f1694001407f80d2000c03f808f058a0482047c06901be01fc0b0843301b60124080820102ce023c4df80f6811f058400180d10dce01a406d80490202080432383a318ba0f142e185b10be6064a03fc06901be036c0248101040205740a98003070e01fc30f80f704b2023c27383bd22f901fe034807f045102f60c3812080ff01a4090838701b60124080821500fe01de37380030f66191c05e4069809200540a180030f661b9c32380bd00d206ec03b85c91a1e016c10a88e9018a25f451f8a110a0e112c5298a750df22dfc49a892d088210fc5838ad90f9a02944ad8afe80ef281c51a8a9114921e5454c4069800600543d986e70c8e02f40bb80150286000c3d986e70c8e02f40248d0f00b6085403b80d1074610e4272828b18ba0e841e280e90b86176c2f986f9125e24b45fc8893277a2d2c7ea82172522097c0348a6c81d3292c5bf89fc80ef01dc00a814300061ecc3738647017a049c02d4077802a050c00187b30dce191c05e80491a1e016c10a8a0714f203a4548404980ee000c373805b028601240908167031e06ec1c385c90209063e024815d00ee1b9c02d80df09ce10e406d80030f66191c05e83b70406050c09085b1032623e42f98df4830f00142d880ca809301dc00187b30dce191c05e804902ef02e4474404980ee05dc0a180030f661b9c32380bd00b60dbc02481bb018a0b6a024c07702ee050c00187b30dce191c05e805b024e1c8c222804882ef050c00187b30dce191c05e805b140e287ca3b8a91049a052e21c8b7e828f16c41a0860e82871b9c00187b30e4a1452093c36f018a2a845088b83150603a62198b7e818b52b44fe82ef0bca398205ec577000502ce71c88d880ef01dc00a82c90381023e00a808f0381016e23a80030f66016a03fc201002a037c3b286e702a603dc0ae82591a3a15c44a9895116ea0ef405480a70146401c43e8c2509ce13e427e80cf00f20e7c1db807f03d501be001806f0241016e2428c1b0a26321a029d41f0629005600180150eca02e40dd86e701a20dbc5c6807700b6014c4bb8a0b14722dfc12382ad153501de00192650f3a1c8c16986f103a21e3416291e280a7005405c800324ca0dbc37d89371b8224b45c78ad9125e2fe45be81bb0eca2e3406884e50dce1e740b0805b00a602cc06283111762020c29e80768167005405c836f00061e747f2408393f62dfc51b4077886611346b9834900ed016e001879d0e46343c166805a80ef161403b81791072225c55a405397f228d41008fe5003f42dc5484015803e005402982c9259d01fe0c7800305422b5c3a88187021a050a00fc015003e2a8451f8215154e28444888935160e4b1200fc01500a628449678a3f12fa0c043288246802b007c05e801f00a600544a98be3059200a403f8a14802b02cc00f8083002a014c00182c900524c6c50a89fd06de24444968b8f2726196c12b876f055e40fc11940b3803e014c16480e8803f007c00a8053042a02cc54986fb125e24b45fc8b75028e144c0934147840e28e2093ca231472080410a86e700060a840d78ad7030e04345818142816708545b18053005202cc09393931d81049e00f851300060a8402980b3042a007c00a86e7035e2b5c0938187021a28dc5108a09028608048108910824f0c0c0c740b3842a007c029808f0396007c0478d0f042a014c01489fd142a24444978bf91cbe144c887408f8dce144c0f44083803e005402980030886129c72680b3010627640de4083802a007c22184a71c9a014c041808f1a4e00a49d389fd142a4e4c32a824d1f5103a650f803d149102ce00f808300a6023c10a8b630371023e253844308ea1b9c0d7808f15ad020e2538003221e31741cb8fc8803f014c0018083003e2a4c5118a7d0866139c50593a91e921ca4150835c803f00540298029003e03a40598003054202aa00fc0e9024e014c014801f149103a607481278a82347a074c2150106014c51a8a1f140e0c3410081951222273c497892d16ea2b6485987d700a629e44b98bf90402195c073408380a6020c5498a2306de051c99b8d628107014c074812701060dbc0218f571441049e20a8a1f061a45fc1b7923481d3000c392864105ce176c30e865118d645fa041c015016e1b9c04182e1067a4cdc4d581308107150469381310cc619844e985e9180635dc935814b024e1c2a00ac015010602f616493a8802b014c0418015033600a437d892d16ea0b24a2593a681674e9c5248f5713f9) (ReplayFast.packedGroup 6 0x269c1d783b30b02113429d842f0866025a07fc6fb142e24bc5d384fb0e7e0a2c4968b75126e37042e3823916fa200c483826704d207ac52e92cd0b6219948df80fe83d717ec1bb8139289d07a60a180251489079e37d892d171e2dd4604892f174e32e45fc82fd12ba206c26841bb96fa13c466983fe82ff0b1c086411f858e17ec1bb810c820b0abc08640ffa16e03fc0828999086a22a40ec8cea812f11a409c826f0732520204ac097012a04ba086c1392871025604b8029076e059c0ae838701e2096400481210022001478e85b106a6254c0868d4f012900260b3863b21aa3bdc4a980ef188a353c89985e71ffe002432884ad03fd041674d811f03cd03fe497892d174e2dd474d81ba812f025c53280970052290437d892d14b62dd40f480ff175e435207fc6eb0e662ed432887690ed615041578139157a363a04bc6fb125e24d45d38b0701fe04cc54c897d145228449678e9b0bca041455085b105f6493409b810d14ea025c052817f0e1a122c29a82971d4905fe1a685490dfa38d415389f6821b05fc08680c0826f24bc5d382711cd104362f9810c820b25f44968b8f0c763bdc53a913307de110c0828a3e81ff1bec4968b75005208a409b813b01fe07aa09bc0290df608a44968b8f16ea24d4583813703e625cc5358a07048612bc1f78443020a28d20f9c6fb045224b45ba80ff03e62fd46cc41f38df624b45ba8935160e36340f9822b06720bdc74980b51f8908ae5ba81f30bca0ce44ba8a6d069a01a42a388f704c907ce78e8a0881ff07cc221800901fe147a09bc0290df608a44968b75126a2c1c375833d0be63cbc121822b026e284c19489f917ea091a121ca910672281a09bc6eb067a17cc79780290df608a44968ad916ea24d4583822b018205fc6b1813728260834120c2010abd05fe375817e845717cc10f8207021908a64968b75272625a44fe87690eda3fa461685e505de18ec77b8a4300d20fbc4cc422382ca3dd4030421b8df224d44968b0716ea0ce2106ca37067227ea0ddceed023e06ec29a4207925a2dd42a084eb172e3fa424c41f38a8243520f5c18f1cc605920f4c34514b9025e37d892d15b224d4583838315322a8453a8a3f0b62178c1a6806704023e2c05285d5087a10ec4c480970f9a1fc471a41e79dda14d2086c4690dd6094c1848849021a132a030c47f1cc6018468141df927e1d0a0e8c44308f6022c09c819d0505072e5f9818d04aa473c01b83bb24b2088a0e3c2c7031a095412b82ea833b11940ce41c588f600220dec66b19921c320ddce93041a1da43b5854b0455000e00184da8373000c95340e180060382083c003020d06be00195048353000c0f941a180064c720c9c0031a69064600183d4831f000c93d418b800650d20c3c003258d05ee001935882ef000c9714175800625ea0b5c00302d505960018a9e82b7000c51e40f1800603c20a7c003144d052e00189f48287000c540413d80062a9209dc003152d04ce0018aac8257000c539412780060aaa08ec003141d04660018a50822f1ccc084839718bd0426221847b08ca1352004c469088604e408482810011042639980ff02720a12082c46901fe04e426540ff88d2132409e40af8006080c05740e989ca0352072d2a508421422041c7bd24861afc360841b0105034613191448197263404489de8193000c497892d112651fc057c201015d031631884f50a0102c637d80a1925e0094520408f8006298a045c469029d001e0c5800681131ef412b818d09224924120808b00a1020e0fc805080ff10a449740418082074c0fd4077840612fa037c2990a0a0224618406d8532141408e40698ab649ac0aa8e3480bf0a6431a812b0425014e0ef805280b71bdc4978b7d086232dc4968b8f28b60d3449a8b0717f22e14127856b013a0cb43f784270a6a206c0ef405388622dcc102895d0dee24bc0ad811123f9005600a86f6809710c4900805f11f1012637d892d171e2dd460484d080572e3c56c8b7508622c347f58c090ac21f641218a2c804f1bec194801587fe24ba003c29f00a5000e001804911a211d43da8369217249942bc800701ca148c09d802b096a265c00a80f70c4a2b5c0a9816701b604841c383b701de033c08c8649003210e407f85510496080c05085b500961dcc4a9895110c631144838f83229a388c04e80270265012e15c82b7084e1c3484c837480570124003813b0a46000c46886dd0dce0cda003c0490c16001c00a80db0056085402d806915ae0464001804911a21d349328015070e1ed41b483b70056040415a847501be10cc10190b90c9204840a980f70096154407780cb0ee603fc2da895312a2255c431886f10fa224448380c91f0605ec03640698092000c00a90b911a21ed41b483b708ea00ac0809265070e19243af828b056a15447ae877280b7001c00a80db00560124001811700b62b5c0c5806e8057000c0248015217249941c3812100d2063412b806f0056265a037c003009223443da874d20c901a600a80df019e021c0b3824b0006012446884750f6a0da41db8203217249941c386490db215446128b75171e1dcc5b2914c80b7037c067816700060124468847508661ed41b483b7217204843af828b0b620712003c049000642e4932800700de0e1a003c0490006234423a87b506d242e402d82151a1e)) (q (ReplayFast.packedGroup 6 0x24d44968b0716ea285c052c26700da288419c89f8805701241338089017e00ac0478a5712d629742188b0d0df616c43328c53125e24d4496905b174e2c1c5ba8b8f040a32e477682e50a6a044c5f4405b94aa29742f180a500c100ae04a8049017e0224047863b041204e452b81050df624bc496802b13fe17945be8bc714aa27947f5805a820b18ec1048a5708d2520c09c85f30df600ac31d820900a21284082402b8df6041c4978ba719722df45e3892d13fe28b401585e50d61041e8db80510942060c0568244820b24bc5be846913ca2ef4669832b09ca3cbc36b8220817f01240368089017e03ac095810516e2493a075c26701661bec4978935125a2df45838b75171e2f1c07485e5067229b41f7945b1fd6083404c8f9700b627ba074c11f195102fe044804904ce025403680b306ae06cc05f814b034204740c38165010e17942d881070df224bc49a8b7d11262c1c0bd82050eaa0ec400640bf812a012403681b3004202242f9842306ae099c05987bd17262df448386fb126a24b449b80eb160e2dd45c78bf1017e179419c89ef08622c346908bbd09ca0cac88f837d013a0d0c00686910eaa14ec45a81ee817f1bec4968b7501662f1c0949413071228242ad85590ed6079c22885b113322c9c0ec86168167280c53d85e5043501b631d8209283e0432024c0491452294c1c3813300a7009449783dd0df101260448095009203c40a980db01be0edc1018025119623ec4a8812f00a603bc218834d21e201b40598121002200142d88be901a620240eb81b7117e264465b85608167119431d80db01e200944a882a30046059a029c0f10522080c0c98121002210c42d8900309c22514043874301d2033a024c089012a02cc0508579009205d40a781430256068408c81b90bc61be4497893516fa2fe47888c672096253c2d988c3051a238c22b8106809315e434586fb125e24d44968b7d174e21f46338b75171e014c4b28a1b142a01ec50c943322562c341a68c531812361c2f186b30fb21c140248831117a0a4c87b84111d4a0d940e1832d05fe09e2029c6fb125a2e3c49a8b07125e2fe42bc868b004a07a46199285297e290c8788d870ab6079c2f1834d013228ac05f825700b60634035805300f21b3410c40b38112025405980a0839302c450b40b38166053c0d08119032607160b285b128fe24b437c85e5023902ce3de85f308462e4c5be8ba70166259450d8a1500f61beca19892d16ea2e3c604912b09a20b540f68a210106061425085aa836707b406a40b38df602cc0c9c7bd0be6108c0418185094207b42d540c18df602ce4978935125a00945838b7513fa0ce45254089811204bc0448a650112025406080b2820b04ac0c3849f02c9030606080730df6099c08281518bca047e2f18a00820b24b45ba8935160e32a419c8a5c8183110c37581d10182363a059c08901431bec50b80a1011d022604a847b00e61ef40a88089076e03c406d838701de00941a6889f11f6059c2f386ff024218ec232810508ca18ec0b3807301de11ec22186eb019e15b4195847721fa0c142694089812a054423d80730af21a2c05981750266053c09581190372178c37c892f126a24b45fc8c6715b204744928b7b1faa056c044814b003223dc673856d06da15641d582a90821032e53a8a530bc64e5a059c09508f601cc2bc868b124a1bec49a892d18ce2dd40a880b312ca28a450a8a1913f244ac8a7834d0bc60fbc03480cb142502ce03986fb125e0094529811f01650546039892508861bac23481510317030436f41518f7a11a40a8847b0886022c02881f9000e022416386eb006e0cfc42b847682a311ec221849d09aa0e4c042411f8f7a11ec03985790d16071431d8465017e04161828cda817f1bec4978935125a00943ef8c6716ea290c4fe89e30bc6453c1a68069003226343388e3b0ed502ce4978935004a2c1c52182ef093e292a041c63b0105025e245853509ea1cea03fc4f108661bec03f87ca812b025401480bf01b60e1c09780df02ba03c427d8097024200440028d9324de25144a3893f1c2a242c5ba843709ae363473181d90a9a266410e8201200d025e0ae80f109f60edc0a980b312a625444ab8e15174e0c646e08d930e7e0a2c14b809681670edc399863b02ba03c427d8d8d01fe04041008e9300de02cc0828574816710cc2a087691fd2194430d83850a3612ec059870a81ff363410f817f086615040a8876d1fd223b45728998817f02fc53280bf14b6025405f8a570052023c07f8a40817f025405f8a8302662a644be81931452284496786fb0bca2e1449789370a0218d45be8dc103920a2c13480971542158c85b40bf8052025434580bf023e287c09d89731492281c2f286f9125e24d44968ba7160e2dd456c8cb9048605e40bf8a3521560bf459d86b11e3611b20bcc4f1086632bc1ff411f812a00a405f86fb126a24b45838b7502f2062c0a7811d1b1a179411186fb0bf6047c1bb815b040204149904179812a00a405f83d10df503ae4968b75126a2c1c04380eb0672277205fc68b1436050c4b78a79148a280c2f286f9125e24d44968937174e1f7c5838b7515b2370474d83391b1a29ec0f98a3128860bf459d86b11c0a1c3429a81f7106e13fc0d985011aae02fc0bc41f3843e081c0bf41eb85161f6a04bc68b0bf6) (q (ReplayFast.packedGroup 6 0x13c45be8ba704b6114c108874280331a843b44013801a008421c83870aa2004404a85790d1601cc077834d00a6033c25788cb119e22443ef8c67160e004c0a282cb02ce179c00c9097009604841e780498562130a009c07301de0e1c02980cf0872059c2f3822f212e040409082c700260122029c073011101360789113117e2c8421981530242013c00285b11a262024307829705320132010c00d0042014c532807f819a2952029c021001a025450b808f00e600ae345896b00fe295a010c011001a02542bc868b004225f451484390056051450885e500a629d41a686f9126a24b41f787df18ce2c1c5c78a3f1672361c04c804b1f2e27da029c4390266108c2f98073150613c49848caf0df20cac4fb892d07c24aac5c781da805710e44be8133005629d42f186f9125e24d44968b7d0fbe319c5838b8f1672361c65d80990aa6014c54184f11ba62b3c03c818d00d6284412b83ef147d014e53a834d0af21a2c04489f71422012e4c68019032e07542eb402b887204cc0398a8309e200ac4fb83dd195d00ae0998073150613c42f98423255612ac1f98a1107c2179419593088043004400680950056053c0668021143100ae008800d012a1a2c01580e300961bec497892d171e014c257896d0376299a029c6fb125a2e3c5ba8935160e099c05081850f7a18ec86a8bf300a63382025c00d0056004404280e3009603aa042c00d0056004404a82670df624d44968b0716ea2e3c04280a181d20ce42a882f8810b18ec399924321aa012430d853b17e60e5404240898f7a071c49281ca80a736a46ce404ba48618ec6ce4049a4861ef4028941f03f2001c42480e4805702543de801104ce003421185f300e600ac0ba81430aa2012431d808305e6051408e86510bca1be44978935125a2df45838ffb0eaa0d0c01d83e109ca0cac06a817a809315440398143086605d40c38165023a17945bf86f91f3a24d44968351069e2c1c5ba8b8f131e07943b9402b812a004400680218042025416587bd04ce00ac37d892f174e4464723828b0c4a0bcc75d8c84805701cc3de80b31406154431d85e505e619447d440218be6020c03983570f7a008437d892f125a2e9c5ba8e470c4a07bc8bf402184ce02ca008c011025e00441db80f101b6009446583870056003404a8021095e03ba010c1850f7a0edc07880db004a21b4148820300e6037c27888c5019e0354955816d02de059c4dc810104ae01ac189813f024d0046008808f0022285c6eb8a41002300440998053145100460068095002225940a78a150042286c21984f1161a1bec1978c53125e09ac5d2402180e6033450c40118056025400680491bae038c0448dd7028610cc0ba81850f7a108c2f9855100221394025863b05e6047432885e5048e374c657815b00f2052c056825700d500461018021051a0a3c199814302ea0354008814b0bf6021c08e85e51ba61be4277892f125a14d44488b8f11520f8c59c839080431ef40c284230be6050c0ba802109ca012c81588c50c7601e40a582f309364aac08e865102da091c076825702b500863de8185084617cc0a180d50b56052c5c5832b00423b241be408980e6375c07140498d1604644b4804900fe2912024c073018d00ae01583b7012a003406d804901de03c401288cb095e0e1a024c0f10522080c1c385f300e6037c278812f010604840278005017a16c425b402b801a00ac27280a10092053c08c812b0406178c04481430866493c8cb892f0b662df45fc844d089e0cc422b8fd50239022604a8bf300550126050802b09ca003404a868b009225945148a151432178c280863501120a4c14a89a708f22fcc50d4049814200ac0068049012903062f18a4280931394826868b17e60122050c02b09ca003404a84230be601cc050814f0096020c047404b8232080c0998551028600440b2849b0b62012a050c00d012a01cc21c8357005613940508a29142a286c2a88b0d065e376434882b70572314c1a7831681430284029c05314a5028604a81c90be6020c06040898df2140431a8935125a0a545838b75225619da015c00d0056022451480a11431022604480cb01c704ac066c5e3196a12ba065cdd7018f290c050c4af1a8e1852044c0cb026501264b48a451486493c2f18179125d00ae050809500e617cc006808301aa0044514934b1ac50046008813314a627dc49e8a82802310e400882031bae05d40a58143030e05942a880870b62480427088331af20d44147828d11b209cc3fc401185de358a006c02b025e022401580df070e036c0248469012a01b409080050b62059c218800d01de0d3445285e71b622404717853b10a608042438101013237e47cb91cf01c607b4210830a801b037c0b3843100da04842d8801106ae108c2f981b3019e0084043800d104221b446588fb04820404066837d0686120c29d80c70dfd0336234833b239e37e2063c1b30f7a17640d280cd02e607b40fa400d886216c45be8907216e2ef4669860f040a0ec418e800c817f2e9c483873b0c1e1394294402b8092022404a802b14522994541857900da2a842d88a110bca2e3437c892f126a24b449b8b7d216e2c1c5c78bf1040a49345a180bf14ea508c47581571b0d02fe5c68133150615e41ab81b313ee2b3c0438bbd0a06031c00688eb212900ae024802b0df6) (ReplayFast.packedGroup 6 0x1d402a80b902c20dbc078807702ba048402783b709d616c41488743128a10e44194005801a004406d80130022036c006829d0022003411e8009002a249400f80df0862010c07785e7069a0e1c06d80f10042048402780050b621bfc71788fb041e2502010c0df08620d340068215047a1ef40c692490086036c31d802111962544837848700ba14ec04c806d08ca01ac1db8e6d00461dac328861b0732014490f81708043054c078868b004a06ec03683b6803f0634248825523ee03ca00ac00d042a08f4004801101b603c403980d501be13942188015076e0a4400f8121009e16c4a3f81de803f17cc24d92ab01aa063404180ad1b4203b41849468802b00240398011009a06ca008c00d0336003477580b7002228a40a78965001215e40068215043e1a2c02185e5003e01ec50d86f7002a314c4978935125a2df45d3887d18ce2c1c5ba8b8f286602946048a1522561f645eb80210a764aac50c834d196e516c4c18561022243dc0d182930416503413b4021802228a4004876922a6064c5fa401f801a010c2f287bd016e085410f80731432007c29d855108f6336a004c00d004e036c009802701b6003414e802704b205741c3800d004203bc02180290bce00240908005277100261db80f1001a085400480df09f6508c59f80fe8043009c12c815d070e036c078800d042a08f401483b7058e060477b80df09f6008409080050ade083c682402189f61a2c0bf80ff00422542013c00d0022066c50f8efb1452003410a821f016e00ac0138a18805728a450f800d1dd6085411e85f300561254852919911d100ae0a78a1b07a23c3437b40278bc6007a010cb7d178e06ea00fc06904c9004e067824b02cd00461b7800d801a0044097400d801a02e403a81610026059405784390109004e0098011001a02e401581608027004c006816101720044039801f00ea008401386fb125e0244516402180aa02c200fc013001a007c02b815e803f004c0068011017201d40b093c100e61bec752892f126a24b45d38bf9004a2c1c5c78e0f1866292c52189fd0182122c1a68b391d0e49342a9870c8027004400680b900ea1a2c37d8013003705840b284390b620322009c6fb125e2e9c0b08053004211f470780550c5e0ca451680970402006c2208013003d006e1008fb10fdd004600680b900760044080801b02c210e403a812100ee42dc4368037019e09040b3403780ea04840b08089076a03ba00dc16101e205742758075009e048403b85b100e1004601d800d0172004400d815b02c210e4057807502ca16c485b886d006e04ac044811d0482052a01bc5e31bc5006e008803b001a02e403a8161006e006c21c804b0b6201f41008b7f016620d45018087170e444a03eca3113c201f44fd404b94f627bc03e8a088037058421c804b0112054437c892f126a24b449b90b7160e2e3c102820112ce28c4517801b13f502260c687a70846126c06a92ab178231cc2b28b3d0c7e50da025c07514f625d451b8a0900ce179495586f90a762cf40e68260806f00442bc803b001a02e403a81610d1601cc03380370b62054437c892f126a24b43ef8c67160e2e3c21c8b43216e3194100855313c228bc4fd834d009500de008800d0922418c22482550a5a34cc0c686eb0f4e18fc18a8e25006d019e4ba8a3714da543c50483ef0df1009e51b8a6d028227ba008c03b001a02e403a8161087200440ad816504020212008c68b001a058403a80b900a6004421c803b06521bec013801314f1009e2788afd004d0046008800d017200ec0ad820101110046345800d02c201d405c8053007600442d88151014228d4535843900cd028637c85b105f60ca409b401180221a2c006816100ea02e4029803b0df624bc49684a3012308043df4011867a17cc00680b902c2125477b8625109230e404886dd08e231cc09a82870021014e548897509d614f421c86fb125e2f8c5d38891240e38cc2c684bb0752269a01dc00d017201d40b0805500a610e401d80f100ee048402783b701be0a442788743128a16c4419403b801a0584029843900ea015405c803b038a046201dc161087201d402a803b012a028410180b3127a29ec5bf8a02816727745bf89ee814329144f189fd00fb13c403e40958812095c0c682d11679014e006807500aa02e40b0805301e201dc090804f076e10e42d88291101224fc39e4053801a02e402a80530232080c044c161087201d40b2808596fe0472029c00d017201d402a821f02c21a2c029857900e6021404481510df102264978935125a00945838b8f1486292c4f180c113fa127c71185b108724934258408585a61e9c24882550a5a2e6a029c00d017200ee03a805502c21bec010c92f17f200946198a491496004e29e83de80231bec7e9892f240e2922006c021025e00841c380db02a603c40088267001a02542a884390026037c278804d01de0d34a11894b11960cb444884bb070a059c2f39097024200ec31d8733028a490c30d404d81e2037c27883870aa2036c2f98053019e021c669804d117e020c44180c301ea0212029c5f308461ef406d80d52556014c1658169010a321435f8c7304fd0216165943880a74aac06a849b0be6108c21c83870aa21ef404184ab0242013c002810b07e621246398379026a0cac02989510e5a1dca029c0f101be)))) (q (q (ReplayFast.packedGroup 6 0x24d458385dd0082017c3668205229e1d540814041925a2dd432d876902b224bc5d387e9126a2c1c6f780410ac218c48a786ed1331010632d876902b2222415f81dd27020102026c7e90bba280c4b18cb90e121d540234045925a2dd432d876902b214ec1578b8f126a2c1c018844308f6011408b903112ea29b44f79441229e1d5430c8792808f19140f0804680970b1c0b08017000a110c23d903108be29d408b8011069a14ec3288ffa808b24b45ba865b0ed2056429d82af126a2c1c221847b022e40c4536944103ba03ea00acab9125e2e9c3f4892d16ea24d46f78bf904022d4c00a402b8fd21c2465c85608027008c00b80050056259405c82d91452004c50a86f920922fbc0d5892f126a24b47d482af05720adc5d38b0716ea2e3c2ac875509be286c221847b206228643c98099084e4ccc119402b8046005c55c892f126a24b45d38bf9004a37bc56c8b8f186627f40158d0f145600de0cc9321003a0114702402b8bba27f43f48579000a087c0158161192211647078439018a278c07c85350c4e194c711800e8057177455c892f126a24b45d38bf9004a37bc5838b750fd230cc52981630cb62fbc7d4855b1332074c0ee825d0bae1b341a6805f03f500562ee865b1aa60052011c00514460dbc2978a0b005624bc49a892d04ce2df45838b7515b22e3c01b89f1048228e402a8aa70672453c54d802301a219c48bf4023800a005c51c8055154e453c16382671446008c53e929319a6377c272803b00863aec5e2829f05bd010e045819d00a100ee13381cd178a26645ca4037800a288c1b7852f125a2dd449a8b070056099c4978a0b12ee00dc53e929303760584553833903ce2a6c51c80ab053e3a3c1124037800a288c1b7852f125a2e3c5ba892f141625dc00b8031167210e401b8a3904024c84449823f016900de02a8aa70aa212ca018c6eb092205842218469029a02ac0c54023800a293400b844308f640c40458d2714de49cc03486ff15360674a0f8051022e073429d87a1133249aa00fc55b05721db200bc005003e008c09e8ac7125a2b6400b815b023a00a60cc8190804f00c432240178046053c00f814b049e001409e8ac7125a2e3c49a87df0bba04ec0ba811d002e05848a091511672388c04e834f05da04540d64017843e0014011813d003e2b1c4968b75126a2c1c0a7814b049e177409d80e1035e05dc0148d8d026211a40308df902ca473c00b829a8047007c00280271db2008c50f897315260c3451a8a07215627b455c820127461ac4990892f126a24b402f8ba7160e2b64116809f013609f46b585b30fa21914318873b075a47aa011c01f004e3b64002802312ca02e416c8a1313be288c51489f90dee347c1528199125a15342a586cb0d9a2b64092871e8047007c013802302c213ac01b8ed901262ae406285010c6a24bc49689370c660a641488891171e3704194803a804700dc002802301c100de76c800512ee28e4505802b13e21794297820103324c849d186b1125e24d4496893717c6017c1578ba70fbe2c1c56c8dc1045a027c01b80e102c213ac73486350516010c17d8ebb1535010e4d386751f16036201bc19915b208b404d809f16ea4c842f28f1b05761c7c38681f71d8a37c41b8403185ea1f42013c01f000a009c0188037061a281c9d18055149100de0cd8161000a13ac37d892f125a24dc5d38891004a2e3c5f88dc10b1a3a6c734873f25ae0a2c01b8631007714d44158c372282046c62c403782c213ac0158bdb01ea30da011c19b0045007e002801f02ea053c08e836f0a5e24bc4968ad9171e00dc0ad820103324c8411681550076058421c8b39016a224a01dc14f06de0474002852f126a2c1c09e8201125a2b640cc822d264205545ba892f17f2024c09d817501c206bc6c68d531ad61f642d987cd00ca30a201bc005003e053c1b7852f125a2e3c09d8257006e0ff40b04037800a007c09e8093029e0dbc07081af031e3ea200fc0b7000a00dc10a803b0062007c4b98a93061a28d450390ab0a5e080499093a3125a2b64116815504fa007200fc037016e00ec018804302c213ac10a8005012614bc2808635125a24dc3198299171e3704194801e808702dc01d816109d6085400289771472282c29785e504021ac449b850100be37044ec80a10b020ebc4d3403b842a0014070803b12e63f6c51a8a07003a14ba01dc215000a00ec8248d98807708540118215000a25dc51c8a0b0a5e17941008199264224bc49a892d126e1ac402f82bd05762e9c5838b751b823c6c38587d9064a158201bc005004e00c402a803714920c349d18a06806f009c018836f05a61bc40b082570df624b45c787ed046d00ae52690611415009e00280e1004e0dbc01b4027800a0384014821f004e287c4b98fdb15260c345038fa90a5e2fbc2ad892f126a24b42ac8999174e37bc3ef8b0716ea44040cb8e3b0fd21d542eb8361131e017c0204027800a03840158026806f1a7c68f8a228057008c00286fb125a2dd450589d90bca50447d486510021009e00280e12752008e32d8d98804313c481480e6803f14f44dd9140802b15843e782350d39004e10a80051426288c50a82b517dd00461638bc4801b0a242654009a5b611ac06d4005801a001405c80590012001405c800d042a0254021836f08d500260068215000a) (q (ReplayFast.packedGroup 6 0x1b6c22c810102c210e481880ef069a33c402b80ce802300340b0800f01e20574275800501b610e4008817d024201dc2d88cd880230044007800d02ba058407884eb059a036c02a8101040207ac75d4011801a058400780f102ba13ac06d904d076d0036002800f070e03dc06d80f10cb6008c06f8431003e0edc006917d1b2e154427889510242006444887330c4a417c25d400d801e036c00280f7070e008c06f801f076e10c432d80f1002203bc2ef834d034e21ac2ad800d02fa0484262803521ba23ec4cc890703b2135a006c0ef01ee037c218886b0ab6069c1a685df0cb6054c0788167006200340808201033206542eb87d911f62e9c01540318c860d62008c00f01b6001407b83870046037c00f865b01e20d5c008817d024200d4080803102ce024c0b187690ed601842ad89991a9e07c448b8122806b16c4218815301e2080403790b7200633647b08951128a140c2ad8559037a1fa429a401186ae003c06d800501ee0e1c01180df003e0edc32d80110af2054c07881670126009c0068101040206640ca806f19560af401a8917128a254c1af802b02c6011201ac86f1a9e38141f585d6801b11a40064027891e009a018c005001e03dc04980db070e008c06f801f076e196c0a980f112a6254470a88631a9e2e9c3aa87e919721c2422b86451132078419a8217177a0a2c05580ce804f190c16e401f82a603c410180250522254400f90c702c6137c4a288632006085c2d980810439008e0078387000a03dc32d801101b603c40118167012600a4018817d024200d42d880ef114a38f401388fb088611a429d80be8063003c0678023070e001407b865b01b600c40778e2b1c7a009c080853b058e045a018c00f019e008c002838701ee036c096917d0aa2254c437803104820402018c00f000a0cf42468733070e03dc32d82c70042139423890fd287100a6002800f01ee024c0b3865b01b6054c078803122fa10e42a88951174e224448387e91c1e00dc077802902fa048485b8205028d00de8be89531a9e196c1a681b50bae02640cc8f97020100a639983d71d1e18849078385283e0122013cb511ca5008e00281c0802f03c427d8005070e03dc06d801706ae0d8a008c00f02ba00141c380f701b6054c078865b02ce024c0e08259194a3454077895312a2255400b886f1a9e2e9c6f780df0eaa3a6c3f483a50a6a19144c381e1216e20cc090884d0e66040401084e509d6006c2a28443002224cc2694021801e51340d4401b89ca13ac2218e4c802f13ec286400b84021be402f892f125a2e9c5fc8b7515b21fa40058d531676273c062818880270664497892d003a224c56c865d0a2208b2007c005001e04f40a780210296093c55c892d15b2047400b801300aa00a40ad40138026005e007811d000a04f40a780210296093c55c892d15b2005c0bb801b08b209040ad4021800a003c09e814f02ea0dbc08e8ab9125a2b64010826700460154057803702b5008e010801384ce0014007813d029e0dbc55c892d16ea24d4583811d0bba05d40d781331f521dac0ac855102c60074030801302b50086002800f027a053c1b78ab9023a05d408c8177040632440ad93210566246c00e865d0169004e0108164801f004c00780230bba02e40028a29000228840139049042a2b1c68f8d37125a156c2ac8b7500421daa013c017002602e40118a29000228840078a15033606340138d37092202e400286eb1452110c23d8039033a286405d82e31d56104a013c9650bba286c03d80268073110c23d8e4c804f1bdc6298d1f125e24b42ad8ba716ea137a009c36f001f001400780b905b21be44968b7501ba003c01180b914522fbc00282d920923ea40ac86f9000228844b280130ab200840318a1280431ccc4968b75055e099c10f803b13321bb431282090c4201441cb810f0995003e00982670046005c2ee8ab9125e24d44968ba717f222445838b7515b21fa400780c51c1e00bc01c800b0a6a191402588a908721d540f080e721be224c01f8027109a3e6c51b84030db6011c0108a30808f0b340d8814d1d75009e005864503c21a044088561111227ec0238027014e30a404683670585002e0058c2912cd012e00780170026008c01786510ca610e401c8ab9125e2e9c70785dd018a1fa44968ad90ac219141fc804b059a2f1451b8a0904022134449404b947e28440548850807315e4133802f157224bc5d38e0f0bba03143f4892d171e24d45838def1122087c163805512fa10e42b085350c8a222442588a9142201343aa81e10fa2437c0df803f058200e42a787d903e2065c0f1403992fa17740028039167201163ec81f103f500fe21c803f0aa603f471b402f957224b45ba917c801f008c55c892d15b2004c1338161008a28444be800f147e2144100801d015209f4990400f82c201144be8a1100462ae44978ba70fd224b45c78935160e37bc5be85dd00260b1c0258a83171a32e43848535005e191444d804f0eaa07843e884572052105c10983350e72508ca2d8157001d013e0b0804d8ca22f1492e404580462ae44968b75126a2c1c4978bf9174e004c00b80010cb62fbc3b482af0a76011410f820116a6013c00e804c809f110c23d81172062019a022c65b000224d4583892f17f22e9c2ee82670af20114026835b125a2dd432d876902b2) (ReplayFast.packedGroup 4 0x13dc61f80df0292035c246833d08e2055403c87fe8013003c0018009000a003c1c38003042a03dc078800d01de177c0b381c1006e02ac14591cf006205f4090932b0e790036003818d001e001407b83870cb6000c10a80f10936059c04981c1015600a414591cf01be2564003841d001e001407b83870cb6000c078848f004e169c0be81210a7639440cf91e8800f001c0018215047a370a003c00f02ba001407b83870cb6001c06f8259002e3452003c005001e03dc1c3865b02ba000c10a80db01e209646528d1501de254401283b7058e001c27584391039001e00780f101b60e1c68a8951004a0edc0018469000e00260048166800f000c10a800f01e2006c0104003801e00340b0800501ee036c21c801900aa04041008003024226fc0b34003801e0044006801900aa0404166816108721ea406d80f1000a100c369801f01be13c4011818d21ae2cf40fe8003062a02ec14f91cf1d1e08ea001c49b031a1ea40b08b3d03fa0b5c2d48f25000e0f04001402381be08040678cd3014622fc56c8b8f044e202200fc019001a003c008805517e6100c36d8161087240c402b8230803300340b0800f0872036c07883b7003204842d882e88033003c1db801901be003c06d80f1001a0e6c0b04019801e003400880f101b600944658bf30806))) (q (ReplayFast.packedGroup 3 0x537c084401180062994001808f00063bac008821f000e2ae40068007001215e45f785dd125e00945d38b7d000625ac52b9433008100460068005000600f4775800914be0044017812c802300140018d270df224b45ba8935160e087c0048a5f148201fc52a805b17de058c221847b00d20abc01d80428013000c004812e801f000c047400d8006285a004c00501c2000c77586fb125a2dd452d800500063842003c003000a297a001c00700060854002800f01ee036c078800902c2116402a817d024201dc1db85b10ca6009414888fb08721314a3f86d1106620d406980ef127e217448481b70e86322c01984e509e2) (q (ReplayFast.packedGroup 2 0x1545204001800604bc0018a65000600440e78005001a003c000800712d628b48068a571572080400e8b0d00de0052000c007000600440e78009000a28b4806802d00022ae42468935125a29545838b8f1b9900060088003039e003c0068009000a05ac52f8a2d201a00042ee8fa914ba002c29d847b025a) (ReplayFast.packedGroup 1 0x2400080b90006001452f8007039e2ae4516820102c225ac21c801313fd001e0038009800604ba003c001000a000c05c808f1dd6297c55c892f004a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307565 : (runProg 6 (evenMask 217) (s2307565,get4 s2307565 0) p2307565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h58 h59 h61 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307565 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1220 57),(R Z4036 u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2017,Z2704⟩,⟨⟨Z431,Z3595,Z431,Z431⟩,⟨(R (R Z1476 u85 85) u89 89),Z4121,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,(R u43 Z2188 43),(R Z2853 u115 115)⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,Z1624,Z2345,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z771,Z3940,Z771,Z771⟩,Z1850,(R (R Z2456 u44 44) u64 64),Z3251⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3433,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z1325,(R Z4058 u90 90),Z1325,Z1325⟩,Z2051,(R (R Z2751 u85 85) u113 113)⟩,⟨⟨(R u43 Z481 43),Z3654,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1511,Z4161,Z1511,Z1511⟩,(R Z2270 u107 107),Z2886⟩,⟨⟨(R u6 Z642 6),Z3835,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u1 Z1650 1),Z2366,Z3104⟩,⟨⟨Z957,Z3979,Z957,Z957⟩,Z1905,Z2476,Z3296⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1378,(R Z4077 u32 32),Z1378,Z1378⟩,(R u57 Z2083 57),(R u114 Z2784 114)⟩,⟨⟨Z533,Z3708,Z533,Z533⟩,(R Z1557 u32 32),(R Z2301 u61 61),Z2907⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1741 u66 66) u97 97),Z2385,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u6 Z1065 6),Z3997,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1946 70),(R u114 (R u82 Z2587 82) 114),Z3312⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3564,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1423 u84 84) u90 90),(R Z4099 u32 32),(R (R Z1423 u84 84) u90 90),(R (R Z1423 u84 84) u90 90)⟩,Z2152,Z2814⟩,⟨⟨Z566,Z3746,Z566,Z566⟩,Z1576,Z2327,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1806,Z2411,Z3209⟩,⟨⟨(R u7 Z1130 7),Z4017,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1978 7),(R u51 Z2654 51),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3410,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u57 Z1232 57),(R Z4043 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2025,Z2712⟩,⟨⟨Z440,Z3608,Z440,Z440⟩,⟨(R (R Z1480 u85 85) u89 89),Z4136,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z2858 u115 115)⟩,⟨⟨Z609,Z3805,Z609,Z609⟩,Z1628,Z2352,Z3086⟩,⟨⟨Z778,Z3949,Z778,Z778⟩,Z1864,(R (R Z2460 u44 44) u64 64),Z3257⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3439,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1344 u59 59),(R Z4062 u90 90),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2061,Z2756⟩,⟨⟨(R u43 Z493 43),Z3661,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R (R Z1529 u86 86) u90 90),Z4165,(R (R Z1529 u86 86) u90 90),(R (R Z1529 u86 86) u90 90)⟩,(R Z2274 u107 107),Z2890⟩,⟨⟨(R u6 Z650 6),Z3841,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1661,Z2371,(R u121 Z3138 121)⟩,⟨⟨Z969,(R Z3983 u90 90),Z969,Z969⟩,(R u6 Z1915 6),Z2484,Z3300⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1385,Z4082,Z1385,Z1385⟩,Z2124,(R u114 Z2791 114)⟩,⟨⟨(R Z551 u44 44),Z3716,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1562,Z2305,Z2911⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u43 Z1751 43),(R u43 Z2389 43),Z3187⟩,⟨⟨(R u6 Z1077 6),Z4005,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1951 70),(R u51 Z2606 51),Z3317⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1429,Z4104,Z1429,Z1429⟩,Z2158,(R u51 Z2819 51)⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,Z1584,Z2331,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1822,Z2422,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1993 71),Z2664,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1275,(R Z4047 u84 84),Z1275,Z1275⟩,Z2035,(R Z2722 u61 61)⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨Z1488,Z4142,Z1488,Z1488⟩,Z2262,Z2865⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3823,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1635,Z2357,Z3096⟩,⟨⟨Z789,Z3957,Z789,Z789⟩,(R Z1875 u5 5),Z2464,Z3261⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1348 u59 59),Z4066,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 (R u43 Z2067 43) 57),Z2767⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z3668,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,Z1545,Z2281,Z2896⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1704,Z2377,(R u121 Z3148 121)⟩,⟨⟨(R Z975 u18 18),Z3987,(R Z975 u18 18),(R Z975 u18 18)⟩,(R u6 Z1923 6),(R u57 (R u51 Z2499 51) 57),Z3304⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3524,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1395,Z4088,Z1395,Z1395⟩,(R (R Z2141 u44 44) u58 58),Z2806⟩,⟨⟨Z556,Z3722,Z556,Z556⟩,Z1566,Z2313,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u51 (R u43 Z1763 43) 51),(R u43 Z2394 43),Z3198⟩,⟨⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1965 7),(R (R u51 Z2615 51) u59 59),Z3321⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1434,Z4110,Z1434,Z1434⟩,Z2165,(R u51 Z2824 51)⟩,⟨⟨Z578,Z3760,Z578,Z578⟩,Z1615,Z2335,(R u121 Z3038 121)⟩,⟨⟨Z735,Z3921,Z735,Z735⟩,Z1833,(R Z2431 u107 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1170,Z4028,Z1170,Z1170⟩,(R u71 Z2000 71),(R u114 Z2684 114),Z3375⟩⟩⟩,⟨⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨(R (R Z1293 u18 18) u58 58),(R Z4051 u90 90),(R (R Z1293 u18 18) u58 58),(R (R Z1293 u18 18) u58 58)⟩,Z2042,Z2729⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,⟨Z1500,Z4146,Z1500,Z1500⟩,Z2266,(R Z2881 u64 64)⟩,⟨⟨Z633,Z3829,Z633,Z633⟩,Z1639,Z2361,Z3100⟩,⟨⟨(R u51 Z907 51),Z3971,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1892,Z2470,Z3292⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1372 u83 83) u89 89),Z4073,(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,(R u57 (R u43 Z2076 43) 57),(R Z2779 u50 50)⟩,⟨⟨Z528,Z3689,Z528,Z528⟩,Z1550,Z2291,Z2902⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1730,Z2381,Z3178⟩,⟨⟨Z1019,Z3991,Z1019,Z1019⟩,(R u70 Z1938 70),(R u114 (R u82 Z2580 82) 114),Z3308⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1408,(R Z4093 u32 32),Z1408,Z1408⟩,Z2145,Z2810⟩,⟨⟨Z561,Z3737,Z561,Z561⟩,Z1571,Z2323,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1800,(R u43 Z2399 43),Z3205⟩,⟨⟨(R u7 Z1124 7),Z4013,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1973 7),(R (R u51 Z2620 51) u59 59),Z3328⟩⟩,⟨⟨⟨Z421,Z3583,Z421,Z421⟩,⟨(R Z1453 u61 61),Z4115,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2169,Z2840⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,Z1620,Z2340,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3933,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1846,Z2435,Z3244⟩,⟨⟨Z1198,(R (R Z4032 u84 84) u90 90),Z1198,Z1198⟩,Z2005,(R (R Z2698 u84 84) u115 115),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 Z1223 57),(R Z4037 u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2019,Z2706⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨(R Z1477 u89 89),Z4122,(R Z1477 u89 89),(R Z1477 u89 89)⟩,(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z2854 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3792,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1625,Z2346,Z3083⟩,⟨⟨Z772,Z3943,Z772,Z772⟩,Z1851,(R Z2457 u44 44),Z3254⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3434,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1327,(R Z4059 u90 90),Z1327,Z1327⟩,Z2054,(R (R Z2752 u85 85) u113 113)⟩,⟨⟨(R u43 Z484 43),Z3656,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1517,Z4162,Z1517,Z1517⟩,(R Z2271 u107 107),Z2887⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u1 Z1653 1),Z2367,(R u121 Z3132 121)⟩,⟨⟨Z959,Z3980,Z959,Z959⟩,(R u6 Z1909 6),Z2480,Z3297⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1379,Z4078,Z1379,Z1379⟩,(R u121 Z2096 121),(R u114 Z2785 114)⟩,⟨⟨Z535,Z3710,Z535,Z535⟩,(R Z1558 u32 32),(R Z2302 u61 61),Z2908⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,Z1746,Z2386,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z1067 6),Z3998,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1947 70),(R u114 (R Z2588 u113 113) 114),Z3314⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3566,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1425 u84 84) u90 90),(R Z4100 u32 32),(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2154,Z2815⟩,⟨⟨Z567,Z3749,Z567,Z567⟩,Z1578,Z2328,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u71 Z721 71),(R Z3905 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1811,Z2412,Z3210⟩,⟨⟨Z1132,Z4018,Z1132,Z1132⟩,Z1979,(R u51 Z2655 51),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u57 Z1235 57),(R Z4044 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2028,Z2713⟩,⟨⟨Z442,Z3610,Z442,Z442⟩,⟨Z1481,Z4137,Z1481,Z1481⟩,(R (R u43 Z2196 43) u59 59),Z2859⟩,⟨⟨Z610,Z3806,Z610,Z610⟩,Z1629,Z2353,Z3087⟩,⟨⟨Z781,Z3951,Z781,Z781⟩,Z1866,(R (R Z2461 u44 44) u64 64),Z3258⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3441,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1345 u59 59),Z4063,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2062,Z2757⟩,⟨⟨Z495,Z3663,Z495,Z495⟩,⟨(R (R Z1532 u86 86) u90 90),Z4166,(R (R Z1532 u86 86) u90 90),(R (R Z1532 u86 86) u90 90)⟩,Z2276,Z2891⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1693,Z2372,(R u121 Z3142 121)⟩,⟨⟨(R Z972 u18 18),(R Z3984 u90 90),(R Z972 u18 18),(R Z972 u18 18)⟩,(R u6 Z1918 6),Z2485,Z3301⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1389,Z4085,Z1389,Z1389⟩,Z2135,Z2793⟩,⟨⟨(R Z552 u44 44),Z3718,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1563,Z2306,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u51 Z1752 51),Z2390,Z3192⟩,⟨⟨(R Z1079 u18 18),Z4006,(R Z1079 u18 18),(R Z1079 u18 18)⟩,Z1952,(R u51 Z2607 51),Z3318⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3572,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1430,Z4105,Z1430,Z1430⟩,Z2161,Z2820⟩,⟨⟨Z575,Z3757,Z575,Z575⟩,Z1585,Z2332,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u71 Z729 71),(R Z3913 u32 32),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1823 u44 44),Z2424,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4023,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u71 Z1994 71),Z2665,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3420,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1290 u18 18),(R Z4048 u90 90),(R Z1290 u18 18),(R Z1290 u18 18)⟩,Z2038,(R Z2724 u61 61)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3629,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨Z1490,Z4143,Z1490,Z1490⟩,Z2263,Z2869⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3826,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1636,Z2358,Z3097⟩,⟨⟨Z790,Z3961,Z790,Z790⟩,Z1880,Z2466,Z3262⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3465,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1369 u83 83) u89 89),Z4068,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,(R u57 Z2070 57),Z2768⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3670,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1546,Z2283,Z2899⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1715,Z2378,(R u121 Z3149 121)⟩,⟨⟨Z976,Z3988,Z976,Z976⟩,(R u6 Z1924 6),(R u57 (R u51 Z2502 51) 57),Z3305⟩⟩,⟨⟨⟨Z315,Z3534,Z315,Z315⟩,⟨(R Z1398 u32 32),Z4089,(R Z1398 u32 32),(R Z1398 u32 32)⟩,(R Z2142 u58 58),(R u51 Z2807 51)⟩,⟨⟨Z557,Z3724,Z557,Z557⟩,Z1567,Z2315,(R u121 Z2930 121)⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R (R (R Z1796 u67 67) u97 97) u107 107) u115 115),(R u43 Z2395 43),Z3199⟩,⟨⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1967 7),(R (R u51 Z2616 51) u59 59),Z3323⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3578,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1440,Z4111,Z1440,Z1440⟩,Z2166,Z2834⟩,⟨⟨Z579,Z3761,Z579,Z579⟩,Z1616,Z2336,(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,Z1836,Z2432,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1176,Z4029,Z1176,Z1176⟩,(R u71 Z2002 71),(R u114 Z2685 114),Z3376⟩⟩⟩,⟨⟨⟨⟨Z162,Z3427,Z162,Z162⟩,⟨(R (R Z1294 u18 18) u58 58),(R Z4052 u90 90),(R (R Z1294 u18 18) u58 58),(R (R Z1294 u18 18) u58 58)⟩,Z2045,(R Z2747 u113 113)⟩,⟨⟨Z477,Z3641,Z477,Z477⟩,⟨(R Z1502 u32 32),Z4158,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2267,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u1 Z1644 1),Z2362,Z3101⟩,⟨⟨(R u51 Z916 51),Z3973,(R u51 Z916 51),(R u51 Z916 51)⟩,(R (R Z1900 u69 69) u97 97),Z2472,Z3293⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1374 u83 83) u89 89),Z4074,(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,(R u57 (R u43 Z2078 43) 57),(R u114 Z2780 114)⟩,⟨⟨Z529,Z3690,Z529,Z529⟩,Z1552,(R Z2297 u61 61),Z2903⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u114 Z1731 114),Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z3992,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u70 Z1940 70),(R u114 (R u82 Z2582 82) 114),Z3309⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3550,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1411,(R Z4094 u32 32),Z1411,Z1411⟩,Z2147,(R u51 Z2811 51)⟩,⟨⟨Z563,Z3739,Z563,Z563⟩,Z1572,Z2324,(R u121 Z2937 121)⟩,⟨⟨Z709,Z3895,Z709,Z709⟩,Z1802,(R u43 Z2401 43),Z3206⟩,⟨⟨(R u7 Z1126 7),Z4014,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1974 7),Z2647,Z3331⟩⟩,⟨⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R Z1454 u61 61),Z4118,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u43 Z2181 43),Z2841⟩,⟨⟨Z592,Z3786,Z592,Z592⟩,Z1621,Z2341,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z763 u32 32),Z3935,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1847,Z2437,Z3245⟩,⟨⟨(R (R Z1210 u84 84) u86 86),(R Z4033 u84 84),(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,Z2011,Z2700,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3401,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1226 57),(R Z4039 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2022,Z2707⟩,⟨⟨Z434,Z3602,Z434,Z434⟩,⟨(R Z1478 u85 85),Z4132,(R Z1478 u85 85),(R Z1478 u85 85)⟩,(R (R (R u43 Z2193 43) u44 44) u59 59),(R Z2855 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3801,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1626,Z2348,Z3084⟩,⟨⟨Z775,(R Z3945 u84 84),Z775,Z775⟩,Z1852,(R (R Z2458 u44 44) u64 64),Z3255⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3436,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1336,(R Z4060 u90 90),Z1336,Z1336⟩,Z2059,Z2753⟩,⟨⟨(R u43 Z487 43),Z3658,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨Z1523,Z4163,Z1523,Z1523⟩,(R Z2272 u107 107),Z2888⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u1 Z1656 1),Z2368,(R u121 Z3136 121)⟩,⟨⟨Z961,(R Z3981 u84 84),Z961,Z961⟩,(R u6 Z1912 6),Z2482,Z3298⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1383,Z4079,Z1383,Z1383⟩,(R (R (R Z2112 u73 73) u97 97) u107 107),Z2787⟩,⟨⟨(R Z549 u44 44),Z3713,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1559 u32 32),Z2303,Z2909⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,(R u43 Z1748 43),(R u43 Z2387 43),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1071 6),Z3999,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1949 70),(R u51 Z2595 51),Z3315⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1427 u84 84) u90 90),(R Z4101 u32 32),(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,Z2155,(R u51 Z2817 51)⟩,⟨⟨Z569,Z3750,Z569,Z569⟩,Z1579,Z2329,(R u121 Z2975 121)⟩,⟨⟨(R u71 Z723 71),(R Z3907 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1820 u44 44),Z2416,Z3211⟩,⟨⟨(R u71 Z1144 71),(R Z4019 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1988 71),(R u51 Z2656 51),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1237 u17 17),(R Z4045 u84 84),(R Z1237 u17 17),(R Z1237 u17 17)⟩,Z2033,Z2719⟩,⟨⟨Z443,Z3611,Z443,Z443⟩,⟨Z1486,Z4138,Z1486,Z1486⟩,Z2260,Z2860⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,Z1630,Z2354,Z3088⟩,⟨⟨Z784,(R Z3953 u32 32),Z784,Z784⟩,Z1869,Z2462,Z3259⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1346 u59 59),(R Z4064 u32 32),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2063,Z2761⟩,⟨⟨Z506,Z3665,Z506,Z506⟩,⟨(R (R Z1533 u86 86) u90 90),Z4167,(R (R Z1533 u86 86) u90 90),(R (R Z1533 u86 86) u90 90)⟩,Z2278,Z2892⟩,⟨⟨(R u6 Z653 6),Z3858,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1695,Z2374,(R u121 Z3143 121)⟩,⟨⟨(R Z973 u18 18),Z3985,(R Z973 u18 18),(R Z973 u18 18)⟩,(R u6 Z1920 6),Z2486,Z3302⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1390,Z4086,Z1390,Z1390⟩,(R (R Z2138 u44 44) u58 58),(R u114 Z2796 114)⟩,⟨⟨(R Z553 u44 44),Z3719,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1564,Z2307,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u51 (R u43 Z1754 43) 51),Z2392,Z3193⟩,⟨⟨Z1110,Z4007,Z1110,Z1110⟩,Z1958,(R u51 Z2610 51),Z3319⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1431,Z4108,Z1431,Z1431⟩,Z2163,Z2821⟩,⟨⟨Z576,Z3758,Z576,Z576⟩,Z1586,Z2333,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z730 71),Z3915,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1824 u44 44),(R Z2429 u107 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z1163,Z4024,Z1163,Z1163⟩,(R u71 Z1997 71),Z2666,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1291 u18 18) u58 58),(R Z4049 u90 90),(R (R Z1291 u18 18) u58 58),(R (R Z1291 u18 18) u58 58)⟩,Z2039,(R Z2725 u61 61)⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3632,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,⟨Z1491,Z4144,Z1491,Z1491⟩,Z2264,Z2871⟩,⟨⟨(R Z630 u69 69),Z3827,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1637,Z2359,Z3098⟩,⟨⟨Z903,Z3963,Z903,Z903⟩,Z1881,Z2467,Z3263⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3467,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1370 u83 83) u89 89),Z4069,(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,(R u57 Z2072 57),(R Z2776 u50 50)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3683,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,Z1547,Z2285,Z2900⟩,⟨⟨(R u70 Z668 70),Z3862,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1716 u50 50),Z2379,(R u121 Z3150 121)⟩,⟨⟨(R Z977 u18 18),(R Z3989 u32 32),(R Z977 u18 18),(R Z977 u18 18)⟩,(R u6 Z1925 6),(R u57 Z2505 57),Z3306⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3540,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1400 u32 32),(R Z4090 u32 32),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R (R Z2143 u44 44) u58 58),Z2808⟩,⟨⟨Z559,Z3733,Z559,Z559⟩,Z1569,Z2317,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R (R (R Z1798 u67 67) u97 97) u107 107) u115 115),Z2396,Z3200⟩,⟨⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1968 7),(R (R u51 Z2618 51) u59 59),Z3325⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3579,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1450 u61 61),Z4112,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2167,Z2835⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,Z1618,Z2337,Z3052⟩,⟨⟨Z746,Z3929,Z746,Z746⟩,Z1837,(R Z2433 u107 107),Z3242⟩,⟨⟨(R Z1184 u32 32),Z4030,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u71 Z2003 71),(R u114 Z2687 114),Z3378⟩⟩⟩,⟨⟨⟨⟨Z163,Z3428,Z163,Z163⟩,⟨(R (R Z1295 u18 18) u58 58),(R Z4054 u90 90),(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,Z2048,(R (R Z2748 u85 85) u113 113)⟩,⟨⟨(R u43 Z478 43),Z3652,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R Z1507 u32 32),Z4159,(R Z1507 u32 32),(R Z1507 u32 32)⟩,Z2268,(R Z2884 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3831,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u1 Z1647 1),Z2363,Z3102⟩,⟨⟨(R Z919 u17 17),Z3975,(R Z919 u17 17),(R Z919 u17 17)⟩,(R (R Z1901 u69 69) u97 97),Z2473,Z3294⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3473,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1375,Z4075,Z1375,Z1375⟩,(R u57 (R u43 Z2080 43) 57),Z2781⟩,⟨⟨Z530,Z3696,Z530,Z530⟩,Z1553,(R Z2299 u61 61),Z2904⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u114 Z1733 114),(R u43 Z2383 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z3993,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u70 Z1941 70),(R u114 (R u82 Z2583 82) 114),Z3310⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3560,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1420,(R Z4097 u32 32),Z1420,Z1420⟩,Z2148,(R u51 Z2812 51)⟩,⟨⟨Z564,Z3742,Z564,Z564⟩,Z1573,Z2325,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z714 71),Z3899,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1803,Z2406,Z3207⟩,⟨⟨(R u7 Z1127 7),(R Z4015 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1976 7),(R u51 Z2652 51),Z3333⟩⟩,⟨⟨⟨Z425,Z3591,Z425,Z425⟩,⟨Z1457,Z4119,Z1457,Z1457⟩,(R u43 Z2183 43),Z2846⟩,⟨⟨Z593,Z3787,Z593,Z593⟩,Z1622,Z2342,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z768,Z3937,Z768,Z768⟩,Z1848,Z2439,Z3246⟩,⟨⟨(R (R Z1212 u84 84) u86 86),(R Z4034 u84 84),(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,Z2014,Z2701,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3408,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u57 Z1229 57),(R Z4040 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2023,Z2710⟩,⟨⟨Z437,Z3606,Z437,Z437⟩,⟨(R (R Z1479 u85 85) u89 89),Z4135,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z2857 u115 115)⟩,⟨⟨(R Z604 u5 5),Z3803,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1627,Z2351,Z3085⟩,⟨⟨Z777,(R Z3947 u90 90),Z777,Z777⟩,Z1860,(R Z2459 u64 64),Z3256⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3437,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1339,(R Z4061 u90 90),Z1339,Z1339⟩,Z2060,Z2755⟩,⟨⟨(R u43 Z490 43),Z3660,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R (R Z1528 u86 86) u90 90),Z4164,(R (R Z1528 u86 86) u90 90),(R (R Z1528 u86 86) u90 90)⟩,(R Z2273 u107 107),Z2889⟩,⟨⟨(R u6 Z648 6),Z3840,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u1 Z1659 1),Z2369,(R u121 Z3137 121)⟩,⟨⟨Z968,(R Z3982 u84 84),Z968,Z968⟩,(R u6 Z1914 6),Z2483,Z3299⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1384,Z4081,Z1384,Z1384⟩,Z2117,(R u114 Z2790 114)⟩,⟨⟨(R Z550 u44 44),Z3715,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1561,Z2304,Z2910⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u51 Z1749 51),(R u43 Z2388 43),Z3186⟩,⟨⟨(R u6 Z1073 6),Z4000,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1950 70),(R u51 Z2600 51),Z3316⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1428,Z4102,Z1428,Z1428⟩,Z2156,(R u51 Z2818 51)⟩,⟨⟨Z570,Z3753,Z570,Z570⟩,Z1581,Z2330,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1821 u44 44),Z2418,Z3231⟩,⟨⟨(R u71 Z1146 71),Z4020,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1991 71),(R u51 Z2657 51),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1270,(R Z4046 u84 84),Z1270,Z1270⟩,Z2034,(R Z2721 u61 61)⟩,⟨⟨Z446,Z3613,Z446,Z446⟩,⟨Z1487,Z4139,Z1487,Z1487⟩,Z2261,Z2863⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,Z1634,Z2356,Z3095⟩,⟨⟨Z786,Z3955,Z786,Z786⟩,(R Z1874 u5 5),Z2463,Z3260⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1347 u59 59),Z4065,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2064,Z2762⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3666,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1534,Z2280,Z2895⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1698,Z2376,(R u121 Z3144 121)⟩,⟨⟨(R Z974 u18 18),Z3986,(R Z974 u18 18),(R Z974 u18 18)⟩,(R u6 Z1921 6),Z2487,Z3303⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1391,Z4087,Z1391,Z1391⟩,(R (R Z2140 u44 44) u58 58),(R Z2803 u86 86)⟩,⟨⟨Z555,Z3721,Z555,Z555⟩,Z1565,Z2309,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u51 (R u43 Z1760 43) 51),(R u43 Z2393 43),Z3194⟩,⟨⟨(R u7 Z1113 7),Z4008,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1962 7),(R u51 Z2613 51),Z3320⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3575,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1433,Z4109,Z1433,Z1433⟩,Z2164,(R u51 Z2823 51)⟩,⟨⟨Z577,Z3759,Z577,Z577⟩,Z1614,Z2334,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1825 u44 44),(R Z2430 u107 107),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1164,Z4027,Z1164,Z1164⟩,(R u71 Z1999 71),Z2667,Z3373⟩⟩⟩,⟨⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨(R Z1292 u58 58),(R (R Z4050 u32 32) u90 90),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2040,(R Z2726 u61 61)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3633,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨Z1499,Z4145,Z1499,Z1499⟩,Z2265,(R Z2880 u64 64)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3828,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1638,Z2360,Z3099⟩,⟨⟨(R u51 Z905 51),Z3969,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1886,Z2469,Z3291⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3469,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨(R Z1371 u89 89),Z4072,(R Z1371 u89 89),(R Z1371 u89 89)⟩,(R u57 Z2074 57),(R Z2778 u50 50)⟩,⟨⟨Z527,Z3684,Z527,Z527⟩,Z1549,Z2287,Z2901⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1718 u50 50),Z2380,Z3158⟩,⟨⟨Z1013,(R Z3990 u32 32),Z1013,Z1013⟩,(R u70 Z1935 70),(R u114 Z2579 114),Z3307⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1407,(R Z4091 u32 32),Z1407,Z1407⟩,Z2144,Z2809⟩,⟨⟨Z560,Z3735,Z560,Z560⟩,Z1570,Z2320,(R u121 Z2933 121)⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1799,Z2398,Z3204⟩,⟨⟨(R u7 Z1122 7),Z4012,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1971 7),(R (R u51 Z2619 51) u59 59),Z3327⟩⟩,⟨⟨⟨Z391,Z3582,Z391,Z391⟩,⟨(R Z1451 u61 61),Z4114,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2168,Z2836⟩,⟨⟨Z586,Z3763,Z586,Z586⟩,Z1619,Z2339,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z752,Z3931,Z752,Z752⟩,Z1842,(R Z2434 u107 107),Z3243⟩,⟨⟨(R Z1187 u32 32),Z4031,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u71 Z2004 71),Z2690,Z3380⟩⟩⟩,⟨⟨⟨⟨Z164,Z3432,Z164,Z164⟩,⟨Z1322,(R Z4055 u90 90),Z1322,Z1322⟩,Z2049,(R (R Z2749 u85 85) u113 113)⟩,⟨⟨Z480,Z3653,Z480,Z480⟩,⟨Z1510,Z4160,Z1510,Z1510⟩,Z2269,(R Z2885 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u1 Z1649 1),Z2365,Z3103⟩,⟨⟨Z956,Z3977,Z956,Z956⟩,(R (R Z1904 u69 69) u97 97),Z2474,Z3295⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1377,Z4076,Z1377,Z1377⟩,(R u57 Z2081 57),Z2782⟩,⟨⟨Z532,Z3707,Z532,Z532⟩,(R Z1555 u32 32),(R Z2300 u61 61),Z2906⟩,⟨⟨(R u70 Z677 70),Z3873,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u114 Z1736 114),Z2384,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z1029 u5 5) u17 17),Z3994,(R (R Z1029 u5 5) u17 17),(R (R Z1029 u5 5) u17 17)⟩,(R u70 Z1944 70),(R u114 (R u82 Z2586 82) 114),Z3311⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3563,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1422 u84 84) u90 90),(R Z4098 u32 32),(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,Z2150,(R u51 Z2813 51)⟩,⟨⟨Z565,Z3743,Z565,Z565⟩,Z1575,Z2326,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨(R u71 Z717 71),Z3900,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1805,Z2410,Z3208⟩,⟨⟨(R u7 Z1129 7),(R Z4016 u90 90),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1977 7),(R u51 Z2653 51),Z3335⟩⟩,⟨⟨⟨Z428,Z3593,Z428,Z428⟩,⟨(R (R Z1475 u85 85) u89 89),Z4120,(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,(R u43 Z2185 43),Z2847⟩,⟨⟨Z596,Z3789,Z596,Z596⟩,Z1623,Z2343,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z769,Z3939,Z769,Z769⟩,Z1849,Z2450,Z3247⟩,⟨⟨(R (R Z1215 u84 84) u86 86),(R (R Z4035 u32 32) u84 84),(R (R Z1215 u84 84) u86 86),(R (R Z1215 u84 84) u86 86)⟩,Z2016,Z2703,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307565 ok2307565)
