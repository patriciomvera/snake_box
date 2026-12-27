import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2474121 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1711436585126035516) (lf 286725) (lf 286725)) (node (lf 4094042157) (lf 15033171973) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 53332555735073)) (node (node (lf 927837191354318982) (lf 3473689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12148170899) (lf 136350717116456) (lf 12148170899) (lf 12148170899)) (lf 14832738507) (lf 128108608643271)) (node (node (lf 10805813403) (lf 3227973) (lf 10805813403) (lf 10805813403)) (node (lf 11584834534455804051498) (lf 16107143280) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586627) (lf 68726792478765)) (node (node (lf 1324083581899038754) (lf 3457387) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 17248542897) (lf 999920078253867162) (lf 13577312605488510795824))) (node (node (node (lf 172037) (lf 1153061708850118878) (lf 172037) (lf 172037)) (node (lf 8707709976289488486564) (lf 11275395112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 123709890961617)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 119859250413626) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449731147) (lf 136905372803303)) (node (node (lf 14966841503) (lf 3293515) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 117112149942421) (lf 62129856929895)) (node (node (lf 26940786663433) (lf 3359091) (lf 26940786663433) (lf 26940786663433)) (lf 1153024871049330848) (lf 53332555767837) (lf 9445818464107210014896))) (node (node (node (lf 368657) (lf 3162371) (lf 368657) (lf 368657)) (node (lf 11745452199) (lf 12080783412) (lf 11745452199) (lf 11745452199)) (lf 58829979623499) (lf 811075)) (node (node (lf 270345) (lf 3178801) (lf 270345) (lf 270345)) (node (lf 104465954128038) (lf 139651399532616) (lf 104465954128038) (lf 104465954128038)) (lf 1712209) (lf 61030211084363)) (node (node (lf 87650737709102135901454371) (lf 3490135) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 123709622493385) (lf 110620845065368920025317422)) (node (node (lf 6789194545579406164104) (lf 3375485) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 1008927827197329612) (lf 17114800375))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 11879702697) (lf 16107315312) (lf 11879702697) (lf 11879702697)) (lf 129207314768067) (lf 7315431461)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 126458870415456) (lf 16711622825) (lf 16711622825)) (lf 132506252353743) (lf 131407411765419)) (node (node (lf 3557105701) (lf 3490145) (lf 3557105701) (lf 3557105701)) (lf 17114325151) (lf 12765570287955625001034) (lf 140203773485231)) (node (node (lf 102815948431523) (lf 139269) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 123710025195727) (lf 136905775456441)))) (node (node (node (node (lf 1204357) (lf 210015244632126) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 15704342533) (lf 7315365933) (lf 7315365933)) (lf 1035937878814244998) (lf 12986944728738600452128)) (node (node (lf 401425) (lf 3244315) (lf 401425) (lf 401425)) (node (lf 12550824099) (lf 109963242962996) (lf 12550824099) (lf 12550824099)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (node (lf 105016045559987) (lf 17046683772) (lf 105016045559987) (lf 105016045559987)) (lf 14698569923) (lf 68727060930637)) (node (node (lf 127004935774371) (lf 3342701) (lf 127004935774371) (lf 127004935774371)) (lf 17248526521) (lf 1810525) (lf 132507192107217))) (node (node (node (lf 1220741) (lf 1148553160883421374) (lf 1220741) (lf 1220741)) (node (lf 4228259887) (lf 14228185172) (lf 4228259887) (lf 4228259887)) (lf 119311039013061) (lf 123709890896033)) (node (node (lf 46732801187861) (lf 3375401) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100949364644900102929465414) (lf 136904835915945)) (node (node (lf 1297089471455658000) (lf 3211601) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 33539064504349) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 10920688686960707141640) (lf 3506547) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570601027) (lf 68725718556701) (lf 9445818463007429755056))) (node (node (node (lf 630789) (lf 3227907) (lf 630789) (lf 630789)) (node (lf 16040452263) (lf 13422960712) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 1261038684136964104) (lf 3162419) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 135252682408102) (lf 128657088397396) (lf 135252682408102) (lf 135252682408102)) (lf 53331750395977) (lf 59930564976683)) (node (node (lf 11476983971) (lf 3473755) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 123159866671304) (lf 140203907735787)) (node (node (lf 8560118009301034123400) (lf 3473789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 1008927826794610844) (lf 2089207))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 132503030833321) (lf 1187964) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 1603340847549022244)) (node (node (lf 981871590655615122) (lf 3211583) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 15033401440) (lf 16711622825) (lf 16711622825)) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 12765570287405265141786) (lf 9372026984762366017710)) (node (node (lf 129204361715875) (lf 11274616837) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 140202833862815) (lf 136904835801273)))) (node (node (node (node (lf 1335431) (lf 141304358953199) (lf 1335431) (lf 1335431)) (node (lf 12684992683) (lf 16643981317) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 1450129) (lf 3244321) (lf 1450129) (lf 1450129)) (node (lf 31339638579237) (lf 126455917625396) (lf 31339638579237) (lf 31339638579237)) (lf 8707854109071898132676) (lf 127008828350631)) (node (node (lf 14832345237) (lf 3424585) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 51132995624981) (lf 110016824881924623630434348)) (node (node (lf 11745419427) (lf 3309935) (lf 11745419427) (lf 11745419427)) (lf 12416589985) (lf 53332555816989) (lf 141303419347177))) (node (node (node (lf 1368199) (lf 141304358904033) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 15704580202) (lf 7449468971) (lf 7449468971)) (lf 128107668971721) (lf 8302034753247350751392)) (node (node (lf 117110136348821) (lf 3506473) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 132506789159081)) (node (node (lf 15100813469) (lf 3424597) (lf 15100813469) (lf 15100813469)) (lf 68723570810925) (lf 972894631594852500) (lf 69826572574767)) (node (node (lf 97318121824421) (lf 3408249) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 105181121531399715324264476) (lf 203416228479026))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62125695688745) (lf 14630920282) (lf 62125695688745) (lf 62125695688745)) (lf 120410416455883) (lf 15504007363)) (node (node (lf 155037179543579) (lf 3424565) (lf 155037179543579) (lf 155037179543579)) (node (lf 66524279119913) (lf 139652204838996) (lf 66524279119913) (lf 66524279119913)) (lf 101553310987325458780586000) (lf 13355929156955920744490)) (node (node (lf 15235113123) (lf 3244381) (lf 15235113123) (lf 15235113123)) (lf 1564859) (lf 1794139) (lf 132507192058063)) (node (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (lf 5704818755) (lf 69825498701915) (lf 25233924152))) (node (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3350935) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906933904) (lf 7584194667)) (node (node (lf 774711505958748292) (lf 3359079) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819341497) (lf 121510733439131) (lf 9372022478413690945710)) (node (node (lf 1053937981860438178) (lf 12482723845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56629748359235) (lf 1008928926708908190) (lf 1121531562716496056)))) (node (node (node (node (lf 1597603) (lf 141304358756543) (lf 1597603) (lf 1597603)) (node (lf 15906250925) (lf 17046683653) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 141302345490649)) (node (node (lf 14161191059) (lf 3178789) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 12080611380) (lf 29140480991253) (lf 29140480991253)) (lf 6376005711) (lf 8781695141208057757862)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 1531274456545771540) (lf 131957302050988)) (node (node (lf 8486285992611741450374) (lf 3441009) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153025970829459632) (lf 68725718605901) (lf 141303419314385))) (node (node (node (lf 9740205152083120300036) (lf 17249018097) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 954862087519248516) (lf 3244331) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 828761849185206420) (lf 128656283091016) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 1080992019110232232)) (node (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (lf 12685107381) (lf 778323) (lf 69826438324303)) (node (node (lf 101716168335497) (lf 3506553) (lf 101716168335497) (lf 101716168335497)) (lf 14161584323) (lf 121510733455565) (lf 1859795))) (node (node (node (lf 1286277) (lf 3514795) (lf 1286277) (lf 1286277)) (node (lf 11216124826914660876304) (lf 15436226662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129207314784459) (lf 1053968771877191842)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622761) (lf 131956025983066) (lf 12416622761) (lf 12416622761)) (lf 123709085573325) (lf 130307900334283)) (node (node (lf 2751766563) (lf 3375457) (lf 2751766563) (lf 2751766563)) (lf 1564847) (lf 51133398278171) (lf 140203773485287)) (node (node (lf 10994736874783114616866) (lf 3506559) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704884293) (lf 6376087631) (lf 25233924152))) (node (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 1378133375302656034) (lf 123156577386536) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3457347) (lf 6241394717) (lf 6241394717)) (node (lf 34638576115755) (lf 136355146301546) (lf 34638576115755) (lf 34638576115755)) (lf 6107603027) (lf 8389501035)) (node (node (lf 1368103) (lf 3506535) (lf 1368103) (lf 1368103)) (lf 12819308721) (lf 122610245001371) (lf 62129722499121)) (node (node (lf 3288703019) (lf 14227767301) (lf 3288703019) (lf 3288703019)) (lf 6912794691) (lf 1843297) (lf 208915598770236))))) (node (node (node (node (node (lf 548869) (lf 2089087) (lf 548869) (lf 548869)) (node (lf 7315267629) (lf 15033475168) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 1585320401457348688)) (node (node (lf 1187857) (lf 3490073) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 11275305000) (lf 1532083) (lf 1532083)) (lf 15906480331) (lf 128108608643239)) (node (node (lf 10537361557) (lf 3293509) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455804051482) (lf 139654083887216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14698586323) (lf 8389533805)) (node (node (lf 1324114368627269666) (lf 3178861) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 17248542881) (lf 999920078253801626) (lf 1657386792661942320))) (node (node (node (lf 303109) (lf 1153061708850118846) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 12080701492) (lf 1433647) (lf 1433647)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 3557007381) (lf 3211559) (lf 3557007381) (lf 3557007381)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 132506789404873)) (node (node (lf 999903581619609754) (lf 3342667) (lf 999903581619609754) (lf 999903581619609754)) (lf 855786745484361882) (lf 121510599237829) (lf 69826572574827)) (node (node (lf 31339370061861) (lf 3391859) (lf 31339370061861) (lf 31339370061861)) (lf 1597507) (lf 68725987057741) (lf 8892402629997261095088))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (node (lf 12819226795) (lf 12482723857) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 811043)) (node (node (lf 466977) (lf 3211569) (lf 466977) (lf 466977)) (node (lf 1107989974287270054) (lf 119860995244116) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 53331750412361) (lf 61030211084331)) (node (node (lf 11208532131) (lf 3359067) (lf 11208532131) (lf 11208532131)) (lf 12685058221) (lf 136904298930389) (lf 110621361578709332567638062)) (node (node (lf 8560118009301034123428) (lf 3391869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 1008927827197329564) (lf 16712130791))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 132503030849705) (lf 16643981329) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 195720318304324)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 128657893703776) (lf 12416622761) (lf 12416622761)) (lf 123709085556937) (lf 129207851638955)) (node (node (lf 3557138469) (lf 3514795) (lf 3557138469) (lf 3557138469)) (lf 12819325103) (lf 12765570287955625000986) (lf 140203773452495)) (node (node (lf 129204227498147) (lf 1187845) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 140202833862875) (lf 141303956185305)))) (node (node (node (node (lf 1335429) (lf 210015244501054) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 15704563818) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1035941177416278150) (lf 1585320401457250336)) (node (node (lf 663569) (lf 3277083) (lf 663569) (lf 663569)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (lf 14832738501) (lf 135805324288167)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 14698569875) (lf 68727060930605)) (node (node (lf 11745435815) (lf 3162479) (lf 11745435815) (lf 11745435815)) (lf 12685025441) (lf 53332555817045) (lf 141303419363561))) (node (node (node (lf 1351813) (lf 141304358969585) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 14630838362) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 99516339626131) (lf 3408169) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 10805829789) (lf 3342673) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 990910679573217476) (lf 62129856897103)) (node (node (lf 10920724715757726105608) (lf 3539315) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644342851) (lf 105180088500219139439820828) (lf 811091))) (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (node (lf 16040583343) (lf 14227767313) (lf 16040583343) (lf 16040583343)) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 1269787) (lf 3309875) (lf 1269787) (lf 1269787)) (node (lf 135252682358950) (lf 131955623329876) (lf 135252682358950) (lf 135252682358950)) (lf 62127843418185) (lf 13355938164705535475786)) (node (node (lf 12013854883) (lf 3490139) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 136354476007636) (lf 132507192090831)) (node (node (lf 8560118009301034107016) (lf 3506557) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512387) (lf 1826911) (lf 2023655))) (node (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 17046683665) (lf 16174686381) (lf 16174686381)) (lf 5167996997) (lf 195720318058532)) (node (node (lf 1286173) (lf 3244351) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 1062978719843958954)) (node (node (lf 99517413499043) (lf 3457381) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 122610379350227) (lf 8855513644349823500462)) (node (node (lf 129205167055019) (lf 11275378728) (lf 129205167055019) (lf 129205167055019)) (lf 954875284611965060) (lf 140202699612367) (lf 1153058410315186392)))) (node (node (node (node (lf 1597575) (lf 141304358953183) (lf 1597575) (lf 1597575)) (node (lf 15906218155) (lf 16644087928) (lf 15906218155) (lf 15906218155)) (lf 40136939708425) (lf 141302345490653)) (node (node (lf 1712273) (lf 3277089) (lf 1712273) (lf 1712273)) (node (lf 31339638579221) (lf 128654940913716) (lf 31339638579221) (lf 31339638579221)) (lf 1695823) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3457353) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 46734814781461) (lf 132507057873101)) (node (node (lf 127005338427555) (lf 3342703) (lf 127005338427555) (lf 127005338427555)) (lf 17248493745) (lf 51133398294605) (lf 132507057856721))) (node (node (node (lf 1630343) (lf 17249067249) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 16107233392) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 810733704834072708) (lf 3522857) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996881045) (lf 119860189937736) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 136904835670185)) (node (node (lf 1008894837821505680) (lf 3473749) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570810909) (lf 990909030104334484) (lf 69826438324327)) (node (node (lf 128104447402149) (lf 3424633) (lf 128104447402149) (lf 128104447402149)) (lf 97322144410151951708749891) (lf 123709890978005) (lf 2023651))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (node (lf 62125695672361) (lf 15033171985) (lf 62125695672361) (lf 62125695672361)) (lf 129206509478091) (lf 15504007331)) (node (node (lf 87421711769747) (lf 3473717) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 123159932829786) (lf 8120639541) (lf 8120639541)) (lf 101553901283135817486237712) (lf 13355938164155175485482)) (node (node (lf 8338730055520019054755) (lf 3277149) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819325103) (lf 52233044189267) (lf 132507192058031)) (node (node (lf 58827831894059) (lf 3408255) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 6510338127) (lf 25233924152))) (node (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 109962437656616) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 33539064487979) (lf 15436054630) (lf 33539064487979) (lf 33539064487979)) (lf 8855446076609772716176) (lf 68727060930667)) (node (node (lf 810740302977712260) (lf 3408231) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819341489) (lf 121510733373595) (lf 1974385)) (node (node (lf 1053944578930204834) (lf 12483338298) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5302198343) (lf 1144037465621479582) (lf 1153058409375531192)))) (node (node (node (node (lf 873787397950718084) (lf 140204310388959) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992677) (lf 17046741118) (lf 12684992677) (lf 12684992677)) (lf 1477220814650114056) (lf 123710025179297)) (node (node (lf 12013756563) (lf 3195173) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (lf 7449747535) (lf 9076843046387410583718)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 1531270608053633044) (lf 130307833036972)) (node (node (lf 1384489) (lf 3457393) (lf 1384489) (lf 1384489)) (lf 1153025970829459616) (lf 68725718605853) (lf 141303419314353))) (node (node (node (lf 756683911430455428) (lf 17249018081) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702695) (lf 11274616849) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769480) (lf 1859683)) (node (node (lf 270357) (lf 3260715) (lf 270357) (lf 270357)) (node (lf 846776247694688404) (lf 131954818023496) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 1117020816129196200)) (node (node (lf 3422855203) (lf 3408215) (lf 3422855203) (lf 3422855203)) (lf 12685107373) (lf 680007) (lf 69826438324271)) (node (node (lf 128105521160359) (lf 3539321) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 121510733455517) (lf 1859763))) (node (node (node (lf 1417349) (lf 3547567) (lf 1417349) (lf 1417349)) (node (lf 97318524526761) (lf 15704342545) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 7315677253)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (lf 132505178595533) (lf 130307900334251)) (node (node (lf 3557072931) (lf 3408225) (lf 3557072931) (lf 3557072931)) (lf 1564831) (lf 52232909905995) (lf 131407411994831)) (node (node (lf 10994736881380318609451) (lf 3539327) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926090784102505085681668) (lf 8523604059) (lf 141303956300009))) (node (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 1482931) (lf 126455112319016) (lf 1482931) (lf 1482931)) (lf 7315628109) (lf 1612345298024710182)) (node (node (lf 4093878293) (lf 3490115) (lf 4093878293) (lf 4093878293)) (node (lf 34638576115739) (lf 15704490090) (lf 34638576115739) (lf 34638576115739)) (lf 5704933443) (lf 7315742797)) (node (node (lf 56627600613411) (lf 3359083) (lf 56627600613411) (lf 56627600613411)) (lf 12819308705) (lf 120410684874907) (lf 1657386792662171728)) (node (node (lf 3020251173) (lf 14228168788) (lf 3020251173) (lf 3020251173)) (lf 6912860231) (lf 53332690051153) (lf 208915598639164))))) (node (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 15435874309) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 139273) (lf 3162395) (lf 139273) (lf 139273)) (node (lf 1466531) (lf 139649252048936) (lf 1466531) (lf 1466531)) (lf 14027432133) (lf 135805726957799)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (node (lf 11584825526706189451290) (lf 16644014200) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14295916739) (lf 7584194637)) (node (node (lf 96218610196643) (lf 3195245) (lf 96218610196643) (lf 96218610196643)) (lf 12685090993) (lf 990912328639266970) (lf 1657386792527724592))) (node (node (node (lf 565253) (lf 1153061708849987774) (lf 565253) (lf 565253)) (node (lf 3288719403) (lf 12483354682) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 123709890961569)) (node (node (lf 5704491029) (lf 3227943) (lf 5704491029) (lf 5704491029)) (node (lf 11363464596172608782356) (lf 126456320278586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 132506789404841)) (node (node (lf 1318945) (lf 3359055) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 121510599237781) (lf 62129856929871)) (node (node (lf 89462576903014139050622984) (lf 3424627) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 68725987057693) (lf 9445818464107209818288))) (node (node (node (lf 237573) (lf 3195139) (lf 237573) (lf 237573)) (node (lf 16040452267) (lf 12483436602) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 466953) (lf 3309873) (lf 466953) (lf 466953)) (node (lf 135252682408114) (lf 123159530176596) (lf 135252682408114) (lf 135252682408114)) (lf 62127843434569) (lf 59930565173323)) (node (node (lf 11476967587) (lf 3391835) (lf 11476967587) (lf 11476967587)) (lf 12685058205) (lf 136903762026697) (lf 110621361578709332299202606)) (node (node (lf 8560081976655523119240) (lf 3416479) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 1008927827197264028) (lf 2040055))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16174686383) (lf 16644186232) (lf 16174686383) (lf 16174686383)) (lf 1053955576194228418) (lf 195720318304292)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 131956428636256) (lf 16711622837) (lf 16711622837)) (lf 132505178579145) (lf 1071986469458690250)) (node (node (lf 88253503491431971867082756) (lf 3375461) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325087) (lf 12765570287955624935450) (lf 140203773452463)) (node (node (lf 129205167038635) (lf 1089553) (lf 129205167038635) (lf 129205167038635)) (lf 918844288368394372) (lf 123710025195679) (lf 141303956185273)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 11879686315) (lf 16107044869) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 1585320401323032608)) (node (node (lf 1187977) (lf 3178785) (lf 1187977) (lf 1187977)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3375433) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 1744981) (lf 8389501005)) (node (node (lf 127005338443943) (lf 3211631) (lf 127005338443943) (lf 127005338443943)) (lf 17248526513) (lf 53332555817037) (lf 132507192074449))) (node (node (node (lf 1613957) (lf 141304358969569) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 15033491552) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 141302345441441)) (node (node (lf 117108525670547) (lf 3424553) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 12483264570) (lf 101716973740181) (lf 101716973740181)) (lf 14027448519) (lf 136905372803273)) (node (node (lf 123705863954589) (lf 3375445) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 8117540287063797563540) (lf 62129856897071)) (node (node (lf 10920724719606218145800) (lf 3252619) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5033746499) (lf 105181121531399715726917660) (lf 811059))) (node (node (node (lf 630813) (lf 3285391) (lf 630813) (lf 630813)) (node (lf 8781505959783715651750) (lf 14228267092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328519691929477186) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 62128917192781) (lf 13355938164705535475754)) (node (node (lf 15235080355) (lf 3178845) (lf 15235080355) (lf 15235080355)) (lf 174826577149998) (lf 136354006204616) (lf 132507192090799)) (node (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 6510338139) (lf 2039929))) (node (node (node (lf 148439304618000) (lf 3326221) (lf 148439304618000) (lf 148439304618000)) (node (lf 16174686377) (lf 17046839422) (lf 16174686377) (lf 16174686377)) (lf 6241755211) (lf 1892455)) (node (node (lf 2214830107) (lf 3277119) (lf 2214830107) (lf 2214830107)) (node (lf 34638710399027) (lf 128658296356966) (lf 34638710399027) (lf 34638710399027)) (lf 8855378520966094717072) (lf 1071985919098699946)) (node (node (lf 99517413531813) (lf 3506533) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 122610379350219) (lf 9372026984762365821102)) (node (node (lf 129205167022243) (lf 12080021509) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 140202699612319) (lf 1153058410315186360)))) (node (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 1015813) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 123710025212065)) (node (node (lf 10403094675) (lf 3359011) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 131953475846196) (lf 33538661834789) (lf 33538661834789)) (lf 5436465227) (lf 9076870068535266394310)) (node (node (lf 8117414157133615939732) (lf 3490121) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 51132995510293) (lf 132507057873069)) (node (node (lf 15503515811) (lf 3375473) (lf 15503515811) (lf 15503515811)) (lf 17248493729) (lf 68725718605909) (lf 132507057856689))) (node (node (node (lf 1122313) (lf 17249067233) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 16644104312) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 954848892909928580) (lf 3162411) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846777897163571364) (lf 123158724870216) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 1117024664621465800)) (node (node (lf 1335331) (lf 3490133) (lf 1335331) (lf 1335331)) (lf 11658617006051033448476) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 101716705222823) (lf 3449251) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 123709890977997) (lf 2023635))) (node (node (node (lf 1417361) (lf 3449251) (lf 1417361) (lf 1417361)) (node (lf 11215841098488869093392) (lf 15033573472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410282221763) (lf 15772442819)) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 126458467762266) (lf 8120639529) (lf 8120639529)) (lf 101553901350691461298487312) (lf 131407546245347)) (node (node (lf 1351717) (lf 3342685) (lf 1351717) (lf 1351717)) (lf 12819325087) (lf 52233044189259) (lf 140203907735759)) (node (node (lf 58827831861283) (lf 3441023) (lf 58827831861283) (lf 58827831861283)) (lf 5167980613) (lf 8523620447) (lf 25233924152))) (node (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 116559507521576) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 1612349146651181126)) (node (node (lf 2214830101) (lf 3359043) (lf 2214830101) (lf 2214830101)) (node (lf 33539064487963) (lf 139653412798566) (lf 33539064487963) (lf 33539064487963)) (lf 1728595) (lf 62129722712141)) (node (node (lf 810742502000967812) (lf 3424615) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819341473) (lf 122610245066955) (lf 62129856946257)) (node (node (lf 1053944579064422562) (lf 13422362629) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 1144037465621381278) (lf 68726792364093)))) (node (node (node (node (lf 1089541) (lf 140204310257855) (lf 1089541) (lf 1089541)) (node (lf 15906218149) (lf 1105937) (lf 15906218149) (lf 15906218149)) (lf 1477224663142154248) (lf 123710025113761)) (node (node (lf 14161240211) (lf 3227941) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 109963645616186) (lf 31339638464533) (lf 31339638464533)) (lf 5302214727) (lf 9076870068535266164902)) (node (node (lf 12819095707) (lf 3244363) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 12544200348022960848916) (lf 131957301805228)) (node (node (lf 26940786663461) (lf 3482023) (lf 26940786663461) (lf 26940786663461)) (lf 1153025970829394080) (lf 53332555767885) (lf 132506789224625))) (node (node (node (lf 900799099506311300) (lf 17248952545) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 11275477032) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443753096) (lf 843875)) (node (node (lf 172041) (lf 3309867) (lf 172041) (lf 172041)) (node (lf 846777897163456660) (lf 136352864600136) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 1117024664621220008)) (node (node (lf 2886000675) (lf 3424599) (lf 2886000675) (lf 2886000675)) (lf 12685107357) (lf 778311) (lf 69826438291535)) (node (node (lf 128104984289445) (lf 3187075) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 123709890928845) (lf 1728691))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (node (lf 11879702701) (lf 15704662122) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 7315677221)) (node (node (lf 120409073885339) (lf 3440955) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515689) (lf 14630748250) (lf 1515689) (lf 1515689)) (lf 123709085573321) (lf 130307900137643)) (node (node (lf 29140078370853) (lf 3440993) (lf 29140078370853) (lf 29140078370853)) (lf 2089151) (lf 52232909905947) (lf 131407411994799)) (node (node (lf 102816082665643) (lf 1105925) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 69825364451407) (lf 141303956299993))) (node (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 128654135607336) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 1612349146650951718)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 34638576050203) (lf 139653681234026) (lf 34638576050203) (lf 34638576050203)) (lf 745555) (lf 7315742765)) (node (node (lf 56628003282983) (lf 3391851) (lf 56628003282983) (lf 56628003282983)) (lf 17248542905) (lf 999920078253867210) (lf 1657386792662171696)) (node (node (lf 7315234859) (lf 14630469637) (lf 7315234859) (lf 7315234859)) (lf 12027736546106405347394) (lf 53332690051105) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446660) (lf 210015244632158) (lf 141841429446660) (lf 141841429446660)) (node (lf 7315234853) (lf 15436128358) (lf 7315234853) (lf 7315234853)) (lf 927851487757353094) (lf 1585320401457348640)) (node (node (lf 270353) (lf 3195163) (lf 270353) (lf 270353)) (node (lf 1466515) (lf 102266661453876) (lf 1466515) (lf 1466515)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3162439) (lf 14832345243) (lf 14832345243)) (node (lf 11584834533905444192282) (lf 139654620758136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14295916691) (lf 7584194605)) (node (node (lf 11342766243) (lf 3309933) (lf 11342766243) (lf 11342766243)) (lf 12685090977) (lf 999919527894007962) (lf 132507192107241))) (node (node (node (lf 1122437) (lf 1153061708313116862) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 13422878792) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 141302345474257)) (node (node (lf 5704687637) (lf 3309863) (lf 5704687637) (lf 5704687637)) (node (lf 11363446580124630417428) (lf 128655343566906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 136904835915977)) (node (node (lf 6509830173) (lf 3178833) (lf 6509830173) (lf 6509830173)) (lf 33539064504365) (lf 119311307415701) (lf 62129856929839)) (node (node (lf 10920724719606218145828) (lf 3473779) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 68725718556749) (lf 9445818464106941382832))) (node (node (node (lf 368645) (lf 3219847) (lf 368645) (lf 368645)) (node (lf 12819226791) (lf 13422362641) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 3825475605) (lf 3326257) (lf 3825475605) (lf 3825475605)) (node (lf 135252279705766) (lf 126458065109076) (lf 135252279705766) (lf 135252279705766)) (lf 62128917192783) (lf 59930565173291)) (node (node (lf 15235063971) (lf 3440987) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 136904298930377) (lf 132507192090855)) (node (node (lf 8560118005452542083208) (lf 3441021) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 995415378645057692) (lf 17114783975))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 11879686313) (lf 1015825) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 195719646969892)) (node (node (lf 837756402579759250) (lf 3162431) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 1071986469458690218)) (node (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (lf 17114325179) (lf 12765561280206010400794) (lf 9372026984762366017742)) (node (node (lf 102816082649251) (lf 1187973) (lf 102816082649251) (lf 102816082649251)) (lf 954873085387358340) (lf 140202833862863) (lf 141303956054201)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 11611234469) (lf 16107217008) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 123710025212121)) (node (node (lf 1319057) (lf 3211553) (lf 1319057) (lf 1319057)) (node (lf 33538930286643) (lf 123157382692916) (lf 33538930286643) (lf 33538930286643)) (lf 15906611405) (lf 131407143526567)) (node (node (lf 12684861589) (lf 3408201) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 51132995625029) (lf 8389500973)) (node (node (lf 15503532199) (lf 3285391) (lf 15503532199) (lf 15503532199)) (lf 17248526497) (lf 68725987057755) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 17249067257) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 15436144742) (lf 4228243499) (lf 4228243499)) (lf 128106595131529) (lf 9445746397716005191888)) (node (node (lf 117110136283283) (lf 3457321) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 139650460008506) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 136905372803241)) (node (node (lf 15100813471) (lf 3391829) (lf 15100813471) (lf 15100813471)) (lf 68723570860061) (lf 990910679573217428) (lf 69826572574799)) (node (node (lf 10920724719606218129416) (lf 3375481) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6644359235) (lf 105181121517887267174711324) (lf 679987))) (node (node (node (lf 630829) (lf 3326211) (lf 630829) (lf 630829)) (node (lf 1450033) (lf 14630469649) (lf 1450033) (lf 1450033)) (lf 113813212455107) (lf 15772475619)) (node (node (lf 155035032059931) (lf 3391797) (lf 155035032059931) (lf 155035032059931)) (node (lf 3825639465) (lf 14228095060) (lf 3825639465) (lf 3825639465)) (lf 62128917192777) (lf 13355938164705535279146)) (node (node (lf 12013887651) (lf 3195229) (lf 12013887651) (lf 12013887651)) (lf 174830805049390) (lf 136354476007624) (lf 140203907735783)) (node (node (lf 32438613270563) (lf 3359103) (lf 32438613270563) (lf 32438613270563)) (lf 5167947843) (lf 53332690034767) (lf 3080313))) (node (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 8855234388183685070992) (lf 98967321215016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 1946378261) (lf 3309887) (lf 1946378261) (lf 1946378261)) (node (lf 34638710399019) (lf 131956831289446) (lf 34638710399019) (lf 34638710399019)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 6641602578041397330052) (lf 3539301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 122610379350171) (lf 9372026984762097385646)) (node (node (lf 837765199746654370) (lf 12080685108) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899528771) (lf 1144037465621479630) (lf 1153058410315055288)))) (node (node (node (node (lf 1597587) (lf 141304358887615) (lf 1597587) (lf 1597587)) (node (lf 12685025453) (lf 1089660) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154308) (lf 123710025179345)) (node (node (lf 12013707411) (lf 3522851) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 136351522422836) (lf 33538661834773) (lf 33538661834773)) (lf 5436465223) (lf 9076870068535266394278)) (node (node (lf 10805829787) (lf 3539273) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 1531274456545771588) (lf 131957302051020)) (node (node (lf 15503581351) (lf 3408241) (lf 15503581351) (lf 15503581351)) (lf 855787295642878112) (lf 51133398294557) (lf 141303419347121))) (node (node (node (lf 4899282953) (lf 141303956250849) (lf 4899282953) (lf 4899282953)) (node (lf 7449600047) (lf 1106044) (lf 7449600047) (lf 7449600047)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 7822230220957683957892) (lf 3195179) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846777897163571348) (lf 126457259802696) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 1117024664621465768)) (node (node (lf 2617548835) (lf 3539285) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227884572) (lf 6376022087) (lf 61030076833839)) (node (node (lf 128104984289447) (lf 3473785) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 123709890977949) (lf 2023603))) (node (node (node (lf 1679505) (lf 3482023) (lf 1679505) (lf 1679505)) (node (lf 11216124826914795126800) (lf 15435874321) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206375243971) (lf 15772442787)) (node (node (lf 120407194837147) (lf 3522869) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515701) (lf 128657491050586) (lf 1515701) (lf 1515701)) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 29139809902627) (lf 3318163) (lf 29139809902627) (lf 29139809902627)) (lf 17114325179) (lf 52233044189211) (lf 140203907735727)) (node (node (lf 10994520702001000833058) (lf 3473791) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5704851525) (lf 69825498701903) (lf 25233924152))) (node (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 119858042454056) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 1612349146651181094)) (node (node (lf 4093911069) (lf 3391811) (lf 4093911069) (lf 4093911069)) (node (lf 33539064422427) (lf 131957099724906) (lf 33539064422427) (lf 33539064422427)) (lf 696403) (lf 62129722712109)) (node (node (lf 810742502202318980) (lf 3457383) (lf 810742502202318980) (lf 810742502202318980)) (lf 17248542909) (lf 122610245066907) (lf 62129856946225)) (node (node (lf 1417261) (lf 13422862408) (lf 1417261) (lf 1417261)) (lf 6912811079) (lf 1144036915530023070) (lf 208915598770268)))) (node (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 1187975) (lf 15906349229) (lf 15906349229)) (lf 1477224663142137864) (lf 141302345490593)) (node (node (lf 945853788618653843) (lf 3309861) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 33538661720085) (lf 116560715481146) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 9076870067985174806694)) (node (node (lf 14966579355) (lf 3260747) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 1531274456545656852) (lf 1957999)) (node (node (lf 22542605918217) (lf 3506545) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970560958624) (lf 68725987057749) (lf 9445818464107210014928))) (node (node (node (lf 237585) (lf 1157564758855909600) (lf 237585) (lf 237585)) (node (lf 16040468655) (lf 12080021521) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 876643)) (node (node (lf 466965) (lf 3457325) (lf 466965) (lf 466965)) (node (lf 12819259559) (lf 13422788680) (lf 12819259559) (lf 12819259559)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 3422871587) (lf 3473751) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 188022797254726) (lf 69826438291503)) (node (node (lf 128105521225897) (lf 3219847) (lf 128105521225897) (lf 128105521225897)) (lf 14161600707) (lf 123709890928797) (lf 135255098540210))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 132503030849709) (lf 16107044881) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 6644342821)) (node (node (lf 102815008776339) (lf 3506491) (lf 102815008776339) (lf 102815008776339)) (node (lf 2039993) (lf 139652607492186) (lf 2039993) (lf 2039993)) (lf 132505178595529) (lf 131407411962059)) (node (node (lf 3020234789) (lf 3473761) (lf 3020234789) (lf 3020234789)) (lf 17114325167) (lf 52232909840411) (lf 140203773485263)) (node (node (lf 129204361732267) (lf 1106053) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 8523604047) (lf 136905775456473))) (node (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 131952670539816) (lf 12148170915) (lf 12148170915)) (lf 13758980293) (lf 131407277777123)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 32439015923739) (lf 136355548954736) (lf 32439015923739) (lf 32439015923739)) (lf 680003) (lf 68726792478797)) (node (node (lf 56628003266595) (lf 3441003) (lf 56628003266595) (lf 56628003266595)) (lf 12819243169) (lf 8191345281055680184474) (lf 13577312605488510795824)) (node (node (lf 3288703013) (lf 14630821978) (lf 3288703013) (lf 3288703013)) (lf 113812943986883) (lf 53332689952801) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2474121 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c4f483f7031e2812616c7c5004a008446a8859126a30b44f482e10fde150c4fc8c2f89ee146a616c8cf10a622ac011801f035530ae3e2827b05b60b12614c857115d30163e489e313ba209441185e70bd2020412482cb181609c460289e8984f0f842954c258d52308e17487ec98431d3c4114c1f8ff630764d88c1b938a270a60cc2d90589305e41d87ea977300940108bb8982b1ca45064c1385ca1fb2608c357163d303e2e8880a981b09ec16b82c49817008c00f84a9895206aa492c925115d301e4f087d3135e21744e7880b1012129c603400384da0e82000c0c300060002604c50318112f46429884b93621f4a000c9e902f2008c0108bd114220b843e28bb3058e0b244f6827105060d244f88bc50556233c429890f1096000450248a588c2161a425c84d004a007c3548b0d07da100420d89f4800301144f080230042000415588cd10ba236449c8301045a060445188a5108e212c443887301a22ed40364bd193d205e460287ad17a130262d98580980f1cfc0364c05804600845eb8a050f962ff45ff89ec91af216c46b4c0385d209b40e44c01804600845ffc7d51362271446782a697fb09ec16c82c697f7146c5fcc85912692fde3338bf58a362fce4b5899d12652fc628d8bef854e2fb649a8beb92c623525f4c90f17cf27144974be585ce1fc25f1cb6911a52f863948bdf8fb22f764048bdb935e2f664e889ce97af18f45e84bd58cea2f4e5d389ae97a300940118667179f2ddc3ea4bcd936626d44cc4bcb8b1e1fea5e3c3f50ce92eb631e8666924b26744db40498092273a426c9dd003a1136143828500350bf64d688a485430b7c3f6400385fa05e4061804513c2008c00f800314221f1415081af115222ac42e8853139e233c42689f1019e0a0c22688870596124c423834906ce21c450c806d046a2022426cbb313da19c6011802104e60a9a150c179109a089c5d989ed008a2784338806d10e2211c44380cf04e62f14150891f8602228642e88d8909b1f145e3444d85061134165467189261f144f189dd05be0b241ad83590101000e0618023003e000c0d784a9915e215c5e0444d93c627741b283630101000e11380c3008a2784000800300da21bc43888731086211c425888d110e22943ec80d1030626bc42e89391342273c27e8179008a278409485cd0a7e19cc338880714321f241ae82cb04e21ec2001c8a10006012642e89af0fa9011e13d82d7058d000e1138049008e01144f08003124a24e44b88bb501a22214443888b1086211c426888d1182228c48f812904ae2eb4395844d0951228611380450002060c45088a31086211c44688870fb203444d784fd0bb2217449c89430a7e12742b0804513c204a42c78a1497930b7c3f74bc786920b7c1644bc5865628525e1c41b177a22c25e0c9b70fa92efe20d8bbd90b224525d7c3fb0a7e129c33a4bab927a26d44ea48bb85ca0bfe41c87ec85fb08b45d582f705fe0bf40bc80c3008e01144f080011176034427e8baf0542217449c89a1176a01b44388847116e076432287b0977727d45dbc3f708352ed627e85d907f614fa150c023004223344d782a1176a27b25d7c4fd045a05e44f080230042000450281830f962294425887300da124c2ec8bb714222ecc4f682a1119a233c42e8853127226844878baf0d4e14fc1f6869b0c761ec25dbc9e313ba2edc4f687d904f626bc165885d139e202c5dd4baf975e27d25ddca1906de0db40404bb989f2146a5dbc02300420a845d8c7d516eb2dd44674baf804a007c5d748bb845a05e4061804713c20004443888b108e213443888a3117601b40ec8bb113da2eb44b8885d135e2ed65d987d914212ece13d87c505b60b1a5d8c0c30046008415088cd10ba25c45d64baf8836125c20f4bad8002060c1fd86450e6a19d25d5c047008a000406781d71116263c45d4ba984e60cac1514ba793a225c25d2c3d70ccd2e8e31e866497431c243858050973f0d0c0324b9d844a075a5cdc919137a23f25c4c4bb17112e663b284bb01012e5e0f686ec972b18fc37886cc97271d1c3764b918f861efa5c7c63f0df21b2a5c6c9c1171727444bd4b89849602025c3c7c1105620825c2c65300352e0e31f86d29703079c1914b7f8e422b825bec4830b092dee3de830f0b012de61f683c707892dde4b38b75938a26c25b9c99d12ed2c6658c800696a32d442c34b7181420a9a5b7c0e50b012db61b3831c96d70f443314b6990ae25aa5b3c3d70a2d2d965aa8938966b056c59a4b638f921efa5b0c7b316bf0d9c4144b5d85060c725adc31d0f6e208a5acc7c716af193c3df4845908a001a5aac85d12592d4e05382a4966b001c0b18b3496a3142c284801a969f0a24145801a969b1b9c376821f090601925a5c7b305952d264df888e968f21c45a2c0511687211c4324b418e4219da59fc843167b21040034b3b8caa11843754b3981522cde0038b3580a221044de886296532ca44374b3385060c6a598c53f165f24e442e8b2d935e1f3a595c919165326f44934b2790ba0fdc592c9710ce92c8e1b3831a9643117c2f5857c963f09f419c831c961b1eec3db8b0c963b0ffc58dc45b07892c660368845137e21c258bc87100d92c563fb8b1390aa271a588c9a113a226ba587c3bb076e1b92586c18f0d352c2e0b482b889530fec2e984c70951) (ReplayFast.packedGroup 6 0xb241a48bc506051de60008c2d17920b7c3e287ed003e008c6068bb304f61de41a4835d06b205e442e8a1912e2324c4f481ab1162216448a8bbb140a1a9c65589f4995b13f42e685629957009400f88a91162217442c89cf122a329e405853d083530b6616883b140130b63e28ca70fce20bc41c8c39142a286450689f10baa32ac4f68c0d17660d240bc8c83139e217445488cd12ca30b2653c7c5105e20e416f8a151432283461c85d513e232ac4f68ca70fe132ae011827306562ea446688d110ba215446c89cf138e0c0c18288070ff20d240e6871f0e461bbc1628a0919531eec3734ca7905e286416f87c50046007c6068bb304f60d241bb817910160ad44e781b310ba27a445481aa994b03942c34ca3869230aa650c73d100d327e4fa84cf083d22ce072832290b7216c45948ad936a22b2605cbd912c92cb65e187fa909b2fd45d24001800221345088b2d0692302c16989ed181a32763e58c9b940a1f3c4d8885312ce325a64cc6ef0ff1325e012802317592d460bc81aa965b032c60582d505a627a44f68b510f961f245028a19008a2784596885d139e2024405873f0e7a176c4434b5193c627746068bfd06b20d741ad8187031e28640408a0513ba00743e789af10ba273c404880b0e66172c2ed8a0913fa117c5a84c8f86a20c7263bc7c906ba3032605c021003e032443dc88310b226e43ea484d8002032c3e2887b069230ac4f682df18720b1416489f104e21ef44268c0b05e21fb463b82cf191227a442e8971191d302e01180211076280450a832b0552302c5e1cb1311a121ee3e2800110f60b345e18a19105e0d746448c2b059221744f68971059e1fb464789e8992b323c1fb8bbf977e25e2637c59f18de30d2642cb1312612f0e000887b059a1f146428c8910ba25c44e78bc313da0b3c4f48c938fda309435986af140a27d450683f719231ca4640c63d0ce92f0e3e2827b176630ac631817906b21fb464789e91922281435389f5004a008c00f880b190214f45e181a8992327a40bc8023003e2eec48a8859116232040d44c8f82f2063c3598a0513ea32361fb8c8b8c7a19ea644c2cd0f8a24343bc89ed059e27a464387ec8ef3259448688a90f8a0094011801f04f62ecc6158c6302f20d643f68c8713d206a45dd8a050d4e1a844fa8a0d083e1de43354bbb93ba009400f801d0cda066400a8143056a0ae41a280b50a8a2eea643c025003e30943598bbb140932160128023107620e45008a15141a175440589cf10ba2594381866a986330d44fc48818c7a1ca433b487b803e0084064888110ae22bc489887b10ba273c6428c3113da31dc43e8853119e1f1401182df187227c417a82a698730d4461c4c65831e1a5a618c7c5004a008c00f8bb305b605e43f68c65035630c44fa4b6d85062db2642c83b105e280450c8c838baa202a640c04513c2202c40485df0bb608ac4434bc98f8a2f2263fcc5d115531f63b1882098f7201c63ccbd912b131de0118021003e03241558c7598c221f2639c247010131c642a895c98df24d43fd885913952d565aa89ce98db1a843f54c6b82f22eca634c5d70c16319e24d880698cb008c00f86b3186d318e17287ee98c327144674c5f921e31764e2896698b7258c4414c598d5a1faa62bc5bd18ab0f8c2954c538fa2314642a89b2910b26f44424c4f8d662f92624c80b094e20225ffc27d0639221e03680d110e206de4df88868003030c000812517fe28040db834906ba28642ea88e914221f1416f8a151016273c42e88a9119a24344968965185a30ce0128023003e30d43f789f90a8a06ac4fa89e908360fdc6128a04985b0d444f88839141a008c00f8ba913da2ecc61b8023031e281460ac703174523a62ea8c48836f280406580230042007c4748a110f8a0b7c61582c5059227b413887bd050621344f88a1506560a9c46788d110a6215445589c718160e7c3f6824f036e30ea605c8390ff21fec50685890b1e1bcc4fe8a0908c21612474ca010046008400f87d3136226dc4298857119e22bc4748c0b13da0aac192839b073a0b741278c3a98171f4c4d7885d139e303416b87cb0f920e7c5028a19181617544f4880704da3052474ca010fa626bc42e89cf0196011461689f1019e221c42388e9186628642ea880b189b201c11b834c98670a0c3e482c507120c72616ca1514021f4c4d88853119e26bc42e89cf0f9a278c011801d05d62ea44f68c0d04f60b5c3d987cb0f920b045028a19107e302c2ea89e9100e062c13681870e3e1ccc1cb8a0906860d140f78b4c97ff049402289e10bf204a4446884310de221406780d117fe0d7450c85db189a284441d8a15004630b46198ba913d931361ae8a19069231263e98bdb10152ffe011802117fe284416f883b18560e6c4f68325185a0aaa5ffc4fd13c228545ff8c490bb60d2c03687d3135e217449c89cf189714fc25288069893008c50c87c9181a27b45d88ba8988f1cbc4034bff97fe20d43e98a19135e31162ed885d139e202a602c3fd0a7d2ffe6028a1917fe1f2c6038a04988709b41cf4bff8046008460689ed04e62ffa620c5e108be160a61fc2d9187b302c4f44c3b834a27a261cc283058930de0d589e8986b00940108c2e98671f1401280230042007c5d982db0fde150c2a389f913ea13dc28d892f10a622ac48781ab1863)) (q (ReplayFast.packedGroup 6 0xb6c6a94d6794aa3596267877a9ac7133c3c24d23812202346914ceb99d619e26b0c091011a063c0e04d5f8e6619da6aec2d70741353616a87d88cf319e451e816114820b5c6a64d5b84f60aea6acc3d50cc5355e1e583ef0835355627f8b3e9a9b19e451e8161148205546a68d5384f60ad26a8c6f90ffd353619289c31a99353e0508d409a9b29746a5ca691a931be43fc4d478b3e29526a2c4fb166d350e31f86fb07b2198a6a0c27b057134fe0528b369a7b1f043df4d3b8b4a1fda69cc63f1a6f1bc433146798cf229640aa8091011a063c69ac2dd0381211e3928b46908b211c1e88844968f2d1c0364d318126024402b80550e9e34be38d87a28cf3297431f867914c21bc4390896702aa198c6988a650f9e26bc42e89710cee04dc6974d319a6229241eb8a4d0a862954699c3f7099e2c963bd899513a22c92698c091011a1acc6914d2f93c61f3c4d789b310ba21544b889990cee19d43bd877d074a125c693822701062c5a33cc15514ba18fc33c8d2f0fce29943e789af10ba25c44e78d311482056c4198a6d0e66278c048808d010619dc33a8179038a1ac452483f107ea20241198b188da71b4c366846f088d34c652e82d91a5f18fc048808d0382072c0bc87e30d6229945248b278f9e26bc42e89711a5519e63368a5d0126024403980710cf21bbc3d287a90e3e1dc435786b1164e02440478cf0964f2994524863f059a2c9c3ea4d2d81460a92692c0a7185d19e64b3815514ba18fc048808d0cc619e416681c102f2349433b897510aa27541668091011e0e7c694c34906ba20245364d2594ba1c7c3998a6d0f92345a33cca5d0c7e05541e386791492349453287d5135e21744b883cb187e34a4695c3f70cf534a639b81370336278c0c088a31a4f211c4224d25812202343578d2385c2072a33cc0930122023435887a7038a10dc0e5871f02f20fb4166867912e221744d787d505c22992690c1c50e3e05e433b4d1f86ce0b2a68ec2731489346e2ea88069a33218c0284d1786ba208a68ac2cd16a5344e16e8a3c9a230d745364d018b9617446804d0f962a26ca686c3570739342e27b8d09814e1462683c6ab05aa28f2682c3d70cc5340e16987d29a0315f45284b3d9086056c59e4cff97ea198a67ec349064a0e7267dc3f70a7d33e637c87f699ef33ac4974cf5859a0c941d04cf393722fe428c4cf186ba0e7a593cb27135d33be3fb8ced938633ae4298ce993621f3a673c3d70cc633965f9851699c701b43a0887712ae2642670c1d103aa158c2b080cd088a110459b4cdf814e058416782a699bb26f448c4cdb876e11fc1f44cd98a06160266bc63d0c7e2bc43a38af899ab0b74669c18f039133463a98ccf83261a5a666c2dd0585332e24583e89993015402b80930e361ea2663c2cf198b00dc0644cc3896e12ac3d3497b8ffe270442e897b13421b2c2ad87b099830d744124cbf88061a5261dc5cb1015233e61d88ce997b09ec1624cbb8d461a5a65cc26d073132de5bb87ce996b1ea411f879e99672754658cc510f9d244e4ce8912995f05e434f4cab8df228225dbc025003e2eda653cbe71361327e3278694977f2efc33a4c9d90ba273c4074c9b82f20b1a64ac85d127214fa649c35d058932263fb8c8797b22702637c85d12e219ea633c749170d30f642e89cf190530ee4e288aa986f2f8c1554c078baa320c5d5cbab0a7d24f64da893c97af2d9429f4b4993a224e24f0cba712c923b63508045992e2812000c0011422011416a82d313d227b464e8bfd031e326a457c06d069a21d44c788ec808b000402287cb140a2f5c5084045800228440228a190faa0d7460689ed0046008400f89b1136e214c42b88cf115e0a9c13882c505960b740bc8c369107136424848599692253a022c0230042007c3e989b11372214c42c88cf1106032402289ed054e19c413889f118720d4416e8c3d059501163e989b710ae22bc4d7885d139e01144f08023003e09ec60682d706920b1c4058809190605e42ef8129111a210c4378c0700da2814115818f1875310e3228c3f87ee19d261ec179187930ce24c8c66980f09ec603834905960b140bc8c3e97e30b8c621400385c6000a46cc27d06720ad243cc2e304da0e5a428c06d10a221e2000c7c500020b3406188d917e227b416789e9004a008c3f68c87184a243c50288530c7a259c3334bf180020b3406188d9191221745f889cf186628042a389f50a8627e4615835d14320d24012801f186a24bc429890f194d30ce615835d143230b61a48c8297e31f143f74bc586560c0a46cc2cd0f8a008c01088d9178a27b441d882f107230e45008a15143228344f885d504e60cac63782a913f2233c2a2885313ea256c267860a978b23646158349107620bc41c8a01142a286450685d51906273c42e89590c16181c267859f13ea15144fc48d9859a1f143f888d913da0b3c4f4883b105e20e43548a011432283450285d50e52325c5ddcc0b100d23663e282cd0fe22774012801f18562ecc13d8349048e236441d882f10720ddc5008a19141a0ad46418143139e066442e86a7121a327a46cc7c5004a007c62786a913ea3254502477992e227444864001800230b43bc88d913d9245627b8bf091b30b7c3e28c3913e209cc0118021054e233446788d510ba214c42c88d91156243c49a8c3302f2) (q (ReplayFast.packedGroup 6 0x13f44d789d1127214fc4d889c5134625144e1808313c6162453487f70ff615842b1846f064a03c4104849d075a032c028886316da26f4522884112320bd400384490c9a1ec26f5c05300ae17125a7cb4f1bd5397e1fb8e5d8a7e24fc72dc99d12ee19d272cc71f0f49367e16a8d9f147925864b189609caf1bcc3fb4e55802e03946c84e53886a2922728c2830f7d393e3e488289c9b1bc43324e4b971a1b32724c7bd08c22cec18c85869c8f1c0c3314dc79c6a181a429cdc710a639165328e43905e0244047835d1c7f0b7c1cf48539b8e31dc5208e3f1b8e162453487cf1362214c4e18e3b148a0d5c048808f0c26390671e839c9c7f371c2c487cf1362214c4e1807300de17c42b78a69148238ec5228b6d1c7b0c943fd4e3b86561fea71cc6ef19dd38de1b388229c6b2d244ac4e338d6228f2718ca5d0e921e92717cc1f0fa938b63a7874914b2191452e4e2b8d4618f452c4dc79b8e01cc03785f50b6617da714c729100d217604980910fa226bc4d8885d10a6273c4e188070fee1c7c37787a49c2b024c0488e149c4f1f44712c7031a1d388e5d389c09c43235c1514e1f8ef638764e78e1b93a2265270cc091011e0e7c1d08349064a202c70bcc870ff538563d487a70dde384e38f8e118fee383e64388069c1b314c4e34e0b86a22912704c6070ff6381e60d895a9c0b0b7c3f84e038e42191433a4e018692208a6dfc3ed1b7d37ee0508dfa9bff1c7c4114dfd815e0aea6fdc3c70a6137e66e887be9bef05845d14df5878e10d26f9ccb3100d37c635087a69bdf01c402a80190caa1bb43df8ded850607ba6f5c28503dd37a637786629bcf37846f2cc710f9d378e05382a69bc3133c3014ddf93aa37764da89749bb705841518be3174937664ec8bf90a2d375e0538cf399e61f526eaca5914ba374e32786e49b8f01cc0378dd31b8e17d26e9c05700a617242f185c69ba3005400b86589b9f24ec4e289a296cb13dc1fb83d70a7e2d9428b4dcd812602340398a1f00ae279c20683e9086d37260538a40970b287c4f386511709371e3078dc7149a372453285890f9e024404789b110a624bc4e18d8d014e290416b83a1064a1fec5344dcb9b1a029c63b8a4099e3024404782cd19e1371e02b80531b8d31c663889b29b93015c0298bc91b8f184c2e44bd797ae36326dac161055536be0b08bac9b571f146314d7d969226ba6b8cd8d17a32f444974d2f94ba18fc33c89671b1e19944b2885d12e21f9c3e08d7101260244046805713ce20ac69887a714b21c7c33a83ed07ee29242a28437149a0fa41dc80a70776215e520885584f61efa3f3c9671ae2364c33c8a5d0c7e024c0478a6d1a5e29542a385431492293405384f707ae2e94520896512d225ac42e885510ae273c4e3893304f6145c2c48dab14c21c8c6be85cb0c6a1f9c15b8a69064a35226d5c0930122023c41b87a70c6a1c7c2e58d7d9946203a697ca6d14ba259c33c863f0baa36d45308d8f0cca259442e89cf0126024402b80551a5d259e4b38a6d14ba1f8c33c863f0126023c53486f90cca25944b4885d10aa25c44e789c71b5635f45308a550e46201c3fb85cb0b1218d24b3c67914ba18fc53486f90cca25a442a89c712ce29242a28547149a295469dc59f0fed259e52e863f0cf229a437c866512d6215c49987e30126023c4b38a4d09ee0f5c28b85890b3e165452a8a510bc618d24b3c7e314ba18fc33c8a690df219944b2885d12e225a442a89c712ce214c4cb854314aa34ec6a487f70b4636ba6d5c6ad1b5629226e2c4f70a2d370e2678dc18b9a180a6b8ca5d14d21be46b84dbf8e3e19d26dec091011a0b846694dbb8e46201a6dcc59f14d136de38f88069a5f201c38f8d2e9b6b18fc3788723177619926d9c349101536c62e58dad8e3e20826d3c2e1058d364e05086791b26369c6b88a649aef0b9c3f64d7194ba18fc33c8d7114aa29a402b80550e36024c048866512ca259c4b4885d10a621544b889cf132e271c6a487f701fe167c2d18a4d0a8a29246d787e31b5a29843d1882b1aed36b64f180831b5936be52e89e3010636ac5308dad899e358c3bd822b0402211a421c84310de01b26d5c05700aa1c6c52e863f0126024466487a50d421c7c6d4cc3f14b1369e52e8da58c7e368e65b86649b4301442238cdd10c5367e048808d059a334a588c7b116221f526cec1951765366e0ca869e9b33065434d4d978fa626c442989670cc9365631f86649b27363c52e4d9188ca161a6c7c6f914d1363627b85189b172ec41554d899a0a0f5c5fa4d878cb21efa6c2c9cf10ba360e4b286649b030fdc6bfc7330ce935f65308d6d14d935ee4e38d7990aa25a43324d778e3e35d668d8a6c9ae713dc2cf8d290a3135c62a385431492293427b83d717ea19a2694cc850ffd344616d8a408cf333ac532867905d20b9451e8161148119e652e867910a633ac53289d31a2234a441d882f14aa29b46b6883914c135b63918d1a9a531f143f64d1194ba055431f867910a625cc6758a651ada274c048808f00ae01543f1839f14d21c6c6b886a114c234a43918d109ae333ac53287e30cf2214c4cb897314ba024c048807300e235c453087a506ba1dc26b8ca590df228f431f87210cee35be0ce877c9adb024404681c1039605e435786a914c22d0452c4b13962625a26b5c3251ad3) (ReplayFast.packedGroup 6 0x2f4c33d4eed85720ad408780b49dd712242754ce78c7a339a774c6af1aed268e4d187b09dcf317c20d4c73806231ca772c367169d3b8e3ab836910453b8613187570f4d3b7e014802d0a613b7654f8a9d15422d9e27c8b669daf058476b8df69db728d40404ed98c7a18fc576486f937a21ba76bcbe305453b561db84649da72b6c2a28ab293c319d44f086629b9f1ec46e7853e9da300a4016853290c729a418c858910c62984767c70314d233bc532486394b2218c53687c710a63b363a788331041218e52c8a69063229942e3858910c629542d98a4d09ee1f3c5f589b107ae271452489c30fee1c0c5308ecb8d463752431ca690632299404189e30b1217543e789b1136627144da89c312ba27543fd87f70c06181c68d8c8301ee082438186f90e1a30cc11b80510e82218c4c5c9bd13153ad613982a29c33145c5f9cbf30ccd38561eb841717d2145a6d4c7070cc92c5628c89758176181a4b5c607125f02ec6c6431992d629842e3892f0b66295453488530b120c642a28a4912ea1fa43f18d2f18ce29b42ea8e1892eb29a44ba8a6d107238524baca69012602444158b870f521bbc58a89751b510c664b58a610b8e24bc2d98a550632214c2c48eb49d8f1f0441587ea9d6b29a452c863d1d9229241fb8eb51d8e19d2764c6ad1d053b1e4b98975138a26d44e189d51a3629b45c387491d8b33e452e4ec38dde1fda75ac71f170e29b441c85d505be38624b5c31914b2214c75a87291d7625aa75fc1790cf53ad62c4831914b229a475a863d0e063afc72983c71d83198c4b4cb1512d13afe53487030632296431e85891d433a8433a4e53812602341f683f71ca53af631e8e469d6f00dc20e4eb586322964497854514920fdc2e385b314aa133c42985891d6a3adc31e86750e523aee4178a6c9d7309ec15b4eb787ee25ac6404eb592e227444ac890d083a0304306492f94d20c6452c88530126023c02980570b1229342e484f7107618dc2a38a4907ee24ba759ce4314d9392605389cb17f236324b5c71f0e5229b43e08820925f024c048863d07ae145c496892f126627444e2899d12e2243c4b5867508363a3438f803714c228f435787a6969f0a0c1654911832a0b2a18ccb4f1222193c2e387c310a6014c02b85c90a061efc226864f00aa015c23085871d2a0c647248b930e392d3e4298093011e2d3c5248547107618da5a7c8531222171c53485b3149a13dc5a7807100aa287c0398589081e3acc3a38a611d5f1c0c7574931936a24c2759c64f0f861a5420380190a121184376858703de3ac618c87be969f171c2c486a10d4e29845248a690e062d3c52a85b3149a13dc757c3d71d5b145c755cb1512612d3e3508a6114d21c0c02a80570e3a1a9c52489110c9e171c3e1807100a6279c50f85890bf2133c2e48503169e1c7c737c77b1cde265a754c7591041259e2ea8de0922329744b386a90d421a9c51e8a6114921bc431f8a690b8e16243fb89c7138626d44e289691222256c33183d7149a16cc52a84cf1bc2372601b853d0839259e4b387c30fd620e452e85c70b12372452685b3105e29545348a610de629b42ea8c891b75372602b80530a1a20ec2e44d7b9af61fda4b3c9671b9220bc3f34dc994ba1f0c4298dc914c21f9c4108a690b12395c5898e609d3b26d44b44dc98f861fb453485c7012602442c48e9d0f4e1d3c5368ea914aa16cc52684f70fee271c4da89311b921462754ca690b1238562ea8e149a6334c43f34dc985b6372243fc9b510fd396e72d89d69d4f20bc3f74ea59072318a751c70319223a8671187f69d3f26d44884e9d8126024437787a50e8e1be452e4e9b815e0ada5a7c7bf0dca1b9c2308b4e9d331b8c1914e978e521c8c52c864f14b93a5603780531d1d3a4e16e83a0889b279c50f844c9d2301bc02982831d1f0a1c0734e8d8c7a1c0c6824e8b8e3e1b9a737c9c51cdd3a263948df29d0f05841534e8596e624fa741c093011a287c039843b087a0f7c2064e8197b6201a636c7c318d9273e6ef88068b8f171c52888530126023c02980570b12171431b8e81139e2992740c5c700a6015c2e288530126023c31b883d14c229a473fc58917a9375604980910dde1be43d1874714b9273e27e8a6900aa015c41b882d14c21c7453687030bb61fdc4e089d11286273c2b088071b7610fc38f87291ba939f601b81aa9cf70c9460f4e798e3e202273bc349058539d63e78e7390762992738c7cb0d2939be4e187f69cdb13f467d4e6b8e46387c6dd4e69933a266a733c3f71ccb133c20b4deb878e2fae3e78ca70a2d24d62e88df2908324d45f582a48b8f37ac0298057108229942a185c69cc70fdc6404e618e9e1d645308a5d0cf238e63788d949c5b1ca41fb8ceb9756201a420c05300ae21042e3491994ba1bc46758d9490e721cc036484194a221042ed8a6d1bd6188c2c48541123229a26d4c71f0e9e38b46d449199492024c0488e61123238e43d24e6194c22f5671287ce97431c0c3fb49398f92209248cc71f0e9e38b452c83f710bb2f543e748419bd6294427e86230106278c2c4884114da24643ea89b1136626bc4e289b513a2270c4a289d51272158c403880b0a7e08dc252806d10e226fc4328a6910ba1fdc3fd8a6101e22e8248cc84114da0b346f586230b12386453448419bd6188c67887d514a2)))) (q (q (ReplayFast.packedGroup 6 0x163c4d44a35876e0f845124a1f802a0a0450f4a338d2e1a7c21386bc94630cac3818a23145f2f0c3fc4a2d80620b02515c585144a28a603080e6944f00cc018869e944b1b944e2871c82df05140b74a2382c22ea2510c56d0b7627140324a1f815e287615c82b713ff086c0b849e78a06118422c856d13bf0f9429549bf937e1fda4eec5450d4e1fc24e8c4610789271637282130dd905be107816e937f2a8c2c78aa0937b057c5d1499b8c12266c3c2401b941e006a4d6c9fb135926ae50b89aa9353280c4d449a79426269a4d2ca1b1349268e50589a2934327dc4d0499d93de26724c7ca07131d26164f5898492c727cc4b1495793fe255a488c7cb122102064f38080929f279c4a7494b93ca252a017c027005d23c600e88f0936b00ac793403b804e00ea01ec027007900e604280388103277c040401380260202008c0110101003e0078080803728cc00d49ad9452006a4d5ca37003526a6516801a934f28d400d49a59472006a4d1ca3100352686513801a933b288c00d498f945e006a4c2ca210035258e512801a92af28ac00d494f943e006a4a5ca1d003501de03b801a80eb01d400d40338066006a018c031003500be017801a91e3277400d407980f2006a028c8f100a1001e4788006918f23c4463406d92ae01b2490c957124121a64c78868909f263c4274849935a212244ec9ad113921864d68860928b26fc4c24943937e253a48dc9bf123522de4df88b6913726fc44d4279937a09e2473c9bd11cd22d64de88b4919726d44654941938a268a44bc9c5112d23ee4e2894491b7271446d48c993a2232243bc9d110ed21b64e8886c91e727444a1414191e60502470c8f311c122564b1889491f3258c4a548f792c625021d9c99d0765082e4ce820a8f6326ac3d848f593521ec2465c9a50f6123264d087b0917f269c3d843b391f20eca44bc8f70765225647d83b290ef23d41d94279919209e243ac8cb04f1082e45f820a8283225c0a0486d912a0502036c87700d921a643a806c80a321b4028486790ce0142427c86900a1001e4278006909321240034b978cae2e5a6bdc7031af5278631e89e09def00cc77b4df9813637e26ebc2d31bad39562858e549ddf18f47774ec98a8a3b22664c09119913dce3908c429ee31f1c6104911850a24427b7c7cb1edd3bee3e58efa99a3194c6684c258f8630925ccc0331731095e04482569727193c5c9425981120962094c08702510956044825482cb008c0b243db804a0f6a268c08b09a1135604584d489a7022c2694039803e00e2793c20f1e4d3bae17288d89b7b024c7754ccb8d5236f25cec02d199513c604984f0881b00cc20644078066101a204c0330811102e019840a87cf00b41f344f3812613ca275c09309d513be04984ee89db024c27640b3805202ca05ac029016909be048826e807700bc01d403d805e00f20fcc1f9173904ce0478132971300cc5c440b9805202e20bbc02b02ed0666018819887d300b41f443e5805a0f921f5c02d07d505d6015817482e300ac0b84173805605ca0b7c02b02dd26ce04789b2816f00a405b4ed588fe3b5266dc02d19b53dbe1418efa9edb117c2be4f6b88be1baa4bbc35112ed3da62a6862e9ecf117c3724f65897a12bc3d34f638f4212c43d44f6188be193c3ad86e49ebf117c25f4f5d98f2182a4c0c99d1301270e4e187d29eb726bc5ec8dba91a326d4468497d938a25f27acc10107353d263e3882290e31f0441148659e9a1ce40368871137e21947a487010dfe01424e1c9c313613d5e08f831c9eab1c4c38a80649ea7079418d4f5181fa1fea7a7c71f0b96209a7a6c5a51e970ccc3fd4f498ff21fdc19983310b4601427a3c0a306660a927a2c0fd054921ae028895710d53d0e2ed8f4189fa14fa79fc7ab0cc53cf637987f89e77163c5614f398c561ea2244c7a109121e9a79bc3c7082d3cd62678e1f1a353cce1cc839b049e04943c2860b1337266c4ce895e9e63046c1cf4f2f983624ea783cf070ef5240e4ab89029e5b163c72b4f2b84aa2d0e0288b43118532a6654831a9e5301441ed8867120326b448048ff937e23fa05bc095020602da793c14502e93c960a5814906353c8e70e877c9e43163c3fb4f1f82aa05e40e14f1d990e1fe278dc325138727144e187f89e33083c18d4f178eb220a2780c733100d2ca6594806c964f07b418d49b3822e0404099497785ba0b040bc8f110f8a2b343e58ac70c7a25dc5938ab092ef3c443e58ac70c7a0b7416081790f8a2b343e48ad10f660a0c52689fb0f9e26c44db89b3138a26744da89c312ee2574440867715961c7c399826d0d623c2c5648ac51dfe17540f28f01024a182c26087a70f460e3c389831d0202019278acbd30f9d3c4e19287f89c371dec4b8ce1b12e13c4616e8c389e1f11741e24f0d89fa2b0a785c83d09d21e9a784c77d1e0f1fe4782cc1b132d3c0e0bc82c09e0329344fd8397064a0cf456780650e261fec372858f08b22b0a77fc323063604145a6471986720e5a38bc71700c61c626fcc09d1bf121be12a806d10de2302483c9bd120d3bf6332866b0c820f6a77dc18f05850b262e68a8c85830b243db82c098cb1f2c6324ef9938e25742d287fb01ee181a6ccc6530f96366277bc407095a12ec3d14ef5892e14fa779c38906ee0b0a778c4cf0e421bcc3bd4eef8fa2) (ReplayFast.packedGroup 6 0x16347f14f339e662a6280ac2710589404e4038dbb0e662a543508a909e672a0c13984fd02c23ccc8098b09190627544658fff8c7e190c320863d09fa27544e98e9d127a23ec29f856100023f547ff501384e613f4809894113a6202c58450138b1a16440b086410c86299c50a8b09190627544688fe3859e3f8c75a4f3382c209cc27e8f33119223d44a08dcf12b2233447c89d300022c24806d0050696201c2528843201a402e2c8858d1a320c9c8054f3382c213f431e86410c86299c50a8af30f860b7c3f689dd0d422afc58084cf059e00dc8088c6111f63ad4192832705e23ccc59f83290ac611ec68c50119156256c0d7860b201f093c092839ea01b158c178900b859e3ad2804c6a70fd5401604580870c1524e63e282df0fde1fb42a28ab507ee1a8457040ed92720d241ae80ec9ffb05f40bd8b1894a32944009800f0022255a7fbc8c9135e340a7f8c007120903b67f880ec9dbb09cc4a040ed9fa22a8c54f8aaf13e22a1c550858b101603b427c89d517ce23ec49e8edd1b8a36342b18561081e0f440548ffc9fe32b3c7e884f71fe22b7c56989fd149e29dc546880b02c2274c1678fe89fe313dc7f88a9b14de2a3c4f68a3f1016162c4ea89d313b224c449e88fb12c2145c6c6853f0ac2181c1eb83d907a203d48024ff19fee202c5758ff115093fde13984f713aa274c498893d119623ec5dc853f15d2162c2b0849d1fd524e649c8ff7200f1f04412500191e62e2c67086cc9fef3f447fb8aa3153e2abc4f88a43150e2a842c584f901da2f9c47d8edd0a2e36342b18561081e0f440548ffd11ee27644058807094208dc7eecfdd019d3ff629f90011282033c13a8849111103b654f8aa3154213e42c58a431276256c4e9853f0c06181c4058807092e08dc4288869121624ac44580ed0ac6251c4988edd0a2e3ff420783d90e52134a076c0ed019d3ff654f8aa109f22a8c2c58edd0a2e103c1e883fc9fef3f447fb8a9b151629bc54789ed147e2a342c584f91ffa2f9c47d85170ac615841eb83d907a20334802853f11ee2764405880706960bec2508b171282190c693500598ba1274800894104ee21247f6891d10ce1124801c6fd1379400631e86431fd93ff65458ffd151d3fde7fb8ace9fff12747f6844907aa11bc3354ff784e63f4456e84f91fee29e451d89e90b163ffc5f389410a2e18f41eb865f14f629cc7f487c30d4e0b343f64fff94f23ff62c5895b0c0e04943e282df073e1fb43f782c1058a152411d86a71ff70a140cc4ff99282274a7fbcfd115d23fc627c858b1fe224ec4ad853f0c060004167808b092e058427c8ff70c82190c7f5892d126e23cc46b85630ac23ad406684691fc53fae32186410c7a145c1eb8fea9fef13e47fac2731fe723d45fc8d0a9fe3162c7f7cbe71a153fb624e8feb87fa001c4854fe984e62f9c6308941054e3ad4320864301520c9c59f8d191fcb16747f0c3d90a2d3f56424891c927324e47ea4fdf958a17345614fd59faa2c127ecc0a7054e2fb46c64fd59fca3f447ea8aa3153e290c5438aa10b1613e43e78935136226bc4dc8be711f62f644b08d8d0ac61584405860301523f827eacfe51fa23f5416687d3136226bc4dc8be718c22d245ec896110160d2c7ec82730ce23fa453c8a75147629dc27e8fde9fd3201c6308fe714962b0c27e853f128212947edc6411fb53f9e0538e869fcb3f445838aeb143229ac5428aaf15a22b7c54d816109fa1f3c2c582d104e626c45f58be718c223ec4a083d907a2146415185630c8603bc7f1c327166d3f565828fd515462a7c5218aa10b1613e43e78935136226bc4dc8be711f62f644b085190ac6158440586030c0e03d47f0c0cf092a08dc7eec1b7162d3f567ea8fdd14f229d45378a7704e613f465989e91476202c1a587cf1fbf162c4d889b911f625044b085610c82190c301849516313f7616887cf136226e45f389611fb13f563e989b1135e26e45f38c6111f62d245ec89611016201c1a58fd904e619c47ea8a7914ea28ec53b84fd0a7e162c2b08941094a145c1d38fdb8c862c627ecca8b151e2a342c584f916293f5e58b891b08913f563e989b118c209cc4db8c2902c20a8c1928fd38732093c78181a69fa33f442ea85db15a53f4657585cd15bd3f3e0ef86e89f9b2b9c2c78ada9f9712bc25c843a9f9307b477f4fc7899a131c5a34fc5983a35227e1c0b1068a0ada7e0c2d5006e06ba7dfcaeb0b1e2b7a7dec11b02653eee122824902a53ee60c9869e9f6f352457c4fb583da3d543734fb39eaa1b927d8c52f0a660f7c2a74faf80fe12d47d6c6ed138a07ba7d5c6a30d293ea625c84b507893e9e03a80790be113c625784f09f4b12e42064d5f8c8a357a7d1cae30b1e2b5a7cccf991f431be457e4f9f95fa2c0c57a8f9d8e421b2a7cdc11f01cd3e667c78afc9f2f01cc03785f49f2b3b647c9c6f90cc53e464d18f8f8c7e198a7c6c7030df22bda7c5c4cf1d6d3e2625e876f00f617d27c3c02b00520ae22f9c65704fe1efa2f7c5f300fa17ba7c2c07900ea17d27c1c78b0f221b927c0c5050caa1efa7bfc3e308693df61ef84349ef7194434a4b7f96fe2b8a7bac2b7057a09fc0b849bf937e3dd43fb4f798a6204442954f778502141c3df4a2190a616e45104f758ff20cac547858f15193c9e1378219147308343734a3792ae)) (q (ReplayFast.packedGroup 6 0x1b1e36381d8a20b154446e895d138e275487f88d3119a30a400085d5100e2d2419587f91c76168c7a68551220630cc252872f0c160d2c195910502ba080c06081aea20b09cc68c886b10ce2214462825702c214fc06084ff01a20694424813d0609440e1a58869162e222c71d85a306561fe47a68273168a44060fe9090a1ff271c139903f21ed412e82590fda1ce271a825d0fb21ce412a87dc32b2112298a87cc41f148d412e00089d506561fe471d85a31e9a0d2c2a890f711ae26ec3e985d51a36219457c870f13aa201c38f88dd0dde0d2c2a88273168a213c58b888b1942412c32786e7039a424287bc9d511ba38ec2d18f4d069609cc1958eb5209243bc0ab8b4510d60c1458b88bd0bae07644328806a1eb3ad482490f382ae2cda878c183034d43be82490ed909e43ae44580d0a1d32ec483a50e791a2288a48fd04903fa247c46650e594f20cac57390e385a2422261ecc3d1381437e05482a8a1bb03b486e8a79059e437a870cb73117d437e139832b014e0a9446688d511ae2fe44e687f909ee232432d851a9897177c6254bab8bbe2eac65050dd8b3e436e7248e3aa1b31c3459b5021a042271a86bc59f1c76271c468827306562d4a855c5d7215503b60768a98a1ab3f1c30150d39a3243461e88b3ea19f1f0c34f50cd8c7e2a4a865ca950e522a42864ca930e462a52863c5d5151d211658b90771fd2211428b43cd90862c5c83b83cd1fd233ca1e6c0a51a320f3469350c5894a14fa861d00f1192199c13b8844a01f190c3208d2681db03b45744fd395ca1c8c57140ed81da2a0c58481611fa53fa627d8d269fa7029c13982cf1fd22c147e982a511aa316c4668bd911a630a4641834905be0b3c15090c3157e00dc663900f035d430e35386ad15e62c04860c5d51c5142fe46a8c5b17f2234c4898b69014e00dc1eb90b10c03331c300841e9fa7058416780a704e60a9c4668bd911a630a41928c8306920b7c7e94fe9859e28545338d031fd226c285ec14903dd42ee4208d8c9b0723246c150b981a20c0a85bc285050e269285ac3d70a3542ce0428089035d42c61eb85170f562e92857c22b046a069a856c7d313622f9c679851f20da0f6468c4fe998c23174139816120e63fa21e6c4fb079a145a855cc330c05428e85181d8a1530c0c4438300a14f0f5c33550a58efa1dec1288fc6a14713ec850c64b1195427e32b909d83c61b9a84dc5a10152363284cc4f711954076139832901520a92808c641109103b60769011203a2c2284bc11b07394256009800f006140762ea901ca1270a940778302995f32bc0d5501d959e407454141b7836e22dc0ec909181a20c12847c8b7162d423601b841ea0c70a1c04f501d960a140c16887d3135e2f64403871f1362318483a89b912c2317450a8a6704e60bac0b09089054e407419480a115f6418c57987cb0c9e1efc14282871356118437289c50dda1bbc0f7866b032e0f1c34b869f0a62109c2a7508b8e0a13343bd506582c218f46fb873f20c9407e31f873b203d42260b08bb11d69421e62e908582c219aa808c0ed0aa22c242ea8a83059e2a0c567816104e6421464183490f8a0b7c3f78545157e00dc80882a711a630a478181aaa0232b3c3e282df0fde151455f80370542320c1a48161142a299c0519087064a3ad44698c611852244c80881ab1aae30cc2678ffd16021a84579508787360e64092824f035e22ac4588c6112c23ad41939082a10b2a0c0b0827313aa276446889611d6a0a9c19483270176420e50a8a670c0e182c239908180a225542d748878462221a83fc4b51da941f639d8808a0f71d1c34a507995c21ca457250778b4216745a2507585a241261399048a0e70a9c838c7ab0a26199a837c2cf17df029c5f78d08a0db13ec59f506b8b3a413a834cdbb14fe1a8415042f78da20bdc2b2506782c218f46fb8ca120cb199c58b84791689418e62e81610c7a37dc394866708f24014830c71100a22622735c6f1099e39aa80ec1610c7e0b443e889b1135e31746308bd90cca407475a505f899e1c8c3bd505d94ae2d1a82dc4110c0537ee62e8c610cce37ec15350598a02250282bc4c10c05415642188fca0a71ccc740ce810fa141462c6904f8992180a826c1250739412e578901714f54126193815d0545411e0d781ad026e060a822c90711f9410e57b84cf1571410666e8d18a07f008401182a6a07b275481dcc511a9940e664a89aea06f2584301503591ba251c6708300a0671ca463d8de0962b24c44b08b14a06315243f54e359c6a3782817c0a7205b162c28c502b9c5a2afa814c6451cbd409e3e287ea85431f14150502593a6201a805c4bb080d001e0038b3f12160ff46f085910b1a402c0ae8d18a04709445a3502198a2340a799c2d10ce2202c1a588070f561f544d789b91692258429f9005075e1294799500d928233a2804c2510f053cce439900d02ae2122076c5ef05d603b47e88f3315ba2ba454c8b05142a2a0c58484fd202e0584804501f8cca2c5c37d8b44a03b202c40387390df61bf4194901b86962d1a80cc7bb0589405e16887d0a01326c44d789b918c223ec5a48bd912c214fc806880a9e673f447998adc96872d0c12b4fff8d421fb27f1c7c320113cce27e8ae91e660d2454c8a67142a2a0c584827302c2320c4ea88d1119619043218fff0b22) (q (ReplayFast.packedGroup 6 0x42c454b81cf13aa274c4ec8e9d1262306c4b087fb0fee431c192832d065e24e20e7d0b1152e29bc0fe8a8f1e76271c4e489cb12c2320c2cf90ab12620b3451f89ed06920d2c58b85d521ae181c1968125018e057c387839f0a32093c7f481cf04153cee54790b1152e3cec863880aa16307f416a8a6e987b11f427541fd951e07f454b90b1187a2a3c53781fd152e42c42cf87fb0fee0c94196832f218e202c4ea89d91d3a24c44b0893993da28fc2cf860308ea2d144948607024a0b7c1cd835906b643c42498ba11272134a878ca41001e004c008899ca163167c51f8a6f06920d2c16f8f3b138e27244e089cb1d3a24c44568bd912c242ac439884305fa249c2ea8607100e180c092839b073e0c9412790d7009e057c38790b10416134c0e7872921e1435e2cf8607024e180c51f90ab162e27b47e38b45152a413c54486ad05413cee16f87c506960d242cf8a3f13da0bac3fd87f7064a0cb419786ef07360e64092870d168a2c5c2eb860712b22f644038ca10e3e1ce43978a9115262a54350864f220d07f6547859f0fa626c44d789b918362f644b087fb0fee42ac196832f03fa320a49cd0b107ae1c340ac8d450a2d07f651f89ed06962c5c3868b44818703b40fe80c3150a0b3c5428fbf21f9030e0fe80ed12723cec53c8a770b1e174471d89cb12c2030c3034f3b859e24e24bac59f1e7524e60fe827301da0cac49c8a7914ee163c2e88e3b138e272c468896112ea0a9249cc1fd01da435c49c50ff97b23f444054c95936226bc46d8bd90606155c405493995a643fc86e8ac51fa213f45188a2315ca233449c8c94a1bb09cc195859521b943fe195908915cd435e0fe80ed21ae424c64389fd149e43fc46688d717b2273488b880aa1ff321c52789fd212609cc19582eb110e202c4e98c1b11b626fc71d830308f643ba86bd0d705d60d2c89987cd21fe234c46b8913139a26fc71d8f4d08f6163c4fe8a4f0f8a0b7c3f78ed3006e233c5a2912ca1ff0d2c139832b207e3ad4824815721fe163c71d89c1139623cc5ec8961223e1744802912ea1ff293c87390fea2670d2c139832b1762163c71d89c71382272c4688c5111e62f644b0903f1d6a41240ab87d314c644c688f912f8ba242ac3018b17168a349c23485010ac12ec656d8e0d149e27f45d88c5321ed321e2c785d11c76321c40550d7a1ae2b0c2c790fda1fa38ea86ece3b18eb271c4688b528833163c30041fd98ea2a141678c75150a29ac50c8aeb0aa209cc076832b0832424c51188cd11ae22844e68303060238ec0fe87f88c03383471d4419a1ba31d45428aeb01da43f45688a850a0641a45838551065638ec7a687f90b46106446988d516d230a44898c5b0e1e2b445358a19168a18042a28ac1006e44b41198229035944b658b86c989860fcc20e46018b1214bc29586c901420f1c56080370c011b2629583c71fc636bc57a44198b1229ac50c82731d6a4124152815710d6028445e852f0a6615141e38ac1006e43d427f83ef0d9243bc18288dd1d3e24f420c85fb0a7d1b2611781d90d8e1b2444a88f4a0d30cac8444c75a1ba1544076906918ea29e2880c273065638ec3fc847b123e44ac07980fd06060a9446888dc98eb0b3c5628a531402440457387c505be1fbc2a28ab5006e43f4139832b1c761fe423d88cf225603e407e8f4718ea0322895c5ab109e254a467c15d2092080c46781aea20338341958a53140209cc71d87f918a62374880912981fa44865d882a4a20311ec139832b0b5625344aa888522020142834c55104e603b41959069224228ec4f485d51016449e4e98c1b11b638ec7a687f906060c040fec5a303fa43b2892c011130944861679120a24700444d351218aa230f488ed09304e60cac71d85a30baa202c4ea89d313b2234446d8961207e0c0c80290eea12709cc1959092a1f730f42a88273065638ec2d190fb0baa202c4ea89d311a2236c81f911ca1273d344e389c111a222848495105a20a38ea88fcf4d17863d1a443c5d704e60cac88b89c111422f641818301110e202288bc5d704e60cac71d87f90b46247c5a28b17222e20244ea89d311a2236c88ed0ef0605445e139832b04620c0487388dc923f09cc48f511584e60cac4d88c1b18c2236c71d8f4d220b0c0c2d190eea0d343742a880ed0696441453a911515021f1416f82a10fde151453985d520d2445c2d28f4d024e44664e589610c0d445e51d9117162e17544f48273065644744e389cb11a225848278b45017e058c154504f8b46413a88bc5d507e6130c88b880713aa3a7c062841ca0d3175451d827306564464434806d162e222c45e90691e8e234477c506993d228ec139832b223a271c4e08e9d11a222845ec8eb501a20c1409c81fb03b22d141ea86bf20d23e5288ec9e914760cac71d87f90b46446e3878b44a23317541f984c3222e201c4ea88d11d3e0a9405e841ca22f1cbc39e8a7f0d4229ea88ac55105a6444e4f48a3b069609cc19587d3136226bc60d8c6111b62f6471d8f4d0ff23ad42d182070baa213c68c8807111622d443280d1060a056c0ec510581da0b3c882511196261fe2887c26b0f5144363998af0a217201c650871f15e21f2c351864f22131e84883c6970dce08ec135819503dd44168258349220a021404482df0baa40144ae88ad1e0606b2882d0e72209) (ReplayFast.packedGroup 6 0x285e14382c4919f133c01b82cf100e1cbc87e88cf11a23a7c84983d32119233e267895d1332378483b8253119e1e12003ca1715ba106400380c292cf1f0c4ee400790722c042e88a1514ce09cc5bc89d513a627644688e9f12c2259c55f8037099e451c846841d0a0e14141d289ab07ee1b2409a800692cf09cc2a288d110722c0416f87c513ba259c57984f51bf52de616788391602174450a8a671016201c6dd82df0e3e1cbc3948afb0f8a43f4579864f13ba2afc01b84cf2102424c4698c2912262de420e5093859e26fc8248b44a10341444ae8e9f07aa42326fdc63d119532be8288b46976312b42774b7987da05846574a178832030c5d88c8313aa274c4eb89d911a23a7c73489611072140c2a88273059e26fc8248a1716022854533850d0f8a0b7c4b3854521022afa4b3c2cf16f216246fd8967157d37ee4ee8dfb15e52de616791410a5d285e580871f0e461ca457d8af30a061f0c32787bf1602285c16f8287050a27745138abf08c200dc267908d16f21072840c5d5099e3784840877aa0973e6c2c24bb1859e030c20c8bb113b225844eb8e6913aa3a7c468883905be2c042ea855114ce4124139903f069614344df8fc7209642948408602a097299c1a58fc70f8a1cbc39490fd15e62d144ee9137157d2ec617585d50a06201c38f8bb10b720c642dd8a1700ca20e43e28b011b761ca457d8af30c9e1efc4e28287050a11844d54bb1900e1c7c2818839160236ec39487c515f62bcc32787bf050e0a144d58a2b88c228ac49cd13f0af9106649c841915020b3c5318a1115ce2a04139904b15b63f346438e3b0696271c4e089cb11a223cc5ec8961175241240ab9130883324e487282d3009224e45d89093083229da849c5512226320a300c59f0c012ec649c914d0ba2412c5d887d313fa293c88a504ba096424c82590faa29b202c82584191761452e28582870f7d3ec62c88fb0a29318fc57c5147859e27644b089d51d3e2344267908d0c060f1c2c491410a6524e649c89d518a22a0c8a2d0171609450e29583c71b5d445e2678de101f2182a840c47b210124e649c8ae88deb132c37a877aa1070a1480fc6570f7d3ec606685629e67158c236856892732c1454180c3107e175449c8fb1203e3ccc56e501f95060b4468189b118c226fc28689b912c203b42a89083135e2d2462e8a1514ce202c1a58807203e0b446308a69142a285c533871f04e6450c57d873921fa02ec88b51438f96140c32787bf050e0a1451384610afa16ec7d94fb19f6217ba833c03708353ec654182d11a0626c463089bf18ba03b42ea8a1514ce202c1a5880712723ec480fd06715e53ec650a8a670e3e3ec457d8739203d45060508e869f631f2c2818a170c9e28843df8287050a26ac2308fb1218e161289fc11f0b0944f60cb8a329bf7058431e8dfaa277182c2398606a27300dc8835137a11a11dc3015135832e1a7a899cc61222f0a9c0ab8d2709fe2504874c3af0a7d3cce68189b111f6318413984fd1e662502863c103012a02ca7a2c2731e89407e0b0901ea15309cc8545013a1fa404c2398b4492732a0c49c8acea16311dc842493992722c127a2c3291e8940ee83b8b16a027201487e877b08f62d12696c3ed083931c60ab82a6937f09cc1948d2c9273029c167827303fb340c4d88c611d0d073e0458087010a1834064887f12b903b616890e8818703b40618a9b14de2a3c0e78a8b12722a342c78c7103fa27544e989d91bba258486341fd951e2a342e8858f147e27b4175880b100e0a841a584fd03fa26fc3fd870d065e42c2638ca6f152e32cc54b8c712076271a638ca8f151a174454b858f147e27b43fd832f05aa1f44638820a9273030c0768a9b039e2a2c5478a6f1272404c4ea89d313ae276474f8ddd183639a44b090c70b4616945458a3f13da1f1416f87ed0fde151454480370d923f6c5a28b17222e2a54267912d8e62402288bc6a115220fdc39f8c80a1fb0d2c58b50c7983628fc4f687fb0fee0cb419785d50c0611d45a28a3f0f8a0a8416f87ef0a8a2a246f084c3152a2c5c3508a910c7a0fdc0be867aa027030c0768a9b039e2a2c49c8a3f13da2a3c53790c70b12168c2d285d51016201c15083490696404c3e282df0fde1514544803721fa42c43fc89c713923a7474f8e69220e2c5c0368b45132226f43a082531ac5441e61984a5083942c651f89ed0e1e1c0c85850fd864a0cb41cd8b4513662c5c66c8493023617d2863c1cf151628fc4f68a8f14de431c4e389cb1d3a25842ea880b100e0a841a590130f8a0b7c3f785452156181c3018a89162e01b409384c91bc226445a2874121af1c3c4de50c7947e27b43fd87f7065a0cbc863880b05420d2c3868ba121632d1454a8b170d4232845484939818629bc54b903d01862a5c07682eb1536073c5458a3f13da2a3c53782d50fa626c44dc8c51183625842ea880b1df20d2c10585890b4624e458b8b451fb70cb479dc70f0ff124e654d88070e3e202c1a48a8f092631a465087390e5e04945488a93152a193c49c83250ff21bbc3738211068e041466c85f500f624440f749398c9e29044f7839d04ca09ac878891103de1b9c5c98f5508c2035c03a80ad0229082e405834b0ff61fdc30190ab065a11d45a341fd938e270447985630ac20bec2508fdb1195073e547859f14de))))) (q (q (q (ReplayFast.packedGroup 6 0x45a6053851a91bf318483a8c5d05a2285453389bf0bbe237c87e5167a2ce45a44055167a2ce45a64ea8c512289237e46f901aa2cf201c5338b0516020b4439787d121fa26c46308c5d142a299c50bd09311bf058438288de8187030c8938839142d45961fb91638cea1eac29f4a17a2062a6c54785d5142d45868a791571a3245762d187090fed455e2d2911f865e1fea50bd11f22062a548938a9b151e29bc50b84cf22ae202c4eb8e6922ba457e381877aa2bb2a5440589d31836453c4ec8961151e285c398872f147e27b48add117209e2d1a8abd103153629bc547911f224e2a5450b84cf147e27b48ab880713aa274c4eb89d91d3e306c7348961229e1dec3849117203600dc3645157a2062a6c5378a8f223e449c54a8a170e5e133c51f89ed22ae27244e58e6912c2445c827901b0e1645661298784a2af0d2c51f872f108627b48a791551d3e453c39784cf147e27b48468ba107aa169480d515592ba3be48278d18a29f0cb486ac70b0ff1285e5448a171016275449e90d513ae39a44e98c1b1bba3a7416f914f1ade2a428a9c59f22a3181c497c931125d35be44087031ade2e8a8a7c9671516167c5d050d58e3e1c8c3948a931522193c3e186a70d2a0fb416f896719be2a2a50bca3f13da0d241a582df142e201c4e989d713b2306c73489611dae43542d28703214943563fd832f21a9285e3e289ef0e3e1c8c3948a931522193c35386970d2a06542008a1700614536498896b92c225aa8a3ce070fed449e88f910315362a3c061883f0baa449a8a0c22b046a06b289bc84310e6230417e913f208d449e893880b13aa314489b8a6ea24f2a3c2ea9126a27f095c101832d0ff1449e54b8a8f14de449c4f68a3f0f9e26e44b08c511df226bc5ec89b11836413c40389b7122644e4898512794de44dc4d78bd9224e201a89bcd4d152d449e54b82d515122a5c54787d1137225844d88c1b18a228fc4f68ef90416168c893873d22633f6c80d512793da28fc3e889b912c2314477c89b11836082c2d189b718521c7c1a5877315221a8c3e5913118d21ce48938a930c9e1a5c0bc80c1035607fc5a151318696214480d8993065a1d04897c7010ff1449e38f8c690e722a4c327869702f203040d6511fa2062a6288ec64902f619da88dc3b7223311fc1f2511591fe2d140af8efca13b1ecc84e5113a18e14ca881c0c3000e2a1488182cf150a41a45838a3110722c0a883d1191c7544164b08608a0d30b448345103800e2c22877c3f7082d43b64308866a0ef41dc20b4dfb899a11e43bd4c8789f2145a5e1c3ef2101106631e8af4800f030c20c8839000d28ae2ca85a70b5243b246fd00f0cc9073e384877a800f001c5728ae914f206de1678a30800f10640618007036e073c53a859f1c76271c4e089cb127a2f644b087c5107229fc2ea88071b76378438f872914fa29cc53d864f0d4e37ec34a41cf836e001c0e78c87190627a451d832b04e6449a363c2550f09073e0db8419018620e400385d514fe0b7c3e2832b039e38ec4e089cb17b225844038de10e5229cc4b38a7a839f29fc1a5834913d228ec17585890b4616942c78a77039e274c4eb8c1b1cd21fe4385901b1f8e21ac39788c504aa1e0a0e7c50314fe27ac4038dbb0e3e1ca453e8a7b0c9e1efc1438285145628b20dbc0070832030c36381b7190e0cac13988df101643bc0e74887978638ea0e7c2cf039e09cc88f8c8713f2221a46fc2cf039e09cc88f832b13aa274c4688c1b11b6237c88250ef8b3e38ec4e388d116a70b3c5a941b7907217540db503797860a920e7ca4b0b3e029c0e741b786960cac13982cf223e40dc4e389c11396234445088f317b2258446f8ba9054a41244038157014e292c5658dbb0e5e43f480d81b70b3244ba81bc273059e447c1a5832b1c761fe42d1859f0b1e27e45258acb0de61c2c80d886b0e5e22f440389d513a6234446d8ba921de40da874c5031fa1396e39e83f51cb63282840c4ff0a7d1b1e2ea86c69daf094c385877c91bf008401182a88d8f001c20c80c30d8e20e41958273059e447c84088df13aa274c468893d183640fc71d85a30b1e293c87a84ff21d2232a46fc80b100e36ec397834b04e60b3c88f8ed711a200048248fc711be43ee2c790f79c764396703860291bf293c46f508184e60b3c88f8a0d14be2b642c78c871c760d2c4e389c1139623444798bd912c22ea48248157225d3f1e0458fc6a0ef2d244865037860a055c0ec4b79865638ec7a687f90b461c3c68c46c78aa2001c1958273059e447c5bc89d513a627644688c1b11b625845d4903f209238ec88e87f902ae168c1a5900521de346418288b50d8e250427f90f496f3154420c80c31072001c3e282df059e28c45bc48df859e2ea40ab9049065609cc1a5911f21fa3f1c84981b70b4640dc46f4ed7869609cc167911f065625744e390051c761fe442185a30e16000468c4b79859e09cc88f880b100e2de455d803721ce297c50688dd138e43dc4698913220e440a5bcc9dd14620cac1398a0d14be2bbc6508ed721fa1c3488d4007800e2a0a467c4fd1281001e20c80c3000e2b3c5bc88ce9bf70fb466fc4f70a7d2de64ea88d104e6337a467c5d510722c0450a8a671016201c6dd834905be1c7c3948afb15e6193c5bc88cf157d2de63e286a70d2a1a5c20081951356) (ReplayFast.packedGroup 6 0x16a4377870f0c5e406c2e5910aa1130cac1a582cf2112150487c8a22a26f1d1c34b513389fa2322873c0c30aae20f442980ed06560d2c3b982cf0076422487390b521f30b3c195827311a6233446b8c29114227344dd8e3b0ff211ec3e88a1114c62af401b81611a921c3c0d581af227e230446188b5168a03cc8b58304a1cf43e48738589138e38ea844d0891599439e16790e6a1f313a4167883d10a60cac178862f0c72172c09890b511a6233446b8b6917b227344dd88070ff21c7c377879f0f4a1a8c13587d115e201948a18f7f0a0a3e9285ac2cf14450bc6014802d0a6903b62ab8273018603b441b90c3159e43e419282f10a8e2afc0538b5309ee23545fc90b49bb70b3c6ed50f9906e430c56782df06920e6c09280a71792151c55f84f7198e21f45f390b4a187150c5e450a385be0b12675c3c70a550bc641b8bc881db155c06180ed05e1335e5a980a7119a23545fc84f71192146c31e8cd707ae2bc43cf86a31579285e045808521f1237e2ee880681db0d2c3b98b0505a2405c07689b1136e26bc6308c2912262f644df8a1711be2b3a600c5df1941285e50a8a670696150455f8037142e0fdc1f9887300da0bf44628257208d285e20e841b186645ca178c55705e2285c5824a2b89ce18e250bc2d104e62dd41a58773064e237e168827302c21f444d889b7135e31746308c29207e0a9c83890c31282228c46186430c7a237a4edc4f90ac50bc658280c305e22b3c16881610fa226c41398c61054e02848cf891f8bb62b72178ca6705a2030c17890888abb09ac3d242f184e6157450b82f08abb0b4460042f1a02e2754403894705e20c9c19489af1692157427e853f0ad2158c252846d2035237e0c18257034d157616882730aba43f446f80a1159e467c56e48df935e2d2489989b08abb26bc5a48807094a14fc27a8acf136231841688161054e028429785b315b9155e13980c311be0cac1188a3b13d229fc2ae8557123e28ac405917f101231242ed8723014e01b44ed88bd138e270446888a10552428c180491f93d228ec2fc8a750a86247c540455794760cac13985571456202c8bf880918921c8c85089c7138223444508301060621a4036888b117a428c86f85db01a128ae4f48a3b065609cc5154b75814e4482515c9d31836236c71d914f14560c0a2abc9e914760cac13985f916ea2a04675855713a645fc4048c490e461ca453d87c32142271c4e088d111420c0403688bd21462ea4166910190761fba851c13903f60762850c32b111933ae19588e191c2202a63ac0bf05512dd64f48a3b0bf2247e48f880b0aae26c4681491f865623864e98c1b111b1c0c3fc455d94fe27a451d832b04e615748c885430a8e29d453980a7111a20142ef91b3138e24c44688d0b055246c438581ff1e11223627b80a70cde46cc4e38931216919be39783f319d51576540888d14fe0b4c19582730aba31d44f48a3b11c1157670689e914760cac2fc8e3b0ff2453c384866f0ab922365408a7f05a638344f48a3b065638ec3fc914f1d021c24397901b0cdf1f445ba8f448463237c06191a9036e08c22abc32b04e6306c46d8e3b0ff2453c2ab83030e1203cc89545398a7223222aed12b0bba406a118c66f141a297c446855d0a8608c4565455d94be28342ae8231859e0cac139891f138e270446888a117b22ea48248301101231240ab823110e601b442488bd2145247e19582731c761fe42d385a9123e2d1451188cd11422f641808809189208c458b46c391ba2754361455d859e2b2c52f8a0d065609cc2fc9101138e270446888a117b22ea4152904906020c0c4048c4902ae0284118887300da21248cf88bd15b207642ae90a0a203297c50685db2201223652f8a0d0cde0cac13985f9069646442a1854715962aec5a980a70bbe465446a8843138e316c4468e3b198e16a4094466fa322150c2a381b7065609cc5068a5f15962aec1678b5309ee465401b88d3119a23244e389d518522d2440588070a7e0d2c33784a5226d46d63818784a173085c13749db865609cc71d914f0b52169c4278b4511162c5c8bf89d311b642e2470c5df2365155e2ee832b04e638ec8a785570b32166c1818b4511c22c5c4ed917e8d870c043618808a353237c0db91a8a36738ec8a791b18b52169c80d51af8b32166c80d51ad938223cc2b0503989ee40e28d5c8e1139946a68348afe91bf237c54151a78a3646965fc88f4a34713dc53a51a1884a0ed41f2519f8a0616cc297519d81f204a28cdce9d1c71466627b9197814e42d28cac4f7014e0b3c139893111a2232c28d82a7137e41241e983ab21e5464e1de84b3080d24566ee893d22c9237e46f8273018605848c885430a8e2b3c48a8abe9c73058471c519190762f2248ac2cf014e0f5c48a518f97da146a8c6c8071b761ca4576518b9076151c5e448df91be2a0a8c4cd39230f302c6dd518596d222fa8c1ce690ef5460604580890f0545fe1a5917d8e6220228bdc3d71a7145de0b090b290a745dc047809310a618e28bcc9970ef545de04780930c6d45d63918808a2e711c480d5171835e45be0d5822704ad45b63228940a2cf014449550df84e60ca486f514587b21c148424a1798a2405a46fd167160a2c048a289b1135e31746308bd911be31244048731142d45ae09e81d8942f28545338a17162d)) (q (ReplayFast.packedGroup 6 0x3fdc403520591e62f642c487bb13ca007438f8805046e1b9421f9205140642ac903cef9168d48162c4800d001600242d9895709fa158286cc00d001600244058ff79fee16cc2ed89569fef1754501405b801a002c0048b25134e1ef4016802904f6267402d89ad0a6616244d587cf1362306c71d91e09bdb0d74004800d00162c944d3827b133a1edc1388823104a1d3c3ab87550e92263c0408a0b0c8a17b44ab84fd1fed30861ae8c2080b748146f68a1b00160024006827b133a2c944d3805b00b226ac86c82d113d609b4141835d068e0e6286cc00d0016002459289a704e22794013801d00561f544d889b718ba31845b982a3054a05840ad8163015227ac13691fd0d621a940e089f7131e05e41eb863d0cf6198c1f890d8a40b37b450d800b0012003413d899d0f6e0c944d5832b12c60d5c7718823104a0e6c3aa811b01013f9e16881610c7e365a6f6c00d0016002459289a704f626743dd805b004e00ac90289b1136e31745b98fe705a227ac1368ded23f93f9e0058009001a09ec4ce9205136e2dcc4d88c5d0f76016c013802b240e3f9c1368ded8d621a940e089f7131e05e41eb863d1abe19dc33189a30e3e1bbc37382411bd93f9e0058009001a09ec4ce92051362261463082711fcd481e0058009001a09ec4ce92051362318413891fd1fce26128fec027005647f2902c00d0016002459289a70fa20034005800924072c9416989a6a40305846cb51ff8242047c18f51fd84da072a8fbc83b18c52266836889902c945160b089e5003a451476f8ba4a3eb19043218b3ea17f058485f82a6a31f0f5c5d282a70f56463a8f9c00d0016002435086af131e36bc4c251f1a3ea006a76fc6410c862cda592c7b704e200340058009164a47cc76f89fb09ee09ec4ce80a723ee283c41b91fd0fd61fb42a389f707ae146c49b88d705d247c415351fd814e003400580090d421ab4357898f13ee26140b082a707ee00dc05384f711a6233446a891316922fe462d841d19f6146466384c10b96162409291fb8c6a1f8c31851f780160024006827b133a2c9476f89fb014e26ac8f982710e0647dc517ca2f054947e64e387f8a3ef0024006800b135609ec4ce832b23c13b7e3de85431dbd47ce8f991eea3eb25c44c751f38012002c00689ab164a09c416789eb1076430c1508c250d661abc4fd898f13ee006c27b863d230a3a32592c00d0016002459289aa976310e45d8843ca3e305844c251ef84f627ba8f6c3d702c238628f5c6890581478e3538406a3b71edc837c357105e2092592ca0320de162402c805d0b8a1ef42e48edf0a8a2c948ed51e18506258a592c9f7001a002c00487e3164a1a8400d870323ce1edc3de800d00ba172c2ea8a1b104220943ac87630eca4782592c9f70f6e00340058009131e0fdc31e91e30d5e006c38184cf12e2286c8f385cb10421c7c59251e7a28e37828f1c00d0012002c4c7863d13ee0fdc13889850d72478c50d85d51b9e13fc2ea863d07ee279400e8e5b23ce25744e389d51df2413c3fb8807101647a63878237168d479e4f2801d1bba47967fe867aa3c71edc8f185eb0bda02043ab836d1045478e3db87bd001a01745c38c67104a1d5c3aa91e188ca020408e8586a0df280c3de800d0016002476889fb20de26aa8eec35d0b962092837c00b0012003413d899d0b3e13dc13891db23ba26140b0906ea3bf1c0c00d51dd8b3e003400580090d5e1acc00d8eaf13ed476e16f828313e6002c004800d04f626743db802700561fb441788391436006c2ab89711f6e281a8ecc6b30fe1475e05491d587b2434a8e9c8c91381474625a8584a39f058c6ca51cd80c2017c38d4e859d0a19ea3bcc7790839472e356843ca3930fe41fd8b18a38f03742c2484189ee029c420851aa38b13a421d51c3876a10328e0c31d04220c8a8dfc77b179a1f428dec1170c6108b6116813d03ad46ee31d87b919d6198a8dcc7bf012e0a2401951b798ba265a88ac4d1222a24a28d9ce9d11a246a633291958f5a0a8a4f3c503233e16cc863858113ce16128b9c46b07b545ae8c28662a27f2954008800f135141ee3218275119539de440880902f239da79dc64f20f53a8e1988f3a9adf190c13a894092e31c0c31e87291ade20244b8913f0cea278475189731bba009423b8c5d183626645d187f923021dec07f82051a3230cc421513f8e5235bc40489710692201c31e8703227e26644cb8e9d1bba314460d8ba30cc6325c44087f70ff205e423b80ff040a43e429b87cf1196298c1388295147e1f148a1c2db058544fe3948d6f100e128c1fb880912e218f438191810ef6210c493913f0cc62da44e487f708e617ec268513f894611c42ea84d09adf1ca431e870313aa274c4eb8e9d1bba306c7348ba30cc6325c4408d6f0fee1fe48c0877d040a11dc11380ff1e55442e4618254a1f32d1484449718e521c0c1198229110225c43be4bed854a2fb428c50e78ca2194c4d1508989462c5a7dbc18f05c2071a7d6c3cb166d2e7e7e18b9e968319145a049cd8f763eb2076c0ed0aae030c41e8fb70ee641a4195834b04e60b3c8448a2311ae273487c4fb781da155c0618fb721cd335e2ee8ca0939b273427487f90dde335a7dbc32b06961dcc13982eb059e2dd45a98a1114c6233446b90f9107a2f644e684e91c761fe47db85890b4e) (q (ReplayFast.packedGroup 6 0x27ac61789ad005a30e416289f306ba440a016c00d0016002493b923d131e00b400d4c2f9406002c004800d24f226741eb8c2f130a13dc877896d17f2145c2cf89aaa1df0f5c006800b001247cc73b9085003602a43839144985f280c0058009001a49dc91e898f0036133c8c783d712da2ef487749eb801600240069279133a27dc41d90c313f60f5c05389eb12da2fe461749eb801a00240059279133a20ec86189fb014e0f5c8f9801b1cee27ac93b898f231f3a344d54e7782c2463c3d68ba48827104c50982ff0012002c00689ab24f2267473b898500b2006c73eca31250d39de006800b001249dc91e898f003639dc3f6441393ee0164013800d00160024015841313d6071c0c78179131e0fdc777441380b600a4015927313ee4a1402c87d9136e244c61489b118ba0034005800902c24a242098ba30cca281c31f8e7d1345104e0b0828d001a002c00486ef0826282c37c89aaa24f1ccc40444138012003400589f70336016c73e898f224e0b0c0bc8eef082606aa893c7cd06a20d641ad835d13e60204893874b107a4a0273ec9f70e8e193c34b81791cf94a3e07d8b36a5130584006800b001242143338bad0dde18ec31f8a0713461d1c79d869707da05e420b81a70982093c3d15285801a002c004801b250a4a22946c3cb0c82199a945c01d04ea2cfa944c00d0016002400d80590fb226c462e9279133a05844db8c291cd231844f2801d0cd619941e583d50f5a0a8c15380fb2512346410081af082a1e12944c16118ba1994321801d167d4a1e61c8962a50b1c0c4d5528382f23bba940c4e10f3d49fe61984d484f31444464813b04f149f61f8841aa4eb1a9c21b52658f5e3422931c3490589484e2a1882d0fdd4776386912a8b8b176c4054059801a002c0048059135a17144d382cd24f2484a2e2c2cd001a002c0049279133a0b3c4f59277247a263c00d8e77218600b673b800b001200343e2802d0a8a27dc4d58a0312e217143818a1b23ba479a73bc00d0016002441789ab12e2286a02cc00b001200341668059138e31443e78a1324f226743e289c117b2377402d926314360b3c4f59277247a263c00d87291ced498e166927514261f1402d8c92a41f002c90792629883167c6e24059a4ca002c004800d059a49e44ce805906a20d641ad89f301ce02044d5832b1c7635242c4859f0b2a268c5018c4112ad4996166927524ca284a93dc74b0dc949e602d8f86a4ef009c0158fb78d523eda93ac2cd00b600a401582d324e70ae44f752718afa49be25e86e4a4db1d7c2f58828a4d720a43c58824a4d3167c6845267848e0662932c7c500b60b1278dc63b0cee0c6c78d8972a4c709240cc526185b60ae292fc197059549764198d16a4b732c44cc5259827e04dc1515257892e135292ac3c9166d494e1eb8d050f56146a928c5950ff5493e27c85950a3131b641b8c6c8ce719cc29f524d86d20c6a925c325063949262cf8e3aa48f07ac1915245894619d2907c763241d490e12086e6a48307ac1b48322a1e7057487950bf8bbe0fcc29f4d7d9afa33ea85dc6a90fe137b669390888b8b280c006800b001237b451b42f1814e42ea02ec0a7217d00b602c802d0052017429882f10a06171291fc8390d5a1fca8c7c161231d48f635791fca4771c8c5ca5239864a16243fd52378e72210a91acc3309a148ce259869ea4631c34842922f88ee1fda86ac33121a91b1e23986c6a45b140c29948e5814e279400e8dd70a3603fc23b8337866e213c472522b8b4e1fda6f6c00d001600242cf8ded0a0626b2914c2b906e20aea913c4a1244b0e9c223522386f618ca910c7b51041487e42788e5066948762f6857ca4370ce418d5219847e09ba5bac2d316e9485e23884731b89478607f80fb1b19016e006800b001226ac02d91e08cdf177c337521582520322901c18d23df09841264b258bc6209202dc00d0016002459289a72406383402d91ef0ff1484e169899ca41f1d94040520d8656270a901c00b0012003413d920313393b460c583590581016e006800b0012477c006800b001226ac02d8ed1107a280a768c00d0016002459289a70f9e3b444d88c1b0ff60a0c4f991ef865647ba856c45f01013fde0f586e69da31ef46f6c00d001600242c4859f1da226b202dc05b1bda286a02dc05b059a00340058009164a269c13887bd13ca00747fb8ed113f626ac3e989b1135e2f9c60d8c61241a27ac171899d1d46029c7a382a7241e056c2d390aca41b00340058009164a269c16687d3135e26c46308c5d04e2484c464920b241a16a42d386430c82279400e870f166d482e60d920b0fed484e006800b00122c944d387d31362318460d8be718ba09c490a87f70ff61c3c38692130cc2144c15391eea4271eac4f2801d0a3e199c07d9212a42b1eac4f2801d0b4e16a428786630cce1c3c909c1591a8948462878940a41f0b344f2800d0016007400482e3133a3a8c0538d19054e056c83688c90cbe146a906c27123de42140b092058a2a0a9a7fbc589001a002c004805b059a09c490289b1135e306c7fb89fb13561fdc27b920b97ce250432d8516a413134c093860ca40b00340058009164a43663e989a69fef0034005800913562f642c4800d0016002459289a700b60b343e989b11372314460d89610fee1fec37782090df21c344d190d9240a) (ReplayFast.packedGroup 6 0x19da954c2b901323bb26b3c9731bba31744cc866307ae29349098d66a54f024404681c50fd20702840c3a521014a963e485f2973f01c4037807309ea140c29f85cd14a100260048b9ea37300248dc5095801242527dac0091f693f260048fc880ef002403b4fa780123e9a7d9c0091f6528860048a2080eb002403a4a2d801228b203cc00900f100c60048030806700240194a278012289a77fc0091dfd3d560048f549ddb00247764065801201925a6c00916994a8e0898107063d4a863de929f816614ca94ecc1b12821fdc7a683a90b46167c794529b891a0f9294cd183136d4a5e13d80b2a52b26dc3e752938bb6201a948c63f20194a2e23f84629f0b00247c25289820a039a943ccb310154a1610781eea41f00249075283841e0aea93ec109073949e60868132a4ef126458b5273859a0b02921c64f0f961a7a91ec64f0f8e1a7a907c71f0e52289c4c751fd801200c45d951f3856e0aec1738170a3e317543014b3587b20f4459a4ded8f5a201c40486750cee0e9409f82331bd921d60368874a3bb193c3a38698912b2ebc1fc844b1129451631e90c3215a43648a2518f89d21a8c21b50ad974626f485651459ffa2c5c0d38203168943660be90af0ced430e0af90ad82b22cda7c3c4f70a36058465383d1054e0aac3d691e10cca212410488669c1b0b741a88f6e9a3f0024018827104e6258c3e48d1e994f056c13a82a696af0d74507c2dd0581281e3568f869407151c7f149f3994e146a4f7c4f713cb029c87748e58a8e48fa443c6af0fe5020641d90c280b338343fb4027910e2ea200ec64f0eba3fda004c02700120b5c4f7400d8eb2208a005c037211a495c20d4009803a00244e389f28013009c02c800d0016002462882df21b1016e2ed8dba80531a94632401d801200340058029140e1f2c013805913ca007416f82dd134e26140b087d9136226dc62e8c1b18c230a402d82ab0546028c3d686650cce11e468c928b251a26848a28d490e06268c507864f0e8e1a8c34b81791405016e02c800d0016002401382df134e0b744c287d9136e30a44d88c6118ba05844728029140e1f2c02d89e5003a020415380a3215a13d43d586650cce11e41d48b4510ce230c48083db006e3f040d5822704ae38e45ab89a2a15b451402c800d0016002401382df134e0b744c287d9136223ec6308c1b18ba05840148a0713ca0074511896306a242b433286430c8248c459b50ad801200340058a2312c60c9402d86ef0fea1c0c37c8a0f13460c7418d87470c9e032c0f586e5087e159c4ab80e3215902061928059001a002c004802705be269c16e89850fb226c447d8c5d02c200a450387cb00b6279400e87ad0f5e09cc332866712c611e41a891450fea1c0c37c8333141e268c18e831b1a321d1c32780cb03d64a2c94683a71342159c7d589570806038c04048e5804e0164006800b0012029c16f82dd134e26140b087d9136231745f38c61054e0aac3d687af04e6199428c82090fea2392877c3d717ea39da7c3c5470fd5324e1148b1694370fdc505c4fd0b9a14fa501c0bd035527ee1fb89f787ae419a3bbc03724f9104e2cd87fa805300340058009004e0b7c4d3863d05ae267402c82dd130a48040b087cf136226bc5a489b716e630a40148a1b0eee104c4ab477786ba1f24006800b00121ddc2f68825135620cc8ef477786ba1f24006800b0012261431e805b059605e49078677034e208c3bb8833141d104e1ae87c909fa35bc209835d0f92172c2e68825106a280a209c66d00b62794005801d0a7e47241658223033100a6006800b0012009c16f89a70f9e26bc5ec82d705ba01644d88c0118ba26dc5b98c61183600340058009134e18f44ce89852402279401489f3082619dc404817d115d104e394841293e7003400580091d4626aa209c9e50e7e2c5c4a2873302c22eb423c801d20ca1c44015c33301460aaa014c803001a002c00489a7130a26744f2801d01da26fc83a90651011009e02d800d0016002401487c90f8a1f2c7c38a1b134e263c4ce87cf0c7a26bc5ec802706920d444f982730a72202a013c00d0012002c4d5800d0012002c01487cb131e1f144d387cf136e2dcc4d88c5d00b63e1c4ce87c914361ecc02c8971141e27ec013802b082609b44fb81c107ee4a0a4fdc9851bee1bbc160800d0012002c4c781791426357c505402980b600a46498a1a88271ac48fe4029a28a00a402c800d001600244fd90ef134e1f4c4db8b7308261ac435591f0a1df0034005800924ee48f48f84e7d92e2006a4fdd14500b200340058009130a27ec00d92791cfa26724fdc00d001600244fd8984942743bc0cc49fb801a002c0049287228a00a402c800d001600248c78a1324f248fc4ce85450a8e09cc19589fb1406167c178518fa28a01643e989b118c2288c93c89eea28b003400580091355104e013800d0016002401581c723fa063c0bc801b1102263a016c23b073d00a620989fb13ee0f5c006800b001200b44d380590fb226c45f384f70a36016c014802b014e49ca877c249248530be2ca8bea93d70e6c1cb879b107d104e006800b001200b44d39279133a143402c87d9135e2f644d88c611836016c4f2801d18720b144f9834906ba26fc50d85c5190626ac751832b0ff64774906402d882627dc02c805b001a002c0049279133a)))) (q (q (ReplayFast.packedGroup 6 0x27763dc8545261214ca348c96d177a25945d3828d0d0218ec02a80531b26193c32b8a5902ea1a4452489dd0a8629541fb84cf0cf610740bc8037254e28f24eec053051a02e2348c54501711a0618c87b90f66024c048808d00e201bc02a807300ae1a04526852b0a5e0eec0508ceb14c20f94688864f0ca62e1435389dd14ba02bc21d82cd21e205d434892fd038a28f471c8161186d344652c8d111d764bc4675c8391a211a0668883190126023402b850d26361a04530882b106e472c5348a6d14aa29242cf8ceb1c262d9452c4e1394d2024c048805500ae193c3508a5d0e36363c70987a28d03344431d93190d0229241eb866316d2272474b8a590c9e297498e8a5514d24c7e2cf8e56a63b20ec6884e979d2e29544168a6912e229b274bc63b261e29a2340c0570a1a4c6c68883191d7633ac3408b7313ae3a5a98dc3bb07d11a06049808d087a10d434083ed1922296274bce97100d4c663818a689a031ee4680531781ca161298ac9991bba3dca967cef10b3e265c60d8e569a2334445344e43899e0f5c3bd91b70cc534467218a6d1a22298474b885314aa0c643dc863b00ae1c0c4b88a590c9e19447f18a5d07ca292429584cf149a1dec8db92ce9a23390c536885314aa1ecc3f587ef06321ee431d80930122015c35786ad147a2924984852b149a0f5c534930f0dde1e9438f93150cce0584688531592ca4c4e5ec8d1aa6230fdc4f0530f8b3e4c32718c09301221bbc37c8e30a61b0f5c760530b92c23782984c3bb07c94c1e2e5930589ee397a981c3bb25354c0638f8d16a5ff09cc70552fd80aa194c327807103e229a43dd83250656291497dc35106354bce27e8ff90b89394e2ca8a4c98e31604528493585063e043df8507129d242613a8c708a772f6462340bda5fa14ec27f87af0f5613d449a8a59017a1f3c4d78bd910c633ac48489b118ba29245f389b712264bec526880b100e08dc630807100de01cc97990f125fe126c397841714c20f1c352852d147a028472952ff8106278c58b8d2702b6199c16983c7194e028429652fd926a1f3c4d78bd910c633ac48489b114922d244058807046e020c038806f13c601cc85f853f10e60fbc97990f11ade2122979c93514b21f3c4d78bd910c633ac97952fb87ae349452092f38f963a1e4058e718692303205ec909149224d452c80930122015c6cf87d3136226bc62e8bd9017a18ec3dc864f0ca2297443183e519d614ac4038dbb149a1c7c5308e871a0902f64848a49126a29646cf87d3135e2f645a489b7122630a44d88be700e6218c67580bd149a201c38f8e71080e14141da852a817b020c4f184f707ae14fc28b851b07da0fbc07e80bd083e1f2c239869b02f2063c51e90c303553a1e37787a28d3b1ecc34e4e5385a23a1a6d9c7cb0f7d242649a8a591ca61f3c4d78b4917b226dc61489b118ba1aac51e82d514b21a8c53086ab147a218c675840f0126023402b87cb1b6610d41e392fb25e60fa429f83a314b236ec52e864f0106278c403880b0e3e1cbc34f8179121136ce3e5868d080211346d982caa5f71a8c5308dbb14ba1aac51e83c707be109440387cb0c9e020c4f1871f0e621cbc34f8b17032a403c4a7866702c23ddc52052f38106278c3d584ff100e199c398872f02b22c62729c93510c633ac52c80930122023404189e3087610f41f683b5078e367c3e989b1135e31745ec8b490a7e1eac27f880710161c7c1a482370f961134165818f147a198c33386ef02b21e8c6938a610e5e2c5a675c093011e172c2ea863114a924d649a8ceb0b12295497c8a68926b33ac52a85d5126a33ae9798852926b1f3c4d78b4913622f9c401806f00e629542fa8e53126a33ac3e789af17b226c462e8c510c7a020c4f186630cce081c5348d1b1df21c3460092f69ca701c4037807300ae293427b853f1ca60f1c1f48cdb0a2e0ee42c5857d14a124d63e789af16922f64041807100de278c03985070a0614145cf894f14a204d42e28935046e472297cc5d50106278c3e789b1135e314460d8bd91df21fdc68d8c010e1e1c3497bc73f168d4bd633387ad054d470e21d91c308794bce41e92f194d225c453047198122023c38c52ef86a24bb40818b1ea5db0b5c15b52eb84da1e82974c7c50d5e308a006c7c70019242e37886ca92130ff4484890b1a4e21440ac8229034d44665879118a5cf0b1c93382c4a5cb005c05a52e383da1baa96fc2b9056a043c96f52e184fa0ad41a0c33f0682019296fc21f00c94b764288992a5b71754403853f094a0ff28bec22922f94b663e286a917c94b5e3fb87fb0e120cbc68c52d58f6e0c74191811304220192969cba71692458c29f873d0f5613fc8f25163974e2d248b152d1807610da967c6f11a094b36247811300c94b2e2808848a59323ec2b089db10161284077823710d221cc58b888b1092403c067827712813f762b4856101e63f72963ce9d11a2465433352c589d2150431752c3831a1a5a6acc70d1ab14b061958331257f0d344738d18a57b413c3018607098603dc5a352bb86c2209295cc82f18494ade274883d0c714ad601280230cd54ace32e9194a5631f445bb8d38a3a3140c8e88cd8a55f1ef43da82c6a55b043c05952ab8e422a4a6b3c1790d5229643598a490d5e29843f487df1ace1f8c3ef8d169acf1bbc31e871f1ace) (ReplayFast.packedGroup 6 0x14cc1e393090cc610b42a086ef0e06295453087a30e3e1d246ba4e538caa195c4a7868114ca1f3c4d88be71afa31c460d86db0f761ee4049809100e201bc02a8073149a0b8c0b882bb064a4944528857d0db21b7c1c487f90f4a1c0c5304d678d0229943e789b716e626c462e863b012602440468c151b462e9453086ef1ca531c63408a650c9e29643e789b716e626c45f38c5d0caa195c4a787bb0f7218ec0498091011a359c6388d7d0572055460a8da30cce298437783c70a6629345d28e5394921ac421b8dbf0f4535f636d87b900e201bc03980a1012a02bc2c08a4d249e2942638c6db0f761ee4038806f00e6287c50e8a4d014202549278c709acf1a04532864f0f9e26dc5b986570f761ecc038806f00aa01cc87881751ace1c0c5308d7d03320b1a0a0c9e30106219c0a08e4d82f62122720cc6118360ccc7a882aa8283020c4f188671a32212445a827503b605026beca590c76024404681cb03821ac40bc8d2b1491359e3408a650c9e29643e789b716e626c460d8c5d0caa195c4a786db0f7218ec048808d010601c403789e300e61fdc6d186631bee058c0ad83c708ee28f40e081790cf60e9459f8d190b52166c5268a511a6314cc04a85809a231a04532863b1a211b6e3408a650c7634c436d864f1a23297433c86f91b451b6e3408a651a2229b469885cb01260244037807314b225c43e78a61136226bc62e8c1b17b2201c4058ca10e3e1ccc52e86db0f4a18642fa4d4b8f761ecc16e82c48db70d243dd863b0106278c37786db0fee1fe43318665064a03fc10284770636406c5224d318d02299468880bd14d9344602a80571a2235f452c8e411ace292438d86570caa1b644a78d4b1a621ee4049808d00de01cc02b840d0be210d42c2931b012a14ba6a5cd1100ae01546be8a591ace292438d86550cae253c3408a650dde172c31d87cf136226bc62e8c1b1692198c3fb83c71b9a293484085411a962952720c05500ae1c726bec05500ae193c38d4d678b961a04532807100de01cc6b385e314a213f46be87ce9c471f3c4db89af16e62d248b24d678d0229542078d110dde1ee431d805726124c3c5268d2f8a9e14aa688cd2f1ace298468888330d0229940498091011e1e9440f87cf1362306c7204d119a2234bc6b38a610b961a0453287b901260244038806f00e63734526852b0f9e26bc5a48e230bc620c452887a509fa1d3c67d8a589c471a04207854e9a2334bc6b38a610f72024c0488d111b9a394a688cd2f1ace29846888a490d4629643588a3d0f72024c0488e4d14aa388c729ca4d0a5614cc6c9874910661e92726c68114ca20c47188d0f1a99388e3408a650b9618ec04189e30f9e26c44db89af137231745f38b731692258486b86030c0e13dc6c69217175e384e07a8db9a2ce134a6b3c7b91ace14ac5268db91b9b01c403780730b3e165452a85e314a1359e2e5868114ca1ee4038806f00e6359c5248db90f9e26bc5a48dcd0bc6294427e859519f6293452c85330c9e364a6e6c6810a9d36e63408ece9acf1a0453285cb0c7601c403780730e061f3c4d889af18ba306c5a489190cc6195c32a9081129e1fdc6a58a550bc615047298a509a9711dc20787b9010601c403789e300e6167c2d28a4d07b614cc057890521e23a8c0284d478e063b02697c3bb078e1a0453287b90c76015c98d83e51a5e298468886b1085a28f429787cf1362317433186670df2058452e8a410cae02bc4a74d319062214a697c68114ca0f1c31d87031a4732dc3314d11812602443d188150f5134062cf8c378de63ab25c2d3150ef5277698a8ef08dab16543fb4691938e377433a46818d020c643dd87b30c76015c3488a611a22296436a85450a8627745248a551b260fdc32b8c37170a1fa435792e6986f01cc038806f0daa015c18c868113ba364c32b8655129e02bc87880951a2229642a28a4907ee150c52a93090f721b6461b858512ca29445a48a0a970b024c04887a30e3e1d2433a8ceb14d91b56688869114c2024c0468057149a4c6c36a8a490d5a2e1236ac69114c21a04697869114c21b543578a3d0d021f8c1eb8d1114b218ec04980911a021e94377866312da2ef44fd4d018d22298436a86810fc6344452c83190c761c7c3a486df14da29a46918a551a02167c5b24d238632024c04793070c691b566888a590d222984340863b0126024469784f707ee348c38f87490daa397453687a90baa20dc52a4d23812602443d187a70dde20dc6738d4714d134463488a610d02193c3508d308d231a445348a5912e23aca5c2cdcd078210da348c69114821a043dd863b00aa193c3298a5d1b2647cc1928d1116d227246a546918d0218ec3488d110c9e2e12688ca5d0cf239325c2ca590d220a34340863b010601544f186570caa05d45c28a4907ee29a43818d591d1a30543318df7149a058c0ad83cb147a150c42492a714aa219c0bc85a5066619ec711880099d717544e74c3794b20fdc32b8055051a05d434083190f761ee43d9863b00e201bc03986ef0db2198c6fb83d7147a2934953853302f2431c33d8d2305c20b142c28b731ace0d2452889d70b8a29b25c2ca590d0215146e686b3147a4c646fb46918d020c6402b896d17f21a444ee8a4d170a29242a38a551b72342a5c2c05706321a0434889dd149a0f5c4b68bf91a49)) (q (ReplayFast.packedGroup 6 0x118474a8c209a2700540734c21816e36ca429c5c710ea293453480930122023c42986350a86172c5328c210bc629b46898a610f9e26c44d78c1b17b2201c405871f06921e941ce86ef1e25344e5348093011e171c31a8c210bc629b443a8a4d10a6150c53285cb0f9e26bc5ec880b069226e462d89b1183615442a08a490bf2024404189e31b9a0e7c1ce82cd064a1fe4384870b225603f407c80c9006e344a610c875149a214c2a18a650a822924049808f0b8e18d42e5808300e201bc4f1807314a217dc27e8c2114c21f3c4db89af18522d2467d853f178629641f98e2502f2063c51e82d5006e06ac0d6825118ee2c5c87881571a4d389643a8a4d10a6024c04785c70c6a01cc03785f700e2294427e85cb0a8629943e789af16921f2429f83ed0a82292467d8a591362317405b8e610d3d308643a8a4d10a601bc038807314a213f4049808f0b8e18d42fb854314ca150452485cb0f9e26bc5a48c208b8f21d452685b30b8d308667d8a590f92308238cc3510e3137c61a488089b9b024404789b1135e306c5ec87fb19fa202a6e5c4f717d533de2d487fa99eb169c1e9851699e30b147fd82c099831f2466048e1812602443a78df090eb21d45368e2511c233d45328cf10fa933d643a8eb291c326c45f3887514da3894049808f11c218d42c48dca91c32f9c43a8a6d14d237346e548759c4a214c27b8a690a1a024c048808f0106278c4708a6119ea18d42e58cf71016201c38f82370f4a1e9c3778f1514ca153434086a31c561ac44d889af14b228f462e8c1b1282312c6d190d71bee1fdc0ac91b110e93c5604189e30a8e1abc3508a49147a29644fd8e0b87ee4b4c4864cf79006024c0478e2519ea18d42e588e114c2214c27b89d5127a314429f83ed0d02151c3e28a4919f629643508f3b0fcd33d65348e250122023c2c4831914ca33dc4ea89d318a2306c3ea8cf50ff533de2868e2510a60c642a688e114c213dc5348cf70d0137b61a48e7899ef162404980910106278c4d889b717ce306c5b985170fee33dc3778a590f521e94715871f1bda2502470c8e11c162902470c4f714d2238453287cf135e312c5ec89b118362f9c7128093011e020c4f18d0b21aa16242d485a7168a18d458b85cb0e62201a705c4f714d2238453287cf135e312c4d88c1b17ce143471288530a9a103c2fc8093011e382c2e586350b1233dc3fb87fb14b21c2410491e10e523c52705cbd90122023c405834905ae0e7a470c77314d2389442984f70126024404783190a8e18d452485cb1c5a296466582e507420e7c192834911c1332e039807100de43c44018091011e332c16f85571c160e7a7a8c143176539ce28487be9c4b39cc3e789af17b226dc73489b118361f345348e250b4e16a427b850d0bf2020c4f1883d106a298453680bd189615342078f510e622c5c4218b45124e1c2c91a87f9218b08043c24f51936e39a44d88c1b14d217e478a870b0ff208043be4f15935e2f644db8e690106278c0288b4512562c5c91a917d0f053b3e16e8efa9d8b129c8624c4b96922f646254b6f8a162dba73ac64710913896712883d14c1389673a8e2514d13aee642924e9d2b026c74a8289129d3ab605a82ba89331264253877a9d2f11842be4e8386ba0032420c2cf1081394e6598808926b02dc3e58911126902de05b8a689c670f5c6884d7d878210326b3c2d90381348616581bb058934463e78b770ccd1b6e78a8f728d031f3c53240b78d02299405b8cf70db629342c484f714b2015c5f5931b0f9e26c460d8dd714822f9c28c80a11a221eec02a87fb0fee0c9433082bb1ace05c267bc66d10c51b6e05b85c70b66295452c868114ca02dc2c492f90f9e29b44d88c1b0db61fda638c0e506411b6e3818a61106638c205bc68114ca32dc02b87b918e202dc526852b26120eec1e38d210c7601c403780730cce198c38186f914c229743278657129e02bc8788e8302c238ca05bc6db011e024c638863114aa167c69080a10d02299405b8cf70a3102de3408a651a421b6c047809318e218c452a859f0a1a32c44e387b900e201bc03984f90fee294437c858114ba394c05b4d218db6023c0498c710c6229543408a650f761ee431d852f149a167c69082cd05a6290415b82b9064a05543fd8e53138e297474e8d758df21992690c6db011e024c638863114aa1ee42978a4d0b3e1a0453284f70faa33cc4d880a717ce306c5208517174234445308c71149a34841e38093011a0f5c7298a490cb21a8c21e4d21878e024c04683c1086a0f5c5244d118cae3b12638c07100de01cc6888c71059a35d48788d21149a1a0453287cf1362306c7518c6117ce029c27b808313c6329c6c6851b0b52169c8694d2180e601c40378d7521e20154688865702ea34843408a650c9e29643e789b1183631c41668ea3135e2d244db8b7318c219544a786db0f7218ec29980a1012a329c66c8a5109fa25041398a451afa1c342cc87f69afb306c3dd87b30c7613f46be867b0a7e05e42ed82cb06ce29b26bec08313c60fdc1fc8a49167e150468c8f4d14a934863408a651a22193c52c87cf136e2dcc4d88c5d0c76024c048808d00ae0f1c98486630cce10b4377870302c2298451e8d210f4535d63408a651a221f3c4d78bd913622f9c62e86550cae253c3dc863b0126024402b8d7d1ca6) (q (ReplayFast.packedGroup 6 0x26ee05b806b14da050453087c70126023434f875914ba24646fa8d388e3301ac7594681878e10f218cc63f0de2368a0a0c7c70e9e32ea035c681136e30a44d88c6100e601c4037871921e20c64532808313c60b4c0358a3d02c205043d587af2402344415182a71bc6082423c83a9014601444358905118a29a41ed8703006e45bc7e0414182822964039807100de1c64878806b147a058418c8a6505a602f452a86811362306c62e808313c629a47a68ea3246235bc43389bb0f5a48044248703251a29847658a489377278c041807300e201bc38c90f1017a295434089b1183629a47518f4d18ba01ac51e923110ce35bc8088940828329a40a0868113623174039807100de1c64878806b147a37dc0b08bad08f218f405e8a55136e2dcc60d808313c63d347518d6f1a322cfc1d2867512071cf483241418d0226c462e807300e201bc38c90f100d628f46fb8161063229945d68479136e30a45b982d30c7a436405e8803220631844dd87af07520a8c15382090146363c0a0406b8d0226bc5ec89b716e626c460d807300e201bc38c90f1017a295404189e300d6240c6b08a6916f234744214d6194b21a044d78bd900d6240c38c89b118ba0244046808300aa278c16e8cd51ac21aac352815502ea2924530928d026a45fc58c4903817a2954048808d0bae32844038a590e5e33543528a6080d701cc038806f0e3243c405e8a550d0226e44b089af17b226c460d808313c629145348f4d1d46240c0358c492156168c95f490386322994039807100de1c6487880bd14aa1a044d88c1b14d23a8c7a689af17b226dc5b9808313c6240c3868b4505ba0d441418efb14b22c5c68ec73f19972024119916692070b4c4e183250122023c16e8351072d1c6618c8a6519d20c645328903149a29a405e8a55016e020c038806f13c601cc60d8ccb0b1e168c2d28a510a060b5c38c827b148a1f3c4d78bd90f7e1f2c52c8c012262320a665cc1b14d21fec1928681135e2f6416b80bd14aa02440478c2d072d240e18c8a651966240c16b8718920702f45348a550b3e240c52249df9cf61f3a481c0bd14aa020c4f18681136226e460d896122ae1754105468186321a023f3c1551b4515fe48188c486333b248f98a4d0632014c02b857f0f861f9c4ef8d1d260e332c0594d1d8a6a14bc28283e499973b24524857f14d237541728a691072298405e8a550122023c04189e30baa3cd4397873119960e5c1a48c8313a6275c4ec8c1b1cd225843fc8d630402456a665c37718551f9e2bf8ccb05ca29a46ea87e7017a2954048808f073e0e841a483251e3a320a3f3d1f3149a200c3f3857f14d2375405e8a550baa3b24524807100de01cc41c8d1d14c2101c8f385051c4a163c5284d1d8f863b2452480bd14aa02dc41c87e314d2298434a8dd50e3e3cd2665d1f3149a02f452a85d50afe1f0c7648a49100602dc038806f00e6332c41c87e314d229846ea91e71e6a163c3f3871f14a21a542818e25080d332e2bf88030fce332c04980910d421d1c3d3457f9d9247cc5268319100602dc02b8a590c7a4bc498987e70f8a15fc00b850707ca14cc04b87be8aff296405e8a550baa29241fb807100de01cc02b8ebf21e215fc27a85030a0a2e7c72e894f08c623dc38f88f5172e347275fc0bd14aa024404782e5073e0d2464189d51766377475f457f80de296405e8a550baa29241fb87c5100601cc2fa83190122023c038805300ae43c4059853307ca0edc16f8c39073e039c97f857f1b9e13f45285313a5e22f22983cc630165277e00b850713bd4be600b80b2a5e320e49784ec9a3e6293497c8a591d924bc297ecddf10194be68f98a4d254f0b7c4b351f3817a29548f98a5914d237542cf87f7138e272c4b091518baa45428f9ca6923e602f452a89710b3e298441c82df0122023c1cf83a106920c9491ace17101147ce31e80bd14aa024c048871f0e52298453488390f4a1e9c37786ad261e2922797c5d509ee167c29f8f2f0fed46c63e79313135d459e31e8676a0270c8c7fdc14905953e5e13d91429ea33d440b84dd58e0629843508dd49e2b1be431f8d490cca0c940aa82b49d23050c0b84e2b8e0e3462712c319017a11847cb857c9a0f341c6cf4c21846a2c5a49ac4fd0bb633ea43ac0e519b1214e03980570a06141c2828463172e253a2e3c59b0b322d1205ec853107a298441a8a6d107629943e789af17b2171c43a8a4d016e01c40378073017a186461085db14a2140c49a88090e461ca452e8a590afa33642308e951b6524d643a8a4d00de01c40398853106a29b461085db14a2140c2ef883b14ca02f430c883d0f9e171c4028e25148a15f466c80e5148a0d244d78bd9136e39a4429883514da29a441e8a6110ea293405b807100e638ac8be877d0dde1bcc52e8461129e24d40f68dcc9c57020c4574e2590ea293428189b71cd226c460d8a6914da29842e380b7010601c4037805500a6278c03982eb0696453c42192d7202603fc3fc86ef0de6297466c8e9101ce1efc00a87cb03de37363b786e69843214c41a8a6d1076299405e8619107a298453487cf135e2f644d88c1b010601c403789e300e6201c405853b0e623084528884300da23bc1a6914f235e4b5a610c853106a29b441e8a61135e2f64403872914b236ec52e85c710ea293428185810afa) (ReplayFast.packedGroup 6 0x438470150c383160b0a85ec2e1064605240cc507786da41da84ac75f104141de3b08822a0cf13dc1fb83d7099e41dc67d506584961daa82ec0530022004c00789aaa07710e421d848507d140461248d0780a6341a7f6c03105953fae4ba87f69f2b13dc7f540ed851a03b2118c19b04610176167805c8aaf200c2ab4007851a001a3b4c6bf1f291d9e37e91ce8d3b014c08180648d331a7434c45c38ece01fc3b445c18b8201842e14fb9811644527d7c333258103b60cd80ec9f4f18f49864231900608c279fc02321852cd60118b348aaf0a342ab40079006001a768c2d1240128d61dd8a349d97281482e490b8c7e242a764c3ad1fd93afe25e8fae9aff19146bf4eb3811649da74ac6531f7139ee32b92e29cc31f049094e458eb248f2718c2dd1da138961d391729beb0a0c5914def848242f26eac1452509367e32790e69b27014c008800f0026263a65fccbf1b1f014c00780130022289a69aca81031e2bc2639c05318e5341e00890949993191c1fc867497830b5c1ae82c2973f0fdc8334b8585121efa5bcc5d10b1e180a536c0c10c1529a65f38dc494cb2dcc61f4a61899e1c845c24a5d936e353252cc59f09ee375a52ac01501652936396903a949309ec776801525cd28f62eb8c46945f3fbc4d849e3938e45344e549bb968a49da4a7c0a11b1924661958a2e91c3175c65048638b1233ba42bc32b0ff1214e17182b48e331f1c3df4687840a08040d343cd8f8a1fc205ec63d261d024e0a2817081233f1c3c2408f87ae020e0aa851f00e7028415e407183da1b9a037cbe718ba1a02035c1870585015662e8c612351014e0298b69136e1f3c42b405380a6296431e806b14da0154530806f106629a40358a6d1c621992037ca6900aa29840298a590c7a01ac53680bd14aa020c038806f13c601cc4198e310126198c04790f102c2058c0ad8a3d0d5e1ac45328a490f9e35641e589b118360f32047ca6900d629b402a8a61106638c4048808f0e3229943e789b118361fe41928d5c889b1d244198e36812701ac536809301221e9c3a48cc880ab01ac536871914ca31dc05e8a5500e601c403790f114d2014c52c87cf1362306c1698f4d0e0637dc75189b71cd218f4331844d00aa11dc5d04055817a2954534805314b21f3c4d88c1b05a63d3475189b716e618f438186630106278c02889050d0e015433a83a507b51a1e534805314b202f452a87cf1362306c7a689e301063a8c68c872d0cf31cac421444d8e0602f452a863d0106278c6ac84cf1ac62d148df88c30e5a09521e6cf4d166d023600a868680af3fc41ed405580a6296405e8a550f9e26dc5b991671cd21dec3be84c7044e014c52c80bd14aa1f3c4d88c61014e329c5f3808313c62e8c0b183cc80a719e452480530e32299402a86ab0d4628f416a87d313623174226885300d629b43e380570119214e33c8a4900aa1a345bc408d817a024c046854b08691a1e0a18eec8d033cfc28b405794c2015c1e383e919b634e41dc8def14b9113634486871375015638c8a6500a619e4524806b14da1f1c049808d1b3e01543a7875914c229743e989b118ba24643408d38816f0b6c50e4055817a02dc049808d00ae1a54200854b07d210f2029c679149219b4431806b14da1f1c038806f00e60154532805314ba2de46838195031e28f422690f1179e058431f806b14da024c0488e390cca2984377874f0d461e8a226c0b7089a3ddc4a7444d8a0a0f7c526405380d629b433c8a490cda218c3e38053089a005c28283df1f024a5c299444d80d629b43ac8679149202dc0398057089a2d64281850708c6253c376814916f1015633c8a490cda218c0358a6d0f8e02dc049808d00e2015402b86a711c2151421e843b07be1c745cf87590dce1a5c85e8853237214ba5cfc06b14da1f1c33c8a490d4e15145348093011a10f41ef83c711c229843368863017a295405b807100de01cc52e8ed50c7e351c2c78a510a06161474a87be949b14ac6c98532948b0f5c520c59f1a8d19e633c88578e32299233cc7cd081e19e442b86bd00d629b4048808d00aa063c1ae82dd1d9e070413d828502e9215e33c8a6114d21c0c05e8a55099e01ac53687c7016e367c3ec89b71cd2244c3bd871f0d2a0fb420e803718ca28f233cc67900d620cc536467980d629b44708a650e9e1f1c05b809301221e9c3528a3d05aa215c34f8bcf0122024c0358a6d0e9e1e9c3528a3d0f4a1bbc05e8195148a19943318d0502c20f1c5268a4104f619e428185070a0a3e9c9104a4580d629b431f8e8314b9215e01b82d5148a0fb442b841b12262f0242bc3ed07ae215c52646798cda218c0358a6d0cf214aa42bc06b14da1f1c05b87d5136e26bc6148b4903562e7c0b088568cf32d6433c48e1905623825cfc0bd173e295265dc643026e1992522c06b14da391465d8a4902f219b4431806b14da1f1c05e8a55016e01c4037805300e6341c69a8dd50f7a09c413d844d05060a1c8788a45016601746c78a4d11a614bc2998b691cc20ed434f4dd580d629b41ae81790f8e0b2a6c7ca2314d134d60bc8091011a015451e8d8f04f60a140ba8d349b1f28f40bc806b14da1f1c6b0c35d1999341e16682d505a628f4520835d04f63bea65dc17916f31c645328d0700d629b438c8a650f8e1f4c4d88c5d13761004226835d0595)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb34a1e54458c7e3442345c1530d161efaa21cb011612462457d544195a22b248c48acaa87f24b44998bd916d2202c7cc543d95c64ac4573543b97d630dc57c54399c7229d263ec7c718f950de2be850307d20f9c2428425097d483e90787290e46367c4c7543584fa431a265c77d0ef61fe43fb84cb01fe0804895543388e644aaa18c5b3107a4b12a17c06508b23eca9a2c341268950b6378863f22d550ae579859515a950a60308063068d2f4e8b38bd30fa13a5e2848e96a84f0b8c15e542582fa1cdc33b53ed80224fb2515c83d1455508e242848b0c71439e32290e6a8431c0c6d1541f84c20d641cf541d84da1a940e44b39974a147c59c8516a83704cc1ce54198a06474476a8584a82f14cc0509120a82b05b415e541391820952a08c06d11de0d3aa07c0cd166d503666d8436a81726c44db8c1b1cd23d3486a90a4a813047c14183231eae08440f8540796023e2c57451ab8656215c8d58302a80b0a1403a5403910a033aa00c32b1e794ffe01e81c0a7fb062c16553fb86da0dbc00953f98a623de405953f78d56100458653ef88c21b929f5d3eb27dd4fd6808869aa7e73ef41ce53f1831e0b749b853ef824212f412593ed801e004c4d253eb897a04841258010808f0d6c6398046913b227443353e9864a2f2a9f3c74f1066209a9f2c46126c53bee13d82d91df5495e13d82d92799113e22784bf090a0f1220fc41b24ae107a861c27b05b2430a9f1ceed016a4f8602f8170a7bf24940d353dd85aa00dc25453db842a09ba9ecc19706da0b0a9ebca9f158e383453a53558bca4d5263dcc7b0c114f56140827f13494f4e27b8dcea7a31ba4372815103dd48de39d9236a79f0d8441150298e6640a29e6c18f26e14f2e3cd879104414f261a2834300c94f169e28580a78f140c66c93c58afa03749e1c45900c94f063dc86ed277f27146f753bd8a12142c4c753bb8d6615149dcc2e10fe14ede957818700613b1e2a286ad1d8d2f8e71c8be314454ed63e5836d269d273e39989cf1abd16fe2df8f54a76705a415a500b8d2e402c34d53b18a8644029d7c9b118360cac1398c951c7546be4ea89d312fa232c46fc2f30d99171e4d889af18362f648bf85c7235e1cbc46f51afa29e46bc42192d68b8f26bc5ec917f1362306c8a78c4910862c5c2e392d6a75b166c5a353ab807610d29d4c1e900214e9e3228b10a74b1d9441153a38f3218ca9d0c33d067601929cfc441168d4e763da87b90ec620a425c869ea7370d4416153998bb6397a671c8091892338a9cbc1e106354e563a5874d001d4b3696686550cae2612966c6e50dd609143a5912480a7014c96652d580a64b5296fc05325bd4b8602992e08013014c0044fb580a63ed27e4c0531f913ece0298fb28023014c008400f80a6003a009c05300253bfe0298efe9eab014c7aa4b9980a62e6201dc053007500f6029803c9713014c5c4406580a601925a6c05316994e4e104921ea72313dc588538f85460a9c33380fb08f2219a9c6c16317460824151538b8d461d442018698a713014c683800f002600440198698a70f014c2dd85b900c935d631f8d74a70b086c0ba53838ca619444d35381843a0aea891c0530026448a76dc0530bd617b476d4fa78df23e9a9bfc82326fb4044165537b8f7212342478532809301242e2434180a60d029bcc21f043a0af29bbc59f1bad4dd62cf8cf8a5a3014c35392d0a6e711542be512580a6004c89253718f960b1a9b7c369063609144144f5782423d5a9b6c3f5098610729b5c52f0a6615041f2536980a616f42df8064a6cf20346ef9166a6cb16e42c253638dd61b9412281eea6c3014c008800f0026258a9afc6e50dd2195c9aec24303dd4d6e08882b6a1771f0c85d50c196e6275c8604ea78f823a9a443c2e91072221a9acc4b3077a118a9abc01908ba07c29aac05308b201942db80d70b014d4e3e186a90d2d4d46145828913394d3e3b28828a69b1bcc549534b869217129a4c3d7082d4d1e31f8d490df233e439d86651ab203fc1028b46a68b037419053438e662a4a9a0c83d25d54cfe16682c6a67b07547ea533b89960f5420b5339916a34622b3c0cf0acd4cde3aa8820a66b1ac43d453338c7e2c42998c36106be43c26dcc59f0baa2d9427b89d513a62764498893d183625846e28d8d0a7e1fdc3fd91f107b203ec1fd870f1b7130f62558c3ca65f13dc757532d825e43c2995c91100e94ca64b88a94a64f0484162532580a618740988f550f494c8e4e389311b894c86070809ea63b1ccc68d5319832e1a5a98ace0f19f14c4e2cf8cf9139226045ca8e69138e3a7437c863f1a8e19943bd877d07a204e4263822516314c3e0a191ef02ed4c3668c88b503ad4c1e1fb92ff8e662782978cbd911e6202c4038561046e128467152e385be0b0a960c0b9013d3e4e31f8f92a57f1184203523f80a61ab42748547247e18bc174803b239610ec1da8b9ca5570f5c988529789ee339a942c48108c949de27b8a8aa47b13dc910d1d30fed484e0b08a70a3e7161c2be810701cd473e02f85c8a3731c0c5544e6587ae3992746ca9515162a447468a88a35318f43315173952a4aac548497592ea2b142ca8ad2967313ec0ad8b38a2df0ef4206514d83ce0c6a898d1150b0e15f408384870b914456255847d09dd440e66d85870afa041c24585c8a1cf) (ReplayFast.packedGroup 6 0x2a14a7884cf18be42321c1c50329e60e0c216952e870754dc76a84ab070553ce1a483c72a76302c16f87c52a6e3b541db911b00f21acc14392e69817302ca799482aa77140ca9d86a72a5d54ee28183c7290654e42be83c71daa0edc88d80790d564ac450f80c2aa732a9c5518aa90baa4622958c2cd05ae030c95855378a0615f29a1d343152154c657c8b05260f2af457886f9260d54ae281952a9eeb3dd4a6b837b29ca50fc1a483c706b254c42e585e127da004c0079451a0ba268c31f86f928a154c61bd8f75107a140c962952eaa534c4457a549185ae28727bad4d706f653941a483c72a52172ca9885270bea12f425794871f261abc35088390f4a09ac1b98f75292154ce48a89d4aa63172ca9895332a6b20e45e45533a9064a1c60555318b961a847c9d4831016275474e8c511f2554a628195290d5a54be88d857caa53539428195292a3d54b62a7852eaa471094a91552b8a5e54a6a819418aa4f5064a81919eaa4b185c30c87a4aa470ed4203552195f653663998af2a9af0dec2819419023a540ca6b85eb06da004c00794d901cd547e297842d0a9d4ac65538aab25622aa2a8ec42b090a13aaa6bc37b28320474a8185030afa11fc1db94d6aa3705cc1105519801e006aa8bc7c51ca10dee1a8837aaa2b4fb4009800f1346462400d5513934e00c44d1801b058e0b3495855118f9e53be5bb876899cb2bf458194f115ea2b044b28ba71ee51f6e3ed87be86f750fc1ac8cdb2986531c1a483c719ca0deca779503145254342be85e12a120b7c35686a70d66517ca5e827b14390deea768cdb0b0a160c3da87bd0a12142c1f38f85006210b41bd82c699cb336ca8783c714523392a87c5eb0afa5436284850b00f13396a4a85850b06004c0078c7320ba1ee427a87b5103e178c4d6913f13461a7c2cf8ce50ed128a6009800f14520fa2a2fcafb0c7e517aa85cad115fa2b045848b0315d618fc52255098b961784a41880b13aa274c6288c1b0f9e2b3457c8b0526ea2b9aa83cb07196e2bf469c8b02aa0b05540e0437b86fa0deaa81c095296d34065668b0509ee3402a80d4c50be953fe284850b00ed0dee1bd8638a9ef3b64a7b880b13aa3a7469b8f8d0cc534de57d8d37160153f67c687f8a9f701eca7cc07f0be953de5688ac116122bd47d080bd15d553d64b88afea9e732cca6554f19f322c22a77c3e707d6005c51454ed885612141f554db890a1e92a63c425076a0f9aa1fd4db287e531ca7294cea9d705ac11054e98d5a1e9424283e4a9b750fca6394e529b60042a73cabf15f62bcc36d8b00a9cb048408e8cd8a9c704c403254e18a8617d2a6fc4071d2953467c694d0a9bb462458054dba9b6195ca6454db80f6531c2818019002a506407394b729b30184a6bd4a907c953560f38152a9a70da41b58010a9a32bec3788b00a99f0d8c00854cd96122b447d08cfea997202c40494670e5251a2a64c24b04861b9aa63d43f19b6530c1ac8010a98b20f43d24c0b98162c1aa61c121023a160aa57c36f06da0042a1fc351287e52bc216807d0a0600548e894b70a5d53060038aad14e2521455354bfa96252f60618aaf154a52ee4b88aa8a9730a14a4c80b102d60192a5bc10301cd52d65488a8f15362a5486094a0a96712dc3d254b181862ab2a57c07d06a250fc00c801507ca018407391d0a95b2bd46958ac0a9572c2457d89cf15e552460618a87155e484ca4854a9885a14baa52d4a51601529e1398bc4a94b34e457d54a39f1a215c8428a70a9432a445498f731511527e3e3869f02961efaa4ec8350c5d27ce4f987cea93713dc565543b8b3e50eaa4cd3c9292f0b5c15a549389ee2a7aa2dc7cf15f150fe1a8807d003200541a483c707d2336c1f3806100c6039ca4a945b0d5a1a9c2c185cb0bc212f49af8ed928be3e34a1f945128b9516e1a8807d19b6005400c83e900c2039ca4a83e7084a018c1a483c72926160c2c285e1097a1ee427a87b526be366ca2d54958bd6160aa49c3e900c601841f38cdb06920f1c35194370b0616142e585e1097a1ee427a942f28fe4a1c6055491a91e3b6474e8666a91f2754405548d9db2522e333876929132a4c0b08a7c9f271f3c57c8f931609521e1be83790f49521637c8ed098172be45788b05224e302c3b45483960e2c243e78b771f3144368868af8a90320c4317547f960e2c24568945915d551f63e78af0a8f751ec54d5477a8ee2c22a1bc5eb0eaa50daa3dcb07150a51e60b08d10a8ef2c1c5428fa11da22a6aa3ad47128c551ce17393b2a8c72afca318b00a8e33b647c692ff1de2513c8c6546f9d3a198a778caeb15822bf457a8f99236e3bc297fcf8d16062bbc57b946125fd51b658485d515d151ae4b894698baa2b82a33cb030baa2b92a32c6531721518e5848afb15d22bcc8608f72a8c32bbc1fb8abaa8bf2c045848afb15d21bc43318c0b1ad934066808afea8b7516c5808b09160a2bec57487cf17b635b2a2dd45b1a021f3c4d889af17ce2f64a2e880919062dfaa2ecaeb18822b42680caf9159a3404573545b95962bfc57294598b3e2faaa2bc5d515cd515657b8a7f15fe3f9c54a5453936226bc62e8bd9231a3e62345c65302d61a2aa28c80b289f302c331544d8e463cd2a25c18702a50e0e31783830c61512618c8afaa88f36e4405543d8a36145c050859f056e)) (q (ReplayFast.packedGroup 6 0x15b4ab08eb9161e12f40094eb998160c2c217856d2ac2048475c93871ed614a42d9856f0ad6122c1e383e50856418c88c81210b12207c2f58a21001e417431d9582a0c704847b59063223317d47c2957b013d418e40c881f0ab93ae62458b9d2636006475f8012885f302c185848b23420f1c760842f085655a428185b30a524e1c1ef835d1d72418ca4886b30d4e1f1488c824b2ae23dacabd82df24ce0b1a88cc7c51ebe427ca3a905d008e52f2831c07d00f6418c1428657213e44643df5491907e16241a494910e3e092c7b59587001e3d8422f86b70b0e099c16e89b30742086c10881c10dd605e431d95890f9e55b2ac4c9b7135e2dcc5ec867710122bd2ac3c9a72aea26aa7b5c1e30022195c7b554918b12427ca3a95869d734e1c2d985030d623ae43a6874b06b64d8400880c3290f09eca484eb99ebe427c83183590aba521c9b083771d72030a831c11d20c601d2ac3cf5f213e417400789a72aeb2f5400d5475a992558403b87bb0ae6027aa1fc09f00e94ac631e8d469d83122cac383ea98170c2c24591a10b120f1ca1f85030b6614a4291938706ba302c2e58121256217d425784bd2b0a0b7c3e28bc906ee51d41ef86b30d4e55ec15b8ec0a8eb0f1c98487bf057e1a7ca3a5539a7920adaa6bd3c905794ac660585cb06ba535a605c35d061650fc29485b3091616241e38c0b2b121acc3538ec105ca4f2475c4ec181862a9c55686f91d81302e185848b287e0d7429485b306920f1ca4195892aea302ca9c86ab01864f249588eb8aaeb50fcac483df06ba0c2c28185b306b214a43588da509164f24aba957b25d95626185848b287e561e281911b2b0e0f926d2c0c3154e2ab455592130df23692ac3c0172375561641c855cab07351c00d5581a0ba3b6cabfc0130022003c4d186f9196e3e3aabec63b0d3e3b62abdc285050e01e2abcd56d19d24faea6893eaaaef37448dd5575aae63b5400791bba376161aab9c07d023a3b542c3556d960a351c57f556b92da2da45fc89b72a131f3c6e28acca87f0c2c24583eb173a336c2c48349078e50fcab5812106b2004ca8485e10d5a1a9ca2f94d11d8155ae185956999b62e7400b91bb0a12161a760ced91d81559ea3789c6a87f005c8dd85090b0e17ac9fd53eb98ba306c3fb8d36a377041c08e80e6a2331a143b7431586820aea185d56b2ad2539488c830b2376555c18a943f06924fac1ef8079134a26acab386ad0d4e006c4b88d92aacf269403c85cb2ad94faea7295570b96140c1a4911b2ade161438f84bd27d60c5c00986eb134218ec3278d93101e27546ee8c3ea3770d8c88c430baad253942819119062a50fc1e38e9716de4f1c66c857d00ee01e403181e50616446c216842b20ba55ac4d295730dce18ec327852f1b2625c400d86ad0d62448c4c29567237629765b48a5caae7269403b807906921c7cab88e53224555ae1b39118a37746ec333870302aa4f2c00d5569a2320c54a1f834919b6530c98b95692ad655bc40f84bd0026172c1f380792ab655c635686a70edd55be37286e90f720c5c2c2556b84962c3c03b55698afa160c3dc83170dd5557e007955eaaab003c8918013135a178caaa913e9edb142c7b6800eaac7047403a850b0b0144661ac943f062a558ca7285032aca55a400b800f23a212f4a8194a9223155a62e58359287e0c54ab194e52ad2140c1a4956b07be01e44d28f85010255b69439122aad7446c2c280e700c2017c9849362aad30d64a1f83152ac653942818b2120ba50fc18a956329ca0d642818b210026003c63980331c8a364c31e9361078e559440f881d1032178ca8e9119085a0f8c2979567134e1ab435987ef003626141668a31176643c2ab3c013001e34443e789b118ba198c381801b0d6226140b090f101624d7e2ae8064a23344649af83e4aacb140c2be85812236540ca5454f5960e2c14a7a8af0aac7336ca619561145254342be8ebf097a4c6c9afc06326bd28a666d8a29002616141f487b900c64d8aab0c24b1f9e4d7aaafc9a50b964a1c4d3555d9bbe449aaadc9a7250e2692aaccb6f1de215f2aabc00f096a4c5e2859316aaab13dca2c540195562be45828aff28022a5aaa9cafd15822c0c36d8af4aaa34f246fec2811bf9002613d82d700120ad25dfc037177d2e7e55c8a7d173e2bb2361d127154a09cc19586c310ad553e3fd859f15923cf456552cf95fa2c245688ac116062bd49678aeaaa7b2abca9e8b08aa9b13dc814554b89e612faaa4c76d1b1d551e195954584e62dd2a95d52b155943268648a9aa4470df4911554395562be457f8a9704e61bcc8d55541aa06160aa9fcaab160e155c54b553d95fa2c0ca008a9aaa774f2415d552f955a2c24a95c5571531545613d82c6a9e7377c6bf5451954e1bcc5544f7595fa1bcc581467181862aba1c1c67113e10dee2e58f74862b0dec2818383287e50640728ef10afa0c54a7285cb06920f1c1b1836729e617849f6801328a153ce28194f30f8a1efc1dd8f84a9e7172ca6bc3491eeb0f1c7c94ef19daa0edc03c438386f650fca6b8f750705317e5848ef116050e0ea7283c706b20e0c2e58c5f0bc2545262fc3830b960d241e3952b085a149c7c982df18be1aa4a3a4c5fa9a2317c40589d51d3a19ac0aa8d4129e554aea72952aa9e7030c909d213150d317e5758ac11606) (q (ReplayFast.packedGroup 6 0x57441f286b50eca063403187c71d2a07cc8f75601a9a20f1c5ce83e719b61aac2be8ed90bc6570e6918d00ab4328a418583c70d7a10b4ae195a12bf2162429493872b925804061952f154e2aa431f8d46ac031adc34595792b0e18ec3e58f768d1709fc345816b2bb957e6ae394192bbe14baaf7c4b71da9577610882baab8728a435e842d0d6e0c2c1e387c72b42575c2c495790c76570aaebd5c7283214bc2f69502ab431adc5ce83e919b601842c2893914bb3a3ca934a2994ba0f1c51487b90f7a140c2858b9d07d20f9c66d80630d461ac437286eb1f064d8c3a4874b028a4ea4ad085e52bb95686a8082d71dd928a652e830b078e575c514848b173a14a49c395c907ca569413586a32a024f24ad095ef0f160b5c1cc55efaa0257f484f960100e9568624593c9173a4e1c13595c914ba0c2cad0878b24f20e72ad0c48b27922e749c38529078e427caf785732bf21b9c110863b0f76055404f95a0abf3083c75c55ef9f9e1ba44e68dd52a7528a6aeb8a5d078e28a449c845919b6446cad2842d0d4657bc3c786e12c0a5404afc852eac0b04bc95b55f9816202bc9e4806529d601d2af7ca5d145224e488d86a3085a1164ad28cdb2bae0f1cafe8cd90a5e1794a8080b1015e57baa80c0c3155629c49098a87154a0b44afc4a29abae297451495a50d6209b4030806308fe0f9caed85852bea3e6c2978015272a5494a7cc6e929f207baa71c32b060928a6aeb8a5d0616538c38f874d272a1d2c808801127da269c51495650b96314aa71ca5d2be610ac21695d72a020f8cab2852f2bea117c2fa883d256e1574a7156038cae4ea4373550187d2336c031857d0dca1ba432b81ef00fe0994a8056018502027aaffc65703c61baaa1fd43f0dcd57f606b80e12bdf57bc03255fb8baa3a02afcc7d116ee2eb2afbc06503de02b403b55f58afa577c2c255f3a2361aec3a38dd2abe31604ab2869d012a57be84f8074abd3540c15d55d794ba57063a4925d8f924972a60caf319f62afa5ddcb3f22a9297618583c72b822eec3da87bd0a06142c5ce83e907ce53b466d842d0d461ac452e4e598f7a1ed41654a5d80c257a42e58a5d298217942f082c51cb2269caeb91229cb30b34740883d256e57bc72c54c18b96530416255e98b06039c08b8631181a3692aefc11f2a0555eea9386bb05b251d40d982c0aa4f1f2c3df868305952eeeae0830b2bbe55ecaf4842d08561a8c35883c714ba172ca938af9160a2bc43b487331775549eae485e52a4e0f1cae485e50bc2297476a83e90b0a01842e595cf107a09943d2871f2022314e40382c113aa0b3462955ef87220b12a6cc9b1135e31745ec876929b2201a52ecb0729e2297454255e9abbe55ecae4830b07ca0184af455ed8ea60994a6255e98bc23b542f295e90d761614af5ce312b9d57a63e585851d1e497cae755e59a0e0b2aabdd5df2b820c2caf286a30d62172caf495eb2af65306a608aab05ae030aa60ced9298257b2abdc3c72af6369450f8f850582050c15c852901623e6ca0c55ed859a1f444d78bd9100e0b5c9a155eb878e520aaf4cb9d07d2336c2c280611f36047c00a85f500fe066416095e785ae3692af2c5cb078e446c1f283e72906018423393651f36026caf286bb0f960b2c3418f771b49579635295e3aa623b643e789b1136e26bc6288c5d12262f6450b880b100e34443318023040e54843b48aa715da2b8c6008ef92035577eae095db0d62577c41e95c92bb9578657e8b0929e22c4c67c55dfabb6440c1f183c72af636949e482d72b8e14a415b55dd885a10ac31755dba2360f94245857cab830c2c1e395c10f6a49acae894ff2bb31ef43da95d783220b2aaeac1611531574e13287a4aba317ac2f69580ab9f003c07355cd93660e72ae5c5e3106218bcae4c5b31739571e2be956500fa3b52ae2ce9d18a21da4a2d55c1861657043e4926b0bda17acae2865902a200440a6875710461e6c12655c58f920f1cae1c7bf2af755ec1428287134e01dc03a957f1355570635187c70e9e446c1f283e7104620a4030806326ca1e6c2f685eb01ce3a3c00a800f03e6093434187beab7f0584a2255bdab7a1ca43918aecab7b2bbc3998af6ab770b9415b4309ab3e0c22adcc5e1097d567e13e959eab6f1ab41f255b5aad656d45658d39159156d6ab58dcb15f234e457f556d95f218fcab655b3a9a255ac33155b186d217ac00955af8a120eecad555ada11a2ae2ad5c2831b6556a60f286eaab4f10bc5684e479606391c58455a58d620f92ad1c7230de63cd2ab9c1212ae5568668889a6ab3f0a240b9543f8f76195ca1f559d8bd61d7c7af431584fa0c52185c3510615566e053851e86270c5c2c3430986260c24110559997a2372ca9f55978ada1b9425e876eab2b030c9b05593955638ec54b5591983e1f3a8ddc5092375563e3df85f3050201d2ac6c7c910a946ee00b84612375562e2db8064a8a35584a2887f6ab131f3ca9f558389ee2b3aab4c7cf160d555603b9554a9232b24a488ad0aac338ec54a8e5715255516ab087fb155a2b3c5829545153155864e389c118a22f643e78809160d52666e58acea923449c563547585b23502933c27f144d446657d8abf15e63dcc58050638496208275cc27b2931302e0a9807697a32a7c5688557151510be5e88dc486170c2c605842f0242) (ReplayFast.packedGroup 6 0x59662c1965901cd5536b2e947d0f9e2be455e954d159959764d889af17ce2f64403965b0e662bcc5638c4115c1596e57d8ae318822b22b2cc50b0af9595e68382c0acab2a9442b8a90aca71bcc3be5651a792214ab27c50b2bb1593655485571529592e553855715254d369a68a94ac93064468356478f6a24e2b22caad1546167c54f547fac7a51fab21c9b72c83244c846563fa8ae2c1aaa9d553160d58f627b8ad0ac77346c55156398bca3364afe81172c6f1e2c3c68634ac6b27ac0df839ca4e3117c938563383be097612e822098174ea4605526f88be49bab18c5d5154558be13d8852ac5b4ab4297562b820a3a3ab14c45f0bc215f2605c6e72022302c3b756278b0216142f58ed4abb31ef43da82cb1a0e57640184305905257bc2c143038f06080c3bd41d9860a0c0c11781d8ac4b133c1fb8c4117d2105ab11c3f70cf958865458c41151d586e00780db2b860192afbc7c92b4155563a48826a07f40fc4f64a2d85ba28b27acc1051eb153e640a839ca8b3448c008913f20ba51644d6543f95c62d04570543d8f7a3eeca7f527d821e49f2958c0a713e546f68028a52a36317acaaa89aa913b22740b24e7d93e603f45f54a5d9b1e3a5451340ad8616297405687b90a060fa466d80630dd64d8c514c1491cb11a2e2cf8ae0815b02b4ae4868b0bca576c2c0842d085646f2345ca2914ba02b4345830b2362172c2f092b10d6a1adc723842d1cfa1ecc3dd93fc9cfb391cae483c72656336c72394f50a5e50f438f82491cfa49cc3e8543da6561164b0186e703be57da995c6e5048a1baa958ca5d015a1a2c8d885e114525724185943d26561af421683e32562003c008936127da155c4ce827b2a4d4ac6327875d2c061b9c0ef95f70a5d46c605695c90afa559466d468bab92178caed857d0b0210b42158cdb0c62045cab240ad94ba28a4185868b26561ad48d892b129f20f8cb0d807d00f6046c08f876f2c423e14056943f0f661eec690543f907e1b9c108820d073902b603d806503de02b4a1f56218cae427c3738def141d586e5148a5d0d164cac35a842d23624ac4a7c8f890bea117c37287bb0cae3e14b0d85292be9586e297856f013d39f64d889af18ba2f6440384189c8f003c73e44198832391a73ed05d1b26004473e93eca9f32e741f48cdb00c2018c2c289391f3600547c494f8ac2b1ba4b07c07f03dd4ac652e868b265628a435a842d084a46c4215959d06160f1cb0a960f2561585e65b8ebca56317b45558edb160a2bc457f92b10ec218f438185892c06198c29789a716d202bc4e48857152d583e5148a5d0d164cac35a830b085a46c4212842b2b3a58541f185ed2c2e586c2c493870ada587cb07905cac3f1d847e7561b94522974345932b0d6a10b4212842b2b3a46c42f6830b2c2a0f8c1e3852f2c360194674830b078e317475e876104b6077cb0ec18b04993af60078ebcac3702b43e789b118ba3af43b09619ac0601dab0bc3c72c2e14a4b099386ac2f14bc05780b100ca1f3c4d88c5d1d7a1d8484f80769d7b41746c980111d7a006ab0ac5ed173a0fa466d806100c616147cd8e8f002a4d8c3d995e4a89f2b3c6928a98a36328a452e868b2656513c35a910307c610b4ac385890a524e1cb0994f52c1e2c045798ae916121ca48d8561382da51d2b08c16702a557c617e8180ab0f15f422f852f2aca57c403d876ea89f28a452e868b26561ad4881842b084a0c2ca2785bb0f92561ab07c7cf1362306c5ea960d955238ec54a55c38ec2077c3735587ab3a20a43b095870cae1b7c2c395cf01c201d2ac3c8292b3a1efca029586a5632c1457892b115fd50161439404ab0f4044507544f94ba16042be868b265628a435a842d22060f8c29795652be21b7c3e4958f218d4cae3558f610c9e50f488d83e52bb61b949b280610eba047cae7468b94ba28a418583c70d7a1adc212943d2656162429493870d164a0eae18f168d171adc327944f0d16561c1408f770d0a1b9c10892829e2f1f1c78b532b94ba28a435e86b7085a1094a1e83e306160f1c99595c3289e3d842fa864f0a5e563c05780b10d0a3e1484f8064ab87193c7b0800d0bda205472287c70dce09046c7544faa5e030ca9f8a7124262a1c8dc866b05a22f3a995ca5d0b0228a435e86b7085a50f4185852f2aca0254995543d8c9e3d845ce83e919b6018c375893927524d8a52eca2906160f1ca688a5d0a06142c5ce83e907ce53b466d8061085a50f43558ed92946570c2e585e3289d570e2c18631022e039aa51d4d12b8550f628585030f7a1ed427a87b90d6e528ca1e85e30bca1784aa494ff03263962a1ed4d12879528ea68858301ce045c318943d9a021f3c4d88c5d17ce306ca5287f929460c947c78af7159250f454955e5a7fa5792b05cb1310ad5826553885715255806a688d22ab8f1d940c6869eab4320a4af7857ca3df53441e38cdb0afa178c68087cf13623174a5286631f1e1eac57b8ac928762b8a52eca2906160f1cad0960123de571ca0c95f9023e10b41f286b500c22972b03c16d0569514e42b8a8ea3df47bc1e383e907ce336c03086ab0afa161449c94530bc257aaa29c5cb2882510c76c8d012af21f3c2cf945315c9513ea8395bd289e201a8f7c3c723de58062c4848b07ca1aacaebced92af147beb0083c72b8e575c2f5842d080e)))) (q (q (ReplayFast.packedGroup 6 0x3b6428187b5210e29042f588252c0220d468050878a060554b4194589e33142c3de87b509ea269c4ce8031277a347c4d1933f274d0e5628183e900c609e41f386ab02ee1a8c21694c719b653b428580ad06160f1c78c83951cf6269c4ce89ab003626143e78703210e26c21cac50b0f7a1ed43dc939d2c8e50f4281839529453f9e5418a991fce2bea1cac7bd0f6a1784adc86310c5e1a241ca82c2a73b01dc03c80752a913c6613c850307d2018c1f386ab02ee1a8ca638cdb0a1613d4056830b078e4a0c78c939d135226b44d5943b003559fe5808723161155ee41e8f68a92b59b4565539d8f7a1ed43dc8305292a3c949ce94d4a92b1ef43da87b9292a0c8c0a985770d1220a2a93c97d0d9929063de87b91481544619e8064a9030cec9cb4f198f6a178c705c835104921e60f6832284f302b4185827d04f221e42458529270e0d0478c8314973f296c55c8aed141229f47058b9e90f359fc13c850310f210b4056852704fa0c2cabd4879815a09e4281830b078e14bc05880af10f2544488d89392a4e1a94af995ab0ca64e0c03b9480aa4f09e4281852f01620c2c0568879015e544477d86bcaa2309f41e383e30682019418d8bff03c207940ee80e3134e52064d580792afd21e605682790a060f1c185852f016202bca40951108fe4d944d983e30d76549c19c8878aa2309f41a08065063607840f29510aa4f09f41e386b507c630641a0939700c9520618580ad04f25204281827d2a4d5206281852f015e5a5ca40911b0d7600f4aed89390bc25a6c03b82d92cad5a6e13e81690022079c0c2826306360ac40e054818a0614bcb4b80af016209f421583e30d6252041a08065063607940f089a7134655644c78985134a172c16a9052ad2f02bc058850304fa1ad41f1834100ca0c6c0f281e12d0e178caac4279973a09e421683e694cb2c145848af315f62afc53287ce948300440c294d484f302b41858cdb262e0f1c1f483e729da531c03082790d5a1a9cb4b8a41067209f418d81451d595a662cf8ac8860b038c2f68304948326b44c7801b135626a431e8a40ad2f4c5c13e8b252d1e5a1c73d85c32b72391c0f3921aa9473404a5187cf0c7e26c45f3965aac8f194c03e807b01c6591c3b6832302921a7ab4ac59f17a95a360aa866a84f309e41f4806300c202b41858cdb262e09f4b46833906365a5403b81f0ad2b09f419c831b262e0514b0a568d815a0c2c66d931704fa193c73d86e500621a141654279815a0f9c1858cdb04f21ac4b4656938ed22c4c6a4568da62e0fa403180612d1a58527ddc01129aa3eec11d87a4a8b3199c688956b159a2c142cf8ae689f7269c4d68985131e01dc4a589ab00f201d44d4863d0f9e167ca2c89b11a2213ec5f38c1b1e7e147c07d87fa84f309e40568cdb262e0f1c60c8e7b1db2528ab48c577064530664d3807700f228a603a961684f30fa42338063015a0f9c1858cdb262e09f414683c72d1e306435882792d1a28a43d98659029a0b2ab46c27d02e2051490d4a29878e02b4146830b19b64c5c1f484672d1e30641f386b129da09e403094c72d1e4c5c13e8a290afa1784b409511934e268ca8889aa94534c5c13e87b51d5a28a47f656499a3a2d1a514c27d14525a3c2c1862f06221e2c0a995b92c9109e61758e7b259a269c4d6898f11e2252c4d5863d1b961f3c27b8d110b5227cc4d7815f04f2346260cc0ad0616336cb4794c729da4c5c13e86b72d065a1c73d81690b8656e4b4687b318315a3e07185e50b055a36a6a81851c8d5a0e2f1949ca92b0c440f38305292a5a0a514c57714520c8aa6ad4d5002150f63da8a5d287a5522b41c5ed00215a0600881e70322054ab0ac27d06723ab2a40c5e32901561e3a4942ea8e339ec03c876f8dca4cac3b740ad815a5a04a3887c30d4e446c1f2848b2d121fa488d8061091659ac18582c4a8e35a0c05696810a0659c4a3886ad2b6e446c030806309165a243ef857d0b0a24e47cd85f5002a37e403f874b2d1551c6b4180ad2d02140cb38958722360f94030806309165a243ef9614a8d7317ca3192ff28d651c2b0ac57d0b0a24e47c48f9b0bea0054b0a8df8ad1707bc37456898a0657d42975587ad0659c405686b3297e5a041f180ad0d6659c417293c9143e561c2949387057a05acb43c07700f201d47235587ad0210b4281852f2b0e59dab3cc7b70fc259e410d82b6ab0f5a041f1842d0a0614bc0588065015e5a0cb3895871f0a3e2484f5685832e0b0ab41c0ad01025a0605683e900c2336c5ce830b0f8a0b7cb3582c4acff0c2c61556798f6e1f8415c56778a0657d4a0c8ed500fa540ab38c0ad06161f04b3886a722360f941f380610916140cb3595f50f7e14bc33f9676ace30c2c05696712cf259f6216967b85be3a9ab3cc5030f82446c1f295db00c2122c9b285ed0bd657d47cd95cf0a5e37e43b096778fc6208ab3ac27b05b635043df8147143959ce1428287003559c618580ad164a1f041f483e700c2018c21686ad0d6620bc6318825104650a42f692192835589654e8aad15462a9454f9625155159be3458ac6acdb2c042cf8ae48d171a2c579566b8f7a161449c8e8e964b1f044168b24acd31cfc95e566795e62afcb32cc4315f5598e7de8cc0acc32bcc5808ae91cce2afa823c037208d29964db87330c8a2992b2fc5e10c5d) (ReplayFast.packedGroup 6 0x2b41858b2716b62dbc2be93c500ee01e40f2831b1952476c5b6d57122352d6e18580ad164e05bc1828b5b0f824c1c0188b6d0b0a36dc7584b5b96b60c2c0568b2702de0c145c293170b0a5a1c3e1864f1d633ac43754b858af2446c18e86a705165a1a5adc30b015a2c9c371c16f015a1ab488d93170d5e2614350898f078e09e44ce8161175a25945ec807900ee00c418295db0b9624e4adb806300c20c2c5ad416f82de2e1418280ad06160f1c82992cd0dc63fb49de8e99262e24e44d3807700f249cc3e889b118ba3af29dec3c7286e11fc96694c7260e30627f6cb850dc60c2c056816f20a64b341e38fed262e30627f6c16f170a1b8c18580ad20a64b341e38579063a0a2c60c46e38dc60c2c056816f20a64b341828feca59b39ec2bc88789fdb4ef43d987bb1d324c5c7f64e998f7615e474c46e3a0a6172c0b78305015a0c2c59386e32b4a0184031847f262e24e44d3803100ee01e493987d1135e2f645adcb5b0f6636de3dd82ca96b7561ca178db727d92c9e1448b268dc7414c0b780ad04f20c2c1e38b5b0c761eec18d831d1eae1b8c07292cd134e51e44ce4b5b970a1aec216905302de0c140568279061652043a486e50af220cc5ad54818b96520423f8579063a0c7c14581e51f0a019409892b6a98f50dc2bc887924e2172c186832303ca0194087809f1b9b269c4c7801b134a49cc3948e80861b0a2c18680771b99520698b89390dca4b344d3899d134a1c7ca634b6d8af22db29ded43708fe0a0ca1b8579277950de2c283110dd521e61448878a77b0c8c0f29510a60f17b414580e52482555a829c0ad02de0c149e281e506162ccc0b780ad060a0cec9e24f93830a09325ddca7b0e6629f20b7c305015a520483f89390b964ef45c2943720a60a2409a830b078e05bc35895f70636079c00885e129063e4c53293070f9e597c5dd5307a60e2be2b2fced90f9e26c44db89af137231744898bd912c2285c40386631a221da411b870f0fea008c55c92bd15c557de9de816f2b4a121435894372902172c5c29053026a0f1c192826d2c8e5686a6a95a114ca1f3c5ddc9b1136e26bc6288c1b12262d243fc8a170df21c3c5048ab915c62f0c5dd55a1a98a37ce38f8df2a9ab2bf4b498b0882df50dc13c80ad060a520483f858501ba24e42e593bd170a414c1448ed906160f1c35d9477085a568418d8f2502de07840a894d500ca17841f195c5a8b259747dd95c50f9e271c57c8ae726ea2b32ad0d07f0b0a0c9476c947701ba24e414483c7067605dc03283e32b421ecc76c94770b960a24afb85e12d01568619285cb2b4257de76c94592cba3eec3e7969315f15686515838705895206056905305120c141859480a77b02b4182830b04f22e1482994372b4241fc2c280dd0d6a24e42e58289078e510cafb94fd064a0c6c0f081e700ca00441f193bcabef271c4e08e9d17b23e64af2d5bd100d56862be858119b6037435a842d002a02cc2975437a0a60c14056830b2c4e038caf295a10d62446ca1b80110eae079c0c2826304995686af29053170a1aec21595a1078e5744aeac7571066574aad0c305061656843d995d4abcb02b4182962701c6414c1448b8506161adcafb85eb0f925792b23caf92d262c12829cb85060a02b418595590b9641fc98b89a7131e268c9399053015a0c14aac907f262e01dc1e395d0aa9b172c2f0954d28fd5206a409620abab02b418295d4ac4315f42c0847f2be7037403255d585122d8a829d053134939367268866a4e700c493955cb81c60c8aadfc6a30d4a57caadcc28b0f7d531e1688e80a5073d841859283084a101a5c2c305170a02b4725c64f2b552e1618280ad170a1a8caed911b127209e435293171c960f94031817705124e9c3a8933f8f964cfaa1ed4451f1e1be47dd533f8972366e3298d9a9c970f1c27d4b85860a02b41858e4b2832038c072943d267e1f2c5c254a39b761c8c7914b858ca62e12a38c4b9097a1a7a99fc3c72ab2172c99f543d878e1f1cad085eb2a4650f432980110eca2972a1ec0772ba1392e18280ad04f20f1c1f483e719b6531c03186ab262e24e42be81770b96392c99f93bd28770a249d353bd8bc2528a9d3c65329aa064c008533f8036268c8c489a49c971f1c2f5933f0f76392a99fd5130ca653543448a5ca36307840a950878f6e0a249ce4e4b8e320a248d843058a060c141f3842d17920c1418587e51c95383eade8e0e9c971ef43da82c494831bcc7258f3c94531a9c1f344fb934e26744c295bf13450e560d9824c860b0e5428183e7085a0fa42338cdb29da142c3de87b50f7202b418583c7060a1ac45148a411cf61b947c189a7006213ec4d2871f0c5e4cfc78cc5cb1d0129060568395060a140c1f4806304f20f9c3588177085a336ca7684f5078e3b6452090872d1e3c62843ced928b23eeca46896512da23245fc965b2c420a54b494fbbabaa2a0a78cc7bd0f7220f4b2f8fba9483140c1f386b10a160f1c4d3899d28f22612514c50307ce1ac421683e908ce018c03094ed0a161ef43da87b9078e572c935958709f615dc5c095d0860b0e5428183e7085a531c66d94ed0a161ee413c80ad06160f1c35b83052d0e51c42e194a32d1e56e47238a4103ce06140de824c860b140c66d850b0f720f1c1828e7b2656567451489a6860b1ed41e383051e32)) (q (ReplayFast.packedGroup 6 0x51345514f598b0a57e47cd87e30fd23d621eec5e10bca004a02ecabf159e2a0c02e8ae884bb00640b986b907ba09728edcafb157e2b3c8ed8ae8a98f5a6457154ab84fa0ce41729478a90352047c78a92a9033e3c8428a7ca8f30c6c11c839893df2ae453e8a9313de2b2212ed3a104ba0192a2cc265073950de3e09436a7970c2c0a880170a120edc0dd9307279550de2f585ed10461d5c00953cb8d5a20e49e583eb2097018482553ffad262a9a9e5d6890fd216149d2cf591f354e8e2a195f8a60f05440dd850925130eeca8b41bb82a20edc28481bb0af947be94495e89ab74e8c318479b82aa3ae21bdc3c72906172c1bd95312bc629943e7965f1362306c3fd847b0ff106ee3cd815107760edc18583051ab64c1c0dd41f38f8e4e920ddc509076e24e42f580130032005c2c28f9b00be07cc0809289037647bc1ef86bc837706ec13094f8a60f356c2f185eb2a3a054428483b712723d6eaea80129ab705441db85090b0a1e6c1dd83052bea24e418593cb002e3e6c080805f2512172c00c83c7260e05c4a838d5b1eb54c1e983883f2c694c1e2f0801304c24c1a9e5c3c7061605443cd8509076e24e41dd83050b0a005c9448f9b02024f2a89ac7cb22694f2e9de89eb274e1a8c35882d72a014e9e4f593a70d4a579a9dec83d0bc20e741328012a74f1aec9cbc26d260f0b741cb4f5bab1259347ad964a837709841cb81bb04994a0e3b29134a3b718fc3918e429d7b2a2c0b08a749be72be457f86f11be52d6e75e8ab88f3705441db83bb060a142449c83b50f3617ac0098b5b23de0f7c35a91878d7a3fb63e395c696b7054428483b70b0a03741dd83050f36178c49c85eb002654741da830b0eae2d6c3e391349b6f32146204b5b8b960eec1e38ed916b651640aa918707ba36dc5828acf0f9e13dc4d78b49298136de7f68af915e22af45668db715cd3fb63e794ef1fd9461e3ab806503ba097c3d282211026453618787be96b71d5c1ef83e10d762d6c032479b82a256bc3cd505386820c6a6f9caf915fe461c7c74d3d8676097269bcacb292a372a12ec1dd04b91e6e3cd8151076e0eec18285cb078e53d465889d52bca541a5adc25b03ba58723cdc151076e0eec1828509127216145ad95af0f361e2c06e85cb06160f1c69b83250622591c69e834107ba0f84aa680131fda09340bc9693295534f63cd879927420f7469e4d3786160f1c69b948304fa0c6c0e68ed9078e37cc5828af915e21da437c873312ca2e2c3664df384fa0c6c2e583c71be60f741f08fed29b21f3a6f9c27d0b960f1c03281dd041e004c2f08df307be59743e74df3aca21aea69bc79b0f3234dc3588d3d9a7a37ca7f6cab9165e3af65648aed1d6313dc67d4df3907a17d26dbc6f901790e560ee8395044134f676c85cb078e1784a41953106f61f3c53289b1135e597c62e8bd92b42201c333815b268534de76c85cb00320f1c35d817328ee0f741ef80652796077400985e12b892e160b08a8096b72d6cad7815096b705441db85090b0a24e41dd830501ba0c2c5c2827d16b60f740328341063607741068c5300252d6e13e85cb06160f1c35d8d370026098c5ad831b064a0d04b2394d5090a37cc3d24b8582a20edc2848585127203741858b8507ba1ac403293a1003205cc69e801303ba097c1104d3d98a608345994b85970a05441db85090b0a24e41dd830501ba1aec2fa8d37878e553462983e104d20192629c4af097a1e925c2c151076e14242c2893901ba172c00c85e100262e141ee86b100ca05cc0ee825f18174e841104b8582a20edc1dd83050a12161406e830b078e1aec131828316b60c6c192964729aa098c0c5824d0e3e314a5adc1dd048a536c03243058a1224e4938932b002505be2a189e682a30c14056827902a205bc5b7857d2bb6302c66d46e395da2bf455c8ae315ee56f4265d0c1187d05be0568151060a1b8c83f8585061e24e498b832502de09e418584cb28ca2d6c2f580111a7a051c0a68b7b170a59f41f34b85970a302e216962c970b1ae413082e927fd2dee3e0882b1dc52d6e056830502de0544371907f0b0a0c3c1858325099651942e583c716b62db676c94d52b7a201c4ea89d31d3a306ca7e8d3696b71b8c18580ad04f20c140b78151064a132c83f8585061e037449c93170d5a0f9c41c8b5b097a53a41c295170f6605341614b5b8166538429744cba0fe4c5c1e389a31356132c5b6801b29fa1bcc5898f9089972d6c26541518dc605bc18280ad04f20c2c0a895592c420a249cb4151878e41fc98b8585127203740a88b250bd62dec144914d00212dee4d189ab13522db400d863f1a8e167c4d6882f016626cc29787e907352db635686a1105626844c788710df20fdc38f89e082a32db40a884cba0fe4c5c1e38551134623c44a589ab0036269439186f32d0e3e443538a2916d231744d0850d1392265c82f84ca96db2d6c0a8c28906360544a8b4b5b8d421964a8b46e382de0c14056830b16b61b8c5b7857d0b024f145bd80e30622086c5b687c1104a20a436f87da96db11fcadb845f015a2db432b93a718152db623f95b708be01dc5b68db70dcd1b8e18580ad259a1b8c5ad8325078e2e149419307131e006c4d5863d0e0644443314b85861602b49668305170a4c5ca1b8db78c9e5a1a5c2c0ad08fe4e825adc16f060a) (q (ReplayFast.packedGroup 6 0x468412d85b700ca336c2c3931b0b120f1c07195a9072a3b64ad943958f3220c40098757104d096e0a8848b04f20fa428481bb220616dc66d8587002e0fac21694ed263616241e3825b01ce01f408b8637072a3e0c3b743959db220f4ad9425b82a2122c13c83e90a1206ec88185b700ca336c2c394ed2636468418580e32b524f2c35b85c3097e004c12d93a107294f2e0a8848b04f24c6c66d83e90a1206ec88185b700ca56a41f5858906160f1c35893a104d620f41cc82d7274a55aca4653bd8baa2b12983c7bd0ae24702951cac5099e2ac2944c83519814a0e6e58ac6861b2be46e58ac884f306ec1858279061a20bc8035219a612545a186c1bb02a216cc90c85bb0a0616241e3830d015a005c1db83bb07be161c073807d0ede3b64a318d4725fd0c360dd8151091646842d99219270e140c18583c7061a170ca3584fb08560f7c072857301c65a1c25f828903c2391c18d8191042e0932186d387061a079459d521984f206ec0a8848b2b6e005c3569309223616cc9c385bb0a06161c90c951701ce01f403d951d0ee25612829c31504fa083c829521984f21ab488d85030376161c0a8848b261256dc9c3830b161e2cec995874b0f1e084400981171eb509e60a893870a0606ec245830b078e09e435a83df015a486427d80e518320a240f093a1063548669c392190f76195c8e080e518311e663aa88270f3212fa937d57f224548669c381e52b5215cc1bd4279861609e40dd91db8f9249aa13cc1510b120c2c1e382790d6a0f7c056830d2bad3bc60c29610861b4e1c18687bb0cae47040729686861b56a40f2857308be4c1c8e0830d063d13ee2c3930723820a2c778427982a216cc9c385030376162418583c704f20edc1dd83df0b0e13ecaf08a652a621f3c4d889af18362f643fb86f915c617549e58c8289f709ac59d8f830422573213cc151270e122c18583c7015a09e4ad293a11d5a0a0c18e831b01ca078427d4eada74207945938173181534de9c386eb0ae651ba605c26b1815317e35383ea8ad71ab41f5452394fe2c045548a9502c20b3c013437ba7420c7a0ddc56b061606ec592837b02a2122c29185c900be043408991db07d5148e2b585eb2a4617b40dd87c102a2122c29186a707ca4c2494180128a470dec2b58151270e148c0dd830b0ade51bcb3883df0d720b847534611a91238622b5c37b03760544245830b1a6e53ec2b583e926360fac2e480190d661a9c02f959703e24a8c756456b9a6e05441bd81bb0ad614a49c3861107be317c3e186a924324a24b3a944ca43334dc0a893870c2206ec1dd830b167649bc108820d0bea046c7adc39d0fca0e5a62fcd3702a24e1c30883df06f6172c2c483c71f123d6c76c946318be1b8cade93148c2305442b7830b0c213d6e0a8856d161e1ba40f280ac9a6f0dec0dd81510ada172c2458589078e57242d983bb07ba0fac99586a72bc23b64af293eb13a51846056930723820a2c7c2437b83760544245830b2b6e0dec415943686f705440dd848b0d5a0fac2d993870a52148cadb80190d5e4c24350856b078e53ec1bd951703ea1844b3c8ea48c2305cc061826b044252c419293fe86f705440dd848b0d5a0fac2d99387261256dc2b6830b161e2cec9378f830f1e084484b85f483770dec90c81510b120f1c30881bb0c273404a4c8d370f9e26c45f38c1b1cae596a0ddc15109160dec30892190376172c2c486130bd617b4a8e8f5a8c270f1ca3f93a507d655ac35187692cba516a308c37b2432172c0a88589078e178c30894411b9655b2308c151091616dc03286150c22184c0dd83dd06f648642c4830b078e097c3d2871f0bc617942e593a52bc2201c4e98c1b0ff60c949de437ba43206ec1dd83b502a216241e383df06f61ad435e85cb1be63fb4ae8437ba4320544a6d81bb0b6616ec245830b078e0dec2f595d12a3a57521bdc3df06f61a946d293c91f7a4e9a6f9d4d12906510c6778df2a9b70c2c0a894bd8ade4e1ca37c28323814f2ea418a652a62597cac8521983760eec0a8856d078e2c3c937932b0e3e0f7400992192795517ead38b06a79717b42e5858928fe201c4ea893118a254229d2d499160948660dd81510ada0eec995926f002617b408d83dd16760c2c9c38211041a48649d1c83f073948660dd81510ada0eec995926f00262cec9c3820d0422046c1858f83073906ee0a8830b015a06ec24583e90ade4e1c2d9930723820a2c1e39218a60f0a240f08322a43301dcae88f848377054418580ad050615bc19181e5270e2e720a8c1510a120edc0dd857c9eb330aca26405d80ba2a625b6c5431ab506ee0a883b707760c140dd830b260e3d645b651db8d661f04417839d2432208a7acc5092c4e005c41782df27492db698393cb02a20edc1dd830503760c2c5b6807f00f63d642fa4f97a9a2476c5804f599eb20edc284801729da3e5a7cdced928dd3e5e2c2883b1f364e9408087e90c713d665b6807b00fe17d428493a296db172c1e383dd1eb2517c75686b30d52542c76c95bd2bca4bfc5b696250dc653dc4e982ef12fa2e52756c3c728be006400b87c51d5a1a9c0cc8f9729793ab61e3945f29a20faca26806100c609ec0b88ead064a1fe44e38e9d12623e3cb2d54d98f8a3e5a7acc3b70a12005c7ac54d582da5942a26d4d10ce2030cb25964d153a) (ReplayFast.packedGroup 6 0x1cccadf89e91476575c40389d51bba35fc5419041900e274c4be8c1b13aa3a7498a8d750ed235245c78477040a03fc24e90412449575e51d89e9150657243e755cdab8e1ef4ad055c9936226dc4d78c5d18362dcc5ec8d750ed233e46a48d7f1a3a081423b80ff21f156fe76c82d52b7d571e62e8c1b1e2956fe3e889af17b2449c4db8b731afe26c462e8c9718361ccc5e98e812b8e128c4be817d00da23bc1a685372b7e2502ae3ca6704f60b5c78a55bf85f23ff41d68b82ab6f0b4442189830e22012c8a255a782c20b443e889b118ba199c1e882d10fa226dc5b986750cee3a042518ffca90b509488e91c88f331e645338af315f62a0ca908a9905a21f447408bd3136e26bc0be8b7317b2569c6bf47999db21aec20787990a1a521452d8a0915da2a4c53e8ed102c20b44377870f0e1a1f4405689b1136e26bc62e8c1b18c230a45b98b492916288c86c8aa72b5e1c7cadb95bf15c63d3402890812b8b24141ed55bf8a0620f427485410b66581495b94c5258a14b409882652aae02caadbc5cb2b6b1754a188ae2ab6716cc96255af8fa226dc5b98e810cea42241d288ff07b5521676c94850a1a3b6420785510e6633a462e8c1b12fa522c6ba8c9719f235245c78477040a03fc71288fd120a337402880692449569e89384a301da22ba3ccced92b4e296c5048a9314fa2b241688ed102c21f44387870d13623174a4583d1272209d47208b3683b73d344358867117a21240ed8798ab4f3b64ad3948594f6521454855a78e663b6467492fb8df2317460d897d291635d467c8d491d7a0c94366850f039a2504138829505e64bec54353a385060d449d155a582c235d2ad0c97d183633e49f58b8ea363011c60651af93a646bc8d85599808e0b12acbc0af2459562e49e8eb0ab13472433a51138a06444aac3c43f0d9556164c089d697bf0d245ef557f8b52169c68c556b86920b02aafc1070b0d3a2e4d88c1b18a20cac42b86ef1d15556ea67938722251b6e54e8aa515521b6c553554d80ea01dc16b9656a883140c0589440aa63036c2c0551390a224aca894e8b91ba27541808809039a3a2aa8ec32b04e60c02a89c41b083a11c426a551184ae3f02781c3491e05542623d912aaa0f25cc621550199da1fe2a26c3210dba51328c1c4cf230553e6a7b85cb289a1b7422f846106f60c848ff834906a60a24aaf544da62e16143de850906420c740f6944ca9ef4f142c187bd0dba0c82a77c50310a953b6ade8808a9d30cec109831aa9c30374a6dd3a1191f0a0c64754cfa70e3362a4ccabf1562167c55a46858d0a543a99bc5eb266d52261fb8abea8ff1d543d2546f89b61e92a35c365299d31c61458c70a8b70a0c19054438a12510aa26c3492ab5510e23083c50dca12ec3b74c8999122022a20d3870a6550de284942d8b0215f406e845500c94ffe57d8e0316014fae2c493cb887e15f29d3c0e516de470418e8587270e473c08984810b914e8e0e6831aa53f140c9c3929ea637473c9844b3386a22cca58ecb1d00f146c660d8f3c8c630cec79291b0871f18bc1c78630a61318d42188632a4f70a2c4d35123801e448a937c5090a1601d25eec6e706921c7c5ee521983ca47ae8e793c49fef1d347fb51cf8b6a562a897c45f24f53d661a994589be716cc2954daf866244ba6d2c589270e1fec0fb92bc90cb1cec4324d378e7e210a66dd1c1270d2c3e42188c104ad21b63998e5c8f3309d40bd886c8d0b116c03c456b88b6004a27dc063239d122e2ea89a88617312c76541bb81ca2c7a0a8caf11afe2be2056c25b015a06ec3e1830b02a2401c41487e523d5054612d80ad0d4e05442458c5f0b76140c88d81bb0b0e13ec1f2801701ce045c2d99387061615ac59d8211041a3d6a2b5c6a10d521a9c7ac44fb84b602b40a8848b18be140c353921884f3271c74e9480815b0c2c12d81bb04f23c5c3e388292bde1a243b1882524d64d3c0a885890ad602b427d83df16ae1af22e1d3c9044113ee1e384fa8ad7122c1e38e5507762e74281858701c649bc82e44fb906a184a1ddc5090026038c2c3427984b606ec0a8848b0b120c2c13c80ad002e14241db8587020e039c032811707762c3c59d95bf0d0a084410684fb0b664e8a27dc3c707d61aac60695988777122c28483b70b0e041c00b80e7022e16241e383bb0b660f7c3cc86a51b4a4f249d343bb878e0fac35195b484f305440dd830b0ad6140c9c383bb0ae6470427d87bb04f10eee2b5850304b606ec0a885b3270e16241e3858701ca170c66d87b30f760eec32786532a25336ead48799aaf21eb43d5956d1be6519ca168bd515f5170e2b5850304b6054424586a3261256aa2b5c1510916096c0dd8589078e336c98d83eb07d21a8c2849103274a16dc03295a92ada0e56a688cee84f3079469b425d95e22a046d78a9684b70544245827907d214240dd830b04b60974592910284bb097413c815109160fac12d86b307d2142400c8017085a53b466d81bb0616440c2c385b701ce01ec08b81990c6e1f94160425d84f2054424583eb04b61acc2b583e90a1253b498d8cdb234206ec18591030b0e16dc07180652b52170c25f8013107652ac12e425b84f2054424583e90a12005c1f5842d29da336c0dd91030b0e16dc12d839501ce045c41a8636872b0c2c0a8848b04f20fa428481bb2206))))) (q (q (q (ReplayFast.packedGroup 6 0x124243ac7990ce6172c43a8715270e533c34e8cb70c7a37a491648758d7619cc2e594312d3640f443a8d4cacbb0d241cc4875815a18f435d87990ce6172ca188773136226dc62e8b73192e5a0c43a965d100a447433a91c90baa294ab2ec9b71362317464b8c2918362024b2e80c3296258b45438aa321ae5aa2b2ec8090e3e26dc5b996831362317464b89b912c2172c9048589270e07dca36965d0116021c3068a52acbb312460d840f245e1fecb4f8b1710862d1449380f72cb95a7e551832f168d21d69d088750e3e20241a494b785065a7243ad3a10b9621d418493c704d6079484f951a86134e849c391e91d5a09ac184523981ee1832904ccd91d2e565c91695fd296d21d62e5834104fa47a474b8875278e427c24551e9a70e0794b4f86e88ce71e6435d92090ce62bcc5638a0514ae48e43e78ae10d1626c44d789b918a2306c5ec89611df234ec403880b21561c348f45239907a1f3c4d889af24725abc60d8bd90dde1e543c3880b0ff24c9467e56af907a13a44d7923917b217942f088071b261c7cae956ad801e4492b55d1a9166a2e8a24bc4970ce95a7e2b98320ac4f180c421892709a60f6423a8662a49713942484673a4121e6435d867313d228ec53a8a83249629e43e789b1136e26bc6288ef9183648bc5b98bd91a763474650870f168d492e53a863d249632cc166883d09d256bc403880b0e3e0d24b519679026217942f0839f04ca595a925ca3b13d21f4474089af0e7a1cfc5ec8b492c4d19ce9048673249637948de524b8ce648243cc86bb2d3e2b3c16a924aa85f328480d880aa4972b144fc863d0fa23a044d889af0e3e1cf462e8c1b245e2f646f490d710160d24b538a9f2d560184031871308b21394a1784911cf61eec32a8589135a1fec072924aad5727e45628e810e7a1f444d88c1b245e317486b89af17b2202cb538a9f0692597c54596a99e9a240ab53d15720355a7e16a969ead4b249c269569f8c7a48243e88e81136226bc39e873f18ba2f645a48c972c4d19ce16a87990d7613a4ad792090fa226c44db89af18ba2dcc5ec8c972d0619cc7408ca12d3e1c7c567922f21ae20f4b5180eb168d5a8e7aa935eacbf4f2413e965f163d5a863a6826506a64c941ce46738fa226bc5a489b7185202140448a4b035a13dc3398e80ad3f1f444db8b732d0618f44d88c5d192e26bc5a48bd91942589eb13880aad3b0c74b2fc31b01ba597ab4dc5d514f159f60fb8710a4131e6435d920914f62bcc6a6967d28d15a668578809045208cc0d3569782b2198428f8beb01f63512b3ec5cb247326bc5ec89b1183613a4ad7883d2cf21c7c3c7874b0e9a20246c98349025e0e7491c8634ab5f1c4c05695d6ab4f2b1c1ec85a7250548263cc86bb081e1dccad389e9147629d454195af14f2175c3e7859f136226dc4d789b9183648bc5b98bd912c234ec68e870f162e210c5a28927241156be53a87cf09d228ec31e85cb136226bc62e8bd91bd2575c41e96792ce21c7c0fb964b1011569e3e795a72b5d5976269860cab5f51b44dc89612b5e59749de49d18caa2742ad7c08b010e292c529859f0c19569e6a686bb09d218f42e58799136226dc62e8c291bd2569caeb967d2b5e20f49e496790f1e1d2c3a6905d2d1f04bc6ae568382fa1cfc8b3568188f6198aad7d65d2b5d59f616a879b216557deb2595f6acf313a441e96710e2a1572b38c06502624c6a977d3c904f60d44977831b2cbf079403255d78e261164adbc5b5092156be4d8922f135e2f644db8b731a3a317486b8c972b5e26bc5ec88090e3e312452584e9162e2d140758f55107a15748e795d6ab5f292c31e89b716e626c462e8c97100a4474ac4522f98363174386922f2351569e31e89b716e626c462e8c9718521afc3b9962d2b5e2a645678fbb05a2569c76890d90cce1cf423c83d12b6d56bead7965d935e2f644d88c5d21ae592c624863d2bc626dc5b98d1d192e306c5f395e8ac9718f44d88c5d2bc626bc5ec89b716e6347464b8c1b17ce201433a84a32bd158b651f82d122ed56be4d78bd9136e2dcc68e89b118ba30a46308c1b09d218f42e5840f15163af452582d11da2288c91886670dde2a7cad7871f107a53142ae824f239e4c6c0d393c5072205e495755d780ca116424855b588f21fda67bc33319ed1e6635d8ed90f3229f4ada962d2bae26bc5ec8afb15da201c39f8ca11412296c4d88c5118ba306c86b8de91be62b8c77c9647968e58d62d1870d0fed37ce28185411be537a61e38de904b558b653e8aed1db258b2049c20f012558b63e789af17b22b244d78b4905aa296c5048ca11016201c39f9627a72213dc29f962580da472447782770699587669d859f1df2082c9c987faab6b1e645768ed90d76575c4d889af17b256d2aebcd4d14f956d657d85cb14fa56d462e8ac92bc626dc5b98d1d21ae306c5f38a0914b6575cafbcc492bd32c5c8f08b44abaf2b2462e90d718362f9caeb91e18b5247843fd55e387b21c3433155d79592282452d88050cea43e41ec85a706191e663cc8a7b2bae579caf18af2abcf26c46a655e3940a295c62e8c1b1aea1da467c8d4902be11dc07f903d2bc3346491b8806abaf15446a689b115e6281452b8c5d183625f46ba876919f23524102847701fe014468c89232b7e48dc5c755bf893e48923ccc7990aa2) (ReplayFast.packedGroup 6 0x162428b87ab2275512e05686730b96002435883092896473c0328e9716de4f1406e87b909ea1f3c4d889b7135e31745f38c1b16e62f6464b8bdd133a252c4d589ad1d4648bc68e8c4b2bd12f760f68bdd10f1512e31e867303ca09a459d90d2a74f195c0b3828928954c6e32b8ff70021434e9d090d312ed44ee4ef90d3844231c40aa81671c662682184c0ad061219ce27395d686130c240de81bf25c1097619f826904b90c2613e834104ba01948e780dd1d2e2dbc9e283210f6a07b40188bfc84bb07940b68220801309743c880090d761544582830902a2172c33995b32c7d0c26004830915562c1412e87870f2a1e443778a8115e2298c50886bb081e1dcc38a8f550e2603ac869931b15ce030c89d8125274e3ef456653a78c7a34ec2cf94b1295227044e58b4517b2258449486091942134a98dcaab15022bc409893a722770d146ae50d3ac7e172cb3c430980122c14540855121a6054433985030611434e004825d0f221c547aa871321a64e1c89d50d38d762bc45408b0521a603ac377863d14c62844566931b15ce34eca5894a9138e27045a28ddd17b25a0c6508b16a637473c89d527b84fa0d04a2650d381ba03ac377863d14c628442e594cf159a434c57385d71a7652c4a5489c7168a3774b418b16a1a703748e7931b021653da12ec0090d761544582825d02a2434c33943098aa205442e58af115f21ccc31e82eb2b420c220a8caf115f21ccc5318a112082201c6ef81508ce72c1457c86f915022bc43398aab24f64e9e54b960b1bed49ee2e58a1114c62bc457c87330c7a0b5cae68973290a0542756c97f171d19ce2e58af115022be4399863d05d60c2497d82d72b990c2657c8af114c625cc4e98151284a449c25188ae84bb002458280ad15021aec3398a9702c23ab428190d304ba2aac061832b04e615042d9927b0a5a275405088d10551097635d80090ce62a0454b8ead21a640f42868b0515e218f45318a11081e4e9c9d08ae7061227544e98e9d1836097486b8f4d2462014448283db0752232c13883512d390c4e1418503062647a49f7874b0e9a448ca23c0e32382533a9f7cfc9134e19549f7431386ca0d8c891845f0e960c4c37453a7815a37ca869c5cb286258fa756c0090ce62a5c5828af10c7a2a045318a110d762b3475690d315ce52c4a5493a7127a3774b4184f70a7e41ec8e44fc98cae0a247e453a7938e27547a692cd99424bdc40350d38ce61aec0048af11d5a2b3454b8b050c7a2a0427b927b13aa3a7486b95e321a549ee405927b01da2aaa869ca9714c628444ea89d31d3a41ec60d825d19ee434a93dc4e92b5e4e84403880b0e3e0d24a629679259a5a7413283dd24f53ab6756963ea3d30a2c9d34ead8b962a5c5828a8109d256bc41e96792ce21c7c3a5874d1d5a448c555812f065603b498485892a893ab6a7c8eac8ce7002458280ad15e218f45408a6314221aeca23903d1be62b9c8f48aab2ade19cc4ea89d31d3a377460d90d72d06455cb2395d38e7a0fec33a4673a792202c1a4827b05ae3f0c4f582b7026652e403d8672aadf37ccb1f51e9a07a09f41a0965f29f2117c3a591e92add52de84083daa88f00245828af115021aec56695d3288e2aaca5b8ae72952298c508840f0ee636e4650863d15ce52c42cf8a631422201c405873f2d4e271c4e58e9d12c2589aa5bc0090d76574cb1f54a9a1ae1c3ca54544784fa0ce4b1f94472cbe2c7c18d8459296e038c0f58655225e004aa23cae7159a2c145318a110ee60d24a2355d389d220f4af385e50bc2448c3a695d2abcf13a4ad793c9107a59c4b3c826b0e961d34b479122a9f30d941b19122a96f39ec07289a6a9631c34af194a9962634ea9e3cc5d21ae2d1a43ad387278d1e660f194ea8ce7066416040098d761e64339903d00121c543c887931eaa4e1c43a8fbd018652a489d8aa4a9531aec7de80c3270e1bbc31e913b150e3b44538513b81ba0cf4a7c4fbda70e140ca2080b1295121d62a086390212467a004c8750d761e64339903d2d36002453d8fbd01862a4455282d10fa226bc5ec83089f7b2bcc5708a0514ae02b4af38c1b05aa1f4474089af1372314438f8bd912c23be440583492cbe2a94105827b05ae4f242c489eb1f863ef490440098d761e64339903d10ea02b4b4d8009150629e489d80c314e2481e9d08351296d0c26403880b0e3e0d24184513b947627a43e789b1136e26bc6288ef9245e2dcc5ec8d1d19422d1c0fb8b71a8820192004c7730d761e64339903d10ea02b4b4d80091a9a030c81e89b1136e26bc6308c2917b258b4403880b0e3e0d245b88309296226dc5b996831362317464b9206861340f49d0969d06123ab459387bb05164f1c37284611f092dc65478aa302c20b449d0969d061209c45b8922c80131f3c9e486bf136226dc4d789b918ba2dcc5ec8961192e5a0c650880b0692597cb588a6715d22ab487e827b05ae00244a289eb1f8605540928065174644ecb3e56b1935e2f644058ca1137225844d88c5d245e435cb5891bd240f26c462e90d7245e26bc5ec8ca118a2481ab58c3492cbe294c551901b01d60b5c0048065143e083c0b58b3b13515abe7a68b46ad533a8c5a3569f8b124e1c3fd81e5064a32a2b4dc0ad1be61aea43ac6bb0f3219cc81e85cb286221d4a34503d8e26116427283e30b72)) (q (ReplayFast.packedGroup 6 0x38cc3e789b1135e31747fb8207108a0a34139815b290a2324836847b13061c42422cacf157e2bcc31e8e330f9e26c462e8ff7040e26dc5b988db17ce0f5c5568a67142a1afc3b98551108a2ba42eb83071fca39f483043078f5e226409b813922ce201439f8307060221a407890ea908b2b3c55f8af30c7a38cc1038a67142a1afc3b986731b96019423d80eb20c11e2e2819387299e15f422c869d2459020e3e781110b864f942e580090d62066c4d889b7135e306c5b98bd901061e2c42285892c8a579c4d78bd9136e2dcc4d88c1b194a195c44f85d722ae167c2d18ac7149627e45458d1d2d51227e4d88c1b15c22b14529889f04e63a8cb258e8a908b1fec3fb820910891e2e9f280ad0b9619cc8e780650f1a172ca25812d825a434a041c5c30222172c004878b0106575caf3c50b0b0215f406d93c2abaf1ac414689b127ca066c2ea889ea1a7195c89790d30021227e62e8ae1156a28045628a53135218f491783d7026a34145d2870f02ca226444f95319cfa21aa6adc9b118362a7454f8aa32c8a2a9405e8d5b0ff5020e00486b10b861e2c4d88c1b0b121fec19285d517ce31745708ab5158a18f41eb82e301062e92039c15500e54f9600c865527c9356e38689b117ce2a7454f89f114860f5c28f80fb27251e2e05685cb0ce6473c032878b0f1b142ca98478b8b96473c74b80ad0ce60194358944b1ab61e2c3c68f689ab7195c89786b12c0604b6096854d1ab5512e4d78bd9136e2dcc4d88c1b17ce31744d6898f1342252c47883d70c7a48bc68e85df1a2246a410395e8a1a71d34b014003907a000a7d9c2072bed38f6134805f02da512c2c48e3d05c620f400182bd272a02d22e1c1110b96170c98d90d328d936fe32a8461078a36fc7d950d38b9604442e1931b015a002435890d32add267674b826900be02b44ce9545255a48b2ab7c5031a5d434e2e581110b864c6c0fb80090b12434c3e789b1136e26bc60d8b7317b221163fd87f70e1a51342eb88451c760cbc5488a3f13da5922422c9f1108951365518e3b151d21165438a43108a2a92869c58902da1f3c4d88c1b1c7a37f42c4850304d202b435890d30caa11841e2912f08154c6e28180630b66302474b96392a064daa2e1c1110b964c6ca3680090f9e26bc4d88c1b09f63a5c02f85c3289a2674285858101c238c47b6544d8cae078c84f912f0e9a0044a02944c8b8713ec74b800904d2018c0b6956f0a1616040708f6d03be170aab7d0d3194a195c0f1827f2899434e0b68e3d2a8a434aa7bd06d13054c6e98d811100121f3ca7b805f0b9626bcab7850b0b0258a407095eaaadf172c74b805f107a267432b909f225e1e343a68635025e00424cec99d00ea258c4c7827301ce18f446484f50b0155160b381e3044153de2e5944b82da017c03182e327924d6cb1982bd1eda02d298dc11100121ac42c4931b290a33b4a255485957e2b3c54c945b87ae1f3c4d88be72b35512e2c482690b961fec41e83252896195423091bb225e4cac1ce812f0025512e2c4826928b604bc3149395298a512c3a5874d0021516e1348589107a1fec1928e92a72b04bc31493952989512e4b18e3b13394c6e676931aa74f195423089c4a63700243588dcb02da09a471e931b044219540ef912f26b6004a6e5cabf159e0f5c6e5531b82da09a42e58e3d0442078c0ef90d30a164c6c2c3845f001e4d6e41e812f00054c6e14080950575434e01780311acd04462e580090d62044437787151eaa21d406e87cf1362317460d8ff70dde1fdc3fc8589064a53da7fbcaf3157e2b3c5eec3d72351296606e91cf29ee042c31a448b88b239ea088c5cb1cf200240888503091621d40f28a5915e61f3c4d88c1b17ba16245b78cd90afa263c071845f26352f7603187fb064a302c6388167131d29662e5887503ca4e9c2e5887504ba07940fb8e7914b20cec6384a5993522674478894b1356175c3e789b1136e26bc60d922f16e62f64422cf4d2c91122e28185cb1cf216cc6048b6f278a03742d9850304ba02b433980b326d504465ee946900121ac42e58bdd0f9e26c462e8be71836434c4d78bd91cf2122c08893c5108a07b452c4ca5935a167c4d448458f7a1ee437386eb0e3e15ec4048349064504463e789b716e618f44d88c5d192e26bc5ec8c1b17ce172c73c8ca503da296408885c908b2161c072899d135a26a44d0894b1356175c7198d1d1d46056c4224a598a1651b44ce89ad14b226a2088c11101ba3fdc9a2c28b013d32962e58e79194a172422c8e7b0dd61ee42c380e51fef26744d689a914b226aa652c0dd0226516a245c0090d62172c5ee87cf136231745f38c1b21a639e46528b6f278a1ee47fb81ed09153fde89d84590dd539e632a8461225e3fdc1dd4ca5801209b431e80090d62172c5ee87cf136231745f38c1b21a626bc5ec82e312ee0ce473c81ed268a11649ad850b19494d6e4d0802f006254147195345867209f49ad80649cf309f489d831b08b20d2473c86e8a27709f49a28064a1a713ec134825d1d2e434c55b8ac715e61a2c54883d70a2e1fec28f829f20e1434e0f280630c7a434a5eec0ad0b960024358867328961f3c89d91cf00ca3a5c5b793c501ba263c3dc8bdca2772b1c55b8af307ae07941348b3b22762dbc9d3898ea89b061cb08513b83ca2cec3e789b117ce) (q (ReplayFast.packedGroup 6 0x43f43c9894515d241ac388430983d2020c00486b10612295c5028ab7158e2a943e789b1135e26e460d8bd912c23f6c403880b069208dc3c9868b15c24af43fd47938ce61b0a184c1e9051a020c31e83091cb61e4c3e789b1135e26e46288c5d183648bc5ec8961192e202c8de8899158a2a7c45acfdb2d4d2266405922f1836317431e8d050e1e58744298aa28f27020c3c9800890a7406c422c5a9223d0c2631e828d0106002435883090f2719cc659880b06921b0e13682e3107a4f241cc467389ce56ba184cab1148e27d43e78ab5136226bc4dc8c512962306c5ec89612c3907a600480830d6207a455b8ac707ae1f3c4d78bd910160d24b2f8713015a19cc345928283d300240f489770c7a09f471981550672214a0f4c00901061ac43e78ab1148e18f43b989b1136e26bc4dc8c5d16e62f644b08de91a3a328440583492cbe19cc08cd4992c4e2ad2041c0090d62020c55e811915f207a41848acc8b871d9c5898ea286275734a83430995e21ccc5828abd1ed2541a0f4caf115f21ccc582812d8df24aaa08cc083160a172c00481190a0604b454b8313155609cc1849387299e3a5c2be80cb08b2117c03280d701b6448c4d3874d04c607a47c990d306921bbc8d543098b960c22189c5cb10ea1c54189412d8232140c2e580090d6204b49c38e970afa576c22c8b70825b020c00485cb023204b4184c715263658fa096c25d10e904660418b0515e218f400486b1157a2b341eb8119025a2a5c1848ea30e1e559a184caab04e618f41849099138d0c26555827306560f5c31e87fb0b4e0c24333896512de232446b851105510c265318cf71422346445a888504e60cac35f863d0aa2056c83688cb11ba0c1e06881d8825b020c08c8aab159a2c1400486b1157a2bc45318a110b96066c2a8828d060e2b9c2e180830aa200240cd8a1114c62bc43588abd160a2b3408c8aab051a0c1c57385cb06124f94096430787ae18f4a58859f017a1c3c3c986c3138e270474e89311bba2284183479387ae18f44ea89d31d3a24c46ee88db060f2e941838516825b02b48e7812c8613020c08c8b052c7e07dc1468aab00121ac455e8acd07ae2bc431e8a631422172c0cd85511c7a271c4e08e9d126237744508d59174a0c1c28b88cb0b5209dc44e4307913204dc8b384a7060d04660418acd160a00243588abd15e2298c50885cb06122a5c59c8ae70232170e3c887930e2a170a08cc84502312ce61eb863d0bae52c42cf80bd19961c3c4e38e9d12622ce2665c63d1d4633dc68c88430e7e29644b989d3199529661eb8c5d17ce2ce208cce79015a19cc8e78065278a2dbc06e87b9134e21e40f690d3023258dc37348459cf20024134833b03091e3628f851701523512184c083159a2c1400486b1157a2bc42e5825d06121bbc3c887931eaa02f452c8ae68613002404185cb061258fa12ec71504b91b0e2eb91572d4e346469b8808830b07946389545134d04b63398065025a1e344d3408381063b6400486b1033615440c28a6715e62bec55f95210f9e26c44db89af12fa2dcc5ec8d5f1afe449c11984a321120fc4439891b05fa1b4c09e8180830b211404180090f9e140c76c85cb0d6226c460d81850dde1e543fb85890d861c6c241857c8d8726c46b38f691d1511f6549832b154d06164d88c5d1bd2306c3588551030a1b0c23e8d5b0df259544d88c5d0df24ad460d8d49135e2f644be87332b92449c36682ef1485356e4d88c1b154e3f6c6ad447da70e26c4358944100ca3da413695970a06172c358847d02d24dcc4d146c38d6226c462e8185135e2f644be8c1b18a215440fb82691ace356c37c8d751a9205541928221039a1b349a188050d85356e4d78bd9136e2dcc4d88c1b14b628245768aa7152648bc68e8d5b1362306c71d922f1412296c630850d0bf244ac1698f449acf26c40b68f6908fb2ae457689b716e600f41fb8c8b02f2359a0c2c9af17b226dc5b989b11836140c2e58f6914b628245768ab9245e34746e59387299e2dbc2be942d01ba038c4d1806508fa11440088263030a3ecc5498ea31ab626dc5b994c51fef1c7c61f4fb382d200f46b34dcb93623da46e58e8a9ed3306c62e85030b961be4ad092b50e661ce452b9347156d3a2e4d78bd9136e2dcc4d88c6115da2ae49178d1d1d15356e6ad85d72d5d3a2e5498a0914b607dc0cd82d30bbe0fdc439884319160bf468c833324b206026e5c33f17bb05b4b17489f996e3fda422c0831db2002435887cf136226dc4d7889f18ba2dcc5ec8a1514ce2bcc57d8abf159e3fdc6af8d7f224e38cc1eb8d430dfa211244fcbdd113d356e5708ae31402294cae44bdd936231745ee86f9256a341452395c9156d2f764d88c5d2bc626bc5ec89b716e6306c5f38a5b14122bb455c8d1d1c663ecc682489f958e2b2452589f92b912116119813721f242247f48e7c822301e4232408381061c4c7aa87150f261e4437781110b960024358819b108a140c9c394cf0afa040c88d922c908b03ac2e583eb0b861f3c4d88c5d183621147fb87f710ae5912422c7cf1362317495a89af17b226dc5b98c1b108a356c3fc87f7065a526444f8ae117ba2b1244fc5d70b3e168c5638a4b2c91170e8e78f68825b1ac409640838b8602b408886bf0b960024358819b0ee61e2c0418a1515e62afc5678aad0c7a) (ReplayFast.packedGroup 6 0x36926e5ceb902d64b9a6d2c0632cb212dca62821d25bd359e0ee831a8f27473c13685b71eaa55143c9800316e246ec9ca80309ab738c482e4d4582c20b44634884a9a6f2e2cac34ccb802644fa65bd3a106a60e72634cc5d18c241cc4a04bc5802a02d25b8c2e302da0702532cdd12b71261e273957a9307515c5b2494594960f5c50b460d814e2a4a0a8caa304e62a3a08cc5d51569020e04580870c1900262a88083023200240a88b048013046404180090d6215445328ed9128a295c5028ab715da1f3c4d889af18ba306c5ec8d59037e33e46a480ff2bc1251631583f70f9e26dc4d78b7317b2227e645880b112f05e436ec349141d18ae4fa8a4715721ccc403904129e506fe3878da3037708143fc4185996e341208cc08300121ac40dd8a1114c62bc455e8b050c7a396c0df8ae702322aac0c289d513a63a7449e8ddd183635648b28fdb22ae4bda0c2c3f70c7a396c5318a1110160d240c289731a6d09a62c4938703ee09a44ea89d313b224f46ee8c1b12c24594b3487fa84d318f472d880b030a256c8278607024e406a035c28500d5061662e8c1b1ab222d208cc1bb037e00243588b0515e218f408c85030c5627544e98e9d1bba306c6f48c971a5e16249c387fb0e2a09a419281848c5706fc0dd81190a06020c00486b1100e202c38f83490c56039414591c1130518ae7e4850327de269c38a8f5508c24e1c8e341bf80121ac40dd8abd01062c14578863d14c6284408c850d0aa217e433983f7037e2aac5b889d513a63a74468893d1bba306c46d8de91ab2322c61f81790e3e3f6c4c38cfb152e564c3d7912b1e8a03cc166956b178906fe00486b103762af4578811907ee16cc28196290ce6020c31e889f0c5627546ee8c8b187e325c0bc871f050653e47e4825d1a420b044d387b3037e47a498b8eff0dba5492315c5b30c5506ee65989450376046404180090d62201c4058237112e1f3c4d889b71372306c4898b7312c2332c6a28af3154a2b848ab8fdb209e3b2c060c6c9018231a26a2c9b118ba140c31e8de91a5d332e8de8c1b100e202c11b8ccb10160d241fb8d37991605e45074ccb940a2bcc6d28ae0912f020c40588070e3e00241a4889696e3202c1a488070e3e225a4c3c5b30a0614ac91680b11eaa019490482692a49251665989450232020c004898715e618f43e789b1136e31745b98de9192e201c405871f06923f244d580e5051647049c38b70992f140c2308dbf01ba16ec2c24987928a0464281808300121ac4403880b0e3e0d243e789b11836261c44f8b718d6255ba59cc84322a9261e9c387152d3d260e9c3889f1a5d251608c8083001232cc35885030b66227c339862b900e202c38f83490c56097246ec08b010a0fdc20e489f84b6446c8e38f548377020c00486b1157e06ec44f8cb315122a7455b8a4713ea1afc65088dc913f1ac454e8ab7148e27d4658895d138e27547ed8ca110160d243c98ab522ae5a9c2d1820a837700243588abf156e046404181bb1512227c55a87cf136226bc60d922f17b23a8c7a689f5148e4b3244fc673240d214e9d0969c8c5709b441e93a1073a18ac09896a284bb140c29541bb8a061ac412e938703761c4c3398317815a34ba0ddd3872cbe44ec0328317288249ec12d41198d7e020c00486b10aa204645088a6315e22af45828acd0c7a396c0dd8a9703d224ec429489785ba09b43588673107a0e7c1cc8131025e0194b51803d043613840e0818b1a0d214e5668eb1157907a61eb863d18ba306c5d295e31d4633dc0ad8d1910ce3374836844b10920fc444b41bb960a2b343588abd0376214c566863d15561ac455e8e5b18ba306caf18fdb03d2298c508880b06925a9c3c98ae683771ac455e81bb10a724ec75841bb8d622af431e83d718ba198c37781bb03d3562c4ea41bb900e202c38f834903764fba08cc6bf01060024358877303d2251408c86bf128a18f44298a15157e2b3c44f8aad153238cc10382730f9e056ca4289b108f62504a7b871090a718f435f89831cb6214c52589f9153e2a2c46ec7cf04e60cac4d889af1836318446d922f17b238ec7ed880b21fa406c45b80fd01e60aa40ad81d890a718f472d83d71c661f3c01189b1136e26bc62e8be7183648bc4898bd91a0a285c405870f11ba214c543498393ea291c54e8ab115121f3c4d889af183648bc5ec8fdb19ee50ba4a2ca57140a2adc5638af315221f3c4d889b7135e31745f38c1b12262f647518cf7100e202c11b83091a32262c3a084a509364d22184cd590f5633d208cc6bf0d621dcc31e8119142a299c55f8acf113e2a641eb8e3302c6056ca42847b0e22260c4c3906d2a61046631e86b10ee60c243e789b1136e26bc4dc8c5118ba306c9178b7317b2258464b8d1d194246f408c8945158a2a2c77c96a8928b2f649178c1b17ce317431e83d71c66341410388dd2c3a2a3a08cc11915610c2635886730f9e26c44db89af12262dcc5ec8d1d1942201c40583090e3e25dc1a48c5d192e48bc60d8be70c7a0f5c7198d05142e081c37788dd04da4e8441e94c519520e7427081eb2659237667b815b1a3241b446488998532146a184cab11512291c4fa8c1b245e3a8c67b8b4683d31afc04180090d621dcc0f4830914ce2bcc55f8acf113e2ab431e8e5b1c661f3c10389af13722f644b0880b0692)))) (q (q (ReplayFast.packedGroup 6 0x277c9168cef016240f47aa8dbf279201947c2826b0f31122e5758aaf160e2b442cf87cf0f26307a0edcaf50c7a17842f284e927da122c16a81db0faa1e2e4d88c5d1bd237ca0edcaf5143229ac2a88ad12c7a1f5431e89b1136e26bc4dc8c5d18362dcc5a490d72bc646a444a83d10ffe0cbc85641858d76103c0048a851612023c2e58af50c7a2c1c50c8a6b030a2bac0ed850d0f162a6c0b082d11da21f44386870f136226bc62e8b490cce42047208f288f172bac17585cb15ea18f450c8a6b051a09f419c8f570f9e0b5494189b1136e314462e8c1b16e637a486b95970bea12d425e878b1f423be44e187f70b46487a3c5cc97172e26920edc2eb011e002457a863d160e2b442cf87cf1362317460d8de919f22bf43c58a9b05a2076a3c5c7cf136e2dcc13e83391eae1e2c2bb80dd01ca3d546df90d313491e2e19c8c8e830b002435d8b09011e2c1c2f085e5107a13a49f6848b150a2bd40c28a9b05a22f3c6fb448b84ca1bbc7d0874d298906162f085e527da0d4c13e833905ae51e2047c00915ea18f45838b09030a2abc047850318161f3c4d889af18ba306c6f4848b1536215c71d86ef1f4216243c58d311339122e0048af50c7a2c1c2458c0b0d621f3c4d88c5d1bd226dc5b98c1b011e140c5848d3f9a5e0b8c281863d0b1216ec9c38cf90686581c57e8dbf27a9302e004848b011e14340c28aaf16122bd431e8b070d762a14061840f14b21f3c16a89b118ba37a486b922d016233bc81e93c9181533be5758b091836455c4be8b07143229ac7d08afd2906270c3fb85a310ce240471283db0da20ea4179894098173d5489f4a598012030c2818b0915ea18f458385890b764e1c13583430f9e26c44db8c5d18362dcc6f48cf90fee2bf43778dbf13be1e644d249df85ae287a245c08f001206145578b09160e20f4ad986bb1582122c54d827315ea18f450c8a6b05a61f544d88c5d18c225046ac938d137e2ea468c898782b63552245c83d2b6616cc281848b27920d142738635025e261c00b95db2b2d261e0738c08891720f4171826d0b664d6c0018399026209ec1ac9607056e4fb4032950308a2160a047c009030a2abc5848af50c7a2c1c568848b15d6167c3e789b117ce306c71d87fb011e2a6a245c009030a2c24583848b155e2a6c139832b16ea2b42245c0090aa22c240c28aaf0916277c3588a59130e4f2252cc2e304da1ac441e800926b60e641ac93ed09c255ea4efcad115ea18f45838a1914d62a1416a963d0faa26c44db89af137231745f3894116e62d24af190d704ee2254a2f8d8d07a234fa44ac63d128209dc62e95e30b52346466e9209167e1da444a448b80122b440c28aaf15ea18f4583858909162a6c1398d45150a1ac4a2d8ac0891716240048ad1030a2abc5848af50c7a2c1c24587cf13622f9c60d87fb011f0c943c986b105c6023a3c9caeb15a22c1c3e789b11836455c57a863d18ba578c50c8a6b065a34643fb8be7150a5a5c68883d1167e09dc27b920a89170024568818515ea18f42da91cf2792122c35882e302da2b0415e803d07ae02843c9963d2999122e8e7826b0b6a4f2441e858900122b4457a863d160e1aec54284e91aba189401d82d50faa26c44db8c5d17ce2dcc6f4843507da19d416b871f298a36340509378830b00245848af50c7a496454d89df09163e8457e9477030a1ac456885030afa10fc52c8ac116122bf42e18fa105d618f45838a1914d62baca4183d50f9e368c4d8815b183625f4ad08f4d0da21cdc9864a599582170c57a863d160e286453585510bf2340c16989b11386317460d83331ab244ac67c448b96de43e474b93a1134a1c4c245418596122c1c7d0818528ed277e0048b09160e16244ef8ad1270e16e4677833b0e2a079473c8c71181646ac4d281672b3e0c824efc58900122c2458389df0b12002492c82eb16122bd431e8b07212e2bac3e789b1136e317460d8b731bd233e457e81db06a2323c5938571020e03946df927283b72c1c3e789b1183633e431e8c5d2bc626dc5b98c29135e2a6c50c8a6b1d46296456086b1150a51ec0b083d121b2076a92cc2eb00122c2457a863d160e2864535828d04fa0ce492c928321f23e8457e92cd0d6250c45428aeb05aa1f3c4e189b11b46317460d820529e233e423b85a5243d4b3657a863d160e1aec17187e705694a0e57a863d0b1216ec9c387cf136226dc62e8c1b16e637a467c8afd192e3d540f291ab0641496619c828d05d600245848af50c7a2c1c50c8a6b15a2496487c8fa115fa33a462e8c1b2bc6199467c8d4924f708142d4921ea4b300245848b070b121f3c4d88c1b19f2496457e408f9582023c719525986720d449778c8f164e123c0728e791349425e2c48b09212e33ba904c3d10a1e250413b8b3ea38f0f4479f51ab8ae60394aff89a4a27f140c2be845919b23a5c05692090f1e1b8491695970d3a53ac4d2513b827242420c2c6b1030a2b0287ccb6f1d2e26940f68289164e0c8408e80dd1eaa434a677cfa119dd425e2db91cf1eaa425c0f28e790e961d3463893ed134a038c875c2890641425e0f28e79213e31c44d2507387f6210a835c0dd0b0a12d47d950418242425a7d9d4f906393e4e121831c9ed309cc4644e8b89ee18f474e893d1bba3e3c5d78d5f07a23ff271ec2650e9a4c926d2c2d704f6) (ReplayFast.packedGroup 6 0x2dcc731871f1cf2209c1ab92088f1f44fc004883315f6143476c877310061f3c4d88c5d1bd2296435d840f28ae0d5ca2d8339163e26cc1ce87950f1e1e7413588271c663ef42bc8490a8b72bb43e789b118ba29f486b89af169226dc5b98c291412296c549948b05a205847688e4121b21c345a28051131a24141ed83a9074a2ebc3a18674a8af29f46308afb154e5104a25cc77152551061688a2294b30024419913f1db22b8c3e789b118ba37a44db8b7315f62bb43588ab907ee398c6ac867b0e3e05e49a48a9314b20d5c84b4a5998362bec5048a5b154e3d3452c534984da140c6979387007a2dc252cc8db18c2306c2a88ea3109e21ac44588bd05a629625adca5711ba291a186caed15c62b2455c8b5b07ee0f5c9a485fb061950c61b3937f8f920a0c9bf522799f21da46a486f91aea009423b832501fe081418d8d19039a337436692270da1336e2b78cdaa85f0fe4424542da98e2beaa13c7c916bd4e9667c8acf157e0f5c9d253ef95622a2427b8f68a7ab2a9454e949319f54f2e38f87571b26004400780131cc626829cac36f1b23573c0098d90a4d71f2499b87c9104249ac3ab937386de41729adc57d223634ba9a3cd5512814cb628a8666a63704c431a530d86be425a977d2ef20b94bde281927d2a3e48b2977d36121e24b366768856a53b0da47e48076a5071f2483b525987aa2cda908d565241110c6aea84310a55482628185812a0614ca296c54f0a5946ae2f18cc0860b19542308304a27f570400450f980be5102869c0af013d3ef67de8064a18b0d9cb2f50ad8f6e0ada84bc7c9104539e61b085ed104d274628489d0912b13dc345859f2c8a294c44a4e3386ae209c2b78b1e9b9b2dcc734872d22ce089c3be4dbf887e242c6cbccb112fd3576afa922c9a8b4894490c921118934fe27b89de9a63431c2974cefa18e506264bc2271f8d307e88a84ef09621b925ffc2d3150d27ae0f28c7093bf3b7481249bb81ca01e2363cddd1abd106610d82170381096e9e5890a837f13bc21a400980121ad420786b729ea06fc5358a1915ea2c0c584863d0e06096c57586c715360b4c6818d971362058c62e878b0831225e4e288748f17306c3fc829525391b1e5758b0316121c0c57a863d143229aca7a840f05c65a543e794211362055462e8c1b11b210645579157229e2f543fc85a3064a219c15a890127aa0e8c1ed425b801253d43e785f9001206fc5818b090e062bd431e8a1914d615444d88c5d0832305412d8a9b02c61b1a12dc1bf16122bd40048b031362317460a84190bf21c0c31e8a1914d615441468c1b0ff21fdc10280ff08ee096c89546c798361fe43fb8333052a11dc908912a84b7306c3fc87f7040a16a490f92091a3106fe12d800929ea1adc0df86c70f9e26c44d7878b18362f644b8870315c22a44a348807147a1fdc7a68ea30e62168c76546c7801253d43e780090d6e0b8ca7a825b037e26c44d78c1b17b21e2c4b8870314ae281457086c7101628f43fb87f90692168c19288b513d62a944d98bfe8f1726bc5ec89b716e62bcca368729112d06fe52f8a0d16022bbc57294670c7a1f3c4d889b7135e314460d922f16e62f6477c81bf2ba65922363caf315c21c0c2eb87cf17aa26c44db85fb0b46169460d8e690f0a1dec3fc822b04023b2a12ec97115c9096e00494f50d6a1adc3c586c704b61f3c5488af315de1c0c5028a570bf215444d889af18362f643fb87f91d46215c403918d1016162419280ff154a1c7c398872f06923f244dd850d0a8244ac233969d04ba0a2c1ef8dcc84b70024a7a87cf00121adc171878b0d6a53d45798aef0e061b1c4d889af18362f643fb87f9100e0c9407f87310e5e26ec6f9827b04b60f8cb03871c9377281452b95a71d962c5c80781be8d8f2bcc57785f9081e066c2a887cf0bbe1c0c5028a57136226dc4d78c1b1cd22f643fb87f901fe26ec3988843118225344ef850d0b56013c36349df8bbe295c5028703136e39a44d78bd91362306c3fb87f913761cc4421892717ce2b1cad395e909a243124ddc0ff0efa1dec100917d08e626ea3c5c00929ea1adc3c589df0f9e2c0439489b7135e2dcc5ec88979102225c4064c0b86b24ff24efc00929ea1f3c004878b160226dc5b9853d1921255602889550b592676284850b276d1e2e00494f50d6a26743e7863d0f15267600494f5133a1f3c4d889b7135e2dcc5ec8b491a3a202c6508971141a297c31e949b0a7e58944a0499d801253d43e78009011e25c452f94f5136226dc4d78be7183648bc5b98bd91a3a26744d78bd91362306c31e8809037e592a4cec971141a297c31e873d037e57a23c9c1ed02a5122e084810b056d06162da84e30c5d023e5658971159d002604785cb00122bd431e8b07143229ac2a88b09030a1ac4560848b15d61f3c4d889b7135e314462e8be71836236c5b98b491bd21e4c568899d155e3be44ef8a9b04e63a8c8aa8885295a2f0c0688b3f027a538a52cc27306562ea40ad830693bf140c69f499d960e2bd431e87cf136e2dcca5681790f330b741a882c08f27167c1eb8e330ff6147c0aa832501420a7ca138a9a891700240c2808f0bc2179471893ec83b70b4c54d418580122c240478af50c7a2c1c35d8a85081e061455781db0186122c286850314b21f3c16a89b1136e31745b98de921ae)) (q (ReplayFast.packedGroup 6 0x12dcb2c4d45892a074c6a28254a7971f249d2c36d10514e3e03e801708b6039c2c3535588ee5a0295dc63d15211dae03e807b0ed547a62d98fbc9f3b20d495d4f678ebe3d9a747d1cf26aa15f2727c6451ed13486a0287c91a4132c6408800889e713cc204959c924319147ce48639486487a40bc45f138920463e491e884b7117c512416782ce33040044167801220d40b3830d0d6e066c2a888111db2534412d8b0115e62ab457d8acf0f9e1c844d889b718ba25f47348dcd294a350c36586cd0ef61df424a922503a2248412a425b861a20440b38e8f00121f2443190650ed601ec38f825b0a12593a12dd4d1196225fc4e387f70b12525412d942c90230c3474786b70012393c38f8761102e20443e789b1136e31745b9938f15e6417431e91670cea37a40bc83ed13a248729c7c30d1d1e059c0048e4f0ec220443e789b716e626c460d88170e3e1adc6df93a51d2e4e3c9e5543da3721fda9e5c00f0022477c65287f6a74b13ec2c487610e3e26c44db8c1b16e61fdc37793e5271e477a1d5c3ab074a19d29c7d38f22cd477e007801123bd4d26102921e9c9f3a3c00493491c9d4dce1719538a6930c3474780090f92218a97bc69d05c60d0cb034dbf95de59bc5d048638d6e4bdc0044167861a1ad40b38717015a37cc18681671db2140c35a886316022bcc57d8721269236fc2be534995d22bec58094d10a1a103c2a885892af21f3c4d889b712fa39a4365877b211612547128b9b2449218e18681671d1e4d243b5807b10c54d2618681670e2e02b4a6886b700124d241b088290f6e1f3c4d88c1b29fa1fdc192858919b248b408b90c705c60e5c0de82b4a6930c340b38863a9a2218c90852f7a5ee20a20b3ce8f061a1adc004816715e618f43e789b1136e31745b98de90dc24d2474b93730e3e1d84408916720ba4e3e0bc921ca6e7140c2be845919b23a5c41487b7242248b4afe869d043a594486353498dc22bcc3e789b716e6140c9c382671c9e1c7c3b0881122ce41740bc938f243a087c1088b3aa43b0b74a0282c29c9f393c370c35f26e5059e004830d0d6e3a3c97b85031c9e1d844089349274a3a5c66c921d01c2035c22c86d70dc201d4032816704ce08841c4806aa74b393c3b09349270e099c2c485030f9e26c460d87fb064a4e3e16e8397022e0b142c3846128094d26009800f0022006c5ea858924214bde1af836107020df4009800f1b26341c008802f003618f4a8294209d1f0c3435b800906ba01f43e482dd105201ac25b950d0b0e543c0838e8f1a414bbe030848f2cb1489e5678d0b153147a61ae8828a3b71d5c1af8826a3570dbc891513f86d601d4897c50b23d104062c08635022e0404ae75113a2263362892c1172a05425e2408586a00743c419593609f7b3364916811d2a053d3e19c93f29c270a2c66d4d5b98ba306c4be92268f3b117c3ce955f1641225e22f8896861b0c340048d5b23b61e5476d4d5b86ba002244acec12ac91e767aa912e88631f241b7836d266e448a186c009106646ac004879d06ae10c43e789b912c226bc5a489b716e626c44be8c1b18ba44fc76c8551061a225469585cb0bd617b48de8d5b0f2a41726add2271aea1da467c827104fa3af428788c89a5720cc660489586ae20cc3588977274a1a2ca4c8eb11e9e310a186c7cf137225844d78b49136e2dcc48989b117ce31744198ed90ee62bb452d8a0915922bec571942d2cb60c34af184f70a320f5c3588baf14fa435c66085cb0c0e384c301479d886200243e789b1135e44fc76c85510f3a22545568acf09ee23241398a5998ee2a6244ac7cf1362306c4d78b49136e2dcc62e89b910661be46ba876919f2352495a964508ee0c94102832f065622545258a8b00a2241452c86bb081e0f6c84085cb19812966419826d05c60d741cc479d98362f9c62e8a5b14122b2457d8ae3285a596c55395e309ee1fdc1e8915724161c3c13b8b368f2b1d5c92e478f8e3e4972218c78f001220cc28184310bc616cc60495b30afa446c3ca835701c6209c3ab8755279641747de89728f2b002441987cf136226dc3ce8b7315e62afc3ca8c42886333a40048d5b06ae34ac35d878f1066140c89f8ed918ba37a48018a83198217ac2f6905d1dc61edc66d843114b21bbc19c8ed11531400e60d8c5d00120d5c175850310661be46ba876919f2352495a858908ee03fc19282051f7a17ac2f68a592aae004c00891251296058490f4fbdab421c7c4134d5b99d244fc0048d2b0d76103c3c7850d1db231746ad8af3155a2a0c8018c771506299c50a8c6118ba50f454c8fbb05a23b44139938f0df6250448084ff07b5356e0048833227e3b6462e8de918361e3c37c8cf91a921e742c483250bd617b452c8c7725dd2966004883306be099452c4d2b8f1e00244198503227e3b6435887cf136226dc62e8c1b16e637a46958d5b06ae3ef45798abf18861c7c84b4fbd99f238ce2c48d2e9a57140c69793490b1205e467c8af31a562afa6adc00910661ac43e789b716e61e3c7198af3157e310c38f8e79198217ac6ad4e33801220cc89f8ed90f9e26c462e8de9183609b43c786f919f235242c483250f3a17ac2f692ef06be296697b93f28f3b306c67c85890a0656843cac71f1cf248223c7c0091066140c89f8aed0f1e178c2d995b30afa2ae488d87cf136e) (q (ReplayFast.packedGroup 6 0x2abc3568ac10d5e2a14568963d0ce6450c54d41e9825a059c63386af0d5a07a45568a1514ce2afc541863d1a8a1e6ca3683f723d22a647dd82731b9e13fc1fb8037059e4b4c4b288a9119a24346fb81ab209226fc20e84751c9935160f48acf02ce18f43568abf155a04b435784f70ce62a647dd8273224907a60b386ad025a07a43cd850318ce1abc6a290931539351631e8167025a07a43cd86af0ee646144f88a4314e22a8c6a2873f23d22a1c90985d507ee18f401b82cf25a625944e088a91ab2435c7a68b43035d47a62818894a30b059c09681e90f36140c63386af2127030c44ac7c5062507a609681e91129405609681670d5e19ce3e282db0626142c2849015149107a631e81670d5a19cc35f86af0aa2424c4f88a4314e22a7ca498a9d07ee2eac8c28a8703d247a28c2c2e52792439a849c63d02ce1ab433986af212623b45398ab127de2a244b289c1119a09cc19581611c764cb415448ed8c7a1abc1fb853907ae13dc5d588ed14de09cc8d28d2491db13dc1eb863d13f6243c4868c5d17ce3b745d388ed1ab2371451f96830b524f1a8a1c27302c244964648965174914e631e89f9149629d45458ebd04e60cac1678eb5119a14e496950e787ae213413888c912ca24b45d280730a3521361eb82b7056a02840aa884ca1270b943e283131d72142c2849015a55e3ab60a18030912b059c41c8167025a319c35786ad112a030c0b386ad0a9236aa603c3f7180d225654f8a9d1546591444a4e8b8d5a15245e44da584f65662189c2db0be60bce13d92e6825b059c41c812d02ce1abc1798313154a2b8457a8aed15e6030c17287c504f6571c4e9926319050c4e179812d02ce3b6435786ad06262ab45848a1514ce2afc5418ae92a4251b41fb8c3f22c62dcc466890d13ae00dc407841b0d920d2487e83d51856424c54c431385e604b40b38ed90d5e1ab41898afd0ce20b9413d95c712e62e7e63594ac8c5730fcae689728627059c35686af05e63b642a8862b06262a9c57185d51cb617541fb8a7d14b628245cf92d307aa25944e090d7116a455c6418d1913aa3774b418842862715440b386ad05e60c4c315c1190c550c4e39981670d5e04b41798ed91a8a1ccc06182e50625351661f8b7313ae58ea5b6c7c50e6609ecae6897313a6357c89381790692450a44ac5d516c918465f38d4485e704b40b386af0d5a0bcc3cd8ed90c222bb45638ab715e60f5c37c84f70f8a0b7c80a916a8f37140c2d98c090a862db4892852e8c233b643088aad16122bec5678abf2a42310c27b89731dba1e1e6158a988c230b7c3e28ed90c2229cc55c8ac1156213dc80a86f905be1f14464916d12ca25cc6fb8d5f151205e4a8a461185be1f1476c8611187e25cc62e878709ee40544a0478785be1f145648d7502aa292475e46118f8a3b6487384f707ae30ac162948d04e24612179c1670d5a225475682df0f0e3b643cd81670d5a04b444a8ead0c221c7c3c384e100fa0d242fc855105e62bec50a8a67159e2afc62184f707ae25cc9888be70df61bf46a2c5171a8a146a179c1670d5a3b643578e8b14e62ae45608ab1153a1be427b8da50b1249ac4b28b69171623244e486cd05e61ffa935c6f91aea37dc0aa8eb915113ab676c87c506b20d6c023936120ba0044007801321e226b44d089a304e613dc1eb86f922d5225635685b318123ef408e88948c231e1c0b3808105be3b6435686110f372a945768ac7156e2bcc37c84f707ae45ac67f827104e60284a9c8a908c2304b43c3816701023b643568611155a2c2457d8acf157e548462184f712e63b7462e8a990f362e92308c78702ce0b7c04083491db21abc35686111d162ae4560880913a6573497d4e8b9db230fc4b98b7318ba275c404949107ae3e626d2c6f9148e27d431a81312cb23a2c21f8eac8c23059c04084e100fa3b6435786ad21ce13dc93583d70c22162431a813106fe0194a628da50dde52348b58cff16d227247d382970ff13e9e9a18a9a8c230f5c7d38e190f361842935cab90e662b028f4c90f13f5439e564873315a11e1e03e80610b6a1144b2c412d82ce20ac3e09007266e20843ab8787015a04b42818fbd0b7216ec9ca412d82ce20ac3e088210eae1c7c99b90070d5a49ac1b794af27f6364c00789a1134604b44d64f05a3d2209a6a2c0fd12a934861fb90e6996309cc873416782ce2aac578830d0012154435b86b5033632c4690876b160a51dc3da8503159a35142c4859f15ce20d498488250262515a6a2cb0515f22bfc72b8f051a893486004816719621d7c3b0912306c20c3435b947b1d2e3482a3dc167061a2bfc5828703155632c438f8af10c7a298c50885890fee271c4e48ddd28f62a5ca418acd2132373433a948584ee4722a41caf1061a2bfc38185890fee271c74e8c1502aa16e475c547b861a2bfc38187f715e2271c74e8c1502b61c0c3fb89c71bba2724578863d14c628446e69588a8ef2c1457f8af90de21c84555819b0aa256844cb877d049e35142c485810afa10fc5c7897f13023a744e48c1528023cf40aa82e3064a0af4a818361022e0e5a6a2caff15f21c84378877d0ef62c14ab68e5708e2271c4e48e9d130230544908b9503fe351259ac0a9166946ae1af91aaa47b167c91e4e4f95de526c57b8e4f1529517e25b8464a8b701842325457a0ca) (ReplayFast.packedGroup 6 0x2bd40c2816704221acc17383e1156e2bb4ade84cf2b9a45e2108c0bd15e604b45778af502ce06141088aed2b7a0b94ae689d31ad906161f581848fbf025c05a4185817a2b1c0c28a91017a2bd405e8af3154a04b45778a57140a059c3818857138e3a7449885570d662adc1eb90a70cc6058c27b932f19ea16a476f418582ce02f4552812d15de2bd4579818515da56f43798ac714ae281476c87df0d660b9c55b95cd07ae265c4e996931a8e1bd43bd80ff065a131480d88088fbf059c05e812d15de2bd40c28aed0fbe2bcc3798ac715c234ec4e08bd91ad9061609680bd02ce06143f04895a01e198a3f0caf31b7e27045ec862b95ea328ca65462581862a1a310c39b07420d641374269a1c230fa05ec167025a18ac05e82690d6610ac72694be885716cc6f9842b23f6302408b921084d30fac0b380bd025a09a45808abf161218f41fb8c9112e6430462e8ae91bd21b8a134c167017a04b435c82e1033618ac31e8e150102102c2c4938703ee09a438189711a8e2e8450c8a9b15822bac1e589c91af6133c7348dcd02b61e14693910a84d32c0c5068a5f1576519c1348ae488171f142818cd9242224e41ad80d701c2446c95082c4817b02f41f5ce4d02cd02f631285f902ce1f84359812d0aa202f46728e8c817b18943f0812d0c4202f420591ce817b18940b387e10d66188474783eb017918960b387e10d6604b4312484186b20b12310ce9702ce1acc09686210c4a0b843e2883b133a3a3cb1484ed18160402312c841112a5264a4a8b6d15a22bac31e8a448813593458140bd881202f215fcacb252e2aea05ec0bd025a059c3ef86b305c21f142db85b5239e20ec1338bc9007a2674312941f07420e7c20c835b057e061c6c887bf271e19623efd18b0d7102f60968167017a1acc3ef40bda9a24b3c05e8f969ebf2c043948b089d1b28545338b01159e2afc58487290c21188614282872d0d102e3dc87bd0a161424b43818703c65842204c1670fc20b843e286b30b1218ac0969093239e16dc41d82670fde1884312803d133a02e4a0f839f0742102c1a4835b043e10642048e471ed605e415f8f5f2d0e1efc04f871f0c76032c33b897318ba2f9c46d92271c2a529c746509382ce1acc2c4812d1081307e247871c9083210444aca4d159d21065b68b0315a24cbc56047e182ce0b7c09686b902ce1f143ef854722011f7e315812d297d19ce03a807900ee36421f0c16705ce1acc281812d0ce6446caed80ad0afa0f8438e852926f119ce0b386b305ce140c09690f90816419cb43827f0be651cc3ef852b0b724f22205c9d1271e102a157c2e51d4d06fe0198079037d0ab6ade872115f9084609686b90a06059c10880ad07c60f7c38e821f043a37f4b43827f0be61f8496f4211825a059c35c85450a061b8c2958531007616e49c380af055a1ecc3db87e1055e0ad496f8211183e510c375843508be1032157c21d02d6510cb4342ad8a0614c4057852b270e1b8c2f996870caa3e048dd846128860ab41578587043226cc1cb462b84f6059c3e286730a0604b431587bf10821c5c05690f9112a19640a68bb2912b4e3c9fd8c2a908309ec3e285030be622547c086b32bb621043f18531015e47f2420c7c52126401a315c27b05b61f1428191250e2e02b43158545277614ac29885b929724b9a315d1250e2e02b4371862b28c51b8e28185b30a8614aa315ced905b61b8c4208b0315821c84315512584f60b6c3e285030be622547c086b32bb65a1c833d597015e4e1c0b68d40a0cb0044a8c49dd93ba2b123bcc7790ce92c965d98c2b02f20d24aae8b40817b4b3c4b8808f157602f4572479b87ae2b02339c12d02ce15443cd85f90ce628545338b01159e2c943e0882d10421c7c3089065157d2c960968b0114ce28542fc81670aa22c24394861120ce2afa308c4f707ae398c98889730e0e1c1430846738f3604b43398717015a2c9489250658a8e36aa592c1670f822c9441688210ed641945c484b1096e450c173827b133a1efcabb857ca2871ae42a393aaa24b19cc0968167224a1acc672cce512e2023c55d83d725fd33965688ac107ae3392892c79b02ce04b435c90678a8e1f148fb4185a0ce04b40b381850d7119ce3cd81670ce61f04592882d212720843af836f20222eca339c12d02ce19cc3cd906785ce1f1413d899d0be61efc32a96871d1e3ae49b9816d01560192747c06100c611642da8e8f2cb119ce33981669c2b52ec55741858a8e20ec17291f7030a1ecc3db967127920ad40b5820f043a085459d86e70dd60e641d096870496117c097800e8f3704b40b3879b1c9a4052526cae909ee18f45808a67142a2afc1eb83f7099e419cb308e150ba6243c4868c5d174e2e943318e63040e293280acb01161251b4394880713aa377463588808f37059c096879b1a9e39364178cc09a9f2c0c568963d15d61c0c2cf87f7138e3a7449882db182a14646a2c1551a9d1e6e096816716da1acc3cd884096db200c04789712cda2aeca338b6490830b6c4b88b6d15ed1e6e40187c5112a0b6c28585092d0e29240f4c143255d04b60b386af025a319c0f48aa51082140c3cd9092908307a45799015154a2a44195827302ce1ab455b8ac707ae1abc4208a7a83d304b40b38c670d5e07a46a285030f3622543384d4582ce04b463381e90c7a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x274c4b98a63142220f413284e91e161ea438f874d0dde203c57c87ff0d9a169c2d481d12ba6406a3efc08f15e218f49d5808f98421f7c0478ead0c7a2a92756c5e30bc2179431e8d9315ea3ab471885569d5b364c41d826505be0d6476c8e3d073d36f65a98a7e90830ba435987f28c57151c17087f2811f30843ef85e30bc2172c0478af3158e13dc552827311ea2fe4315853923322ada315caa506562bd413988c913823b744e98a57140a2bbc42b89df0ff633dc86a880b08f61cbc80d408f98421f7c2f085e50b96023c54f936123162a741fb93d304e21f1416f8840811f09cc61087df0bc6172c146808f0c5613dc47a88f71d62462c55f45398d5a14e2315c5e3051a18ac04745398a8e13a4443803b2385023e5678ad1011e36f401e85390d5e10ae174842b110d36f641d86ad1a7d32d641b86ad09d232d23efc7df0c7a2b1c5528ead15e534263d58b0920562c02520c83905d209b47b285f502423cc24eec7a71b7a1e823efcc210b961f7c5708ac7140a2a9427b827313ba2bd476e88cb11ea256c4e989c717f24eec345820b15e527765638a4115491f7e61089dd29061f7c6848aaea7f71f149fd4d09954613dcb228d088fbf520c4ee94730b9613dc3ef947915ca4e5457547df9ebe1f7aa41c9dd28e63aae0478ad093bb17b42f5947313ba520c5549361105e1f041af88230ec22a9c55696450de63aac6855483a8e617ac2f689dd148317b42f5882f0f822904370947b9046404416f82c0948313dc139832b0f62235ca3c8ccb16a638c453c49dd905e1f0454f940906be208c38f8761159209cc4fc8ac515962b3c1958a410de62774aa781d5138e272474e88cb1302355449088fd1c4a198aa39d47329262a7c551964528f62abc684cd09125a2f6446487c505be320c1389262a8f717ac2f6945726c151ce146947328ed51e627b9014a8ef20e497480c2a8e717ac2f6945705be518e1ae9656a8af1f041af9442a813003c0099408a88720aca12c7571045507e007801300222682a04c01113594fee3598c22a7df20ac9744217842e1e929ecc4ff07f2373a610c10315e218f40818aab04e62bc4582832b159a13dc4a0893b117e2dcc46488cd125a029c6928d0b05520f642d48c20a78f20443b09122886310c441253ab959a4eac55553bb8152168428c53ab95ce13dc80a8b04a72b1ca44ef5385815214629bcc70702c62e8a964c4f925911e2e011878aa35f1bcc8d7534f8a064d3a96bd14f25ad4d9640194ca9ecf03847b353598f8a59d2987d30f02e9421e1459086a6af17e400352ff82424bfa156c7730559366e3e58d9aa6a31d643e0882d1042178c32785e71046048463990cf1b1e090c37694c909064d62105d00504154b2601092c89f0f30d47c350a9894e42a295ed00525793c6e3dd8f1a9f734ad47dc50a5a3024292835c33d20d54d3eafc852a885720f4215534581ca4d12996c7c905953bf695a8efc837f00bc0df4f679ece586a987c9b5261d14ee2ef853a81db200c0764bab87f62eaa431c9f110c52c3e0448b0ea10f1eec843532586a651e2318c2890c61391e0098e46a613194ca4f52ff80f6502230fc61f264948fe41c923e84630a341184f958c923e528efc01323bd38f630f8e3c8f3b17ac3ce521d86b6487297dc35329552c76a868b1ca5bf01e4aa6505380c6414a967c5292ced4abe0909562a5431914a12491984e6246294ec76125393e762f48f9c96e3099c5b842ad8cda0ab2945c7cb2d0949ae13994e2a37746ec74b5227824256c2912c27f28e540be27c902ea3fb1f249ec51fb85ba507a6b0c7c91ac1476e2819364a3a71f1c9a7490985a224227dac6571f69461641991daa2f311acadf51438972101a892c7c52775442e03f9356a1c311ac912430f861e58aa860c27d26a10ede1db928a80a7087c0295093968a346458b8f95167d4056139859f23a638ea610cbaf14c628440ad8163168a346459f83f90cf6308433a4f958e5a05fc33b4f6b8e562c5a721c6f11c853ce63d48f6309d53bb61eb8a9c9dbf1f0441787ec9d5b59bc86d4e8d82aa0af270ad32b1baa1baa081c103017a33626f4c83b1a7f151c8134ce585b60f3266cc83b05412db63e28c12948b1ea43d387150ee1279627b899d859e2792315c0a7065609cc27b88c9125a27044668d2510ae1984154453995622b441fb8538885709b40e481cb02864e140ba83a1043a3ce2081ce4d05be040c215825d95d22b8412e8aea8857040c2158aa515de2bcc563966f1b7e1c0c4e389c1139624c449e8bd912c218ac548827315ea2814a3484f7247a14fc8558f94899329143d58eae8857040c21584c9155a2b3c7af8a990c7a1f7e584946d1a7d1326081842b1c2a13245688b0315361c0c31e827324791326047859f1c2a25c42ea8a952c1a441c49789c68857040c80a81031a9e023c4b88a0d14be1f1413d8db924c6532a17fc27b0a1614249578ead1dd9040e16f87c5017a0bfa05ac095020602d2205c4c9168d0fae31e83d703090afe15f8aee87c31bc4549421181862a920c2d1a50a2d059e4ea8ddd18d619da096c21d26f21f7c15a40bd87d604b405e8af315ea06145778aa502ce1c0c1f08ae104222a442ab88570d66272c55b896128d23784170858908150f862d986e30856446ca9b4211817a2bcc0968aef0e06) (ReplayFast.packedGroup 6 0x5594a854b1b84f200b43e1950d273a440c2b8c405163509e601687b90ca2194c93a4261a10e00b489793c504c2006414482790d521a9ca8584072aca557418d82450ed909e6144802d0f86557c3b68245064615c4a324261a78a00b4897908709f653442c487c3273a0eec28480132ad6098435486a72a163e5c3fb89c1139609e45ec89612a720f5c5628acb254647c2130d4d10f8655e41f684012a164fd47cb8cf9138209845ec9538aad709f45c84261938e3a740ba826104f235d41eb8ebc84c30ba40c6826103854f16843802d225e1f0ca7988ed2b1200743539586a10f00b43e18b6f278a421cac5959d2ad555967cb94d1064a0ce4a6589c104f22f64a9c83d7158a2b2c6b68ac8aa732ad455d8d6d157112b625d8f252742124425884ad0d294f165b7802d0f721944329864f2aca54e4354954ca10f00b484385090f862dbc9e2956b92224e729fad57715914f168438b6f005a53ccab68509005a1f0ca7f8033144e55ac9fa508796de00b43e1857d0b02038c9e295492ae2421ca32939caaef2b8c7978afaaae3023ca1b83bd067655dc18d959f0e2e34f29e2c58101c62dbc01687c31d2e4f1419d8b27006200cc51380770d3655aeab8956aab5f23b47b055a7a14e2ae2acec07f00fa14242b5857cab332b445608a9b133a2a12ac5cb6f0eb63a5c7e48078a4eb54e48819131006600bc93a5589a25e53cc00e8013002200cc9fa5587802655aaabcc69b0d2a09243b655778f861aa40c6869aaadb3f243ae8010a7eb4fd452e556b880e29743ae80112812507c665905d0036167c9975565805a193c32986510f722dbc2be95592a7200cc88a92d0aac71c8c5644fd39fa62baaaafc69703260524ae59388aabb1f0c8678a5d0292572aaabd5ab005955365b7857d2ab200cc0179115086d55161708f6eaa73194c328863b1b3e269400d89a9135a26843918e42aa6f1a6c8088694aa6312dc259869489771a5c25d869aaa4b214ca8fc0630b6a4f12a8cc6450d99545622a849098e33e4c638828900ed22ce14588b2805b51e43e6947300590dfe27085e10f4e09ac1bf91cf0c69526641b826b239e18d42be8391293110ae357803d08554c16a9093049e3b3c74405550f8f6e1ecc0f58efeaa0f25b45fc8dc493cb2b3c55f8a9913ca2a0aa82d6ad283e50244f290f0a5ab20dc9744539843a05d2081c7b525aa1602047cb6f03ce0774a1b8076805b023c08185e10bca00b429c54f9954a2abc5548971155914e629c8a86a9ef00f40e554f39ce6038c897887900e939ce03d807d1ce553c61ab8824a9d72e84b06532995222a6c9948a98a93f09941ac949ea9c7018402f871c9c1f383c3fb54d99412296c5a3448185d220e435787ec877701f403d80e300ea0eec0f8848106f5098e131818b03913e4e7c9832080bb2b3c02e8a9915062afc3d7899ca99b1be454954cb8ff61fe437c942ca03f0a2480f54c9887610e424284ee9b7f36fc57954bf95ca2ad48bd8ae2a9772ecc6398c2aa95f0b848ec52858b0e4a142c04177843605daa56c21f16f952ae01882c6a93f0e7c1cc810b026552663da87eca06f40dc3fd54919d5609745778af32cde1c0c6c68c851a7552361a88c2aa9171754af24b558b3e17544058b551b19520e0538a88a8f31f340b394738f8a509616f8c38a757328c641539596de50dc4d14bd789ee2f5a745cc210022534c7455331812605c410d8c709d573aac5634b7d8e3a307c5be513f8bda44fa94ed31713493b966838ee4a48347040f851998f8a454e14182c2a19725848f84f8b87ee3e2a85ec36b104916862d0902b824e181a798c3a50ccd369e3e282831b4d37466e8914a9d5b0dac7454c2198420a2c07292409d17038c43c807b0bda44fc739c461077530863b081eb253a195423086ec9483260c1fd9054930718f461f867521160fe41ed48ed89f6307a3f0c7c505060b1485e82ca8fbf202c40383490e3e3f22308c6551ce500b6172883b0f8a464413d80470586186c01696568a73040c2f18a9b15162a4451f89ed0bc217e42a88539152a432c4b8861123162a2229cca91107614e454c8a8911da0a820b3c16715e218f40b387df160e2aacb1f8acd15e22c1427b8bab15ce298c508859f12e2260c6dc880710161cfc42189270fc2256c8f894b109a51f865f38c1b1fca22d23efc1670fbe31dc54b4431906610c499b8edb23565092218c8330861059e3ef81030b96059c3d587ad0fc22904563868b15e6308457a920b1a9f274c651880a98431f042f585ed105e364c1af88230ec23b62520c7df0c7a059a3f0d2bb02cf040c0b38a9118423a2c3f0416794823ab474581030b96353c5848f5f02ce201a6a7ceab04ba353c4b88a0d14be36e465193649d1720e474582a09d5b040c610c5eb0bda20bc3e082e506ba536461096569483040c2e58a87151e290454a8ead15361ca440389d513b22584545915315313ab60818a8714822a545458a8f09ee1f042f585ed105e4cc4878882320221d845498ead15162a64464859f1382395a756c27125c5290675680c30d5e2902756c5eb0bda515c8784c218492208a3efcc21011e2b345788aab0fbe18f42f1800904e62bc484c897f138e3ab2758c90b1a86111a756c5e3160e17942f0912309ee172c5828ead272a2bfa756c32b09ee3b7449d8eb1157a)) (q (ReplayFast.packedGroup 6 0x133c71c91b70ef545363e0835d05be33c262fc6a118bd44be41785ed06c2401a867c75d2585096e3ad825a9f2f101ca9b4f85831e0b849b84f5b8e464cbc55c4f27aa620ef4a9b4e558f861aa40c782e126a61a6c5c482c0910700b444180ac9c874f8c50e4e178a1211848f94d3d8eba1bb2018c033006201dc45286990c9e1db24f7c5870afa041c9c740b9805a1f0c05c89ef0bda41ba62fc74f271127be05c802d0f8620bc1ab906f03e617ac77249eb8032004420387651d2926a632982890022534c3b2955e93430da40f947db8eca01dc2008f7a8c6318fc721461786d2474a2bdc1970d3102e601680b90c9e194c32887bb0f860d4416f928b2956039424344ad848222ca05cc02d01720f76350831190720a82130c07b00ea0a2c24340b9817209840718121062221e4937951686ff385c403431181720984090802d135201ec03e876d0f86006414493c523c6557a187c20d03e1098605c802d04c20c44284850b061e3e1472a85f4861f15dc28487bd005a1f0c2f0883b061e18c461286a729fe5414775833901260c82188c261017200b42bd83111caa0042188c02d017209841bf83dd0af61a9c3e183111996363ca04905d0026003ca0f871f0b3e477c00d83e7899e39ba188c57b0d5212d425e8f61102e1bb47938b7d06a20a0c16f83110fb50f763e18a290be90dfe016956b0f86178418786a90d4e15eca82430f8bc20eeca9b956d0bc20f741bf4261817200b43e182610d521a9c18787bd0a12142c2bb939d0c6251c42f081491f2e0c82187c02d134200b41308717015a1a9c35480b90f860c3c1f3939d01ca542cab28c8e87cf15c42fa430f805a0984354956b02e61c5c35380b90f861784aa483531a7a0c3c9ce8407095a22ca187d1cf005a1f0c05c85e12a920d4c41d956b04c21c5c05694d10d4e1aa42e58c5f077a161406e80650922185c30e89eb061e1fbc1ce82cd07ce093c4f794a318e358f4acc4c5f86a612b41e283718af211541bd4261817200b43e18a292a920eec13083710f7a5a421b8c02d134200b43e180b914520eecaa4826111660dc4a9b80330bea0ef441d8c5f073a186c3f54c5f805a1f0c9d085b5229a1612514c4b9097a1a524d2d49b0a7d220e2468c5e8c631f0c00881e706460eec12586a729bd15ee00e875d03d61bb42bc8461295a31c2256c241048a433a243d24106450f763ae81eb0dda22cc230803286ff17941ee800f11490dc611f823b0d2d098612082450d2d02e601687c304c202e43dc86510ca6193c1b886a1106e1fac2a3848111760dfc58d807700ea54121bfc0790ea20dfc897437184c200b405c864f0ca619443dd87b90f8620ec61283711636367c03b8075003626ac478894b134a26b44c2876d241e13dc9c495a10d4e265c4e9941f2ca63b5c404932f0cde1bd411483798b522d1a1b8c07901ca2dbc99885b71dd64b0205cc261005a1f0c05c83710d4220dc3a884e12a6252643d34371805a098405c848725f600647ad837114521c5c1a8837887cf543454a437986f2220c9d0857a86f34c1c8e7437190760a2400c802d0f8612ec3f687eb028605242a383e70e2e12b41b8837904420c848e780dd11060192256c4bb028654c431891cf0959220e22888828af70a2418d831d03c203742bd888300c940ee01d903a9eb73d6c97d550d9596526ca35ca7f133a2aea9fad56315954c560b08a72a5f702e4a869516a10f342c56844879caa117c3ad88172a1a473c2be40b984c200b43e180b90d4220dc24380190fd6151c2038d98890f00b43e180b90d42121c728438783ca1c5437340b984c200b405c9087003220ec61293150d4e101c9e2801128764bec0bb8386a78b0a2400c801500f60d543b6955ca62b1f0cabc87eb0a8e101a1c3c289028605148678387063549e66ba95a6a10f02e44d4c02d0f8626a4aab49eb972200b2429cabb0e462ae205cc02d017251ac42949a185125192429d4f32ad902e6175802d0f86421c35486a7017214242858a27003626ac478894b134a26b44c289a10e3e1c0c1eb932f0b52169c4298349101227544e989d71d3a306c73490850ff23b5c90f48538a12142c03a94ff0f7a214c031950502e23baa05cc02d210e1a9c35482610f86547c8f5956b017227ac84b875d2a0927ae5b789eb001e014c00e5097944e118451240b9a3d6017c016956b0171421e130802d0f86121ca8f91eb2ad6017c84380b99ce601d405c9344a10f0eec89788a508c2004c3ae8a249637039458d8b6e84c30d441304e5588be39527adc28928ca00b272ac75b172d334620283c49637425c72a49a98a12142c9ce44878a12142c45243bbaa6e31cc5c48696870f092c3b642798d965614404426184c244bc01686a10f860e1c13c875109761a54202819500f10e1e32886531b3e26944d489ad006200cc4d5859f0baa1a6438f931484f300b435087c3107209e41448cd10022038c18e87ed070e048a13cc839225e00b435087c304f22294284848709f60eeca9b8013080209943a989dc914b00c4019869a890f15f42c080e32a6e0ef40194279a25e53ccac487471eaa363c51380dd29fe2292130c02d225e09e43e1908709f6098403e807f2b5e2c6c24384bb0d521a9c1378f9724f23d6a3edc7db0731121e00c8b9d1e4a06249d084871f2e49d620192d09f2f) (q (ReplayFast.packedGroup 6 0xfdc8b18cfb082e1eac33d87c902f2068416587752ce506869a788570ff2413c8ab8a95065a133c6b1841d03423caa772c7cf137225844d78b49136e2dcc4d88c1b154627c45548a87209e0fdc8b18cfb1786445c6f3c72b0f5643548494a6d8f9e26e44b089b712262ba455f8b0107ee133c536841c895741bc2f183170bda17ac2e583b50a062adc5708aef1b26379c2678223184216243e78aa5136226dc6288af31836244c77c85a3229e34bc1e3841707e63b2a242d11b07ca1ba424284aa9cf305e46454ced8bda17ac4f5cc210db71f247724571841a1e8a255c2390f450ed61da857125110ed683784ab062e0ed43e4843089571b6c4f585b927923e0c18b8571017a4e1c2dd85890a063ef48c2883304d63ce4377821d2aa212ac38f87551b220d841cc82cd0faa26c44db8c1b16e61fdcb3344ab90661e9c4ee8e79095647ca36dc5711a5627ac18b8f830b121b6ca738ced2ac13e0e83783170ae227ac9c385b91f0616247dec39529cd3e0e1ab830d106609ac41388250eaa1edc27594e90f51388e67c8aec93d7140c2b8857d13d657bc4084e0b84be52b22b8c5e30bd615c483783170bda0c347c18571062e41bc18685e30bd6388c9c385ed0b9620cc1358ec11c162772711ce2320de178c28193e31a5d3e5e3e78b772351388e2b885e30bda17ac18b906f061a388c7c1d1231d831d5c419826513b9388e3e485710bda17ac2e5831710660d5c77188231c17364ca0f871f1c45348e144801103ce534c18d4a1f95220cac57943b595f22bfc58286f3076927ae837956e8ae341bc2f185cb253241bc18b8ed90bc615c4ab747919362306ca7e46858bda17ac99880110cb115c61e394d11a460ed655e8af915ce2bfc5308af086fb2a647688a82862f140c1be83170b66178c6048b211d2e3c5c08e840718e6391218bc37d062e140c1da8f172376576c78b8fbd0a5b1d643e38f170c9e4e1c40b93b507cf0d846c743b586fa1d6432783170f8e41bc2f585ed228628841f3852d076a3e5a296c7590c9e14b423084071c8a31cc120800d0f221b9a296c64f1a7a3e0c121800c87cf1f1c2f585ed13d60df432787591442450c18b906f0a060f9c203801708c2412c84b43e78f8e461ca9b437d8a5a0c5c3e3850306fa16cc2be911b1f7a382a1bec6850a5a0c5c3e3906f0a06478c2c4837d260e576c7608f7b0e3e1d3ca6f8c0d0ae10df68f1858906fa1c7c3a783e68ae353443e789b1136e306c734945128a50f9e83794d107cd0df68f193870b121a1429683170f8e208441987c710520d24410906f0a061c5c9da836106ee0df41c085712712419c50f91f300f2194ca984a1f802a287c9c750678e2e419ca98863b0f76194cb0381f504420554a968aff1af62c12833c7170a06161c8f980cb002a419c0fa822102aa489ca96cf272a4733b4a28535ba0de140c9ad54498ca2194c03a43e7aa461f3c1f346858a5a1f1c766906f0d0a16242d994d128921c7ca6f87cf2a4726c44db8c1b1cd21fdca29cb0115d2359455f54498a5a2042919c7f71e4f51245804685a0de14b418b85030afa16048f18f27106a1a12908cb0112162bea8f1c5030a5a15f488d906f1a5d1a1635e87c723c62084412867f023a003c3424f2780f64842296d4530e9e17b42f592332a1a4e221dac5030ca23c9c7bd95f5076a14b2919d45320de1f1c2f585ed13d648cc2c4950d1db64cc4007905d134633b467c550d9066474aa29d06f0bc6172c94c906f0bc60c5c281947b27c74b3ca96534fa8a62a8a94cc58929a24a6455e8ae715fe479c58252998f9e26c460d87f716022ba46f38abea4df1bc494c87cea467178c18b906f0a9e4d3a913d5431609450e3e385eb0bda363a7f6c0af27c50c5e18b94468ae319442b88012862f450c7f687c70a0617ac2f689eb062e4e1c2b692271dca384e1b48e1300ed489e3a78651244e4cc47b881dd04be1e4412680ad0d1a0f1218bc7c70bda17ac2f191431fda1d3c8378503062e363c9378d2e862f41bc2818ee30f220c5a7f6cfed288d1a162b5843f0f8e1a144f581890ec648ca342c7c70d0a268c513871f1b2d3fb62f5914320de1af4a869523015a49bc94d8fed266154363e385ed0bd63b9483785e30a060da4697837ba70e16e42b781dd06f5450e8a194478c2e1f1ca13836705061d8ca238ee49b2f448c82e8d97171d537ea6883e7957a2b9c57f83e7160952b627587a2a9332be437c8b04a28717b42f587c71dca1d940cb91430d2d51ee83785e32add519657c8ae31bce2ae27cbc5eb0bda3e5aa2dc18d0d314f8e13e8315067e083c19051438d3219448a153c58e9e2e1a92fc36d24bd4e761429464a71f07d4a8d53538a06556a998c5eb0bda004a983c3b52bb5225e281889693773a7460a48978bd61d7c22f88970b0e19544dd5303801e004c01752fb8e423c1a971d5c712e54b0e2a28c4ea583446c374911b26061bb2956c5030a6657d405983c328b549be98180aca4834ab418f47eb8a8a1acc3f551e38bd631f28e9c35f03e541be417906f0bd63302837d06f23c61eec897882f0f82003c1af882320224b8a837d12f105e1f0428191d30bd641bc41084b723e5478e3e091e30a060a143df51e38f82452c89787c10a06474c2f5807908b641bc8f94e1b9c3630fa8e9d12f105e1f041ae947aa36f) (ReplayFast.packedGroup 6 0x4e84691437b81361d94080871f0b96103c286855106f62e5e76c834f0f9e58044d889b708ee306c5b9879d0cea0e941ed88fd19ba15bc24e90e08adf25f460d94d10d965824908437b8136091440f922d218e490204dc5ed0bd6026c2c4837b2662003c6ea437b86f6026c2b78503172e0a048694c05a9a23012705c7c906da430ca434b97813606841bd94d1270e16240808b97078e0f7c967807704fe05ac15c82cd0fae26c4602cc5d18361fdca524b978136088c1bd94d1270e07dc2b685890b9604042818b970f9e26c44db89b918ba306c7348b7312c21fdc67691bd15f63c9c5808a1515d252943908b410c0e2cf43be8127033a3caa5cbc7c7062e2e5c93387be86f7026c2f585890bda172c0808c05002a005c0078e13081e14341a787c729a20db4143819705860b3416e837a980b026c2c485ed0bd630149988dd58022333eaba905c980b026c38b85890b960404207906f0a0614340d08c0507be02b403b834f191b1f1c18b8cce980b16242e5840f0a1a4fe41a787c7062e44f4532c7c714c90d3ea6887cf1362306c3fb8aad153209cc1a74b97862e0dc25b1c9b1136e306c5b987f727fd0dee3ea89b118361fdc7f341a186d20dea04dc5ed0bd6172c080840f0a0614340d0809b2662332c007801126c2006c4d188f10de218fc3e789b1135e26e462e897d1692258433183c721022cf41ed88fd120e48b4afa843f0da21b2c49081d50e4a355460249878c7e261c7b4409b98ee026a5b0c3bd1f492cf623b84710c052996355818d0fb6194c34b49ef86da4ff2473caad1ed22a621d4c63f15f50d3e76c8afb16022ba41a784cd07511e762b88af286e310041e2409b8a060dc432c83c72832026cb0086b78c761c6476c4659802e0054281922d012e1adc32c8b628d6f1f1c92f43a9a9a21f3cb0089b11372009460d894112c20ea48de83db11fa240435b945129fa4d3c2d28867065a0cc454346b79e4e2cf454c4371834204042818371078e0f7c96780770a5e108c98484ed9db258021b8c5eb02020dc427781a120de140c91695f5255a11941de91351c620ed635b803b086d0dc603083e3016506862f685eb0db631dc0d0434f96022bcc390926e862f1944329807683431f240d08503062e299408085eb0bda4e84691807707be53840594317834204041f1806300c2140c532929e83430da42f685eb02021f1c7a48317069e11949d081a0869f018c987943b00ee0a2c07288b31f26090477943178a060f7c20086510d3e0f14120837083434c5c691807682030c5c1da81010e923b040d085030b6620c474b95db1e090c5e1da81a102021d247608317017a140c1a7807d172e3ef21a7d06f069e0ed40d081010e923b0418b80bd0a0613b42dd93870b723d54473879d0f6610c2473ce0b224513b61da81a11d822d82080c1a111ce0ed42818ec11d1e16cc59084ed13de01ec41a810093df239c1da81a10a0616cc590906f069e4f1a473d06f069e2af457f8ae7099e06844f78589160a1c0c4738e6e93df06849ad4679870e21d2279c0e30db50d3e28183b5069e16cc0d08e97181213cc0708075254a19e24e6cc8d157d19e60d0834f0a060ed42d98e972bb6444a2b8caef1522428455244f383420d3c28185b309e619e41da44f3869e0ed42d98503164227aa275d09f0a0601fc22f89ef00f21ba44e680af1baa57721a7c3b5069e1d2418b906f061a068428184f300fa3e0c41487b31f7a16ec9c385b91eaa13ac2b886e69f7b3a5c2be858108b2035c7aa95fc9f070dbc279c3b5069e140c279879d0f6620cc99b4ee58cc2105a279c34f09e60c5c837830d076a06843a48b61172f16ec2dc8f5509d620cc3cf4b618a0619e674b95db241113ce1da81a10e9221d45b08386869f0d3c0d08ec1062e19e42798b971dca06841da85030f92204413d90831f02563c03a86df01c2161a772d41f001e00446658d9300260fdc00d84cf0f9e26c44db8c1b1226105c1e392090b12477c3fb4b9783420c5c57987cf136e3ef4473c71f1021225e3af845f172e225a1a7cec1062e068428188031dca1c7c7c187cf136226dc60d88db12262d6c7de904b13ea2aec55a8a89153a458471d88e70b12160406594a724d608bc1a7504b8f9e26dc5b9871f1cc53ef65b98e63157d3e0e18b8ec11dca1c7c55b8ae115de2a945798a1f099e1c0c78344f383420ed418b85031642117c4f785b909e53b960d08810816702cc9164ec18cf206841da887506ae0ceca798b27112e1b6a6f3cead0db533b63fb8af2976f210c8b0467983420ed4255c761102106862f185eb062e41bc0d08edb09562bfc1868ec0895741bc0d08abd0bc62b9c267831715e20ed476d8c2115560fdc1118b0514c628442e585030cf2105c1e38d2f0b124e1c2b684ab23cd19e6487890d1836458c33c916094db191c9ec41a1876a57040d044ab8dde587a0d0cc770bc612ac3e789b912c226bc5a489b716e626c460d85ed0bd6172c1da8ced03424cc46659361001e507c00890f120ba413c8ab894b11e2006c67d8bc31bce45920d0c3b50bc612ac67685cb0f9e26c460d8a6d03422aec54490a1153906862e585e309560ed4676822314da0c5c3e789b118360d7c3b081a128f61624a7541a194da0f1c51a87cf136e244c5ad8ee5137225844d78b4916e639a44d88c1b176e)))) (q (q (ReplayFast.packedGroup 6 0x1dac2dc91f30786517a1bdc8110f92140c9da87630ca21a3c94282cb023a573a1a7c5030b0207849044221a0de5344047810103ce026c281857d0b02565c904922d087e445403e81e10f6e1f3c4d88c1b12fa07d4a7e8325044245bc1da422185c64bdc15a8169022107d657d8b0112422bca0f3c08f20de079c1e381f515f22bfc31f86f12ace50020fac1e7011e026c28181f50f9220446e8876b2bde47ca0fac1f50b7604040f383e307be023c04d8503276a20443b18d91250a55cc07089110ce507d60f383c709da140c04d857d03ce3b5425995ef0e2e02b41e387c70d2a18ecb0041e7811e0404207906f0a1a15440f3858929a207d457c8aff152e2c145559401065627244c0822115e21c8449092fb092a204a110d06f03ea2a5c57c8aff011e50044e38e9d1c722a0404d866d276a204469a876322460dbc50741f583ea079c2c4808f01360404207850d0aa2204438f8ed9069e1f3cb0089b10ade45e45cd8e2483eb026c28181f50b0e10fc0f3858910221c7c67494d1183625f43fb921083eb079c04d93b50f8e023ca688717270e16241bd801501c2003c0fa876318fa20a41c083770f9e08844d88155183648ca1bdc1e70ae6040404d87c7011e140c8f994490f7e0dc4a0241e78136444a0f0c76b023a20a2088c06108aa01d4073408fa0de023c57c8aff0de22b9c508850303ce09f435b809b0202103c2868551160a0eac57887212b4225cc4cb877d0ef6131c40985890b4a15f421f823f1682080464b408f8a06079c13e86b70136040404783e329a2044429487e70629044608083e3068209f4281955903c25882047c1e7011e4e1c2dc837b022203947f6437b84fa0cfc0f0c1e1164504460f3827d011e4e1c19f811106f61624837809b0c2e04040da8b1d00f21ecc1e08b5f09622f741da41b58026333a088c3691acd023e38b906f0136079c30b810104fa140c2be85812b2e445407187cf136225f433f8063067e023c2b5811128be11940f0816b16be12cc97082210f660ed40da9610811f023c926467f8a061604071857d087e48b4acb94d10d3a114433f83391a4519fea1b9395131e248400d461784fa040428187c70c2e1c64329865116be44fc3b1867f16364174aa68e7f003506fe00981be902718fc72b8d47139226041228b8e875741bc5828aff0a061f1c30b8b5f0e3e1d8c89180e30b02161c2c4843f1cae2e345c7437b86d6038c8e041e783ce16e49c3809b0a060dec3e4828306ce1efc9d0936f1bea0b2c6a581e103310dee04d9446847f1b2c5c694fc83cf140c04d858101ba15f45b780b32bde509a0eec2d3282d06865808a9506562aa20a3ca1f1549026e837809b15f22bfc31f81dd078e0eac0ee907f02020f8c1ef83c7034241bc04d8af915fe3b6c2f685eb0a0650644d9823f259e5a242118b0503ce2bc43b481472d261c8462e8813103a0c944cb839d049e594a0f3c7652612382a0eed06f01363b6c1118ae715fe2be450885cb03ba16249c381f7160a33e44e589610c06181c0938fc683bb0684080809b20de2be457f86f11db6088c5738a631422140cacb852b245a0dec578872103ba2aacafa843f222a2d8449083b5130225f40cd89c9132e422c3be8b0522ae453c79541dda0de2be457f8af10e42565c87c86f10c7e3b6c531855106d209f458287171ab6265c3bd84c103ba0c8c18d857909220d020eec1dd03ce0194a8a89a686f71f1c3b28a65270644f20d0d06f01362be457f863f03420f1c1bd83ab8b12351c582437b834241fc08083e307be0f1c837809b152e2be457f86f10c7e2b9c5088551283208fc555827306f62bc4331916b0e4227844b28c5d09fe0fec5c5899712425464845933d088d0dee837809b15f206841e3810107be0f8c83f9419047e2aac0658a9715fe3b6c3b28b052802489c4e389c106923a744508e3924d62a040e69202847f17b42f5931701ba269c0328d23064a086c582943b2d250686837809b152e2be45738aff1db60404207850d047e16245828cf9138e27244e08e9d1bba39a471c8a8103422aac1bd828b86da1d9435587c7031a1a5c3dd8ece834341bc0d08eda847f41bc04d8a9715f22bfc5738edb0202103c286823f15562c14a0089c71392270474e8ddd1cd238e4540837b0eca0a2a1bdc32b15fe1bc431f8a1115e25a4c33287211bf60eac1ed898711f90a2e8378edb02021f1c355818d0d2e1eec1b682ca847f41bc04d8af920de2bfc582906f0de23b6c1b4823f0a060a0c83580b2847f18fc4599317051603940e6843f063a1b4419289811392352204dc5ed0bd60404207906f0a1a154404d871f047e4cc4665800f0022006c4d1926f1b2e574426382459c4a2e6c870423f8202026c40d85ed0bd6140c3b28245047e0f1c1ef83e320fe051c2c28589180a33a20a3cdf900ee09fc3df814723de0d04691423f81361d9411194d10e3e172c28687cf136226dc4dc8c1b1cd22dcc4b091bd047e162467687f7180a2d8c5808a4115d108fe122906f0202026c40a87650bda43e4099823f103e140c9168f4f2bea44545b083b505c60e7a122c09b0eca040440f871f048a172c207850d0aa252f45cb4245813609143b28101103e1c7c2e5840f0a1a15441bd88b3172d0dee04d876502021c7c2f685eb0b96103c286855106f60f7c1f18077172e) (ReplayFast.packedGroup 6 0x97c08087570f920db46e881970d32093421082130f45036e070907f02020f8c04785eb0bda025c007875720de0644a0c814101b6019412f88330f4e10a4b4441918d460c32070c08f0bd617b404b800f0eae41bc0c885bb270e097ca8680e08323025c2f585ed0cb2003a0a0c017011e040498b846509ca120caea40978bda17ac8378097078e56040a08097812e17b42f5808f020206449988d07002200cc0c985030d0a56320c9c74f0d461a620c8c09721f217b4099808f03224e1c12f883306be0d0c1ce4191812e48b428181912bea563404d83c300ed06461b4827d0f920b1416582b102a7090418d40978bda17ac8378097078e560404b814182020f7c03b809b8f920db40c882850595025e2f685eb0b96023c080906f012e3b6c9988ccb20ba00444d18011260600cc878863f0df23b444c286b1086e130468182d31372270c4b083252006182c092883304da343204bc08f0eae04048378503012e16ec9c3856d04be026c070c30d10660d7c3d0805327e5026e18b809a816728fc8bb8a3a81370dc40a0819300ed025e04780b3245a20cc132835f24f9023e04b85e3020230242a0808f012a467a047c08f0a06025c2f185b30afa11646048e9701364dac27990c52a05026e04b85e30a06023c2d98c090afa116474b90c726d5025e04781010a06026c1f1809701c206d414080af0846054c0df9321001e3db43af84eb270d06fe080809b07c6025c0da808f01c2054c3b083b50849054e0a9871c836b026c04b80e1036a023c08083df03be06fc1e3906f0a060eac0f341b5811e04041ef83e303be140c03d8c210ec201dcb01827f0e3a087c10e91ef057614a42c040e1812e040404d83e3011e140c2f585ed01c20a04057800f0ec2027c2bc80db00ca3f3c0a9c21f043a37f2070c5ed0bd6040404d83df078e023c837815301c2585c76d40e1811e040404d83df0a06077204bc097036a023c281837b01c220421bdc09706f510967b395c3299d108e61084dc837f04041f1808f0a061f1c2968f170c9e1d6459094e5037d0ed63d993a4837f31cc1dd91a10d3d025e04785eb036a17b40078c2101360f1c8378097037e1f3c4d88c1b0f3a0a1c2b5834f0c763e5c68883b51f7605843818a94876b2a0c3818a7e812f17ac2f6800f0ec2040428187c70c9e2d6451080970a5e108c216869483cf004460c41df8a06225c1e041bf95fe2c1438181be836b41bc080809b036a077c1ef83c7011e140c2768c1883bf04041f183df011e140c3e3852d1e2e193c3ac8b2129ca0eec8d08a5c836b41bc047809b078e04041ef8153036a140c0f381dd89da01da0dfca9715562c14578960b235106d62f685eb18423a2c76d8d9320ba006c3818f9682a717b42f587c70c9e1d6452e9143144e1094646409b811e0404837809b03ba4e1c2dc852d0962054c00b8281015e06d40df81df076a1d7c27543b589de10341da41df815e584a0dfc053270106d6281934482a70404258808f0136077429685b9270e16248378503037e02f41e084ef03be06d425984330a4a054a259cd7d2b1906e6381863d1d41054e4e88437076a01d40b6865704fe078c15c81b902a50c566408af283bf01ec70b840d03be0ed20dfc5b9011e41bc61088971d163ab40df8d930026448c82e85250c7a006ca108155062912c6259808f0136140c258837b01c31d7c00780e10b0e1b7c2b5c7c92295137644b8ead001d12c60ee8503011e026c25883c120de14b41bd8589036a12cc38f84dd07da2744279c07509db1f2484144dd89ba1f3c5828af12b2618f434844dd936226dc60d8b7319021e72259c09b102106d68918011036912c6047809b06f6225c6f343c180fa117c8f941bf811e040444b8e8b1d5a06fa1bdc4ab011d077604d808f0a062c8474b858103ba43e4acb837b09e648241d5d2a500e90dee03d8c2101cd0776889809b811e17ac2f681dd270e16e4277809b07564cc46838011001e00cc722837a8757023c2b693870bd61d84b0f8a2100a6087432786551afa37f41bd409ba0de17ac0ee85b909de026c047810103ce1d8451087bb0c9e35f41a783b483cf17b42f58edb20ba4d8487891df2599077604d808f0a06079c0ee90f92b2e48b4afa846108b244545b0806506f717b42f5808f020241bc1da81df1a0e00449818b7083bf01dc0ef865704fe3bc21a7c18b1ac10886030805f144a1c74230961883bb026c2f685eb20de140c1108edb20ba4d84878900304e60772110c7c9011e1d840f3809b0a0648b4afa8b61222a1184080906f0bda17ac1da8221012e27ba110c503245a431c059822100ed079e047864f0eb2450c04d81e68443017c5be960283cf023c3ac864f0f8e040483785030a5648b45ac95f5012e118403b8a65029628ca04dc5ed0bd627ac047c1010a06023c2d985e30a8215f404d8ed509ba527204dc08f1be60402047d06f0a06026c04781e704422be457f834f078e0eac76c8af10de22c143908d470ed216244b28d370af90d3e837808f04422be45738aff01360404207850d0aa20dec57887210f920d3c2c486f1160a204c2638e6e86f7079c87c808f0136140c3e3827b06f61efa110c2210136023c0f383ab078e13b21d5c5030f8e204413d95ef0f7e15f42dd837a8443079c047809b0a0643e43e4881104f61efc1bd82211ba2)) (q (ReplayFast.packedGroup 6 0x1544123825f04464f2c38f8221049a2aa40f387ce849b13dc3e789b1136e2f9c60d8e6905162b8cb2d8aa722ae06346fd914f04990a2e4be8c1b0c8a4c7c379916d1e7a237c551422195f62c041108aac84bf12ac0ee89c718a251f2123cac5159e4614255819c826f04dc0709184826f154407a8c21026e091a126c5d329b107765708aef15e64c7c576413784461f3c4d88c1b049a077409b8afb2d2a2bda09bc7cf1362306c09b9375160104de3e789b117ce30d44db8b730e4204dc5a041dd83ba2b92126c37b15e5091e0708c2101ea023c2a88ac5159e46140cecac9158e292c4fc8acb0f9e1bcc39089b1136e306c4be8e6916e6395caa789210efa1dec66485a30b4a080424a8da0826f1f3c4db8e69230226c45f38c5d06321bc46a181370efa06740ff82551e56230c84d8165913605920eec7cf135e2d244db8b73136225f462e8ed915c645ec0ee41e780f601fc04781e7135d08863e789b716e639a432287211c06460412f41e79c9e1f249e5836d04f64df20a0d115281903d69da80e1811e172c2f585ed01c250249988d07001e332c008802f09ee00cc0a0802d18be391400d89a320ba329472b932f186e272ca0f83c712c21a9c07a41418bda17ac07080112662003c665808f28123b6c82e86db0f924d848d8835d21e249cc30040f5a0ae10da070c0e101ea023c0168141001a1f04a21864f0ec230842f685eb032e44d434b86a70fca101c2b591fd08c24e9c110932b183e59aa0a0c08f005a193c3e087610bda17ac12382430776391437686a7257d03d607081411842023c07a81670b96079c126818d0f9d0936070808f01ea30840b3814109ee2bcc55687cf136231dc54c8273042718f44a041e78ec249746108ae11402294c5748aa315ca1f3c4d889af183631845a48cdf07f231dc718934f289a2a3c53c87090fea16a416890f482830384610808f01ea059c11185cb13f2292c5628ac7159e2a7c0a08acb0f9e26c44db89af18362dcc5a4916120e627e429f87ab1aaa19ec718817b14e9050604780e118422b3c07a8ac502ce0d7c3b085cb1066099418687a10f4e1bbc26081410f9d03d604780e106be30842e580f515ce2b34582859f032e278cac9827b1cb22d6207ac1e701c2193c3b085cb226a0fb407a41e781c2193ca86808f06be1d8461085cb13f2292c5628acb159e2a7c3e789b1135e306c6308b4922c2065c89a83ed0a7e35541268e3105822a2c53a82cd02ae2ea20c6c59f0319077e2a5903a81eb40e43e740e1811e0384016882f23a503861af85eb011e038407a8af102ce06fc3ab883304ca0c3421884890f421edc9d094e92be63eca0dfcaf9160a2b345738aff263e306c10940f58f2a03d20dac399073e4e849e4821f02160d1a0a0c9b11372306c4b087f90c160c9482640f581c2023c1af82230b9603d40a08ae5292a06d20a0c14115c650b40dac7cf031b26c44dc8be712d505063e789b1136e26bc60d8b73028206343228ae1263e2bca0c6cc1b09ee31dc473931f0755050660d84f703ce4c7c0ef8af281eb023c5628ac915962b1c39087cf0de20c644d889b718ba39a45b98d390efa2d044c181ff033a15fc12a40e1811e54342e580e10282298c57c8aff15ce340458286f30b3e1fdc4e389cb1d3a24c44b08d8d1bc22cf43038abd01ea0a2c210414181c205043e787652a1a172c04789b1135e306c5a48cdf07da06d427b87c706be53440c687f7037e50b20c6cc0d1fcd0506070950d011e172c0a087ce81c30384047950d0446172c5668ac515922b2c54f8acf031a1f3c207808f149627e42e589b1135e314462e8c1b16923be48a78e570b46219c48094b71a7106363798ac5149627e455892a30f9e26c44db89b9183639a44b0914f076a1dea070c08f2a1a1f1c1af85ed0bd6172c07083c3031a2be457f8ae71a022c14379859f0fee271c4e58e9d126225846c68b3d0c0e378405080f5157a108c4d493450fb5108e53186ab08432a04140d1c71ae906363e783c3011e1d94a8687c706be172c4d789b91692258466f91bd07da3a540a0818d0fb612b434c418d8b9626bc5a48cdf07da06d44d88be7186a306c62e84f705d61c5ca6880ad050251547f3842115264ddc0c644219a761082140ce9504fa2c7c072828088432b945748a791cae3cf418c8e391a8649ea0a0c14115ee50b4a324141937225844d78b491362306c5f38c5d01b610842cf8c411cae0502210c9b118ba2c048bd8abe87870bac047950d0b962b344fc8a4b158a2b245658977159e29d43e789b118a2317460d8ef91cae3cf42d183191c724d221dac72522b50eae5478f6915450dee3458e2286e340e43ea43179b6e4dd2140d4ff062e01dc34f83c5048215e4191425f89ee1f3c4d88be7186a52144a0424d8f8e09ec92f41bf8f9e26c43e381be842725cc0ef41e795c250fc322894102f209c499641df968205e43e48b4e83bb13dc69c83d11a862b845bf8baf1d6249bc59584d0837f18fc4a0827124bd06d6355945a831b26bc5a489b118ba064427b86ab031a14fc1f6869883232b8c5478e3914f1050655d905b134904069518aca81c31ef42bb8b8129fd036ea5f8ac4812f3634562408f8202023c04b85e3106256ca04bc08f2b82025c695808e812f41bc080808f0322025c2f585ed001e038406d808f270e) (q (ReplayFast.packedGroup 6 0x4400780131352006c74e880d9c7214ee63b90f0860700dc008800f002626a400d87c3099e252c47885d5241e14ec406908d07aa346c4eb89d91cd225841818783222e408a406c5d5099e24344898e9f17b2257c4cc880d222e0c0c8458783168a324a29dc53b121a1b22513c931205d288616f8a1f86ba0b024f7c6af180527ae3e186a11e7517ae2a285ea9353004c0088d07001e2ecc3e290f110720b7ca5582710542120435686a12d5a507c6c981610c7a26a44d68ba5005a259452884f9119126a668382df05820d743e28c3917660204aca49a78a8e1ab48e249a589c63dfa4d1c4e90869263e0098011001e30b496f498795a2167c58446f78dee45624c1d2c9100d13265618ad315ba174c264496b85a60a92420c83b0a8e2102473c7d516ee35d246fc305253922ce0478ad92b822b5a452ca4f011e29aa300c6011f15226e39488970baa1eac716489799d630fa40fc7f71626421240ed1b323f1206e2a1919e902f06549b8481584f6204e2818b908fcf530c61547e59f7e2c220c4c7b90a12142c452818920151f6e27b8ac48f3b176c66f479b8d4220dc5b64795ac7a023c34247199f422c2236fcadd0df22b5a348d24f0a361a2e1eb8abe8d0b13dc786467f8d421f0c45d4673953e3cbc5564659ac0e0192326c7051c5518c64988ad1081e108cb1e91688c2f286c56f4601921a17d65a48a1a8be3058438191b28bdb1a9c57a816118290fd61f883f5163117ae41c8c588bc7164481545d392ea2b74574858b159d15fe3e186a90fd915e60508a1c8aef351428d456f8392071c13381748adb0d6c5c4456b8c7a368a296c97115b113ce2f8808f0be913be1ff843489db023c00444eb89ee13ac28c44d78806135c21b44eb92ea162c56e44dda792505403244b382d2061c0e344b198ba35d40ad8767183618fc67c8d4926aa0a54199894110ce4b2c89544adac7a2b442118cfe8957055470a863b0ccd12261728fc2886713e456f443185c242ec016442d9542215c54644299556246454b44238f362b42126c24d1599108638a8a390f410f9e10c821f07390f063e38ea8877b004c83243bb917a075a140cfd521c107763798d4305023e3a047c08f0bc64a2209bc7c929e1040e009800f0022268a07ac709245503863ab930c811f023c08180b901ea03840168137278a193c78b81dd06de117c7b092ef04b50ed63548d76826f040c897813686f70ef4203434795960404737413786f60d1c08187c1011e02e401680f501c231f44108c5f0026004438f8111026e1ee435383ba86f720bc0814111801e4a148f9800f022211921a3c1030f82023c05c802d01ea0384803882910561c7c3b18b99026e003c009801126061a9c45281410f7247ca123c0e3250906fe5678bd51595067627d8c1f27c9059e5548aad2c8a2f52081c0e1011e040c0ce81bf02ce0d7478b41bf833a040c07a80e1037e1d7c123835d24d9091e22f87b30f6a205c37683c1002a07ba0efd14f2afe4b5a0dfc19d0206023c07a80e10f9207741ae837b10521c7c3e789b118ba306c4db8e6916e636fc1da89b912c226bc5a48be7017a332461a84f7048e0f9c1a381bf0b3e31048ab80830ff61fdc1968479168a346458b916702fe2cfa0dfc7cf136e2dcc82e8315149a459c1f68179037e48740ef43e789ee2f9c61a8c1b18ba294c5748ae50c7a453c5ea95e3175e16a48494247848e2a8a1dac9f914962b145678a9f1596455c8b3908b229e1c0c60a8cbb10ae429444e4247848e2ab21bdc8332aa9091eb4a8aa883bb1f2478b87590c9e0f9a0dfce9713a216246f5419d820603d407087c906ce49b4a7986da8207023c0ce8ae7159a2c142cf810302ce2aac21290db152d040e0ce80f501c2023c1ab81dd15e206fc21888330f6a209c3aa810322450776070835701ea1f1c41488250ec60dea0cec08f01c2154412387c906ba330441488330e3e067427b8ed903ba1f3c0bc89b1128209c416541dd9db21f3c4d889b718362dcc33b81dc8207038c081928508aa161a123c0f501c23304408876306f60ed41238421084610961ae87c71819108e2cf83c32a45108607a80e119820dec1ae87c7181a2a8c0a88a8f06562dd21bdc37b0db50ed612380e107861f1c04780f50aa22ba457d8b0106ba3304408871f0ec641741bd8aad076a2a6416b827b1df60b0c2a5803b0d121a4ca648631157d0ed657d8a1514ce0b4c13987d5272226c4325864d17ce236c1da909b0b3a10821bdc35d0f8e0a0c071837b090e06547794421967e212468c888903a20c9c84843b5945e1f52123c0e107861f1c0478ac5159e2b24565835d10221c7c1da8a8b05ae09ec77d82c305fe00ec3448693220644c421b8246876b023c1e18acb0de60ed49668a9e876b19b417583b5202e4f5a1e1c7c71d990ed652589f90f8e0d5c4bb93e7105229d4565871f0de6502a1d5c65314390dee071836b06390676562819d159d0d1e1fd834686db1c9c80443698dee094c3be43478ba6337a186c0e31222121a09bc00f026d0a2e1eb89f284bf02d415b424d87ae2af2123cacd15924a8c9374137a812332c0098011283e268c318801a81eb023c09b80f50059088654f8aa31cca2a720f3d17b153904de070808f01ea04dc578816718420da48c281be826f03848c280e10956023c07080f5026e) (ReplayFast.packedGroup 6 0x341c87890c1077a2024405871f0b961a642ea85c51996255c19a81030ae6367c6c7457386721ecc3da91eb2a3e486402f8387138a597c37383210d7a15cc10e88d92c2a150491143358062448c82e87cf135e2f641de88090022004c007811105d626c460d8c5d038a5ab44a5923711c6352467c8d7501fe057c19a43bd8db643c2088c031038a5ab40098011001e258c088834901da4b7c87841118026003c008803122461f3c4d78bd90012364c019880910161c7c2e585db12ae04443e58a5c822300246c9801300221ee43278110866f0a9c15180fb04120cda114c71f0012364c0078d070022004c019924284270d2414187cb0595055e59e851681cf00dca894009801e004c00889ab02ae4fb40e280312246004c008800f0f9e00244d680e70eee09ec16b8e4281cf00c4891815727da1f3c4d78bd901ce26a4893871f0e52040c1de880b0b96004c683800f06a200bc64195d90f66332c1c391eb1441039e0088013001e00244d6803122460714b56815727da1f3c4d78b4917b226c4630894b11e20d2407388070e7e4b7c87880a71212472466f40e782ae4fb440280e705d6004c008800f12960d3447785df00d9039e0189123038a5ab43e789b716e6447407380110026003c478817d02bb39d433b40e78022004c0078009135a00c489181c52d5a055c9f687cf135e2f644db8b73185226c460d894b11e2084c87882d119ee1ddc175867901ce23ac0be82290cee069c3d5815d10ce169c6eb48eb91d60d32073c15727da0044009800f12961cf40734777806226c460d90f119ee0714b5689af17b2236c0098011001e252c4b1900301da4ebc4d490a91015084e018912302ae4fb43e789af17b20044009800f1296084c36dc0130022003c1a492de8cf3055c9f680130022003c4a5821393523124073c73f10e5002636d803122460714b56815727da1f3c4d78bd9136e2dcc4d880130022003c4a588f100123004073835125be43c4109836d8f5a09d44248ffd10e61cfc33b40e78026003c008836d0f6e1434018912302ae4fb43e789af17b2258c07390f104e619e2073c0130022003c4c782d725be332c7e1834901ce202c2e285cb1812255a33cc013001e00444b1803122460714b56815727da1f3c4d888db18c2306c4a588f121e2400c168867886db004c00780110db614340189123038a5ab40ab93ed0f9e26c446d8c611836252c4788d07236243c4168836d0f5a00bc4b190030cf34d5c07693af294e412471d920d224203bca84402f86a22d3a004c013001e004436d803122461f3c4d78b49136e2dcc48989b11a0e191c4a08271001246c416590f106a23b744b140098026003c008815727da0714b5680310cda00cc01787b307f233246bf853f0e3e1ca408185cb0bb617541de89571996002433c85b3145a4824a0f83c70eed1b6e27f80312246055c9f687cf135e2f645178e891942202c1de83490062448c0e296ad0f9e26dc5b989af17b21b6c08187ab02ae4fb40098011001e252c47892df21e213f450f80ed12ae507c4b1903d240d28be0189123038a5ab40ab93ed0f9e26bc5ec89b716e6004c008800f129623c43d58c010a6e4792516c5412389287e1fb91e48db7055c9f68f010a6e35fa29dcd07143d055e82e86db011e294427e808f14a214ec2cd85990026003c00889630062448c3e789b118c20714b56894b11e2341c50f8c7721e2347c8248ba91282219c0ab8e748a77004c007801112c600c489187cf1362306c71d853a943f0b3450f4a218b8a29424d4c0311ca6448a0e2c03122461f3c4d78bd9038a332c4d493ed002600440078c2d145926a66838b56838b341c0e28b5727d907160098011001e07144d541c984da1ac478541c59352103c40185f90062448c0088013001e00cc0178d070f9e26bc5ec81c514421aac34c89570e3e201c2e585df03921db4136883d09d2463cad987a9091a0fa20e4c0130022003c01891230f9e26bc5ec89b71cd200cc4a58d07146e006c8ef8bd50ef61df423984d122fa2ca20e2c02f2d0e09b441e84e90d6207240e28a4505c605d24d4ca2f146626c482e8c1b14721a9413689a89473477c3fc92571c1a400a51bc6a523b928ce01887cf2245288601891230022004c00787cf135e2f6451085c4945f507c01891231b2628bc5288b2f126928be6c980312246200c0098011001e00bc68380090f9e26bc5ec8a2f077a09b44c24a2f8e522024510c349145926a60098011001e00bc683898585ba0722181c2e10fdd00c601883032322332a423c4fd108d00c61818ccb0a86151c01889a927da261435494bb2a0926a601887e928c500c66838a211352004c008800f27da26143e18030930b0044009800f0606332c2a189ad09ee151ca0f89a90036364c0168a51108f176c71643038bf213cc726800f0022004c4d48303283e211c3e186a70061211e4d48e4686db3b744a0896304e20d4416543038022003c00989a900360c0c6c9836d11364fb21b6c011001e004c4d4801b0606364c26785f9011e29442e68a1b127a25743018a3713550c0e008800f002626a43e18303130a1aa495c80308607004400780131352006c01987c3099e17e4279894b11e2341c18193ed011e3914528810309fa1734378882f29e2258c517894712ba26647d890510ef61bdc1b68846945f))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2474e8f9b18363a8c3c58d74848b25f460d86f92b8e33e4365827d0b1210fcb3541f59b261db438b81f50d6602b404786e304ba00cea688ed9006656f459488971e6a2bba0fac2e10eda53446c9808f079a097412281f50f8a1fc42a2803329162ca44ea89d31bba306c4be95bd1db2398c5768571163a1b320fac08f04ba534476c81f4848b2db412292250eda0f3438b87dd17ca4b0c6b4827b02da0adc03c93870a4e02bc03a84552a2a1f9c2788c392a811f7691285030f6e1f748568079015e16e46138074879b1db42a183cc848b1db412285430e2e1b8c05687c527710916192808f1b261db4286855104ba365ca688ed90ff2271c4e489c11d3a3774734898117b2522c57e8b0315ea3e7c7b991a9092e09126cbc08f1b260974a688ed90eda07d60478b090a1a1544a368b0115e6548457d918d231227544e989d71bba25f4734849703ea1dec26782449b271db43e186a91aba151401e8d931aee0b9c6694d458f763a6c6a24cd399a60e0477d4b8d831e15be5c6856e9b271db46c7cd5d0a8a00f435487c31b1d05d629c817500c63ce26bec6a905c235f2677c81b0dc616cc677476d805a1f0c240876c9b23221c21585489afb3edc6be8cd29b1f0b840c78fb719a62e346bec21502e935e641d8c248edb1db401682871f091db60168d450d52023c72a8c6500fa01ec3b64d678f8609ec3df86831765357617090ba9ab7063c34c4d4b85421f0c34182df058d3516328865300e92c2e1738b0a9a6f0d9c8034d2996062c247578ac0903f0f5c381881e9a47267453c4d1f953e2a744ce8a709a0f2b3c6838abe9a1b1ef47c24d07953226745414b5796ae2b42680c443273d33b6327800d0eb20f0409084f3267e3afa675c27311e933a61fb8e8519f5333e56a84f9158d332e27e8ade813f027c03a4b87801e13cc3ab8b8699830d841ce4ca5954a2a746738a9e992f2abc1398a9a886710cc56842498bb62b5211dc24904761e82586c6a91619324e3e0882f1c6d075e24f908f03ad32366bc899898fb01eca4f40e181c230121c6c7a3071a1e7a62cc6f914f930de1698a6e984323244b2892d174a306614e851a980b1f246608f9d180930263278db2980b179c00742c9859217540478a9a98071f0c1da883b0a912ff65fe85cd15b12ff60479466815702ac03a4b9982f24f722f4c5e70bd12e5e80388230ed62e4e25e84f292c720ec60945e98bd2003a34dc69b216e4fc234dc18f12c61a943e5818f0ca21a6c2008019031e1a9416e803d0add2e3600c865320152e2641c92e88fcb2c245758adf0fca2e067908b7d9c0e370a5bbc74b0e9a003a5b7d1ad0fed125e39584970ef52d8e3e18ffe879f349c1e78b4496c31b9c25b86ea96bf1b9c376848308c52d661b1924696af162c56f4b4f9c6a286a597c63d07a20f640128ddd09f222043948c911196201c09f89d313ae23ec4be8e690ac2460424e88491172247422486f129462e5467081f8895b2c0c57e86f109592ca655d8abf12e22ada264c4c915b12c8e39492929643289c4ea4b1d85060d440e68af30d7e2bbc37882eb14ae0c6c19287f913822f64af294ed0bbe08bc4574b1b9d2e2dbc03a4a6595a22b14561810116f10bce3e282f294c33aec36a4133891604ca52ec4f9249e145c67a80a524a929464d889b7135e306c9178b7317b21fe43fd8d1d0e1e4eb2526c1ed21d5291639f834b101129062c791ad1e41191e41e931a86bf191c82c400986c20d7c0044a39843a05c251bc7bd25511b6e32787590db63912519c7f71611142e5808ad91596493c2ca8d2886ab1d6c3ae800e84874d741218355001d06f60de83a08a13142c28480748cb31c8c57f440595ae0c6456c43c584f601e4246848f080a0b8c1e280190ca64edc6d94405815e141c29943c584f601e4246848300ea194428283c5080a01de3e580471df501d603a807680f30b8c7e193c90cb101de03c8077001d28be2a785349443108ca2e40d781ae161250fc5951b8926b638984e70f3d26ae9d08355073926a63e5818f0d4a24224c7cad10b2a2b7a319c7530ea2003a2a6c6350c6613a42a649638f962ff24abd4d128a210b42c7934e889b193c3a888330f8e0f0422684b528e24efc5c9494b88063eaa484c64f226d23c641782a091d720d48e9420d841a09ba12dd11b0afa24e42799271091a096a471d5f5286a1612436c0b100c9203629d92bc900b13e491047779a4e3fa41d2851a8db737bc37646c58d8a158233cd3871ab915ce3db87ee8a77201c11b880a877f1a843548556877b003c2f39094866b13e49cc41c58bb621b20c9c48d0a55040e27e856280672c0c57e8af514c22b0200dd00b077e1a6a009c7031e41003e08893ed0022003c0098193003600cc0048d931a0e3914081853b038a5ab401891230faa26c462e880c83270044009800f135600c489181c52d5a341c08893ed0022004c00780330012364c0c9941f0a761f1c3a787d51362306c62e8e452afa040c4a588f119f235d437c8d591a9203fc0af81591f5a3e42088c031224641743e789b118ba0714b5683350222569408142298dfe1fda088c1111a0e00bc01891230f9e26bc5ec8229100e172c4d483490222004c008800f0f6a1edc68d9293199654944ab4335822200c489187cf135e2f640048d93038a0044009800f0066) (ReplayFast.packedGroup 6 0x462c0f3c21b153e2a74a4982211d762aa463386010f860f5c0f381851c322a9c13881550c9e19cc3df8b0d05b628da110cebb1552086c54f8c670c020884557808f154218fc553935115462fa454e8b671262271c0098aac97d3088455786010d4e23c2110c60104422a8c6ea821b153e2a741eb87ab1d76319c28b8931138e50f45564b0d8436347c54346739f0a3984142827b007a35f2110cebb1552086c54f8c670c0217e43398a711f0a39845868a9d07da0f5c1108be91b8919ce32086430f5627c452185d50ce625645ec8c4b0a762c62339c21b153e319c3d5860103363a0c54e8a431d12196c1e391f109824b441f686729d1317543d58517125a2f9c5ec895b2156320c29d88ae9d073aec554821b153e319c1eb84cf0a2e59044994deb9072409a636c54318d9305e2a18d5c93ff193c6f546838a86305a10dc60104360f74554421b843618043e1868305d21aa44b3803d17191a0e10d92130ee62ab4633860105be02044b38d7b0c7e1a0c55387fd905e3a0a341caaf153a2aa455184cf18ce2ab4a1e8521a196272a10dc60104361a0c2908ce48d07180416d8967007a09ec3e182b71a8236744ff86a919a60ed210dc6010d06086c6ce80e919ca14ca10dc60105b6259c54e867f1552150c55184cf04f6319c29282b71a820c9410d938715422ab42e6860312b6306c8dc87fc8d071a0c3004ce584f61f0c9ce87bf0ca201d2341cce504f61f0c3418bb298cf319c54f80811d113b062f980749d133a245548ebb87ba1802744cebb1d122aba75dcaa3011e2a842c78aac9d133a245564eb18a8a3f8a744ce8918ce2a7c95386009d132a746338a9f1546163c55085030b1218043e195a3154e193c6f590831d2e118475f8e88945337ac74b846114523a22756c2e90d5230944b3803d19a62e32633c50d18ce17e4b224e61850e3e12633caad154620ec3008c6705ca1f0c609859515420bfc6b34c678a1a18045438c670d521a9ca498d1e98cf33645514c478bbe311a59cc5492cf518065528c67167218044179125153a0b847308aa3011e2a843e0863d09fa17349808e5e8c03319c30080811545371e2e68dc71435180659c8c670c022a742a2967a8c032a946338b391d5a2aa4538808f0c022a82756cec7153a023c550863d09fa17343c78e5e967353e45568aa5155e319c31e89f114861f1404084810bd62a8c5388a9d0baa00dc1fb88971cb64b4c39f8965121a435c6ab8b391d533774750cffd1915319e0168aa118ce2abc7508aa30ba22a7c2c587c5154a13e431e82df1d522a741eb90331c322aa40aa883925d229249094ea9955e2cbc55488390d5a1fb2597c5d10b1613e459189d512622cbc28b4ea198ce00b45508aa523162abc54f8ea11539319e633802d154259ec754854715453aa65568a9f194a2aa435688f0994b17342ca89e30025319e0168aa118ce2ab454f84f9237216546524c67805a2a8454f8aad0b2a2a741eb84f9154a339c28b86f9125a2a9c5a48c670b964f52750c5db16ca16545564e9b82b6394c6b74e958d623b820f3ca9d03ce0f5ca834e8ba6aa0f645f544a7894e3a2a747c4cf1aca1e1424c8e8b8456210a744c93909e53a168fa86629cff1c1c0af90a69ceb0d7416e83989ccb16a40528cf29cb31f544d88c1b0b4e56d42174e55a45e59225ffcbff1555394e3d587af18d10ef61de92831c9f17a441243cfa01e1994331815b079d393639095189c8f24b44e085190ffe2b3a721ce6109e51a0e34181951ba703a43df4db98c7a33a2596cae9099e2c02585c021165908fe35f823e8997132c58444eb8a1a13aa471c9711b71125e31e849691bf008494741c58c8a07123a6c08f11bd12163a684848cf3140c33c41e1823e078236dc7590db51f763ee84ec8a0f1ef4471426181be098213fc27f16150bfe28182fe8a0b1d646e94287a7ee02ba074c505050d02be14280e880eb02bc03a40d981b201d2069c0d300e9037e06f807481cb039403a409d813a01d204cc09900e90a1e2838074812b025403a40e9850e01d200bc01701d1005600a80e89c6f2a0c9ee8abe9c6b29dc2ca8a7487a713e42c983d317d538ae3e78b049c4720d470bd2831809384e56e85cd15d1382e5468557154126564ca8e0797b24a4a3afc82f0f8241dc41088250ebe0d8401843bda5060dbc1de4e03905a1f0480388230ec217a26fecf771f0201d26fdcb0116122bcc56e8847157d37e6a158ac6847b0e8411e839a9beb3a245794df3930e2baa6f7cb091ebe394a6f5c7cb2296420c03a4919955e2b445428a9b059e029c48c4d09a19e32fa265c72915d251b455f8d090995379e8bf82511e45374692d9180802337440084dd59076280a6e8d3a91a7936fe0078b5985062d626dbc4f7189532fe007875b197d36ce16a8a7e9b431eac3fb850f0cc50436247839b0732043410c806497fb17e45fe46db8c9e271436d423d847a4f6a6cfcc391d0e59326cbc0f701fe181a677d11b146a4a6c3724c418e3e162491a4b2d8ac6158407783a7166d2c762ea859f188224b45f3893117b2256c4e3880b0a76413c7d787fa8fcf2cb415145ed8d662c0c99485ed15091f760fa86b88d3b140c9c3852b0a5e50641f1869c8ae307d4357876d0a8620dc3f9876d05ce33ba278cb8903e90f3637c8ed91a36225c4ea89d3148e)) (q (ReplayFast.packedGroup 6 0x1bbc11d82cd05a60e64a66832527920ce427380c10f5213b435886df1e5e1f3c4d889b7135e306c5b98bd90ff62f1c522859b1ed908ee5ce812f1f1a1c6441e8c4100963b646558c2f09ce13a427086c31e5e00f400794cd0fb226c44db89af16e62f647638d8114b608ec1998f4e847726dc5b9804b1db21c644d78bd918823b1c3e68cab1f1a08ec2768a510dbd08ee13686ef04762612663c59b1e9531060258fa0985f3e341368719107a1f3402586ef298a1ea438f84ed0f3a1b7a5cecf8d04da20f44d38f8d04da1c645ce87d106923e3413687190dde26bc5ec88090e3e53145edc4e10a4d2e761a48f8d107a1bbc16682d307425334192852709c20dcc620863481e313e42ca870d1f1a2f6447988070a76158438f84a103923db402380f0961f13f458849a785ba0e7a349c4e11ec515be2a482ae87e7039404f43b190623b8c2f4882081e300fc2cd8e2f01e215942b183b109421b047eb430d89f20f5c61740c18df22a9a025cf9b293203043778f8d06de103c1868029008e31642b78719009653343e889b918b626bc5ec89b712261c3401b87531eda0fcc619841c80971bbc7c6836f081e0c340148c590ade1c6402387d11372316c4db8913185226bc060870d0ee60b5c3498f6d0096269c0aa8b0f1f8103063778f8d06de103c1868029008e31642b787191f36526406087d1136e26bc4dc8c2917b2316cb4c81550ea6533416b89a7806e269a516cf3909ee39924d3c27b056a350419280a11c5e1e8e07c80c88ea70ccc71780f901fa331a014c6a5005209b41c986511ded030637c87d5135e2f6429d89b7122603042fc80670e1a3e343b98a090e1e2d14494927f1b911a4e5ec83f318663ada2bdc59517ad15be186925d1f190e4e3528d5a861b3e6c7c6874f0e3218cc3a9871f06de103c3e5866d29321be43878a5b0f9e26bc5ec88092526201c1a486df0bbe0c34553834b10e60bf41c986a5031e3bec16e803d0add0e4e1a594990f9e26dc6148f8d0ee631640238b0f208d0dbe3e58f8d0dde3cbc3518fb106de01f43a88ef31296137c3d1857b1f0652640238f8d1ea21f544d78bd9072620cc38c439399060d241c98ed48af73e341b787511e5e1bbc41c8ef286df3cbc7d88f8d0d461f2c1b7865108023deca9b874f0af619fc34980c303ce0a0c1b290a28d2700ec4d3457b9f1a10043e586a31ef61d3c38c94990e3e3ec402387d7007626c44d78be717b2346c4048f510692463c51683c71e72349460694cc86df3e3479786a30d260dbc319857b001d0dbe7d8803b06de53345ce8bdb29323ec40238c591a0626c463086f914462a9a5edcf8d134e3aec1788f50973b3e343518d9906ca09823cec7d717b64a4a1b7c2d71f1a19fca4c86a31b3202bc7d880470f960b141a4812106de047438c80490dbe1424942469387da3cbc7d8804718b21a4c7a8879d29321f5c4d789b918a22d244b08a0b00021b7c04787191ece0dc477c853f237a1eac27f870f0e1a3cfc02895c51a211e767a887cb1f1a19fca6685eb05e2079c7c68f39017213dc93486df125a2d243ce8ef10e311a4e7d8803b015e3e3437784e9173a1a4ca4c8cb50a8e20dc636800f2396046ca1183e88d27172c7c684e907da3ec402386a30f961bbc349879f10621f5c38c89af17b22d24405853f069213f416586df032e17940074b9d9f1a13a47d8803b015e1a8c3778b9d29321a4c5efc83d0f3d1a4e7d880470f963e3438f874f0d261c645ef82ca973b13a42a3883718da472c5ce862e9f630b747d6c28727993e7e16e818f007a5072186c28306193d8e419947e98bf0bc4aa394988beb1e847b1877085e317d40238c59051a17e47cf808f0f82317c17886de9f431be45764f9f8bea0a342fc80c28beb2e247c642f19ea2163ca66832b04e63e342fa8f2f0bd60bc479c45f58df2288c57685f51199317e7c686ef01861a8441591d30e9e4f147b8879f06de12bc62f4f9b87ba3e323b6c08f005a19fc05c876d1f23030c0f34f83907a18cc9408633001e09943d040c19ece3d443ea89af137231445ec89611df2413c06090ab1f0503067b387d508f626e44b089af17b226dc48985a501823e0e3ea89af17b23dde29d8f6d8df21c3ca6c4f678baa3d421b9d3c906e651ba7a8c6f915c53d3e37c870f14b639545764f398df22b22797c6f915713c9e41c8b629e47023c584452786b20d6c0074047808e316416794cd05aa526416694d10dde30ac26dc35906b6003c41c8b632a6a1f1413d84da808f0b34a6886ef15060b3c16a8a99293209ec33f88390f8a36ac791804709b7372c7a88d6924523ae4524837309b6149429394b30921372e3e2867f04f6018c6e54f2395060b54a4c82cf0f0d3c3641e93c907360e64098826b00c93c162f488269de71a8c26f879e9de320cc3a783571e913b6e16b8c389dab1ecc80c4cc1825e3302766d5d50bd13b1e650873d24893a264d78bd919ae2942741c3d70f563444682816302b641b468c847b2b3530763e78c1d19ed2f1e39e8bc69a3f1a9413692eb0f4620f461e4c67a3ea3b425ffc1e717fd2fa631e8c5d1836250460a8601852a1fe21f3c26b07ce1ea2110c65f2409086e6c691d70a2d079e30081e70d4e08844788aaf04362ab46338ebb23721fdc4e58961138e2a7c8a88aa2961b1a9c3e18e048443) (q (ReplayFast.packedGroup 6 0x23c0f382bf0ef230ac0f98787156e2b1c6fc814716411e1e3c389a1152652844f68a3f1516269c54449a18f0e09cc19589a115722ac432286f30b2a029c4648e4693431e1c1fb89a114a11e1e5468ab304e61e1a528cac919622a2a4d3c9a712e51e1e56a8d2115ad09be097839b073e0d0c1374779857e1dcc0f38e031006150c3ca854703e61de488c8afb12e645b413987868ef32bcc0f9c82d03e50afe4168779057e07cc57742bf8a8e023c56c85431596380c3368b0129a2165415f49a78b2a2f9c60d916d04ee297419687010ffd1de670185470a86023c4d3877915f62bb456b8ab913422b223bcc9a703ce151c2a1808f0ef22b545288c2b15212c8662083d726461ffa528cac715e60a3486e82cf1b2229ea4d3c82d1ee126760538ac28ef319142a185471c061de40cd81e710061e54047899d1856341c5468a8b151226860608595252d2676322819b051a3da468389652b491de60f38547007a200c2a18795105a023c16f899d0d5e098c3bc499d950629d471a8ff5185629ba3f0c82d16f61de20f9c1f30ef317a48034733905a34dc4d085e886f359340f388032a5e1c0c2ab89ed147e030c1bc91910102151c5458a8909ee0f5c0ef866f0c3a27548bf88428c3b3a74742437983ce59342ab8a6f138e270474e893d17b245fc51f89ed232202042a38a8b151213dc99785a71cfe42fc1bc42118f8a020418885eb09021a8476c83cd042229e453d8a7d14e61874542421181020c443e28481079a1a8476c85eb0182084452d8a0915da2ae457e8ae30baa0fdc9698965138219946fb87f902aa35ac54943cd8d4220e416f8c7d2299084618886a11db20b7c04087c5090217ac3b9821115ea2b041fb83cd15365694167896512de2e9c46b867b144605e40f3835123310f3618886a10ee602043e285eb09020b7c1088af5158209ec63583f725c6322a108c2df079a2adca348037042209ecae38d4e84230b7c548821102c25694167835112de466442d8b50879b3b6416f80c1079a1ccc1fb9311112e310c1ea83cb12e625e401b897d11ee1de43658935092a111c59584d4879b1ccc55a8d1b079a274c3b8c27b2b8d18e64e9931c8c3b1ccc44b44db8b4a38ba23ec7f50a2d0bc633d82350ce9092e05686e28183012c7c680c1293220e4125847d299a136c2a18f5105e2079c16f87c525d20d4463e8cf089b70304a4c95351f1911f6060949905ca3e3441c86ef0f8a4ba426d8cbc8497092c23e8f2e84970304a4c824b1f1a20e43568b6c88fb0304a4c8f39009600b436f859504762d94620424b9e720304a4c804b005a1b7c2ca8f8d299a092c38c861d1ea21be405386391d7611f4139903727de011a31cc7c110722dec2f494f08c3b0304a4c824b0e321f04a668f3900963e3441c85f918be079c6498b7b06ae53c43aa8b8705eb047c3f0424ba99a3ce40609499009600b436f84f90b2a08ec76c8f8d0dde200c17a8f510496316430e86ad23da3cba30ec0c12932012c01686df1e7208ec7c688390dde187438f879f09822de4513895c8c3b2c84403424b900620e435782e904da092c97587a9024a1c7c2608c7a85eb533406094991f1a0bd42fac84108550bd662c80c129323ce4025802d0dbe13e47c688390dde00ec4ce8f2f0d5a13a465a8547247e1e7c7e5877084770304a4c804b04761c6417a802d0bb61b7a17ac0c129320bd40408f5085eb08ec2ea87188477023c36f823b05ea17347a842f581820204a4c423b9f1a0304a4c85cb10721f04a78808f0dbe012c76c8f390b2a13e411d8f51247e1be479783d70a2e24c44e39251064a11f417290e68477023c2e686de818308ec38c80c11ea231040258ed90e1a3d9c3e789b7135e31445b98bd91df2574c7bb424b84da4bac2fa824b073d08ee0608f5100963b64655870d011e1b7c3e780f18b9a163c4d889b9183625843fd820911f613f46cb80831282158c68c82f5280503067c686ef018208ec2748ecd0dde3e34025883d047613a44c280470fae26bc5ec803b0182172c3e68719100e1c7ca62879f0aba099427686df01e23ce49b485410c725814098800f00ca12e47bf423b81823e3479787cf135e2d24528823b04da03042e58f2f0f9e26bc5a48a5117b21c644058349100e1c7c11d8f8d107a1bbca62861d134d29462e58c41011e39b436f40c19f1a0304516c83d01c1261641e826d130903067c6883d0f9a31040258ed90dde1c640608c59008e1f5c4d889b7135e306c5b98bd91d8e08ec79784e9145a09ac2ae87a90e3e13b440486770dbe05f4528803f0b36447c4574a2d9f1a030411d8f2f0096011c3eb89b716e63b6438c8c41135e2f6476389b1107a28b4528c04b19563d3a516cf8d145a1d4e9b492c48477012c02387d7136e2dcc76c8c41122630a462c8f8d107a1f34377840f0d7608ec1278fc10ea63fdc3cf475389821984846423b8fae26dc5b9804b1db21c6462089af17b23b1c4dc8c5b1f1a20f438686ef0f521e842fa84e70446092c7b68753299a0b5c78640c19f1a20f4377826d173a04bc09880c1130a08ec797498589d24cd211dc3491f1a09b438c883d0f9a31040258cab0dde103c01e87cf135e2f6440491270e3e296c97594c509da139c27086df00ca003c639835316e211f474440c19f1a09b438c883d0f9a31040258ed90e1a) (ReplayFast.packedGroup 6 0x1a547bd87bb0ca60eac03a83d727e9126e1f68f4285ef2b643918ad684e331745f385770ccd092e17b808f095a148439182f704962aa424d80b8849714843918c43157614f43548a7f006e0bdc0478a5f141a1ce4b3f863f29a21c5c3e182eb2c9a18841258fd328ce0b943f18d751ab205640af827113822f646cf42718c7e455c45a8f151a32202c1388d551ff11f8e4b2896d16d22f644b089c91906413c45a46218e46297c31f93f529360f5c67f8f8f22d625b45b4827717f22ef44e48cf51aae1fe47ed88de8a4314f417b808f29a21c5c62186a915ee2bec57e87310e5e1484571824b27ea02e40f38ab914fa296c504861d87ae4cbc2d385a90c42271c74e861d1cfe3462310c84303bd148657b82f7011e2bf439787310a7a2bec3548a7d18862ae452d8a090e2e02b4a6885f9208614842c494c70a0614ac2ea87e90fc6207c3fc83250c42257c4ac8e6917b2358c641824f2cb91886305915b024a07dc310481f9392272c73489611ac6094c8ad4521811e2bf429087f685ef14f4a6886a90f86310c17b8afb14fa1d1657b8ad715721c7c3a28a9302c20b3c51881e719262bf4398872f101a207457183330662326c40f808115911d1657b8ad715721d1457e880d15c647dc2a193f50b2a3d6a406c58f0fee174498589ca8e8b2b5c0a38fa317022b8a17bc53d0d52310c17b8add16022afcb3f87250e4e051c59686f78bc625744cc814715d22a0c5338a150dee1b662e69117195d178e5418e9d1c72296217bc53d29a21aa462185e3028e0bdc4f48a3b14fe29dc5398a790c7e32d217bc63f0bc6051c62182f715762acc55a8013138e3a7471c8c7715110bde2f1853d29a21c7c64981e705ee1b642618c7715191b6664981e7028e2dfc2618c77151d130e1678be285ef00dc38f8c9303ce051c3368ad915ca0bdc36c81d3046e31dc54a95a52a3a22844b242f78b1e130c2e78443094a10744878c1b11f625f417b87fe8db3297c40192dd0e89178e29e94d10d521f0c621863f095a1c8c39d8739157629fc56c85e30db22da4499880d0b2a0204565480d957602045b393f48db356947c78a9507ae47dc2a18aca8bc7297c50694d11fa6163c79085d1101a1b644e58e9d02be25846ac85e3168d32ae2a191f699371664a6c4b7d96fa004a156c2ad15e92dfe2c78b7d1cad14f66218c9b195614f4ade94d11db21ae43ee819b19ca1c841568a0914b62b5c0a38b7f1f4632c2672ced919562bd45028a5715aa051c5bf8cb58b1e32c60098d471af60f545b84cab956e1c8455c4c4398861a9c64dd5bd18f72c0c639c71f18bf1f041ae882f1045310ea6886a70a7a56f43598c4315fa2bb453e808f028e2b5c5bf8013138e3a746fb944a98875344353853d1db256f435987210e4a1c9c57a8a7b011e051c56a8b7f0b1e004c6a389c71d3a56946ba917302aa1a9c13d82db057202846b48325011e2b5452b840f0b9a13f46b98a41109b4154712453d95e62c043908afa895b12b457e8b03055a2bd43538ac116121bcca85853d0fc912b658182ad15ea1a9c35484ac8af32bf431f8ac116062b443ca917b109a2da419289c929f912b657e863f16060ab457a808118e212b413d82db1b3a15e229ec08f16060ab457a86a715822bf40fa8a8516121c5c1258fd3099e00dc6218cf9138e272c74f8961083a14f46f04c43811e2c0c57e87270e4a18fc0fa8a85161229ac50c94d10b4a168c40d86630cca0f2c79f481b8b4616942678c5d132e1bdc5a346d9a9a22bdc58089691ae9141e672935889370c4c0fa94d10a06545c1418b01011e2c0c1a882df2332053424d865125160394243449b829a05e457795bd0332090478d43138626102e58d85b9240d0c4e04785030f8a141c2c485b3270e16e457281f70db227fc0578aef28ce102ca6a831288172c045548b0314be283454a8523034243dc883912506fe126c0938abb0e7e102a36ccb01011e2c0c3e28f81274e09ec38f81a128ce0dfa283c5030f8a420c36c8f810caa3a5c2308ebf1272141c40d84f28db3140c3e280af0f7e310c36c96892bea1514916937b07c9310e621850313fe023c58187c518be316489283132c99317e05785030f8a420c0478b030a6657d403a845f2c9a444c27982e1264d316628189ff0f8a420c047911b07ca576c0318f8929f65a2a58dc7c50506184458d4c438dc6206c2a185030f8a420c0478b032d12118488d8075224a59325accf5f15e52c6e28187c52a2e420c58d80e516b216148e8800f255e3a62620ca7d208656b2406c95d138e27543fd87f704122032617c0a117dd20362e88de1141a20325cdcb9b08912fee293928b001d2fbe1928a50973b0b84686939d0afe334c6be4b878e46242a5bdc7c7106a474c7274b798ef61e140ff822b1e552dc626789c9139639a44b0877b0f0a07fc1158f2b04aa445c74788c091032c8c6ef88809657167c5f74b218d563192409c8130171297639785dd1d01294613d95ba934f326c9ee49a18bd242f4007482d960248ec57d47e18b36219a0a3c1472cf51e1e3968f6a8ef323346f1476b864a0cac18d81e68e6702746c345e79252135215fc821261a17a204ccb91143a28dc04c93e125c907ce31e83d717f633aa0a3c35d105a1f0470181470e66208c3f090070ed6179c9bf41479c06200c2a187950a8e)))) (q (q (ReplayFast.packedGroup 6 0x18f45608ad10f2a108c30b827112751a6633f8699102b19fc077864f15822c0c5848703102a1f923b8cba7173d1486327809887e70a3463883f301de084458443f3950a0b3c5608037036e29ac50c8161161214843b983f312da22c446a81af035600ac0bc86f71bee2bd43e1875d8d42242237bc2270e1a1c3c5a143f395822a140db81610a421bdc584875d059e0a3401b8aeb18b62ef447b841d08360f1c3b886ef1036172c8748fd10bf617fc01380c926a63aec05081e505062cec3e2908307e5206e1ee81b715d62b043e28af5143633ec3388adf09ea407ca8b82831636195429283f28ee323dc5608a85036e148437b87711fa2332c29f477195822a1401b81b715d62ef46ab86c90a421bdc5358a190a061dc457a8df712ca2e9c7504771851a06dc3e1864f0f7e0a0c33846f787da0fdc4f58af48a432c241678aeb14d62864581870314621f940f38521177a3e2c37b8af48a431c0c0b0896d1396267c9468665210a14847a6864324b11d7654281b715820b3ca9a8b030e0628c43f281e70dee1ae43e28e048def193c31046998f2a2b446f98d288c2f2bd401686168c634944617924e88c7028452841b7810206da1b1cee7175906de5688b0908c62a143ca81b715ea00b456f87c50b2a0d8c54d82db1492108c0aa863d1c310d8e1b18b08836f118c0db8b030cfe31c22f6c0e92a2d0d8e16f87c5059e43741b141b79612118c3b98ac10e0603bc2f681b715a24cbc2ca8adf005a193c48c809985b609ec6ce8098836f1f142a185ed03ce2a148fb81b7153517b62318ac101022b4405c8adf0b2a4cba2bcc12f135515de1e38ac103d64b0438f875d2a5114f68f4802c88c720ec2a384631b562a6a08ec11d002912de13e8dfd03da2d345264463851a34fc3568b031baa2c242f6870316d21f1404082df139200b45688adf0b2a1ffc19583639872079a156c6e70dd612dc231424b932a1e0a122c36506c6003a0fcc5471f96151c50191c281df091454d80ef138e092c31881f9048a2a6c07789c71d3a2bf45818ac1108238e4542424b810207e612580b701de27247348afd16062c2437981f91581092e1258a85224a091454d80ef138e24c46f990868497091454d8afd160603bc8cd89c6848b03bc4e489811cd2271c74e8a6b15fa2c0c05b87c50de22e544858b091aea3e640aa8eeb03ce074c1228aeb03f21dec263824b0a1a2132125caeb161229ac50c931315a1091665591f70a8e108a0fccb031aca2baa077c0ef15a2020457e8b0301de2c243798aeb15a229ac50c80b7002633e456f85890b4a168c28181f5150a091456085450a560f1c7c7896518ba2e2c4cb8b8f172a3b5cb29877b087e21ac02884c7117a248c223800503f20bacb4442458c7e1bcc6b28999132e3a7471c8f8f15360f1c17290f9048903be57e80ef15d62c0c98f8b0881df2c2457e8b030de614343fb859515be00b405c953d10760b94501827b0af102de29e86f7055a092c38f80b7031e0a1c76786990806149a05bc7f11f1a092c2568577055a1bdc3f887710e3e02dc62f8afc816f1c7c953879518be37cc5198ad1138e270474e893111e6363405080ef0172246413d8d9d016d204e16f87c30c06130496892750802149c05782c481df29ac38f88131fa2158c07781dc90272b7c649882f0a16079c7588a8d12ea436c56147718e3e1dc23f8c71f18be12b458447e999be29a449d47758a92357237bc4ad04960ab437b950b0f8620bc81846f7855a12b437b92b9158212b45848f750aee07d43f2474580ea0ada37bc745095a1c7c37b877198be2a123a2c4ad0e3e317c56046f7855a1f0c2bb84ad04961c7c01b86f718e62bf47e98a9b099e0b9458487250d2a0fb420e8771121d1c963dd86530ca201d41d546f78e3e317c7e994d102c20ab43e18577095a133c3ba85510dee163c3a2863f1af51bde57d8b090e4e1c9437b4775914a1dd47918adc8eeb0584167871f1462079c6498afd14321c9c392863f1c72206c6bd46218506204a156c577095a31cc1564577895a31ea285c2e51dbd12b62568b01034315dc9fa84ad1006188486480a70eea59340d094d109e2142a3bac2df2b7a1f0c61c4621ab7a1f0c125827b16da15dc9fa880312c63f4c31095bb06ee3032310c0a1181a0d245aa45778aee56f412587c305ca36740748967007a304c66985068c0f01d450e4577895a200c12595bd0f861a0c7e98af714be28348648577138e21922bbc4ad2b7a200c3e190c905be3a7449e857707da3d0c56c8c3909e259322bbc4ad15ee56f4125871f0d32063cad28a7e895b1c8c2568ae30a7b20ec12582a0895b200c3918afb0e5e1cc425690c90a7a256c60d8f4d21aa18843918afb009656f229ec72315f617e429e93f5285a15da29ec803095a43243918afb2b7a181c53e82cf29a2058440e83310a7a4a9c55c453d8e46296c504872f0e6214f2310c7f70b465362303d5bd04960ba44b3803d173912b639195bd0496181c01e87c318260b942568cd314f9181e12595bd0f860b943f885f90e462bec2a293f5285a15dc4ad8c1b29a234ea2bbc5d523e2181c3ba892f138e34ea256c19b0e462bec52d8a090e5e1cc44298037095a244c74f89990a42257c29ec5d522b51486129870b1ac512b6391904310a6092cade87c305ca1c7c620841d07da) (ReplayFast.packedGroup 6 0x2b42a283e522361214aed806100c61dc48ed8939097a344c0f792c0932b306c42b832b0ff63a8c35f847b1e9a2f2c00388db04e6008c48cc15b10d6213c45e888b060d1f062fa8c1b06564284a7e8ae517960c4c56c45f58bea306c85089951072306c2fa90a1132a1f04016832b1232193ca654995a92a38ea48cc273065631843e0802d1232306c85089950bea1f0c19582eb10ae532c3778747221124662fa87c1005a1f0c60d832b05d6215c37790a129962b2c327874710721a8488445f59232318460d828d21422b2c2fa88f791ee0b3c53a49198f8200b460d90a118c2246441d8273065626543e187ec932b1a843548dbc92330cac1398d148f83306c48c82df0f8123de1958273054a2ea414680a71d791f0660d87c1132a20ec8508b6318360cac5658685141a165447b499590763184561832b04e626745a982a514ee0b342bf49198ba638ea3e0cc1b06561f045028ac715aa37e466788f78ffe1be4386870f000e236c630832b04e63b746b786410cba503c0ec90df26711f06139863d0d0a2502003c8f7149624645318c610f82001c5d4815512d6058451d496b910e1abc174826d0a8a53da3e0cc1b2142297a003c8390f8229ac04092e9000d1f063e08481059e28ea48ccc61065609cc48c80a112d52466169891892d31c0c2d04919983624645278c6104e62ea4467865d10ad256635292ea923323dc5258c1b0656154428188a50ff61624297922d078e0b4c3ea8919136e294c4898541142d24663ea89b912c2175480248f79fde31842ca8a4f2a8e298c053832b04e60a94286802d059e19cc51d48df88f211dc3ff46238b3638ba298c7cf13622f9c5f593bb23a910c61ef92f90a61099e04781b71712023c0db82e10f8a07d413386a9005a4e1c281908308622a6c58186b3158216cc57584cf161216e42c49207155e02f42e590f6886305b413d82b91f0201d2133c08f036e10c49c385b904ce05b413d96508863023c0db82e1005a10c4730857f0c461522133c08f036e07d458187c505c216242819387224a420c584803d1afa099c57a81cb0c7a05546bd48d5864a38ba429c0e50641213665b800e903700740074813831e20062938a0e8bff0b4c58345fb85aa2a122e7c6a509d9131e26385cf0c050bfe13d82d705fe3022238c15b0ccd0ff619481d8853f09eca4b425b96062c2438195691362306c12d8df31465096e5848b030e0655a4583829f15d626c460d8f2115be140c62e825b07fa198a12dcb0715d60a7c5848b030e0655a44d88c1b1e422b7c281863b0c7a18fc5ea8af515fa162412d8d2e853f2c24581870315d655a44d88c1b0a1a26bc5a489b71cd231745838a6b1432103c14f828d08e2190c3208bd50ff216942d184a71dfa47d447e44a7840a3cfc44e4471881e1c0c2868a6b143250843318bd50ff216942d182051a32219c426890107b6420424c85fb108609442d0429faad226e44b08c5b135e2d244db89b115d62c24581870318362a6c238840f0a1a31745838a6b1432204c0b0829f150911c619985a510010a7e50c8a6b0e061434207881302c6066c734881b0cc62134400829f053617fc238908b167a1684253822b282517fe0cd840f0a1a39a45358a1910ce2de4430890100720f6c84085ff019121362d1886716f224042fd94b690371c0c42b8aaf0c7a383457a48139b4619ac3fb87f90c8216942d183311e511dc649c84f30af916863e78bcd0f090ff61e38e3317a9044e1fe904507b5043e32180d784ee232204fc5090226043c06b8461013d14b607b80fb01910ab600c86570559148638689692bc505068c58140849309242ed852d15b90fce38187f713822f64403853b0e5e2c5c48d83f308d60f4422443f3a01e351a0a0c1410d4e0fca27dcfd1292212b4714414187e614840a044ad8ba61a144e98c1b13aa24c428c8097159e004c5614141836e0b943b887c304f6304c01d8813095a172c6ce8c0d290e149c1bb80b51766100c15a8e91028213ec2c144ad836e5344256881b13a6275c4ec8e6912c2213450a8a8316022b3c57d8ae90b420da4852484d9836534417287f72b8e50b240dc807036d204e0db877129a212b47e885d31c22174c5808afb15ba2ba402d918913b20f1c4b088128ee300b47e894d11d5609742e98e0f16022b745978af28d332b5c2ca8ac8883700b42848b9086e7028429a41b796120dcc20d8a9b0ee2151440d80ef16061a6457a8a8502c206dc5758703182a14945b48adf1392215c20581e690371ab46f54771950a06dc20d8a9b0d321dc458445258a4a004a3b8ca1914d62bd45688aeb005a2d5c2198adf0c7a058416780a7205e38647e88bd7125a24cc49883d907a23be41fd8ba716d230a48a246998f862a1420d8a9b02c20dcc0db8aeb059e1a642f58b0915a21e545959425192d1a665818a8508362a6c1678373036e2bac5848a3103ce1a642a28b0d06e51a6656880b90c2f329456f441b86e6106c16d867f12ce148407745259376271a20dc37307e730ac13d87c505ca0b1c973808d028615146b4837718c50dce0db83f315361a6457a863d06e61dc4486437387e62a6c5428ac1036e1a6457a827b15d60b9430b848907ee00dc7c5841d08362c0c26083c7107254d45848c2b0422149c7aa874b06e6372c52880650a4a114c248461795ea)) (q (ReplayFast.packedGroup 6 0x405c49280b2902b299c0d6890902f206944558007148630a44db9017284a298a0d2c1610112021416781a48fcb0b443f0c7d1124a42ca3e0c913252906b60d687cb0c9e022453387c114a60b5453186a10d4e297c52387031ac6265c60d8013149e34ec52585030f7e09ec51f83050506290a3e0ca67035a1f040d682cd0f96022404586a10d4e297c381878513323a7c8808a470a8625120d6c7e114c61a8452f819b035a02cc456899914ce022404591b4835b1f8453186a114be0224042808b0fca05e40d688ad133246d453347e58fc22ecc53147e18f96022404287d7136e30a448981ad02f21f943f08a5e8fcb193c042808b0e8e1a8c34f8d2d148d1f86044808b12d2299a3e0c2d514c51d368be82548c2f3d0c56c46119e862b722ffcb092a420c522fac533078e12aa2e7c7f917463684197832d021e22722bbc63d284115c613d92ec8ab309ec03c44ed825e18a4219cb772989099e0f2832083970b8c46c41c78a821ed462b41b780ca4da462a40ef838e06dc42080ee838f06dc33981cb005a10cc56f8af50c7a2b043e2842315a203bc0db83f704ce20dc3578ee9161200f454d859505be349470c892d02aa2e9c73c81c684cf2bd456081cb15a200b456f8b0316121654381929683970204077403181de1b8c28185b30a8606dc2b8911b2c525a2449c80310aee1bbc73d874c81df06dc0778d5d09da2c0c0e581b716121c0c13387e5224a2b02133c4ed16062c243818af50c7a072c0778aeb04ce140c29583c70cc625b45de8e67158206dc89281ca83ff07fc43741cb836e03bc6ae8aeb09da2c0c0e58b0889db03bc44381b681df03bc27685450ab2205454d455981de1f0c0db82e90d5213b42a2803d051a2e32077c1b7171203ba288c5030afa09ec22c807881df13b40778b09160606dc2a28ac10f8a144454d827b00f2018c38187e504ce140c58d861108b217cc3df80750cf24dec62c451189da03bc5848af50a8a2b0458183f715d606dc0cd8a1914d61c0c3f2826716362abc1828857121e271c99d8e9d16e23052276c549036e1acc18881b716122bac5818e6103972b44016861682eb0ba441c826d0d5e27bc77481cb028605d2088cc610bea03440888305160e51045424263ac863532088c4ed04c617d406885590046001c46d8c1b065609cc5758bcb10ae1fec103847b109e222c08844ed8bea03441828b0705a609cc00383050bea156406889951606098c0ad8c6106560a940b184ed18ba306c0aa85cf04da14422e7c0a1130a072437787ff0b12029c56885410a6a58141e3863323522bd2288c03d12d513b60118c5d0b9e1ac43528adf15822bd431e835f1ab22cda183c541256d098e63089bf0bea034418285fe822344ec2ac8c1b10ae081c19587fb08f6001c011886b117a213c44588db04e6352418340d1932a0c1460d832b01a22bfc3e0811081a303443e08c1b065604466a48c1b10ae0cac3fd847b0ab2081c011800711b6318413982d31e8e2462068cc1b060a044442b832b0ff611ec2ac82070046001c46d827315ce3d3443588bd0cba25040ad8d4901a20762088c55902c20c1428884ed04c60a341758a81107a0b74088451198c2306c19587fb05a63d1413980070ab2008c60d832b0ff6215c23d865d1282081c2fc8c61054a14443e0912a89db17e44cf84ec8f83156460d8857040e0cac3fd847b0046001c3e087e0933f156460d8857040e0cac3fd847b0046001c630827305a62dd47a3912b0f82219a276c55900460c1400388db18363174195827309da2b6c4cf8a810d621a9455e8af102c6056c1af863d12823564965940f1172219c0ec859b1aa1267e0b0855889db173c5c24263907a138413185f913d60c14249807d0ab2008c0038c1b0656215c3fd86ef08f6081c2768adb0b36406c4cf8af916ee05843d2826d150127ae24983051836215c2768a170a1a156460d8857040e0cac3fd847b0046001c630827305a63d1c3e889eb2255285e2ac8c1b10ae081c19587fb08f6008c0038c6104e60b4c5ba8f470fa22b0c4f5d01b192913b637784ed1ec20302131c4e1107a306c42b86ef0f3e1d2c060411184da149c1cf89eb025e2614088803d04c5156663082730656285a068c84f111615640684a1798ea3ad24cacc1b21411f0660d832b0ff6215c46d82730f8219744a043bd906a0ef22fac273060a0c0404784850bea26543e3883516f60afc3b191aa8beb0c042428835060a385c57c43b7906a1f1c3ac82be8603121441a8c050656306c2fa94fd00fe121416988350ec241dc3da8c61065609cc15280a70bea023c46d8c1b065609cc42b87fb0dde162418083b7282e1c0c5654a0990621d244d549eb873250a40da49bb94222c624cacaf1132a2b6a4d5c7c9057d267e1828a11000e236ca8e94a703a603345a3499589fa45b24b5c2dd03951f062ac92cb027249aa180c6e90dca07343d98e010601121604784850beb306c42b95c10181121660d832b10ae1c0c5728bcb15b10f96941914c860b0c1404085f4860b17d4630832b0f820c1441c83e51d6a0b3c9748a7887cb05540b0896b14f10c1660d832b17961f042fa830510720f940aa816112d629da1f2cc6106563ad416792e914ed0c1660d885701820cac3fd85890dde1f042fa8c6104e60bac2818305132a0aa405085330a5e) (q (ReplayFast.packedGroup 6 0x47c5c945118dda12d45af42398d56193c684420d84720832275c4f90b1633ca1f9c0070b2a13e43818b6f0fee27045ec8dbb07e5118e82086368593030479040e192b6180a045c0a71ced022616d87bd0f6a1ee404c92e6810f001c29f8bd71276164c62e8be718c23e1a041c2c9151d01a60f681e501be035422b806480cf10ac0ba40438bb615ea020c9b50a721b9a01fc5a71fc1007e003801f21da00e2003c041007e010c03380690a223b2c5338087114a001c34f8652800f020c5318511010e293c01680071476294c07091bd12ba3a7c8928b5a810f299c033804100d200fc02185111d96020c53180071476021c04585510112294c070858f0c1225744ad8dc71262306c523912514961fec81784eb064a118c51f408994ce019c0208069007e010c2888ecb0106298c0a38a6b0bb602242a185471496291c2ca8b648d3f020c531800725aa28ea044c08314c6051c535869f0106298c0038a3b0d5e022234fc08314c6051c5358a6700ce0104034803f00861444765800714760b843f988370ca5022652f8067008201a401f80430a220224765465392e2297a288c511000e28ec34f8a3f0f02294c32983491df51e060418a63000e28ec34f8a3f0f861aa45f285470a86300a34fc0071476020c53182e10afe20ec0418a63000e28ec2888a671006294c443865312b60d2418295451485194e043808b01c23d74641451194d6020c5318007257228ea219c7c7016510c64d889af18362f643fc8cfd10110ec62708f650c5d0e4e270800e869f16f4515401b8f72006a06cc6b109d23b842f481c9130a09b43aa800f025e33040298634816720c41d88ee30eaa2682042c0d900c9020e0428a3f010602cc141839281a33de421840b381061f541a78a6b0166294c4d880d1010a28fc1a88a430222299a068c9b1000e28ec16e8085147e299c4a280d1107a297a068c083000e28ec4a280d114be290c1368399073e0c949d0812f1386139c377843301810d3e0598a53000e28ec0428a3f010620d43e4834f0bd253c41c9ca4314ce04444254085810a294c059c0b31372258480280e18b9a175445240b381061f4a042c00714760b64042408381060b4c51f4083800e28ec16680b314ce09ec52980870116020c2c4858f0b3e293c52587cf136226e4ae3896114b6182c2e58510810702cc0418a5281670b341698a3f010b02140598dd114bd02ce0428007147620f40708a6b14ce02cc11d87ce85431d4403b423b907a09b44d889af18362f64404880706922fc41cc812f064a2ddc11d87f8816720f40038a3b01c229ac533826d010a1f3c4d889af18362f6440483491e1a0e64273832519321e92042c007147602cc52f871f0392291c042808b0f9e26dc489841d07da0e4c5ad40b3800e28ec13d871f054229ac3e080b2854320d41ae834f1e0902ce38f80071476021404587230e52296c52b818f0f96193c34f8c6507da1aac20e8a46800f001c53182d5000e298c3f0815510de028405982d71a8102ce0038a630fa226dc614819b01650696141939a82e71f2413d8bc0810737940414007800e299a044c7290112022c125400780ce0104034803f0086001c765817314be06940a3897114d5069652f8067008201a401f80431d96294c0d289711149069604480870116163c2e68703133505ce00381ad16b605cc51f890f122e044442d8a4305be0d448cc8179034906b6356831082e720e4033804100d200fc02180071d960a843568a470c7a31ac46e83f718de2432003c007147e21ec0038a3f02e60104034804300ce00fc0d694d907ba1e02003c27b000d06a61ef852a82e7001c167827b147d001e00387e514c5001e0d6800702aa05cc02080690086019c01f94d9035242ca0b9c04100d2010c033803f035a536431f800702aa022404581730d42297c05b86f1191a1dfa0b9c0410086019c034803f000e05540d694d902e606a64558c5d1aea299a0b9c00702aa066c0448085035205e440a8653176605ca40ac7c309760b3c8d88a3e8fcb0b5440a80078fca28fc003887b90f6298a3c0c78114bd21ee16881610fc11e068bb8c7f1c71001e53387e5035a28fc02080690086019c01f94d90df2001c529887b1496022404582110f01001e02080690086019c01f81ad29b21be416780890116001c3c0ca5f016e1e048cd899890f7167c8a38082800f02140438c6d1496029c064887d17ce001c9278a430172293a3f2c7e514c649843f28a63035a21ec43f867f14bd21fe3b980b7230121ee050804100d2010c033803f035a536404280871332265c43f8c1b01920b3415a83251a92299a3f2c7e5014221be16a887b010a021c16a80c88fcb299c16a81ad05760c9406089c28f073f143e741ad8f96299c0d687e51232298c3278925076e29ac3e789b7135e39a45a4886f07da09ec7a18a4f0f7e14243c181950d2d1e0e044808b0e3e1d1c3c18a5e90df193c79d869510de297a4a2c089011625a2492ca530f9e26e44b080830b1e167c52794ef14952466044808b0f86142c33f896314be221c4af8e692369221e5298a6b0baa46f240ac1550fc11f9653380890116205452f87030f0a299c51f81610fca298c3e181ad0c9e02240428999132e22b400391770352290c16681790976149c8a9486f8e3e460240aca3f033620543e18a6305a2) (ReplayFast.packedGroup 6 0x2b52215c0ef06062b0c08e83210d7e1f1456c827f14ee0b3c0b085eb156600dc56e85f913fa271c4ea8ea31e9a58d43f088c3131a45c445588b118ba2ef47e88d1b0d9214ec437874086432b641088adc823b03bc13f8773023a382c0778add12e22b541818ac3254e03bc56e897115aa0c0c5618ab30856193c2f680ef06062b0c56e842b023a2a3438185f90f8a27f480f84f521d23cd433787df0e62274c4ec8c1b12c23a8c439411d81de2b744b88ad506062b0c13f87c505ca1c944b38ab3085618ac5ad833904fa37f45c0832109120472315cab3099e09fc0778add0e0617e453b89fd03ce3f4479a8b8d0e5e207c52344c98e5e2192215d5a315ad0c0e2fc8fd106062acc1eb850d0bf203bc4fe8add0ba62d9452584c915aa19fc546430381de0c0c56a8add12e206b456c430385be1a9c28687c50fda09fc07787c5107230e4173c14106f109fe13f89e30ba60b9c6bc8ad485cf09fc4f185d3028e03bc56e897115b220dc35782e70c562aca173c27f13c6174c0a380ef15ba25c456c87c5106e1abc6bb840f085509fe1738ad50c7a1f1413f87eb15660c0c9748ad9172e03bc1ae83b51a661c0c56e43b58f8a37fa173c7c504fe0ed46c7427f8f8a2e7454682e7258600f413f86a919a509fe5ce8a8d05ce2e844f1858915aa18f41fb8bb704fe51d407481550a660f1c3338965174e2e7a5dbc83915aa0c0c5ce8a8d0f8a0b9c5d08add0c7a09ec56c84cf0e06386c05b8f8100ea061c5d94b9d851a2e746c78ad4973b20e456c8bbf172f0c0c44d8bb686072b4c0a3854301de0c0c41b8ad915ba25c46ae8ad48607150c3e2830293c71f144f18ac3172e2e74569854306052e765f186a915aa278c56187c5172e1fac5598bc10bf22e7456e4be38f8a2e5c6114bc1a5d22e5e41c8add13c62b0c5e08ad5172e305c5694b9793c62b0c5cb89cb12c22b642fc82e9105e2e847e88de097832b644b88bbf905e03ba5dbd12515652e863e287cd15663b4c8ec4b9f98d6322a5cecad315b2226c077863d0f8a1c0c8f38db11a65278e4f18adc9467377449e89311d3a18f44fe84f71b8a36347f28baf07a202840528d41146605546d449e3973a2a341738ba115661acc76f8b9d151a1f145d08ab3189e151c5698fd1173e2b5433f8ad90e06278c3fb4b9f8f8a03bc4b88b9e97431f149978b9f89022b625cecadd1a161f1449889c709022e5e5d08ad8971b44b470e917e90e334dc0f344bda23a21ea17ac36710e212f4a2b82f528612e2656b8ad315b202dc3798d64970b1bc48db4b8184fa486a36dc07f00f613ca1e0c3c1001a0d5c8d584b5896a12e436d4b7fabe2216a3d1c0fd0f4507161fb81c496f3074c0e88a5896eb050c5af4b7192c2094436c4b6f80a224125b1c543106e36aa5afc285058d2d6e3e2827d03da374a5abc7c5172d2d5658e844896a733743e14b4d9566173455a4b4782d251d25a2c0750a5d141e2838d9d01d12d0e71283a71fe12cee3e284f3001e418c8034b37893a125420e4a55957e52245df4939832a0b1a32cc1d303aa298a232c6570dd50d968be877c856302dc32c4261840a091e07f8868813f091c04f85031ce6118432a8939270e0794ad4821f23fd091e04f801901c601ec1418365090d048606087f6813f038c04f94cf05060d948e0409f848e0a0c281812119b6027c49c42478a060a0c03e82470242336c49c846500c2038c1918261029250647ab853314aa0ac416046598cb22be259acd491609027e071831d2382116443c809f00c92c5e16382c502f22c5a595cae72c7e17340478ada963b214449141e383c6019258dc0930dcd2c6631e8ac6962f0d249b348e585ca21044728140961b0f5c5d28663040e2272585c8430f8529ae3da9369032601922e7d3a10731001e00385ce83ff001c0ff49bb800e26ea298c0070a61129e00384a694d3001c7414a67800e50ca531c0071631297e0038b788fc7001c3f1461d800e187237bc0070ded086e003821a903f001c40f46d9800e1b623c3c0070f0d296e003905494b3001c68043cf800e0f3a52bc0071d5122be00388ae94a7001c72a4a4f800e2c2a525c0071639075e00381d68c9b001c3264a47800e2eda521c00721e50fd600383f49307001c4c1436d800e0db251fc00723a912c600384b0866f001c19b40e7800e039a44ec0071139077e00381de83bb001c0ee4a3b800e2cda519c0072125285e0038f2a93df001c83048b5800e22d24f5c007166925560038954937f001cb5549b5800e487a3c5c0070f1526860039512933f001ca08478d800e1e324cdc00719c525b6003940e92d7001c91b45c7800e171a471c00711c525a60039312928b001c9c94925800e4bc248cc0071fb9245e00390009207001c7d748dd800e4b4a452c0071e7d221e003908890ff001c8aa487d800e458243dc007239121ce003915a90df001c481486d800e43f2435c007203521a6003912a90cf001c81a4865800e2c5a42dc00710e5210e003884290a3001c428484f800e21a2036c00700d92056003884e8fe7001c4354051800e01423f2c00710cd1f860038b448f87001c68c47c1800e3ff23dcc00710c91e060038ce08ddb29ec4b88a7e8d5712f42fb404b80960162329cd750ca51a7e62e8c1b0ca6012c3fb4653959e0ea434586668c134da4436936a8a73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0204fc8f1013e067635386ad0d6620bc08ec3e506ba20bc0a38b568207050c0cc409f82060c4404f4103828e023c13f84fd1c26027c3508af30c7a52243c78e5c813f20bc04f863d157e051c047827f1c2613f405ece5f06ba0ed204fc09f15e62afc3e2882f017a2bec3ac8d16817b4ae40a38b01165a1afc05b80bd02062e5205ed2b9150602f448581038bc625fa05ec6f1028e2ba4047827f0b1a164450a8445020631744cb80bd0efd040e378863f114a199205ec253044a296204fcaf316022afc0a38ae90ffa02dca68918315e61ff405b8afb028e2ba455f8b2d1602023c4a4895f105e4ae404f87630eca1b847098605024a0b7c71f90b90735027e57992b9028e023c13f8a151926178c0f3897f172a242c0ea81d1088211144b68e130205006e03d836b090d002600d84df001218ac37980b7013e1c5c05e80ef011e09fc4ba85c11fbe395c31f89c713923a7449889810d9610fc08e82e51b8a493c7378665078e028426081550922535a08ec7c50b96002405e80ef105e53c40f3801b09be18ac37980b7011e18fc04f89751cae27244c086cd03a609fc365855f088627044508083133e529a004c09f00360024401876d1fa1002607787c50b9620e49e280090af1027e00d8211013e03bc05ec01b0d5d027e00d84df0c561bcc05b809f011e20bc157827f0a8a02f495c8539042e09442e685d9169a280408e897f138e155208ec0371d3a3a7c6ba8d57023902f613f801b09be18ac2bc861d1bba3dcc5a6409f8036137c3e285cb0106027c7e8827f105e53c40f3832b04e6209441083610e3e2cec3aa87630c5615e437986450c3a25ec2a988ca813f027c00d84f0813f023c06181e7011e03bc28187c50b960b7c1a89517050606940a6809f03320904191831b01ca0cec9c39436813f006c79386ae8037172c3af80ef013e172c3af8fd128f202e40f3801b0cfe51da00dc5cb0ebe03bc7e880b9003651e40ce86f71a1a27fa00dc62b0b961d7c7e880b90f8a0b94381801b068a4f2422c80bd2cb201f46d240bd8b961d7c7e8827b0c561c0c00d93c908b251e432787c50f7e0b9405c88ed1c2a28da04fc09f10063f443e28503017a193c3df827b013e02f46c786f783ce200c06140bd83ce200c7e887c50b9651a405e897128ce22ec24080c2813f200c7e887c50b9602e428186f728d225c4a3388390bd6027a37bc64f1ca11abe315897128d21c0c4018fd10b96137c6c985390d5e079c05c85030dee020c71c896516d22e2c4e48b8727d61fda37bc2e50e4a55aa357c62b12e251a44018fd11b26137c05b85cb01860b94ae689d3194645d200dc08f01de18ac4b8946905ca1abc327801b04f61a9cadd82b517220464050815509ea4ef41eb8bf5214d1abe04780ef0c5625c4a3482e50b96137c6c980b70c7e050408c95cd132e457c82f81010fb6439a00dd479011e19fc17287c50c9e09ec15a8b91083605a40a18141003506760ce8e96842f09fc2e582170efa265c60d897d0aab1fdc2aa8b8e8c572ff4572461d8de625fc4e389210aaa1fda2f6c0a9147515e625a8ae08a7312d453c44df95c612d62ea85cd01de023c13f42178f8a36b204fc09f0a0621d480f8b770e2a07949d382830dd2214c61e8216801320944108755001112263e789b912c226dc7cb8dcd167a296c1ed443b846622ba02bc7ad04ea015c33341fd85a207f2201c257063f1fcc46242f58806137c21d427f95ba07e456c808b028e2b4c381831f1586174c13f8a8d0a160b943fb932f138e2acc3538a3315a909fe0458147063e174c561827f21b6079a13fc2f5011620bc13f8488863f0bd4045882f03f22b6413f8a77063e2a341678a3103ce1226649875907c90c7e3af882f0a160b94157831f0a8a1ae40068361096a390a17ac1f9016e2b5c56c808b028e2b4c4fe82f512d22b0a17ac08b05ea2a3418f81e7055e2b5c31f81f9016e2b64381814715a609fc53b87cd13fa3b4c2678b89006e3c1c7378999132e0cbc19685a31d3a3a7c4be87c31f1e1b243658cdd21c10c7e41781470f8a3044a78853919250bd60fc80b715ae2b64381808b028e2b4c13f8a77051a38e45c2896516d22acc5c589c9172a255c79e8feb024207341ab83250ed615142c4831f0f7a34c20fcc08b0ee622cc0fc8a8d04fe29dc167816115ba022c41595a512de235c5d481e710e23bc417a41f98116142c0a3827f079904760ac8a62811751cc0f3811d15a603bc13f8a770f8a27f456e808b19562b0c4728685156607e456c87030cde1874215c7311bcd07e608e8ad30f8a022c6558ac311ca2acc1eb868505ca09fc53b879b15aa18f44fd8271121d022e08e8ad3107609fc53b8a8d08562b6424488d316d200ec16785791586022c55986ad09d207e491f4579823a0204569448995ba51cc0f3827f216a29da215d47303ce03bc13f87730aad0c8616d87c50f362d8c5244303a98a13842738579001d0ab6031826b03ca0ab4a8d411d8bf209fc19081e7018603bc08e8add15b219fc56a827f14ee18f419081e706062b0c2fc87c513fa17ac5598fd1006e0fdc72d88dd0fc6270448690d71ab2455c6ab886b14ae523a190c321291a2a32190c7c506062b0c08e8ad90bd62acc13f8a77006e2b744fe8161059e0c842158e9d115a23440d581af005605e437b8df70eba) (ReplayFast.packedGroup 6 0x3ba43cd832102062eca1b1ce0713810abe03d807f29760946128837904fe1654724827f0b2a0d8a128c37904fe165427c8251011620dc974877306c217e44f68a8914de0f5c01b8517126624c448989c7211a1b5492884750e1e107c49487e1065e0aba1bcc2510116143401686a119b109c61eb8f8e84a3022c0a380ef0a1a094413880b906f109c61b0827f04e22aeca41870314c109c613f859509f209441b082711d5e51aa138c59509f23abc54a425186c200f404581470a1a0944138827f265213e42ca80a70d2224c44e383639c760aba1b0c08b0f8a0d84286808b028e151c1b19473107621041f983f583ce155c07743f3828e280c99443e58bb60fca1b1c7c5189e05021b0c837140d0bfe01280210a390b9e224856685c312542508e6e823b23cc4ed4097938218fc48b408b812e022c28682df2cf615243538ede812f022c28680970a920b7c4178edf27f61ab408e4097acf6022e04587c50902025c06182ae82eb17445ec880b0a76238445740db8196323a045c08b012e036c286802d04fe4ca40ba8a27138d05d63e29249284a079a06dc08b0b3e03bc004809701b61f14a12837881b703bc170818f05823834354818f0f8a0d2429384bb29d6193c4e080b71939025e045859f012e27544e9893118361fec192894f14a1025e04593ab01dd022e0ba80db01161a9c12e8c770a1a036c04586a7005a09fc5708975012d022e0ba850d011600b4570825d04fe14344ba850b012f2a3c27c817515ca342c31e8703125a24cc49888c916d2271c60a82950ffd022e0ba8ae50e0614340458975012e2a3c6858931138e1ffc19582afa8e6079a04bc17515ca1c0c286808b12ea09ec5b682db1b3a1fdc4e38931012e02845288a1d06ee3bea045c175011e03bc286808b01b505d60d680db8a1a1f6c28682e704fe00b40ba8a8f05fe0abc5728703156a14340ba8a8f15c6036c31f8b691b1227240508bef0ff10b9e157836115c90abe0ba8a8f0a1a1f140fcc5491d4905d62868ab5051a0abc17381f9005a02e40f3815106561dd40ba8a790f56376a173c2af09f205d2157c2e715ca14340778361055e09fc05c81e70eea155a0bac03d156a1f140ba8d2286c3165427c8eaf15690abe55a850d005a0abc13f42e78a1a2ce2157c84715c10746197886a8023142432785e10bca15d400840ada32e29ca04fc6cb0d9a110c222865881332e2c46486cb0d9a09dc222844103a228ea043c099035a02b4043809f16120264045c0b904a20b9a043c09f161202b45808099159e022c043884105d22ba459782af15e50cd649d893d17ce27546e2851907a2260a157cfad0131021e04f8b09123e2c0404c80ad159e1f140a08a99014e021c5798b5909f60cd42a382df0ae62c5a043c0ad0132027c0a08a99159e029c541808b2b062c04584891f059e021c1f686a7055e02b404f8b09123e02644038de909590cd641d84ad100d037e06f831c855f1f1438f8c9f0fe1092e1e886410cc507ce1ec85931b89075629d8864813302b4567809f0496022c27c868b157e2c2450a803d01322a6468380a70a3624b45d3827115e6075431e81f304ea2ab46d38179191619dc39f83f484e33e141428d7c813309ec15782711f0a193c056809884e30b6c55f80ad159e027c125808b09f21a2c5848af30c7a09c449d8934855f0cd40568acf013e092c04584f91a0e0abca468aac866b0abc556828305c24f341d4809f0496022c55f80ad159e2c24579952106690abe1d48afb049602b4567868b157e027c584891f055e0d8433f94dc86c34c1457942af815a2b3c04f824b0752022c27c868b15323da4496944e849702b4128824b13c90946339802c849702b40168673015a00b433f8b0105b609ec567868b157e560c6ce8a1d0142146c4998b6922f62bec327841a83ab027c0568acf15e600b431e808b09f2469a056c1d515e618f404f80ad0ee62c2450a87c504962ba441b8b63140e4ba454c8fbb157e2a0c01b948906c60f1c1e583d50dc6022c48f84fd11ba373c72f890d04ea1cf420e8d270bcd092e2fc81d515e618f404f80ad161228543e285d50496151455f94891cb620e424082df150631f401b88dd121a355c52b89d519060d24678424baa6a02b2112cc3310865a920eac3dd015b020405687c503aa3ab454141d58336027ca3680ad16121f340ea82b10c9e089431085070ded089605687cd013e2c24a3681d50562193c580872f0e621c7c0cd8ae9142a1f1404585ef05be259c55f8b2d044a18441f68d9b187203a437b94871b4a01d422e844f2a95089649f893d1cd2257436c870722b107565808ae9013e2c240568a1505be259c55f8b2d03aa140c4038b2d16022ba44ea89d71d3e39a484694071aca0f1c1f694d113a227fa0eac08b252613f4125866f13b2094c5b840ad9602027c5848a1515e62d6431e80ad011607545418b23110227540be817b1bba574c6648a62842f1344028892a83ab4494056809f1bf5054e3e2854523b102b604f8b090f8a02b45948545295e027c58480ad1652151428187c503aa54bc141840b2a2e1a7416f81a506a20cec0a681530331075629e809f16122c045798b2515f502b6579863d013e2d6420781d504ba1b8ca4483c714aa2a0c4f086e30a861f1437794d1015a2f944f341d5881e2bcc04f85f90996)) (q (ReplayFast.packedGroup 6 0xd0c9b4832508ce07a4050822b0aea006419c8aa105ae0d3c55983e309c6071c4d2843d071e2d7c3468fa4869f119c11585f90a1a001c13f8adb13fa353401b89b11372306c62d80c9024a0d3c56c914f1c5e03e4434422b8bf21434003827f15b615045598d4d006e26e462d80c91c5e03e42d58859025107a623393690bf2143416b800704fe2b6c4fe8d4102aa045c2a08ab31a9a00dc4d889b71372306c6148c5b1f821fe471782030f4621a208bcd410aea07a4297400784fe2b6c1158573022e001c56185f904fe2b6c4fe87cf1362306c13d807908ce0dd43fb87f9048e08141968aa10ad6383456a437586ea1c0c56c43758ae6045c0038ac3059a09fc56d883d18ee2b7c16a8a7704f60c8413680790f9e26c411d95c70f4a1c4c56b419384f601e42de8321107a28ac317819306ea15d40c382c08aeb03a461384fa832709ec03c826d07320ad4293816918a603a40c9423998ee2b7a0efd17f1086077a003c5751542045c2b9827f15b60b5411c8ad9064231dc56f8a7704da045c41e8575154215cc14682cd04fe2b6c4fe87cf136226bc62e8be7183608ec0e487a70f4a2acc35286ef0612001c56a423b8e3e08ea11cca77051a09fc56d89fd0ee61c0c5ea87cf0b4e16a44d889af18ba306c8a780071b422b540878efb0f9622741ad8405214e08e455945758ae6045c2ba82eb051a0b3413f8adb13fa0ce41a88e0d15aa15dc56c883d197115de31e87cf13623174af18c1b0e062f5460a87f90b5208144da457584fe08ac56d411784fe2b6c08b822b85aa29da08bc27f022e2b6c3e789b11836174c3fb870315b21c343878ad304fe045c5618adb0f9e26c460d937515ae26e44b089af17b226dc5b98be718ba174c2b982cd13fa1fec192822b0cb60f5c4d48c7715aa2b7c68e8ec7044a48e4529422b8a2e147c0508e8d20e1045e2bb8ab30ae6066c13f8ad315b627f413d811715b21f3c4d889b7183639a42ba8aa100f2455c8a784670fe62314267870322be358c1158254822f0b342b9827b18ee2b7c2c68aa106720d449cb8b1f022e04ca2bbc57304f615dc56c8c7715be1634550833906a20c742e0c9b3272d16362b9827b04fe2b4c1668adb13fa1f3c4d889b7135e306cae38b7317b2455c7ed8ad713522b542bcc63d1d8e294a2bbc27f15b615cc13d807908ce2b4c207850d13fa15d455087cf0e062f544d885a518ba306c8a787f90fca0c94480962f02aa3bf22bac573059a09fc56d88d906a23dbc0aa857715a915ce13f8adb05a62a322afc29b0ff1024631e827f15b60c940488a8d284215560aa829e86f303ec4da40918c7a09fc56d8da304fe2b6c31e8ad306620ccc4fe829b0fa226dc7348b731b9a125c0488ed106f112561b387c905062e4c08f849487230e2c1c882bc827709fc56d8ad91386081c4fe87e112521f0c66e86ef0faa26dc48985f909ee155437c865d0dbe403409d889d167e157c56a874700162acc35184e917bd157e4d78b49136e2dcc5d783f9089621da2aac27f15b619844e1447d8cc211f22a9c27f2a022b6a24cc9af169226dc7348ec509323bd48df45478faa26bc6258e5916150a26144879289f703a45a244f19372258485588ae89bf03144d044d99d8a1c9c43244cb936223ec60d858f1e421b1407844bf8c7a322c1788b7e89770f2c331420b92ba271c4ea8ef90c061fdc3fd820b08ea2512256c27b181112864658866892b404c97f43c994ee023c542401f84fe2b6c56180a717ce146c1698c610a3216a42d3926902222a844be8c1b13fa435468187e1136e26bc4dc888f18522dcc62d84951bc60aac22787ad0fea0f241d283a70942007c90a44a186a2174c56184a11bf22f645bd8adf1b6e5a6443244a18ba619d449087290d32388c4c7449584fe2b6c56180a717ce27f428d83d1014e2f9c28c85a90b4e306c1698c6121aa1f0c24a82a502762cfa24ac0a705a631845f385190a360a541108940889f0b4c0538de3055609d459f83310f85109e7aa8b770f3e1574213806508a612fa20fcfdb0fae3a044d7873d17b221ac405441b936226542e38a8c8817190c3208a3a87e7060c17e87e486f71edc15f437984aa0d8e03688c486c313a42a095d50bd21d4c31b826b025e1a4c007434595e62b848108f2086430b5c27384e10a4e3c3217fc3970f2e0e6a114c5a304510abe29d88af101509be75187c284a314ec4574249a51a0db2044cd9d0112359a0d0c5db0c7a2e9c47988dd2d06574c2b083f916a9022ea98837a802300443dd808b034220ec6a541a1855e0d84286808b028e03bc0168b2904fe13e42ca83211276092429f932f28c102e61a48cbc8023022c128836105ca0abc286814701de004413f86850b2a02e405b86bf0342271c49882ff1b8a0f5c1f28aba8343165492886d5064a1c0c55d83d721ce176c28b863d124a24b205cc5950a1a1a141b186d50e062aec1eb8dd92525004615782510116051c077850d002206841bc4011907600b461280b90f8a0b940088d53047a04c413d95bb178a106a008c34327920d148e784592cd61efc008965900f6530c13743798a1a094404587c512c6220c17282af06c2030438b83791d3a49e40aa8d53279246c422884d92b6d0de6128808b028e03bc4ea87c51be23032190c25117ce306c31842af855e1f140458251106e) (q (ReplayFast.packedGroup 6 0x1c7c2fc80070fa226dc5b98e6315aa1d1c042413ba542191476388af224d007e56e85f904562acc00f808582762b5a00fc129151a2b7411c801f15b208ac11d89b102222a841b2883d058632a404281eb03ca13842738260810b32a4593827f0f3e1e9413686bb0c9e021437242c382522a3411c801f15b22b741158ab3047626c460d83651d46317441e85f913fa1bbc7aa87f90fee04c41ce826d14ee058491890a7048d08ae1b2801f15b22b74003883d047204a454685f913fa13a40e48a7702c20ef44d889b7135e317460d8c61022230a45ec95a515422b5c1ef8adf2d3248c4751822b05860e7412781a707e61bbc02a8665210a1fdc3d68221048d0fce0bc8b2719520a0c647806916961b92161cadd000e04a454689fd025e003c01582c2845720f41328f59045653121efc83d104e5a8478243bd84762b721b2c129151a2b7400f8ad906ca139c9d0837b954204444d8827f1a062b6a1b2c32506ca1bbc2a98adc86cb0c9400f8ad915ba001c41e827f15b604a454685f913fa1e941368a770fa238bc83489b11542306c63093a10ff2119c0b08ea32566362c7208d110a2a21a200fc01f15b90c060948572803f04a4546801f15be08ec4d88c1b060243541b243018666223200fc01f047209fc56d8129151a20d478283bd0476543c4d8830115410d9600f8239025227f411d89b1136e26bc20d8e6917b22a847e4870306c902165ae806983d60794034800f08a6442c042436598361fdc17b87290e5e1cc456a864f06ca169c56180e92b550d964fe8b0a85ef09fc56d800713fa201c17b836506f50bde239877a803f04a45468ad705ee08ec4d88c1b21aa3cf4199801e86f71f8475991be86eb1b34367864b08da127c5a9844685ef2b5c379823902522b7c41a837b047626c460d897d1e7a10b41928f4906362b540e68e4c803f2b5c379877302522a342fc89fd04760bdc4d889b7183639a472b801f0a1a299c3bd401f958613dc00f426180ca003c06a8c8e8477001c0a2423984fe2b6c0948a8d05a608ec11c8bdb15b108e61ae823915bd08ee1ae8adf04762b6411cc14515ba04a44fe841b047108ee13f8adb15ba08ec09494c50dde098211dc27f15b604a411d8ad915ba1c0c130c7d71362306c1a8842c847709b453b827f15b604a45468add202e26c4088823986a22a82094c129047104ee31f827f15b6001c3eb89b118ba356460d89fd15ae03040908d4904c235d2094c12915b220f456e800704fe2b6c19087d1136226bc60d8bd9027609b411d94c50f4e0dd4352838f00062b541a48131224e3d5456b413b82762b5456e813314ee09fc56d80070fa226dc5b989b118362f9c62e90d72d062b0c003827f15b627f4342824ba3c2151a09dcadd02662b0c53b827f15b6001c3e889af17b226dc61489b118362f9c62e8129051a27f433686851b6e478472c813b2d3235d42a3899b1fb622ba09dc00713fa04ec0ac847d0496129a1c7c26d05c60e6211dc2e304750dd619293c90ff2139c37794c4869f1c343f042619a0a0982115c1311ea904a61158ad50f9604a476d8aa0825331dc56f8add04fe2b6c1158ad5057e001c3e889af17b20d3c4d88c1b13fa077c561925702510d3e0038c4913aa31440a242bf8f9639c2115cadd18ee25c456f41738f8e20d44758f9d02e60afa0f4c7c7106a0dec4758f9d02e71d8c007414584fe1f5c56d413382522b4c16b827b1f8629dc0998ab302e605540f493c900ca15c4049821d02d6051403a41e984fe2b6c003812915a629dc0998ab3006e05cc0aa84a903d21f544db8c2904563f02161c7e109262192115c46700c6089c0aa827f15b6001c3ea89b118ba27f40b881350456270c5d1820107e508ae1018703080507a63ea89b918b614b426d4173806e09fc56d80070faa26e462d89af17b226dc48989b118360b5c13d89fd056a23646a08eb9064a2a8405084670ff603242fe8c7715be202c4039139116904ce13f8adb000e04a43ea89b118360b5c13d8133056a350475c832507c61fe43fd858902e601d437780c10e06115c9258ad882e709fc56d8ad3000e1f544d88c1b05ae236455091571d72119c4fe81e902e62d7c56f8fd10f96107c56a41e9826a001c13f8adb13fa05e40ca8ad50e1e3bbca1787e4826709fc56d80070faa26c460d82d7026615c419293c90ff60f8c2c485330f6a2dd4074413382aa09fc56d800702522b4c3ea89af17b226c460d82d704f60acc09994b90286119c0b98adf11ce2b5c6168adf04fe2b4c0038adb13fa2c9c1618aa10f96455c56a8fd1083d04ce159807507be03a40aa812904fe2b6c003817111ce085456b865502060ffc787410385ae09ec2938397026601ec6d282c10f96040a094c2d704f63f0c53b800704fe2b6c0f48571056a00ec0508155025252e403280e900ea28e404982150456051455983df0a5616247138ad9064253144d1856d1e19051613f8adb05ae001c9ee88e702f22b5c32a8144845709fc56d82d7000e15044738ab315ae4f7432a8179028b0b04293845d0dd504a60aa85f9000e09fc56d89fd08ce05142a0822b156600dc6a689b7137230a462d8fc10a5a03241008129102a224a0a2c5bd05ae09ec7e1800704fe2b6c2ba8143028a1f444d895c715ae2d7c2de80630f6a29ac295847f08c907a653b803b2792) (ReplayFast.packedGroup 6 0xdee4e087fa869b54cc403427f83ce2aaa12ac0ef160d08e622284411475023613d82c7011a4b9a038c65700e108a60c0813d000a1b4a099c7ab0cbe27ca048c10f21a1007e59e83da800f007c569827f15b604cc546809115aa2b7400382390faa26c44db8c5d183604447348aa1069a2b5c1148adf0f8e0f0c1ab882915b21c7c37990d51aca101412a863f0f1508a656e827f003e2b6c00387d5135e2f6440183df003e2b4c13f8add15b6001c3ea89b1183604cc546834d1e9a27f456b82291b5e1f841b485d710c90d360998a8d15ba09fc56d80070faa26c460d8ea302662a3456e827f003e2b6c003809115aa08e43ea89b102222a841dd8adf06f626bc5ec8ad3077a306c7a686bf13fa1fcc47783f3069a266a1f9c133151a2b7413f801f15b6001c0488ad504721f544d8811115420eec56f89af17b20f7e7e8853a877b024456a823902662a3456e827f003e2b6c00387d51362044455083bb1372258460d8ad30b461fdc23a8fd10c050dee00f8fd104fe007c56e8adb000e1f544d78bd915be14ec0998a8d1362306c86a8ad31e9a26e44b089fd06f63f1c3f085a30c050eee1ab8f1686f72b7413f801f15b6001c3ea89af17b22b4c56f8a3d03a90da64d889af18362f64161c7b9100d08e60488ad5003e08e42f74285831e283a11dc18f0db9089e02781630b5e19948fa894c81232b740998a8d06f609fc56d801f012208ec4d78bd915be2b4c47082eb000e0a14afd8237115d057629d84f08123024456c8833003e22cc92e81370d7e1252048c27f15b6007c00380910ba6389a048c09102ba1ca456f81cf8f923c420aec091033609fc56d8133151a001c00f87d1136e2dcc73489b118362b4c16181cf21aa3d340ae41cf899a073a0aec9fd0fca285c1138f9502b90b0e381877c812309fc56d8133151a001c00f87d1136e39a44d8897d18360bac56989fd14ee0f7c0bd817d01222b5c39082c30de60da4a8c8f4d0fe60eea048c3df02f202441de828306a2001c00f8ad304fe2b6cafd932d15bd0f7e13f8adb000e1f444db8b7316822b5c0488bd3077b19b400f871f0e522b7c1a887c9284e0a0c16586db03310d9619c827d05760adc171817082672b741b2823915be0ef40998efb06920a121dec36504722b7c00f8ad304fe2b6c56e80070fa2314414689fd0ba63f44105436595ba0a3400f8ad313fa2b5411d89b1135e314460d8bd918ee2b7c7e882851802082c29d85a3116a22ba1b0c7cb185a3032180c3250aa90bde380820513850b0e2d186ff00b1053e380832d138502460a7835d01210a16003801f15a609fc4748ada829f09fc56d8cb301220d2456f801f19062b4a048c28515aa007c569827f15b627f456e80070fae26c44db89af18362dcc5ec809115be23840a78aa11fb6455c529414f95be007c7e887de81231f2413f8adb050a2b5456e80070fae26c460d814f003e0b0c414874915b21c0c04887f8858709fc56d828515aa2b7400387d7135e2f644d88c1b003e2b4c4fe8adf245e23841618a8d0be643a464187df116a2a82161c27f15b6001c3eb89af17b2007c56988e1136e2dcc4d88c1b13fa3a8c7a68a52829f053c5938879023e0ab60828014829f053c38f828515aa04d455082ad15b22b7413f8adb003e2b4c4fe80070faa26c44db8c1b16e621f46648b3e855b007c3a485ee829f053c00f87c90bdd053e32b80190a22053c7fd42858472007c13f8adb15be24441a48add000e1f5487f89ae84c71f2c14289388037047c00d425595ae03047c74239803e2b4c56e82550b46169411c8aa11de22b642128a8d05060d9c7678a7704fe001c56d89fd04c31f544d88c1b1d4605843e191f52841095613f8adb04722a847788ad915ba001c713423984fe2b6c00f8add000e1f544d88485084a2a32115c3d714d24ac20a2c9af17b226dc5b9814483530f4453141458e52311c1fb8c3f0cfa19245bf412988ea11e4131408581d206a427d401f84fe2b6c0428adf003e08ac2e5871f02522a3440389d518a20512042c22b0b96021456c801f0e3e09fc56d8129151a17e42f482230eca1d8456a8ad706021f544d889b7135e31748b183fb1c721bc45b48e6913024de469c892121c211ac4918cdd118e249c12a877f08221342115c22b25122b7a115c08515b22b74381822a828b0b4c0a2422b810a2b6400f871f02522a34003827f15b601643eb89b1136e26bc60d8e6917b243543fc833305ed021600f827f15b604a454685f913fa20f404286ef0f122b74003822b0b1208e431a8647025e3d5431987d715ae3b644e18da315aa26c491785c31f2e091c14a850f201908e600f85cb04722b7c3ab85e88473007c56e80070e3e09fc7408ada8457001c04286ef04fe016456d40858456162456e8085156626140948a8d047226c460d8111154209849b4833b0fee0ab40604261958609fc56d86851bad08e613f8adb02522a340428ab3130a405c53b422b84fe2b6c0948a8d010a2acc4c28a7705a21f441158ad5010a2acc41e8add130a29dc00f823906c20c1c962812f0d5508e60948a8d133a09fc56d8ac3136e2dcc4d88c6102522a34168801f0e3e27f46648d710b4e16a4521844e845709fc56d8129151a0214559898514ee0b44274883d003e1c7c3a7863315be04bc78c8634810b2b7413f8adb003e)))) (q (q (ReplayFast.packedGroup 6 0x25e0478007159e174c4ed408d86360ab419140898506037a043c6e700d21b92040c8511325019e0048e2a80673d543cf403180122c14a368b30805b1d3c4d540118a2e14640528a3e8013019c00883f3002200240038503006100260438009005a2bbc3e28067002232ac57080970b1e2df2018c009005a023c0438011012e103c0188aef0f8a019c6558ae128e61c0c0198f350e3e17cc04493870102446c960960f0ee10226008806705ca018c9d3855904f6181a040c01100ce43e4a3993c30cf100260168097081e02040cd866d0d72025c336802d0f8a019c0088cab0a1603bc0438009011241e41a64089812e0fdc3e28067002232ac04380090a1619b40778081006e066c016947303ce226c50688dd138224349b6808913aa579429d88430a7a21fc003832d1795022604b83f70f8a019c0088cab010e002428580ef0102066c336802d127a245430b853d016d020604082db012e02340168a7f01de0224394834c811b0204336806700220b6c077802d0f8a32ac04b84fd000e07d412e889b062502263e28067002232ac04440818f8a019c172808d01de02e4040408d8f8a019c0088cab010e002441780970c7a02f2040c097005a1f140338011195602045728e2d011300240434081980e025a016c02d010e019c33f88390f8a3ba4008853d042100b600384fd0022019c172867f005a03bc00387c51956021c00488391dd21dcc0408ae10b1e084417986bf16be050c4928d6913824fa2040c7c500ce0044655808700120b9433f809710723ba41798b5f02f236e2016c067002220e43e28ee9117632ac1e64011833a019c01680970f8a004420781f8805b00440338097081e1f34016856f04a900b60438011012e2b2c562802d000e1c0c406402d8022025c207810115962b144fc806728e6079c016808113aa274c4eb8e9f183639a443e854925b229d401b86c9225a210a040c01100ce1f140048e8680230044033883b0112019c0468011810e00443e2806712c6051c35484811d55019ea398141010e0204008814700ce20ec0638c2517a105060a080ef00ce02040638097081e51cc0f387c5010e00445458acb02022b14088895b13a600245328bd1077e36ec87b8189159216243278a28828320bc04780c706ba00341da808700ce020404b840f068d019e04080870022031c350809700ce29d401b8a8b059e51cc0f381111156103c3e28ebd11ee06ac469817916d224243298ac880cf025c207803d0f8a019a040c0c71b1e031c1ee80810f9a51ccb268255028e2b940478007010e163c29140818f8a020416693b10102050454782cf14f1050604b84cf28e61f3404386f70012095404780070b1e4394a754081a8e602045378141028e0fd20a0ca6f012e51cc53c8539099e050437b83c8828351cc20281e68103025ca3981e70f9a021c518870301021bdc5478255011e001c1de858f0341031e0639535028200b43e280c70902023ca3981e70a86030a063c1b9018e05040168097081e05ba063c141011e06e404380ef012e00240d680c71522226c54a40c7811e021c077802d012e51cc0f38273060a0cac4ad899713a608c440583131bc2445c267889b188e281438185a30c1622d452f89c7103a234406382a8835b0504047808701de51cc0f39079151e06b440341b9828206e40168097081e1f143ee86828373050404781b9010e03bca3981e7151e002418289d32bc906e60a08087011e03bc04b840f28e6079c2fc84b52bca52d40d6c30513a505060038141010e163c2fc8009012e1f3416f825505d206b45a781b885d323c49f783cc85bf200c0a085f928e6079c04394770282001c04b81ad113606e604b947303ce286c2088a94835b001c0a0858f012e51cc0f38a9115de04440d0c95b1b8505060ce81410342020454541a1833a06840408ac68343001c0a380ef28e6079c0438111127624d404b4141800e025ca3981e7151e2b8427e80870012044449d8cfa812f025c0a08ab1033b0044043414182820b7c0ce8ede8283025c174814128e6079c0d08de9018506860dc86ad0341050617481ad02810ba60dc87c5090206820dcc1b90cfe495c0a041b9810e00443538de9158a03bca3981e70f8a2a2c0618111031e0a1c4e98c2d1999068604380111d55054e2eb8a46812f025c0a980811569054ea3981531baa3ac44b3882f05d20b947c841538a8a1f142f582df0f8a3a9c3f7883b04b9025e04b85f90a8a0b7c3e2947303ce054c4b3967b1792030c13d82f3058a2d7c0a183771ad1025e04381a1012e03bc0dc82df0d5215fc0c7803d19aa0e04160409785be3c9c55d89f5096a51cc0f3808f000e20bc1ae84fd0b1e0ed40068ab906de025c00941b983420b7c793947303ce155c2838a888343106c5398ab7010e27d416f85f928e6079c3e281b906220f3410880ef0d7e030c179853d16be050c0038eb91ad213f42c78467064a06841bd441b8f8a12040dcc08715762adc4fa84b528e6079c3e68b290e0618f412a808f000e20bc1ae84fd0b1e004c52083b5244206e44e482e1075a09dc6e68a628823044449d4405a1f6021a201c08f000d0ffe3668b790d9502260448b6c87e7495c28342db811e13f4003408d85b61f1404641bd837a08f21a3d4d10ba600441a343df8ba20ef481242898cae0a221decc1b1e41) (ReplayFast.packedGroup 6 0x14e60f3814d020a03bc0f8950704e10e8620f847f279209ac38a84ed0741148e36886cd0e72111a0e1c1c103861ac401e451184f64ecc03a450f8f76195c32a87448a170f8415e450986461baa283c24119a20392281c595100913ee06e83131f6a0392279cd1f0dc90c4e1c486550dc9047e25a832326c6001c22a811f0625138e20882448113007432780710dca10441c48323048a003c9d0808889931cc426444b58c9e1d6c25a44dd8b96115226dc6630cd6190c10283b489b3317460d855f0cd50c4e00793a90625134662e8be7099b306485344c5898a1cbc70f8c4681c30504082814703220b7c267858f077a038214dd23d18ba306c4a08ea30ff258d47a684ff00a20a6c48283db0cd105961008a1704b235641ea88c30c86059433544cb899e132c3e785a10e622f544d885a50b46306c50b82010ff1132e3e78bcd1ac912d620886e4896711fc12084a98822129e214845486c70d8c12c4495851a0b44188448585a601fa08ec017155903362cb80cd023a145a240c0e508a1035e06b8b3e88ff107c212806488fb437413f4469880a003a18fc02b063e45c2232c83d085a04bc0fc422989c210a431a417f8c8a357cae9817f0451118600b827e88bf1744105445d887e115208ec11d12590c3e1a8831b034a4c941cc8f25061d116e4b588088893149ca0d43e188aa577c00343ada5961f920ccc0cd1615053e1fc83d10fd1052e5e28b46823705041b88ace805b20c401640998f9e1654687407f80fe052c54a80df01321f5408d807f029634ac54a4099880601fc0a58a952b822a4c54c8a8f13da020c22d407f81be27b4201835d1c462a4c5168a951532005c9a6807f150e07a47678a6f05aa1f5c02c84fd135e16642cd814f169243343f084d9013101fe41a83ad0bd201fc5438a2d080613f47118a93152219148b98a9501be27b43e789af15320f840cc43ad9c462a4c5488645145a45cc201883501be27b409b8a99150e4d3427e87cf135e066604c859b0729052e54789ed0806020c27e814b136226bc4dc8c51183623ec5a48961153202942b08a0b1df23c8479687fb098e0eb423789450892337443e414b8f9e037a08dc2cd10661b6c1ae87c908ba13cc08d82c1058a0e7c0a5826d1ee2066222ec7c906ba20cc3aa882288b713f44d884cb0dfe0ef20ffc1ff0f090cd62ed833484b31d3412c42218f5e159a0c6c5d5031904b63d6822080bf017c096408780e2021a1d5c7bb075511662a885f6802b154400a40078b0a001a22ac57d000d11462c0800681cb0394003444f88b6001a226c5b9000d11062dd800681bb037400340e381c6001a21bc455000d10b62f280068853178400344258b6e001a20fc5b5000d106e2d980068823117c003440588a2001a1c4c461000d0c8e22c80068483142400341498a06001a006c7c91872323c1c483571e220a0c1658323029209040cc800d002d026e2d1809a866b13f419a43f59bde05021e7d2b5079d0b8eb1a88b4815709ec05541d1865a07420c9c2e303250fce0008658838b13f40e243dd9c6e0502096c21f025906fe0df80ee82cf059c13f437d86fa05020dbc541036d0f3616a8cc4879300842f64113874a044a1e1c00114c50f063278cbe877f009451f43b58046227217ac6a305e9036641980d887031d44779437b85b212ca086c05302190dde3e5931886df1d444a5436785c613721a6c54113490d1e2c58b668627193c69e406983da01a2188cc37032d0ba631982e8860b570400b42f38b06001a178c587000d0ba63528c650f764f32172cb011bea0502055c065015654ec9b981708013002488642df80122caa16dc00916690b260048a2e855b00241e0425b8012096a126c00913750846004914883f300242a641f5801210a20f8c0090499079e004949883c3002469741cf801255ea0dcc00929e906b6004959283570024a9f41a18012554a0cec0091a6903b600480ec832f0024540419180122b9a0c4c009142105be004854a829b002457c414780122bfa0a1c009107d05060048b04820b002455e41018012153a077c0091599037e0048a96818f002457840bd80121ad205cc0090d7902de00486ba816714ec42140a59532163c547409d936203c41de409b8e1a0ef4520895b08d2180a046c3f9011a3322045c08b0d2902561eb8bea811f20cc50487490f8e0f0c22693cf09e50236178874280f713843178647084d006e004808f000e13f45958b051f9a158200bc36705061f24047801b00f60b2c04d8241032e0c6c1918733020a005a03fc07b00fe50c2025ced90fae26c44be86cd14fa3b44549401b839e00243e4828306ce0b1416682cb011e001c00d86b70f7e053424381990ca21a3c04a94270bd23bc4a68948728aa012c3ea837d136231741de8190809700245828af915022b9c54b8f2d1626569200dc0090f920a0c1b382c5059a0b2c0bc808f000e006c0cc8ed902923c940468323064a078408f80b3284e1c7c0258af915e22cd44e38ddd0ced012e76c87d7136226dc60d8b730cee2bcc1648ae080371f241418367058a023c488848701d202741dc804b03e20c6c082801700360e2409b405d89c610da025c00906ce24443e48283058a0b34165808f00c6017c00b801b284e1d3c34480a516f6174c2a5803b0c262ec4126804b00b9029602f92e520a5)) (q (ReplayFast.packedGroup 6 0x9d45f38b7318b6513cae983d106da15fc693889110be00e48ce80c88377008c54d81bb15210b1641e826d05ba184c0e18b7703160e4ca62412b907a261413681c90dde3d5438f8b77025610c20ddca9913da49dc3e78bab136226dc4d78be718362dcc5ec91e114a61c3c0dd856a84371f2c3a3864f03f6126c7d5412d896a0c4c20380af1b3604b20fdc7cb0e8e193c3518fab121210040ca80af025b0904604402d942a2a0c7dd87d50b72480499989b10df61bf413a8c5d17ce318410d866712aa145407f8db4804700b4011412389f243749998aa6822b0ea42d68aac80bb01740cb40d3959e03042db8ed114ea48344bb8a9e8087010c3e140ad867a1842048c83d0e8e193c35184e91e1626b4210826500ca11fc098864704521612021c7d5136231845f380a7194e41b428d812d0c95008e3e5883d0046050406f80ef04aa029c27b805d032e010c16790ef0c9e1d1c082836f1f561a8c274852707da100448483770f3e06541e08f5501a604bc09185cb0af610b202ec83d04da0b7430982e8808708440a680ef09ee029c0a08189107a00ec0cb82cf21de041435184e9015a1e9c3cf826b04ca1c6c324848d00ba09fc26b83ed05060d440078043012102b641e866d0e3e18cc1ad812f015a10b40fc83e708fd02b605382cf09ee43bc0b085db249e16544968fd917ae2e2c13a8ec9171d02460718465238211fa011c773004626a43a385830122279463887cf136226dc62e8c1b18c230a40008115015a29d475e8ab11d4648c401b831e815b279460e85830f9e00044d78bd9136e30a44d88c1b17ce19140568ea3007e05843e18c4b2d32210a08ac7cf136e244c4d88c1b17ce31744f28a8b151229bc0fd830923c20fb41f79243114a2e62048c9a90b0600ec3a3864f107a1f2c35184e906de3eac48489ad06ee1e9c3cf8527080205e40ca83c1049e1bbc7aa80af07d2034c097843d02460b14307842d070a045405080910bda298417b8a748bdb2a0c17bc16127be1f62048ca9914c22a2a011c2f7007a174c4f280910f9e26c462e802314ea5694564402381821f3c4d88c5d256a2f9c2c189c30666008c2f645d384da1a9466a42f79f62160c04882f714ea2b242db8acf0df2480217bcfb10b060bdc57d8a7d0c1a030490087ad03f90bde7d882f70c7e480454191a30faa270c4d883310ba6192e5888e6504ea0efa17bc4e90d4620f437780c1070257b43d48a83001e09ac2dc842d025e11fc0fc409195322a4c545927701822a644f685830fb2399472c89c311ce26c44d782f718ba1f0c4da80911f1d13b6276839c8c9305841398f690ef10bee2ed82fb00910ffe1ff814c8c8b468c0b08e528c6f175c39c8e808c630b5c1b78da487ff031c004864507fd18863f98037118a45c230ec739115d186627e8191205a03ba30bccc305e1184e097835b073d1846122839c8c17150421e4607961e100a107c20f042a2d84081460585a62a2a11dc23b101517f617791748bef0f8429945f382c2421459e8efc8bdf14f422880e3001d17b655c860d24a517ae88d83e08633176c931880e83f729bc4fb8a8882731c8c18c8b8722ea36ec5ca9291027208bc0fd82f903ad179e5648a8b12ee50e22f2ce0d150912962ed85c50a760d244578ecf0aad0dc62ed8acb0f3a01241b88237094a02022c1c2d5062110be4a187d5136231743d68e8b1a4e0f442c1842e88bb36ec5c385cb08b9178e57b863f179e198a1e4cbe70ad22ee40114299853227ca099c3c902660a9a0abc58b02ad1786625808082af174427c89b1135e26e45f388fb17b224944b081570a2e158429d8cd7074e2d522eec5890021167631e87d5135e2f644d888e11d3640347f4886482af16740ab402398ba008c3b38be70c7e3a6c8368941077e146c14c94448b2f0fe443d884903a61cdc48e86d282bf18fc37e815e81772f6429d8b4917ce13dc66f89411fca219445782770b0e1ddc11280bb0c15057e0af86648047350c2cb4021804a008401192f513d9174e62e8be71282226433445bb877e226433345b982c213e431f87d5266626c413a8c5d17ce1d9c3338569077d165e3b387c28ad313e42cb9384888b3e9c949444395223e9c61f8a8885f70d2c31f84f90fb24ccc4d8827705f623ec4be856913b63ccc22186c1088a165c4528da28b6f18fc56445b581c610b42284217a42e085a24ec5dd093a15822d9c86510861f8432683d92351060645785c4827f04fc0c0456f8a6e15ba2d6c273201916ae32083c88b4331745f3894111322e922c6c57f0545161e5a484f71786043c6934585885a003a2c1ce7d0b5916060c79242810302043a04481848212022bfc275109115f63eb89af169224d22aac2df0cda100c0ce85551c890ff613992cb12da22e41fe87e48aef0fb40c78e448ae7056c688456f9ade21ea128c2510b8915b6191800709f713ec0718b768acf04140a3814d03220b7c735455f87c2115430c852e88870be45c184450886298a2accbcf0cd515561f68f40894f113c25342c982020b221dcc57500c90b26164852f07724a6a2a9c5050eb2022a2a8c323000d153e3da80e90a9b061c5af454b8012398c063402f82f200ba2a4c5d11d0115163d782fb0ac50ffe07784f90d7e079c0c488bf119626044a386cd07fe165c3c04543902a254a29ec41108a9) (q (ReplayFast.packedGroup 6 0x2f644f68a9902722a4c6db81df150e010e1a88e4b164e0902011c043028203bc01181910b3e037c02684032b820c1427c81e704fe0cac3ff89c7126249a2026c04d0086031c011825501de037c31e81410322062416f84f711c62eac80a82ae809b010c077802300a2013402180df1f620e4a026c043028203bc01181910b3e037c02681050236100cae083c109f2084406391ed022a065a08dc023008603bc026805183e209540c881050282037c0c48a4a809b010c0778023028206442cf80df00a2031c31e804d0806570427c83e71fe501360c4814101be064402880c704aa01340cb811b028206442cf80a7206e0c94195827f06a21704647411b8282167c06f87af04e609fc934892d126205d44e381210ff60c7c3fb404d8c7a167ca548161296201341f78c690fc222ac4ad897313a643648558864809b1ebc13a804d077e3862028c14101be01442018ef108f9014606f80511f62065a028c16104aa05040c8859f00a2079c1088121138e3a7449888d10cd2167c93282a70a264882028c1fb066a086a021c05115162b3c3e789b102222a7c1ad805100462b140218ab10ee62b3c54587cf1362306c7518f4d13f258d43f088c302222a7c4db8c2912ee29d475e806f806e45c2028c0510046010c169807f153227b45478a9b1512167c1eb87cf012a0c5c4d889b7135e26e43d58a9317ce306c0378b7317b225841f8851f0ff61c3c85580fb136a294c06189a91521045635287c70e9e20cc13689dd0f4e12bc41040d38faa26c45f38c6118363a8c0698c5d00420542069c7ad0265010e02186050046010c169807f15362a3c54c818d0f9d010e0288023158a2a2c207877301a657045688acf15161f544d88c1b1e9a58d44fc8ea30fc2230c3f282fd0f86044454f89af17b226dc5b98c2912ee29d475e969904ae069c8fa8043000a060c4708a5280a3008c02881150ee6046c20195c11db20a64060850308065704091829989f22ba457d87d50b1626c462e8be71ade1d9c2b483bf0a2d046e3ea89b117ce306c630811b1d46048c81f813302a31f544d88e9b0531048e3ea89b10f5a1ebc1b6411b8faa26bc5ec89b716e628545848af315d234741c2859c822b008c028811b0806570477884f902a2048c08a415184e6054455684eb01820a5c4e1411b804601443ea89b117ce306c63083eb02363a8c9c881338f56190c09943af8e8e022208dc3eb0046014458487d5135e2f644d8946d2b06046c29d8d6f128236dc1d783c28267190401f813287d7008c0288773070b1f544d88be7186a1ebc3d689b912c226bc1b68b0928da2ba494382939b6e02ea028ca8f0fa62a6403f818d153500b641e8351130a072413682dd199a043430983b12021008e0168023018e18f407780df070a04140f882930782014427b8c208783050420195c109f216540f38ce680a3031c3b985f90312050412a84f70c7a16841f583c1119245ac48789730b4e25943878bc7174a056c02842938c7a03bc20387af05220a4c5fb44078c7a03bc3d7840721de36245fb81970dde079c0aa82c4870b00b401180ef01be0e14063863d014e57041f3840309f205048d2924e87cf09cc2304385804600b406380ef01be0e141f384f70c7a23244b2894112e6037c166863d059e065c3588985039209b4377871f0cca3c7c8b343e7818e0a3c149829104ea1ebc31e80ef02822fdc1f383bf0e1e44444df43e78f5e0a4c0a085a90a3224c44e38cf687270b3c0cb4385805a008c1c280ee809b09d43d7804d19ee16a4054839307cd101e05380ee870b0e1406f43f18b4e14821f7c3330b5202a481b4393866616a41c9851887d30cc40b1881c87cf32143c643c1866616a40548bec872724dc49888d7138e0aac33087fe870b13dc12a80c70c7a05040c48bab06da25cc4e98d1d10860e1484c88c9138e25947518cf72bc61f0a1c2c63d031209d443d824d097e0f440b08bf31a490dde6bf8d5f224e08cc43d436d98ba2f9c60d8e9b12823a8c67b85ba86b725dc24a405180a21f0c4958b3f09aa0f2c1f8841685a31f3c4db8b73135e2f6476389b118363a8c01587af14a60b4c09b402d805a2a2c0118b190c0a2b1c1688ad12b82034a18fc6ef064a13ec647430998363a8c6638a5285a32b3c4fc87cf136226dc4d78c1b16e62f647518ec705a21ebc09b8a5285ef13fc02142d1959e27e40154137866644a4717404380a21f0c4828b3f07b615ca015c7cf136e2dcc4d78bd91a3a3b1c4d88c1b1d4631846b7887b14a612fc0b082d1005500b6021802d00fe100c27c81370b2a375a09bc40309f21a2c958402d808600b406cc4030b2a13e46eb807e805b010c06c95c115f613a40118ed9080613e4418807f0bf21f5401689af1d2a3da42f4813715590ba620187d7079226c206cc07f01b21252137c0dd03773d5427d40438376008c02182e904de18f43e789b118ba011414c84f71add09be5028ab709ee0f5c3e78c1d012a26c42d38c1b0b4247d413742e9ab062afc3458af30c7a16844d880668087103c0dd80230bf20ba45848a1900850ba617487cf13623174022804385a61f3c4d88c1b1d462f9c60e8e9b05321eac3d6803f0086482a14cc7cf1362306c7518c5d183a578c3e1906d201a0efc14c8d1085d32854ac18af305a6029c31e87d5162235c44d889b71372) (ReplayFast.packedGroup 6 0x5de53f81a502ed00160b0969904ae069c0c180050c863f041ed866682ef19b407bc04d14e500be3eb89b118ba318401089af17b23eec01780f701862ba42e8815d82ba303a07bca8316021f5c4db8c29136223ec62e89af0dde19b40bb81a5157e03dc0af86fd009903de4dc8c5b1362318405182ab01ee0f320d2c83d0d46034c274910f26d105de23c846f0cce1eac0b2c5db0ac1057e5808c5d13de1fcc31f88c50cce45c41e38035015a00dc55f40ad8d4613a4305402f9f762a0c58087d7136231746308021135e2f644db8c2911f61f2c23d8133015a030c5748aad066e17442a487af0a76057c4f78203005e069a0afc5d10c6e1b0448c40ad826611ec2c4850d0bf2034c55f928d0b6202b44a882090b1904ce07e80ff055502b62a185b0809f138409880ac80872a6c54c80230a1a010c71387d7136226dc4d78c5d183639a45ec804f0266054e54c87030ff227b47068a8722fe057c0a98a3d05c6202a0afce0d150e45fc54c832d033603fc38189ed14ce1e147d88165151104ce4f68a990b8e3834543404f8046143454c89ed1536010c53781330292389c38187d71362306c3fc80ff064a26bc5ec897d0b121dcc027814301862a3c31285a305060d44647831b136a117407180dd041a07dc549835500ca11243278089164e01a42468506809f008c537850d153227b409987030fae26c460d87f918ba389c2fc81510c82190c07f89af17b2311c0af804f0149057e3eb89af17b2311c2fc8a991c4e03fc4db8e6913da299c89683c28267389c38187d71362306c3fc80ff14ba171c0098599136a02963eb89b7185239a44d88c5d040a094c3358785035e10547dc4043952a010c043cfb11f3d010e3eb89b11836317454a8a9b13da2a64537804301862a3c312963505060d4404380590ff23c842d28325136a0c740af80dd03762a4a043ca990dde030432787470112021c05288d5191d010e53787d7136e244c61489b1183631744d78a9513da2a6433680230a1a17e402180590ff2162407f80d3151204cc0a881770cd63f041ea820110d105de07f82050cbe299c846415181fe19949aa820510d104ce54480ff0fae26c462e89af13da2a642cc8bd9009a1714949815f0e7221ac4da40d38d461504b02803b0c660bd478580a784ca003a021ca95107a2a6433686ef01821be43a38043151204b4026cb4917b213f42e29293217e08dc040404389d21a8c3cf40238046013406f8147008606e4053814101de100c2ca80c70c7a1c0c3fb89c71d3a30541489098814f051c0a080ef08061654063863d0e06037c6a387f7138e3a744988c1513d607d420180171c461862021c04d0282008c0a3870301de037c06981910b3e1fdc4e389310266010c02681410046051c38180d301de06442cf87f7138e24c406f80a7026740bc20140d381a6008c026814701be05040218835055a07a41ae814d002e3b3c13f84c3032d010e02682550282008c0a3870301de037c02189c71d3a24c4099815109ee03bc7d8810503e213320a8c7cb059a037c0a08197035656940d28283029a30240ca82408267013406f80ef0046051c12a8043138e24c474e81410e0613e42ca81231f6204140f890a7053a1472091c39301bd034e026814101be008c0a3870301de029c20185950fee270427c83b7015308441f388c8814f013406f80ef0046051c09189c702821c0c06984f90152050406f870302363a7483d80a68153050438180df066602a42f881f51c1a065a053c1410e06037c09981971c1a029a099c3bf2109048e12a804382821c0c36a804282370cc40b191b281b321942648c3322bd034e06980a7814e07d2069ce9d028238340698197064a17c2021c1410e0642843fc827f064a0d4414180d300860c6c4b2814d039a2e2c91d40d38282383402181972b4a0532026c023009a046c0698ac5159e3aac201858f037d034e011804d01b2048c16980d28247008c02680d90236019c4d889b912c20b4c5748b01142a04cc20181228237046c302811b159e2a2c0118acb0e0601345628e270fae163c4d88c5d183604443fc8167064a010c2f3411b8046013406c82d30236008c02680d381a6036208dc023009a03641698023009a019c4dc896113622ba45808a1501b204cc201811a82673a6c47d8c6117ce317427c858b09d615a41e481f3098e2fac29889eb07a236a48ca8849064e222448e82e681b32a645479695152901360268023159618145678a8b0e0627e43eb89b118ba306c0888ea30ff22a7c199897714ea48c42058ed0809b013403f82d3009a01fc06c88351c2e0ba457d40518466588a026c02300a2013409982d3009904ce06981238fae26c462e8045135e2f644db8b7318c22d645808b0915e6202418a880726f2347425185b3203a22ba028c051009a008c08d84951c1a1f3c4d88123022246e477684d882471f3c4d88abf0d162c04ac184d1051616846b787050e0e16aa08dc051009a1f5c4d88c5d18c200845f380d3157e1a2cac18e7d0455014602682d300a104563ea89b71cd226c45f389af09ee36dc10b912d0a8d014602687d5136225f44d780d317b2008c5808b092b0604e46db8afb1f6254ac14183511c9612941208195164e05dc144404d80464ca454d8023152a2a643818bd50f9e16544d889af183625f493b87f9064a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc3f088c504b213243be406d8e06299c8af87850e621cbc1b1405580aa010c002802f0fae26c460d90d518ba02b4011850d0e06389c0fa92b50ff2091c19987e5120201b40968261099501b6011850d081e057a02ac02f004602b40a48005008614342fc841b00aa193c2fc87d71362306c86a8c5d0ee6155c3818e27256a1fe4123846708e648c48df8a710e3e03741418a250e3a104412294e880ab1f5c4d88c1b21aa31743b980230a1a5344a7e8121256a091c23b9480805f008c05680050ee6010c28687d7136226bc62e897d17b203ec02a8ae9014a066c0178abf165a1f5c4d78bd9147a26e44b089b71cd226c462e8a150baa445c8f8853b00da210c462864d0f0a089c12c402f8c9e51b40178e80814b00143eb89af17b2015457480ad136231744dc8961136e39a43b980230086143454180a5157e2cb48968a3d142a175488b91f1109e210c4a9864d216216ba052c0ad081e01540618ae9008617540944055800a02b40118055014a103c20d87d7136231744be89af17b203ec0a4818f03f608ec2e584550dae464c92141fb896a204a07dc77315f652944168b871b7645d4117849f163a45e2052c0551f622afa02ac023015a106c2fc80050fae26c462e89af0ee628540a480430a1a2a0c7dd952b1c7216d457d81fb0dde0df4842805504021eac3d6854103fa312c55f80fb07aa029420542019506008c1be90850f5a0f1c1b981fc815b02b400282010085080e384859900b108063eb89b100df04444d78bd914ba01ba09cc7d71362317495a8c66815b00143eb89af015a04e45a48bd909fa176c949853f0e3e0fb42c04139935e2f644d8897d15f62e1c6dd855b027102b600287730fae26bc5ec8a5d0086155c037c5db04a100be38f8b20800b010c0028b09160601bc575802f15821f3c4d889b718ba306c6148f4d0d362c247518a19150a05849188620805f0014581840f0d3600140378aeb14322c0c584802f0086008c2868a850ce205843eb89b118ba306c7518f4d24621f9448080891df901be0028a1916062c240178043004614342fc841b0fae26c462e8c1b022212c47518aaf15fa01bc4d486ef150a1fe4056805883f712d440d40ada462091a037c747096a0c4c00e80710b0a1202002c005008601bc04380ac80df01bc00240ad8fae26c408881ae81131bbc1d780c0800b00bc02180230a1a02b40028b01141a102453f8ae50fae05844d889b7135e317460d8c2917b2569475181f51e9a5a6457b87c30fe61f94462890122e2210c2eb88070e3e022437780371df904b698a8efc800b02b4061802f0086008c28687d51362317460d8c61025a001401081bb03eb58d49188a7883771f544d88c1b0ff21fdc75189af17b206ec12341f3852a4d1a0afc7d51362318462e80210faa26c460d87f90fee3a8c4dc8961135e2d245ec8c5d02be421453c96350377320cafd82371205057e07f8477048e1f942ea89012102007a002c7d51362306c75189af17b226dc6148c6118ba314433680230a1a1bbc060870d0e8e0224551963114e20e0c77c87f30fca229c4628901000904b605687d5135e2f64061802f0cda51b4403853b101604b41be87ab0c7e1782096c71f155a1bbc044861d15f504a63ea89af17b2201c38f8fbb150626e44b08b491362318462e866d00461434094837d0be61eac32088fd120e4b6a094caad142a1bbc04483a915f6199c37d908100ae0cda056c02f008602b4011802f083617e40a480430a1a2c04506840914fe1f5c0b089b118ba306c63084b11d4648c457b80dd0dde1fdc099886881bb022400e8355085a17ba056c0230836143406987d71362306c056812d0fee1f5c4d88c1b1d46044462e8c61004217e409489c302a20c94123863b08ce0f54918948114e21d1c1c3806501ba323a096c6ef01821d1c09641298fae26c460d8ea3022212c462e8a7315722a740b092310e8e390404488691d8502b63eb89b118ba318401089b918b626dc614841b01a62a0c7dd8abf251a02b41ee8fc1025232ec842805510920f5410087e482533f04101812902bd02b60518db5006e14b2017c7d7015a010c4d88111005e021c0d7ce0d1551060e5ec84fd0bb64a4c625853b010103de35286ef01821d1c9a040ad9602021c017406f810e2c02017c043004614340178b0914322a140b087d7136226dc62e8c1b1852331c75192310fe61f944628901015a01bc77e40ad96122a143eb89b118ba2c0c3778c1b24623a8c50c8cc70fe623143e189b7185205848b880371582069457591f501e100be0218023005e02b4336850d0fae01644d889af0b12163c62e92b50962059453c8a7f0cda034c07b416580b2166c3eb89b118ba4ad42cc8c1b1d461f9448087f3118a229c4d78bd9136e30a400240ad805e010c5418fbb06fa1f5c2ac87ab0f5a18fc321864113620f1c0fe88fb00aa0594056818282cb11dc2358164815b1f5c4d78bd9136e30a45418023064e1a1c1008aad02f206bc01a80ad15d2084c60740ad960219b4056804d157d060e07d8a15147505de38787d71362306c663870d0fe623143f28901114e26bc5ec89b718523174002402f8dde010c33680230a1a1f5c4d889b7135e317460d8c6118522f64010802f198e1be4387870d02221fcc3f288a7118a23bc480800502ee29e42e88c4d181d) (ReplayFast.packedGroup 6 0x18f406e81370f5e00aa06ec7d71362306c75189af17b226dc5b9857880df14342fc87d7136231740228c1b1d4626bc5ec89b71cd2066c5778af50e06389c3fc80ff00de0544533878504b247d4460406f95de1f5c4d8806f15e900d6025802f004620f413680dd023a00d454d81130292106c0568ac10faa26c44db811116e62abc73185b504de1c7c0944113806a2a6c08e80dd005e212c3ea89af169226dc5b9863d04da20f40cd84fd1ade2ebc25f82dd07ee184c5608b77039100d608e80dd005e012c00287d11362317402281130c7a1f444d88c5d1836057c4d78bd9136e2dcc7638d1d122604ac136883d0ee617e454483f71cc63bbc38f81790af2268407580351eaa531427384e100ca0b74293841907310596a62830309ce07ac9d08ca882bf1c3c3fc82050cc904e63e889af17b226dc5b989b102660cbc3114133983604b67ed8578823b0374017826d107a012c002802315221f544d88111023a2a940a4841b0b6a09bc5bb812988a2001c30f84290646213208ec04b000a2bd406e802f0d7e1dcc3eb89af0256013455b40dd809603040028ed90bf2008c28680dd00b21f5c4d889b7135e317460d8b7317b201145d193550ff20814123811d153612c457e411d9d8e0c2422240dd80960014011850d140a2a4457687d5136217e425840d3941e12a4293404b800a2a64017804b004501b650a885110b626242bf80d28097066c579863d0fae26bc5ec8b09136e2dcc68e804b136228540368b0116b232442b78e8080db1afc579863d0fae26bc5ec89b716e63b1c68e8b491362318462e819b0ee601b420d80ad139a214442d898905fa2dfc09f815b1976199c23c80d3a71a1c42056c541039258145bb406d8bb64a4c27e871f03925302025caf316121f5c4d78bd9136e2dcc4d88a152a422bec2ff8e81110e246c763885b05fa25f4949817f10f500be056804b005e001401180dd0fae26c462e8af5150a058460a8b031bee1bbc0888aaf008a26bc5a489b716e630a435f850d00da052420d80d30b6a02dc053406d98ba058460a863d21b2306c9188ea309fa331c4a087c300da262c5da874281bb0014017804b015a1f5c4d88c5d1836318402280dd023a3a8c5778a7b0e06389c0b09231026604e43e140dd800a037401140a7907a2ddc3cf87a109c2029a06ec7d7136226dc61489af17b2317402280dd1362047662e8045022718f416840dd8ee6306c751811118ba143453d8aa502c248c4b4c80dd01a62adc72087e11186544206ec17702c902b6025800500464ca495d8a91015a2a6c3e889b716e626bc5ec8d1d136e2dcc4d78bd91d8e244c3b98a6f0bf20374543818101a720f40a4841b0b6a4b1418384291c7a003a056c02f000a2a4454d92bb2652012c35f802314de1f444d789b716e62f647638d1d122626c462e87730bf202b45d683c701a6037654483f701cd034e41e8a6f169227b42a0803b13460fb47a188dd0836033e2e592c4815b1f444d789b716e62f647638d1d1362317486b8b4912261dcc2fc8159015a2a241fb8eef033e2682056c83d16e634749178c1b13da02b44a080a514a6198419787f8815b13f427f841b1a4e4b144368c3a814b1ebc43d885110ca3d0c4918d2708960eca025c02f000a17e4011850d0096030476c87d71da226c44f484b114f9012e060800515362a445498a6f26861f445e98e81009626c44d7817d02f6317460d897d17b226f43fc8b8f10120bbc0eb406d8c7a30fc6648056805f0014579863d16122a0c54c80230fae0df44d889b7135e31746308b7317b22d2468e8ec700da00bc5808231115e2f82017ca9915062bcc7dd8bad08f21afc3b9802f142a0cdc579863d1d8e2a0c5d68a15014a092455f40a5878e2854286840f0a82015c01d83a3074a268c7a1840d1f4a052420d853c805f2854017907513dd01b65798b091a3a2854a9084bd0bfd00862a086a309d2034c0d29369043e08643d38633025e118a002c00500fe100c03687d71362317460d8c6100420294381820321aa004c66387c302e64d3c7068c6714f10296002807f015a033c0528ae90fae26bc5a484030aee282a052c0a50fad033e056806d0fae26c462e8c61004226bc5a480050f8e01fc20180230a1a2a0c71c8afb0c9e1d64067837d210a1eac57489b912c226bc5a487730cda17345058499167a0fb40898695081e02e2067cc5d00fe2a0c71c8afb1f76100c3778505087e2ba447d8c5d09fa17345058d6f0ac2164432691f51e622cfa056c7d7000a01fc1db80a588060ea4021c4fd008501b605280cf00da001403f87d71362306c08880ad035d033e052806d000a01fc20187d71362317460d8c6111f604447518cc7004202b453f8aa915ca5694918858f1e422bdc3e186ef110a14141dd843f0b96033c2b240ad880657040608f211de24d3a052c5f900da001403f80230a1a1f5c4d88c5d18c2044401084b1014a0edc57b40a5ab8210cc553406d800a01fc2018b012b820ea402ac4fd0faa010e4d78f69023900be19490e2800b010c002802f16121c0c3eb89b118ba306c08887f9155e0ccc02a92310bc9015658487d7136204445578c1b21aa286438187c30bca2864633402f8046010c00280ad005e01543818e270fae26c44db89af18ba306c7348bd9256a1c0c3fc833321aa066c286806d2c6a)) (q (ReplayFast.packedGroup 6 0x232429b867a818700140a080df004600ac20d800704fe04444b989d31a3a18f4ae9890f0e1a1c3c37785f90a1a09b44c281051cc60fdc38f867b298a13040548ee5004d02a60a080df04fe09cc0c488691e8a03cc46688a1119249ac27f813d049902360b08111004e03b445589d30b3620246248057215e2192044c0df0282062413f81ad04e6009c4e389c102b6232c450850107f9020e23583a717363892015c0050282037c0418147032200ac20180131382022427e80a88113001401180df0056020c0a38089018e050438181910806004c4e3811b139625844e088f3127a3a742c781890a1a193c3ac82df0036378421f8a2508ce15540b085f11dfa0ccc5b74089828206442018013138e3a7460a815b1bba27247348703092e37dc8d48dcd138223cc0c4850d01122d0c00d4089899e07fa041c0050322050401584030b1e037cae081e704220f9c27e922080df3a8cb1a8f4d0fc101560a0832b1e3a0d241438ece8057001412a819101be0504011802b028e06e402a806f029a084415880f11ad901be0a182df04aa064403789c713822f64405880706921c7c32781470282383414181971dfe17c41068325073a26cc647406f8282051c38187f90fee3c8419285890292193c1a88283191e2c9c18d80e300d203940f5835508aa003c51a8fa880ab051c12a819101be050413f811113a645fc62380548057001416f82550322037c0a0802300de19b4041827f011200ac0a6808d138e3a74ad280b3810e065a046c0df0282008c3368089005605342e1821103120b6cb1a8f4d0f8602344ea89d31d3a04a46ba408d8282037c011866d011200ac0a68189058500ae3b986bf023a27045ec880b0fbe0d24074802b0b1e13f449240898cda1dcc0a081890dde079c37c80890c9e1d1c2c784fd0dca10fc2b0894711f623e449e89d3139614ec4038f4d00ae263476287408107021c061406f81be05040c480c700de0bac04180b3029a002498e83df13a6052460d808c81670bac059811d8fee3c842c4800681070bac0f38083016727045ec880b0fbe0d2407481750055020e0a081e703123d3402b870d0e1e0bac28680b313aa24f4089858f1436020c3fd411382920472059c70d0e1e1f0c47080b281e3170c38189d513a6275c6c28e9d1cd23e3c6b2878a815b275447081d4811b0f7c2e1863d2c6a33e47a685890fe61f8445e808d0b96175c22a8865087e09e45c782330d8e25fa046cf01139e274c11695268107205444587e50c7a020c4b989d31d8e34744324083920218f462e808306be25041ed84712595020e47d8c6118ba088414b82951c4a4bd2037c63d01be050413f811112e6274c7638d1d00ab21940a080df04fe0cac0c4805500ae1fe440e89c702c63a741e740578e1e0d3a02ac32b04e6169405190368087052420d8454806b26142df80ac806320f40b2402f819e3a02003c14904de00ac2718006805701bc13793a116b90016002802f0056100c03f803115e62b842c78e2715de57040608344806300c401a8b01005e2ba400287d71362317402289af169218f4015807f0806008c2868a0b143613f45da85cd07f2250424482730e0a2ab402b87c91e223eea01ac005005e00c43eb89b118ba0114015807f0046143401a811315c900d620187d71362306c31e80dd01e23c82018c0230a1a00bc015840300fe57043eb89b1000a317402280310c7a010a018cc1b01823c842588ae2805700bc00280230a1a00ac12d825d26521f5c4d88c5d183601140188af315de03743818013037500c601780050056096c12e932900623d7cafd403184b61f5c4d78bd9136e2dcc4d88c5d008a306c12e8ea3010500ae0178005004600c401a863d0fae26c462e8c1b008a057c02a811100562bac5578f4d01ba1f0c04687190cca1fe4094c15b03e502363f989910fca1f5c4d78b49136e2dcc4d8863d0ee61afc04684f509fa0476137806f29b502364a08baf011a15fa06ec70d0b460162015c7d713623174002802a81073d342bc406f889a1c4c2b6406d8b960bc202ac02f153600d400287d71362317402289af17b226dc5b98c510062012e547863d18ba306c0af80831df215e201ac031005e0014011850d15222bd45028ae128d21f544d889af18a2306c5ec8ef92c6a3a8c29d830b0f5e1f544d88c6118a23be460d8ea32c6a1f0c6aa815b054613f43d589af17b214ec4dc896105ee06ec3fa92bc806300bc0028a9915e62c243eb89b716e626bc5ec8d1d13622ba43b9931d19062bec01884f509fa13fc01a8aad04de26bc5ec84f10b121544a6d40358fae26dc5b989af17b2347431e8ec71362318462e8a1510da349c0ad856b0cce11e403640319ade285443d8030805f212c02a802f106a012c011800500fe00d420184fd1c2e317431e94d10cca01fc60d8941052a53f202ac02f106a008c002807f006a015431e860680ab09cc5568e17002d012e0118005005e01fc01a95c10096030403f8403109618f462e8c1b17461804467404b805e008c002807f006a570431e8055080500d62fc850d15e628143eb89b1096220d470b8aec805f17e400280230a1a00bc025803526521f5c4d88c5d008a01bc08980dd1605044e31e87d71362306c7518c5d0e06389c5f48c150ff24d540ad80ff075a091a06ec06f0fae26c462e802b808a) (q (ReplayFast.packedGroup 6 0x26dc4d785c717aa317460d8e6917b2054a056c70b04a61fe41028fc0814f3c843fb85951589028e51e886522ba1f82044c7cf136e26bc5b98bd9062a14dc403407f806201fc00f9328810f388c00b406f99921f02034c5b50952003a028c1870f31012e0188a98806b01fc018c2d3000900b64d78bd926ca26dc5b9880728d218ac08c80510289009e16a802c803f022400f80870622009c016c2cf01bd009e044801f010e160a00fc027145a007a013c089003e570400b807f08060b34419835d004e0504063819103ce09fc2c7832b0ffe271c74e8df7032e09b473a839f0216598a013c01f090a022200fc01f00de037c04482cf032e031c12a81410c7a00b40828031029a152c0e28973004e04445ff403181120b3441e826d0c26037c0a08b77006a044413f835100961c4c018403587ee008c49d8973126a322c0a4841b02f2034a016c02301be022441e82cf032e09b40c48141059a00d40e489850a821ac4016814d17fe09cc19580690762162420d810d09fa176c1a484a080d30224166883d04da184c034406f81120b3400f883d0b0609b4309811b15362a6454889ed00464aec3e789b1136e26bc62e8c1b12262dcc5ec815f1a3a574c03785cb0bb6052420d8a53258a03ac2218f550952029c16281b3100101be2fc80890ee63c04549803515120fdc26f404b86a2173a00fc04b04aa064416f80df01120b3c0cb80c703120504011863d003e0fdc44b8e5b0e7e028c60d806f10c9028e4b989d3113d007e31e850d0312050400f827f015a05340f3931d13a6306c14d828f05b5007e31e827302220cac536895b13a6202c650886d05c623fc4e3801f1d3a2344693815b0cd20aa40518056815b18f4089858f09fa05d44e0806f0ff602b414788ca8097046c54d8a91153227b43e789b1136e26bc6288b7317b2012a08dc2d3011103de09980f1865e104a076cc1b22ae15e2073c58f1589038e1fb80e7006e05f48a0867c81b32bcc2be8abe81ab2bcc55f95212cc9033e41e82290a4e0e7a040c58f137225844d78bd918a21744403853b2156000404083690415030e54f818d155902ce4d78bd90ba2163c0ae40a995e651b47808afa811b449c21d8d5e8113001c516802a80d34044400402d8506150441e898504da0b741a8802d038e06d202ec5b504de12a46df404f8a8213a41839605258a04c401d845909723d547be80c2804f008c20d814906a21e6414185b50316061c0078487094e0392003c00504aa00ac2fc80df02820624011850d000e079c0a683e90962265c4e98027028e0ac402d8c470efa052420d917d1086230412c8e3912ca2e2c22e40278046143400280df031200ac2fc8141029a12c44e981e707d2084401385db09fa4a4c29d80090e720174043819702c2569440e8d8312ca0ccc13a88f304722462013c02b107a008c286800501be06242fc8141029a12c44e9897303ce0fa4108841b004e013c13f8087032e0584ad2881d12ca2da41928b8b139233e4123846d27461b42027c83d01be0504195805d103a172c0b092c51f3e065a013c14d018e152c78080cf0209001e00282550056037c01180070372009c0278141028e1c0c706819702c22074192864f03120d441418c8f06360794034808908ce289403280d506a90226381881d066613f41f487e10f8602248fa8d828113176c38187ad0cca259462e8bd9132e14ec06c404f8c9e052420d85b509520d5400782452a1e3942013c0050282037c12a8007028e06e40158189004609fc0d58273214204444e389d3188e007427e85c51196403c436401d8292106c2548812800f1afc002802b01be008c41e8027000e176c00e805d04fe013c0cb802102c2041433687730f960d44141803703060b2c4548b50809f1d1c41e826d0d4a25643d3804f1ea9017606f814106563c74076805c803b1d1c327883d0282062437780f7034a065c0b0808d04fe007437283032326093c3a3866d0ee61afc9218179034e060c45440078056001406f81410046001c13f832b011220740b080b281131d1c32781410dde03dc3738197039a288c07688cd11425472013c005004600ac06f80c7004e022413f80070152065c6fb896517b22e9c2e28c0101b7347445740a9800a008c01580df107a031c013808904fe001c2ed826d01e23d54098833d1d25001e20d80068113050431e818904e60444195885712e6274c40e89c72ba634740ad88cb09fe298a013c005018e18f435f802b01be050401186ef0e1e1c3401385db09fa022405480f1032e058407188f50fce23e419280db0ac5038e0cb816109fa176c0a0818904ea0d4408d80e30afe1f941998cc7138e270446892c711e6293c6da411b907a4da4135833b09d903c600284fd0c7a00ac1368985020a397c38f8351006102a627e85db02821c3438786ef018e18f40c485890fea166c02b87e5114602a40cb816101c615fc71087b081c7065c063818907460fe40618105251a23744b240c3907a150496284e9060e58147d2813116ee00ec1a6935e815313f42ed863d033626140828ce907ee397c11a813f1b9d022627e85db0c7a037c0a0818904fe022413989df0b364bcc39e886a804f00140a0870d0e1e18f401585f901be008c286841b000e09fc139811112e6274cae98d1d0186065c0b08a2301da009c466880b0152) (ReplayFast.packedGroup 6 0xe24191860926d61c54760909d00e900be01c8af30c7a2c245568a15005e2b3cac187d5136226dc4d78c5d12822f645a4804f821e18f45b995d31d1629141bb81a9014900be002803915e618f45848aad0fae26c44d78c5d11f62f64020802f01b213f42ed85c5252615044a0952116b2064c2a2883d0b12013a017c03915e61f5c4d789b118ba2c245ec863d136e2dcc7638041155a291442d8a15005e2d646648089021e2122017c41b0fae26dc5b989b118ba20f40649521005e0352020c005155a2c245ec8af3148a2d2413d82d71f862854a3680a905ca201c7aa871f008213f47a1810f10f5010600282d704f601049e480791d72143c58d404b800a150404240498a82064a01cc00505ae020c01c8a0515ea012c56387d51cb2063427b89b1135e2b8460d8bd918963f6c422886b0a8e077c024880b1012088c39d8aef0b962bb441e8321074218bc31a81cf0c8e04bc213800e8097012c0028a0505ae09ec3eb89b1135e171cae38182809700142868a0505ae09ec3eb89b118ba306cae38fdb15da012c2fc80c915de389c38187f9064a091c14f84772d19012e002827b05ae1f5c4d895c715da26bc5ec8c1b1fb631747e18a0515c251a48ab80dd190614ec3e1834901460c2c5778d551eaa04d402082c11daa01e45094039810618f43eb89b1136e26bc62e8be718362dcc5a4804502be00e4025879515a2043caf188450f860efc5d78cdd01ae1da4008844b07f20eca025c00500721f5c4d88c5d008a26bc5a489b716e6244c6148c1b0c7a0b5c13d95c715fa02cc068804b16061c0c60a83010ff1012e00282d704f63f0c41e83211eaa2ed406986130095034e41e87730bf209b41358a8526d2013c0718ac081a300142fc827b0fae26c416b95c715fa143462e8c1b02be03245818e270e064d5412387f8819300140a4841b0952149c16b827b1f863d540208f0c8167001413d87d713620b5cae38afd1f86317412d8aeb1eaa037404e8041279201e475c80650a1e083a020c0050292113419183e10bea0ae201cc7d71362317431e8c1b02be01144d78bd9136e2dcc04189711a3a00e40208eab293621142a34041800a1f5c4d88be71836317431e815f136e2dcc4d78bd91a3a03b4043922f0272010406082d700aa20f4190826d04ca09ac1d080b3108a15e2059c1390fae26c491789af17b2317431e8c1b02be26dc5b980ed00821be43778ec71a3a2d2446d8a7514a62194075832f116e0194717832301e612449e883c70e3e447405281d8810f2b143ed824a807300143eb89b118ba011409c922f135e2f6431e8c1b02be26dc5b980ed008203043778d1d1372316c48982d704f6052401c841b095202bc05982c11daa021c3b7832300f102ce00280c10292106c25482d700aa3c341328323001e10b40214039800a04e40a4863d1d8e3474917897105ae294c42d8851065e21844958e2f09aa162407e80f9015e00e455a81e107ee3cda01cc40f019200e41608ed50336021a057c3490a4e202c2e5853c810f05e45098eef026a21ea041c00505ae09eca7c8aa513e22abc31e87d1136226dc4d78c5d17ce306cae38b7317b2057c5538d1d2ba6020c043949304962a7a043c00506420b5c13d8fc31eaa06040a4841b0952149c786832309220f841e384ab0571020e55188af190501ae003925106f2493a008c4f90b2a043c0084055800a0c8441e82d70c261bbc060804b96ee1e92020c7d71362317431e8c1b02be26bc02c87f923520cbc12383d10f86368406b4031800a05b40b49369077100ae2c7845e804f2abc0598aa28047008c0028c5d008a09ec16b801f1db2007200fc00504f6007a011c00504f62a945578a7102762a9c00fd0831f0201d4a43401d800a306c62e95c715da2bf4571815f01d9006e7ed80ec800f0a34002c005000e006c015801d03d2034c091401d800a007c12a802b0036001c0a380df0282008c3818027032e38347d8827f020a044485084c51276274c4e3917f006200742ed84fd178641ec1e14031803e00140a3802b000e009c0cb8e0d04fe09540a080df0222274c8bf87031f620414262884311820cac0a682b10b860964784402b800a031c00d801f028e037c0a081b91c46021c0a6827f022225cc0158f73020900ae0118007000a007c0dc835d059a1f24013819700d603a40a080df0036021c13f811112e6388c1f3814d0806051c38180c70c7a15045a084fd02f245ac6b083c701a202ba00dc02b000a064400f814702821c0c01884030b1e004c4e389c113963a74479896101c2006c6e18041050e034a020c141003e051c38180230a1a037c0cb8e39210a0b840414031800a050400f81470e06001c01587cb0cda064416680df04aa0b7c0138197033a38342a6827f022201544cb81050ace00f46b28d630c9e1c7c1278041038100ae0028191028200c420180c7003e001c0a380df0c7a004c29289c1052244ca003c007009605cc01540d386ba3b3a03fc33b1ea5012e00280c7000e007c0a380df004600ac025808704fd012e0a087030c7a100c0c4827302220cac4b984fd1b06232c8b587b102c6271c1e388df11ae1ffc15285891e8a02843f085350a8204143c38e62806b0d246444031800a007c0dc4005806a012c00281db000a00c42c180230a1a01fc7068a87003e2a544f687cf1362)))) (q (q (ReplayFast.packedGroup 6 0x2e0138aad005e00e4567809100e62afc34584f91cfa1f4c4d88be7068e0f4c4db891318ba1a2c55f8773142a00f42e98a830016249c49491f5112a1f841038ba480e72b3c3e989b10d1602c4002883d17ce0b5c05983a10b12107c34f851f279201ca058cacf157e1f4c4d78ae917b22c2450a946d1906161c6db886c8123009c01c8b09155a00bc0488acf142a037c7d88afb05f62a0a048cacf1612285405885f901222bec1d495830faa4e444d7827717b236dc217886d20fa2192058cacf0faa26c44d789b912c22f6457487731612285406f83a928da0a4c6414039804e2c24556802f01622afc3eb89b1135e31744be8bd901a6202c4048c490b961c7c62280d101ae00e457d83a91f1e1cec1ea83cb10a2248c1f9852281af2c243eb89af17b251b440540d3857e0012068c6ef004e02c43eb89b918b600bc0688005083620f455f87cb04f60b5c01482631506287405083cd024a08a48d840d1800a009c58487d7135e2f645748361005d02e63e1886b08b5008641e8020816300bc00282d71f5a1c94047c263011d02b64d88be701162ee408d40a9800e2a7453880ad10c5023e07480b880b3166c0544027800a009c04780590fae26c462e80d3064a00bc13d93f1016102e600287cb10a902ce002827b05ae0c840e7842d08522fea047c08f004e016406087d51362317401789c3064a02c63e580a6805300141508028814f001416b829f02aa35d4002827b1572269c53e408f804e00f42e9802e809b013455d408b93f203e2040ca9d061a2a7a02cc0ff005e193c01380810fae26c460d808f0172022c02c87c7076e154c37780a681170204013808f017200bc32780590f8e1d641db85530d2e022c67793c1144a123c0f040958e064ad202cc005000e0204013808f005e1f5c4d88c1b135e03fc35f866d0f9609ec16b881700020374101870300b21fe42cd8325056a05540b881f7136a171c089408f804e020401787d71362306c62e80ff0d7e19b40cd808f09fa03d405883b701a2039c04a81be816326c45f38c310222171c079408f805e00141e287cb04f601dc60580790eb6018c22986e901ae07ba040c0ff0d7e009c017866d0ee6023c04086ef01621f544d889af18361b5405940b1800a020438993c91eaa02c42b84081805e023c3b980ff0d7e009c33680810faa26c44d78be7030603ce5688423143d02ce558804d15a10206017802701e604bc013802f011e1dcc07f86bf0cda1f5c4d889af18a2306c08a80811e42173450c8ac10e1e21fc8fa80b2825f001416b827b1f861d1c41e832104c657b42ae948703de019403a84570dd1045655a804d15d5039e2ca80e682272b044d38a8481eb46e407a40ff8226009c3eb89b1183600bc08a86ef0ff21fdc192858901fe02e4002864f0f9609ec16b8817048228e415e83e10dae022a07fc0e1005d03d600387f70ff203fc5548a9d153e03d41eb84da825702d41b3411f8292021a089c027005e044c3ea89b1135e2f9c60d8bd9022a0426002871327923d54377840304f60b5c0418a210fee16241318241056e02bc08482fe822b042c0174113800a1d1c0a480f302261c4c7aa8715279202c422082c9095214cc41e936b02624b0400c81ef04865162089c0050c9e044c3738313012609eca9d80b103c601d2079c0050e8e193c1e284f281bb060c5814087895a0012013c0a501ba021c38b80f30dde1f5c02c89b10b2a317495a802701f103ce04380dd0e2e0014043802f0dde1f2c16b8fb10fae01644d8858918361fe419282631472090415e83e1082246c2043c0dd01e6047c3ea89b11836000404380f90b2a048207ccad101f22a7a043c005005e0374079811f0faa26c460d89af17b20b5c13d800117ce317420780c1024253f407f80e101d60cb404385f9025604545428afd03ba2b4208ac32d01fe1f544d78bd9136225f408a87231b7645d41778374822b2b2408a8a7c82572b2ca4d85e30253043c1df4123824253f40b39495298e17f491d411f805e00143e5827b05ae098c07487bf27e21c9208eca9f23721b5208dcc5104b600ac55185c715c90466002824102d228da089c1490c9e018c226811e81e700bc0138001021603743ea86bf005e19b4079811186e22c0a085c0050f9612d48d84027800a00bc7d8803b05ae1f2c06e87d701fa009c2a0810b04c6012ca4393690b7a01d429483431d72100421a86270c5206f2085c0050a820b5c13d88170096521c03a8529080210e2013cc5104b6009c00085c700562b9207ec149003d03e62e38aca810f096ca4a94c722fe35b404340f38e0601642ca8ad10b8e2a7a076c6a30c663e0c78591cd04ca09ac032800f091a135a010c00500420f144c240dd81ba00bc41e8fb101be03044e18325000a09ec16b88170f960ad48d88a39070103ae00295c7154d037601780dd01c700140b787cb01c200ec17a91b081c3495c00240df800a1f2c327863081bb00bc00286a301ba0c949e489c309ca1bbc060874707190376002827b05ae205c3e592571a8a0a7c1b78171042a040a06cc5890241035e00282d90a99034e3c887d681a32aec0098ab481530cbc3ff402f805e029663b8004814701f42148d1305e5022605a8450810b540c1794083800a20f416b80610262109478682290a4d00ae003802a807300140a4841b0086) (q (ReplayFast.packedGroup 6 0x3842fd800301c2002c0308029000603843e5800b00e6038c3e789b1135e030c0118be718362f6403b8c49005e0226084810a80ef39c40024029800600a4005806100521f2c027c04f00e500a6002818f00ee4e2c014406185aa2a0a027c0050f9e26c413d82cd0046571c07e82d514f900a600283c50051006e027900c8007001c00582cd000628545798aad16120b54541863d00c22afc00d8091159e1a2cac19489011224d42ed893b16ca4f4c0668c5d0b2609dc5864089800a560c567826d107a184c1908abf15e618f450a808301322beca9080d5011240a413489730dfa172c13b8be70bba073a04ccb771eaa1e92048c00504da20f4309832104f601e401381c515f62ddc38987a4804f001413d80790b7a064c2a7826d107a184c067861b1c62009c007406180062bcc00582d5150618f41368b09155a2854166801b107a184c4c281c90dde1c7c5bb8afb00822b3cac180890bb601844be809e811318f403d85df009225cc640916702f2070c0aa8d83174609dc4b28b8b0b2d012662e8b6b009101ee31e8e5d07f60fe4024806192e6274c8b38f03101d012662e897d1282198c36582770501010602480048037000c579863d161228543b98ae90f9e26c44d789b917b22584470804100362b3a020c0030f9e26bc4d88c5d0081006ea3680bb1905000e00580030bf6006c3e789b1136e26bc62e8c1b16e62f6402282d514f603dc5384019800a0c842a0801926d216f41a18f0d1d7215c4293816b0a5213bc03a4019800a20f4962804b00323e941a693c9297215c200dc0030036002c16685fb00f61f3c4d88c5d183602240428005064220f405b805500c1022600580450a1a17e406480471db204840a887f880f7002c00182cd003617ec029807b010b0014041827b107a0994135801d08fe01940fc84650716003c202825f05e501ee3e789b1135e2f6460d883d00160b3402a86130fee1fe42c4832507320d241ac85271012007403d82d51775014e002841b02921504025852b0a5e0f8ca5c401d88521612001c26d0036002c02a8003003a2abc029809915a1014e0028af509fa18f450c832104f617e43b982cd03263f0c03c854108ce2b041fb80531cc64c4472f826912f20f2c2ec8277177a349c49480c509aa1072029caf507ee13f413685f90ee61c7ca628f5515fa1cd439b8053121e137a029c63d18ba250425d803584ee0f0a00ec00504da015441e87cf136226bc60d8bd90ff20c949a5838e8007006c1368055001600d457a863d010a1e545688003158202fc6c44003800a002c166801b04da015401a8af5010a0464041883d0d62261400e841f00a604341b380030a4e02d430a8616803b006c01a826d00160b3441e861303922ddc57e898500aa2bd40428119003a120c0028af500160b342b5878302aa0c942854085800a18f400582cd04da20f4309832104f6106c2a78193012201e4067861b15820fdc0448965174e19d438f94c5091a120c04285328113002c166854f23522e8c1e381550a66070ca81818b08d20bca01ac00500160b341368055064220f404480350f9e26c460d87f70ff2162419281cf013a0e3a01ac83d0392261438f80ab0b1200d408640ab800a072438f8985023220f400e848301560e3c2938429007102ae08c83250ff227045ec84dd100d01864d889af18362f643fc832500c1007600280830d86007404ec4290a4d0226002826d00aa09ec2fc850d00f21f3c23389b118ba306c02287f70ff2091c19682050ad62a92030c7a71bda0e6201cc083003a009e2028454803b001404483668037007400d402398a200ac16a89e8803b1f3c4d889b7135e26e46288c5d16e62f644b08045003a17342c783bd0056180c57a84750c7a027200ecc1b154603c401c401b8016009c2fd802700161f3c4d889b7135e317460d8b7317b20114039801d01620b5400d8a7a803b001400580270f9e26c462e8045135e2f644db8b73183609ec166814900463f0c3d98061089a01b476c801d01d501b60028f55064638541f08d4080c300143d9827b1f8605249e48eb900ca42b4049826b043a05ac081807516c2113c090858907c1009e00582cd004e2b845758aa314021f3c4d889b7135e306c5b98bd91fb615e442280af1589009e00582cd004e2bd4557863d0f9e26c44d78c5d17ce306c8ab815f015e1e54568812928b9009e002826d00160b3405780b10f9e01b4013806100c61c4c19180ab0f66052c9b140ab800a09ec60580b90e964f42013c005023209ec9e480270712104405c8527215a0e5c5ee848b178a02aa05cd1b1000901b64d78bd91362306c060802f1a7623845634027800a4f244d88be7186226bc5ec8c5100da0f84856802680db001c2c485c9020e01b41054027804e0012058c0c30f9d02be002827b0a9e01e42268091020207842f581168123001413d8079089a153c13683e30a6602bc15981c3030e024403a40af800a153c13d8079089a0f8c2998511012310dc1f0407385aa29e201ccae102662baa017c0c122ae04843fc89870b3e531c2d1832d13f202e2005c0a50015009e0578c0c8017001401787cb0016009c3eb89af17b22c2473885c48017009c005802f000a2c043eb89b112fa2c244d78bd918ba03ec13d87cb0c9e0b5c1638c0d236206541a4875b0822202c4e284b328d9) (ReplayFast.packedGroup 6 0x3a013c98500e6017c23f400580e602c4041883d000a11940428098803f004441e801f00a2008a00fc00300220954001800b04fe031c039802700a6065c0828037003e05340f380090a964c444b9897912fa2ef4a8c8b8f03a62cdc58e90e0803f01cc01380830836052400f84a90f66149c01880a68023004400bc02d06a2323c2e080228023000c008827f00060004005819101de167c063863d04aa0b7c27b88e3000e232c405892f05da3822008c00304aa031c0088003029201ac03980810322005c0a6801f1eaa1ecc018808701120194049826b16c202ea018c149089a01b200bc00b011618e2008c073015d002e0a080038016000c00b803d002200c43e789b111f6002c001800d02e60eec06585cb012d00f600880310016011c58087cf13622bcc4be8003009a00b41ab831b039a00f43908b94807b000c00680b506ae00b4026803d15f5011e00183050015006e00d804700fd002e02b801115e601740058afb002218f4584800305d6019c4db89af16e62f64763808c80bb0044579863d1612000c17582e516b20fd43e7885d136e26bc2518b7317b2036a005c031001620f4001802d00d2017203fc04d04de099c00d400b8ee61afc0088b0900622b3c574806702ae002a038c15925962322034c351017d01460168149083601a402880bf01ca129c1224031800600c401140158f8e100c026864f00e21d6406294e31f92028c1b5801480d301347c9801d08a101760018c8f166601cc05a809300b9013e3e5804e8023004402bc7cb0006013e0398c38808b022c4e9403d80fe2c9c05e402580ae2192008c0110006008e0168b33012602a2008c0310022000c026802d0052003405a804e802300c4001897700223b64060800305d61f3ca8089b118ba306c02281210b52169c04a4011800600940188977005201343e780110232002c01e8069003a11fc011824500fd00463e789b11836165400887f6812b057c04a402586a607ac056401189f2165400182eb0f9e56445f589b10412009423c80108063000c0268029010202ac0168351191e283c0d88399072e26cc316803080e31f1c026864f0eb201c4062400587420012062cdfd0009030e1c88004817f0e3c00240bd86ca0012003c007041502ee081800481630c8400240ad97020012055c1cb000902a614f8004814f3c3400240a3896e001204fc725000901d603a800480f301e4002405f80be001204ec3ab0009025600389b4812342b4002408bab8e0012044ceb90009021e9e4800481033f0c002407d943a001203bcc0d000901ce16b800480d709ec00240618576001202ec2bd0009013e15b8004809b09f40024047867e0012016c339000900a616c8004803711fc00d824100b9006e002826f03da293432b83410e261422008cbe7183601aa005c00500060ce41378c8e8007001463b80050052006c001800b059a011c2fd8061005a1f2c3e789b10022098c120804f1b6646c43e789b117ce30c44d78bd91836124c0ef804c8023000c3e789b118362f9c4d7811d01163f6c5dc80108097042c208804b29c6307c05184b2809f001413d800b059a021c075404d8f9e26dc73489b118ba2b2c0df804d0b1212a2026ca750e062b249fa965303463652025c75b08222712023c003003600a4005825b00c201cc01687cf136226bc0568c1b12fa2f64091810b0dde34ec16a8a74807b096c12e8eab0baa06341724029800a006c005827b00c200ec2fd8003059a00b433687cb007a098ca43807500861f3c4d889b7135e317460d95c7185200a408f804d0e062f5404a95010b3616642e380a880870014074827b1f86150402581b70b7a0d0c75c84011efa189c314823c807b17ec01687cb009e0182016c06105aa1bb2010cfdb0fee03c42cc87e08037001492b819b000653e40108eab0f9e26c44db89af18ba2f645a4804509ee00b45798b090c7a006a016c00709ee1f3c4db8b731362306c5f38c5d135e47840168af51606305431e803f02be043c1da402d98ba01145ec8c1b1b6e077c0968aee804700142548411084a107c09582f0804300140058003004209ec166854f1f8601e403181b70f9e26dc5b98023000a000c13d8079004216f400582cd1f86153c03181b7017a53e401e837b0aea1f3c4d88c5d008a26dc5b98c1b08ce010c57a81a115822c0c0168e63229e1cb439580f11615010e002800304f601e401085bd00160b347e1854f00c606dc05e94f9007a0dec2ba87cf1362317402289af17b2306c28685f91652010cade8ed929a20e54a7e929302a1010e4d78b4900160b342a786bf005a24d42e38182805b001413d80790b7a0c8c021855f003a186c8fd402395e62d64a4483148043001492b8007000a0084001803d04f6096c0cd825d017a1f3c1bd89b118a23174022802d020217545ac820b031a1624755857500f10086003800504f6000c12d800b059a09743e789b1135e314462e8bd9008a00842ea95e505ca082c0c685891d56153c03c83e3064617da010c5d100560b92001c0210006002c01180e10076018401787cf136226bc5f38c1b17b230c4023808105aa3f6c0088a74808f02cc04480d8805f00143e580df01da01f48d84021800a000c00582cd0046038413d87cb00423f0c3e789b118ba306c0148f55025d00a603080471e26029a011c0030016))) (q (ReplayFast.packedGroup 5 0x160058003002e002407780110b2a1fdc4e38019020a001405282548033000c4988019029a3a7400b800904e203ba002c00b0006002407785950fee27045ec89c7127a01cc00287cb00d6298405080e11e860c6404e83ed0e3e3eaa00cc00b0006002407780110b2a001406f81f1190d005e0058003001200140f380df03e2029412a86f901de00442ca866d0ee637140c1892c8023000c004800500e6004441e808301620384042803b0c26026401785390b1202ca008c0030016002407780050322167c00881f1062e053408586ef1a76271c74e89310d01004600480e30009003e03a800301d214cc9b583c700c63e3c0b88b6900c2272419282da801300240028073013e023a004c0e1000b0294007883d000a0044004802d00e60d445998c8f07320e6c04980b501850046016883d00d10016001800504fe002400881970016000c12a85db018e03bc27c85950c7a053c00b8e5d07f6006401a88bf16e644741e1401986964bf4b4140178006002c00080c704aa176c2ca814f09f218f439e873f006a42644648185128e25941ec89db21ae0662008c0030002002c002800901de13e42ca827f001e20f4063863d04aa00a413685db16ca041402a861303921c7c5bb814f029a0ffc48b8277125a2704424803f0ffe016419687e48013000c007800504aa13f42ed80110006031c01d883d0c7a01ac03980b10102006408280b71cbe1c7c01980088023000c0028255001e031c001826d005220f403580b10c2601040408105013207140a6400f802e000c00280c704fe0044001800b04aa064407784f90ba21dcc04d800e802300143b980110006065c12a8191018e000c005800104fe17442c7863d003a0f7c403837f0e1e1c344ea89d313b20c941978e9d1bba23ec4b080a90fca5a0c88e867502aa4b2c24e8bad20b6006a00ec0030002002c13f85d10b1e1cf439f801d0e1e1c3400d801f1016274c4ec8c1b12c24af45e5401f8002002c43581d1024e382200ec00b00021cfc39e85d10b1e18f479083bd138e27044e98e9d11e6202c5d1854500e2216a00dc00b0002006c4e98c1b22ae009200dc00b00021c34387880b044a0b8c43589cb024e4412008c003000a031c001827f0ee601ac03c8467001f000c005800104aa06442e8858f0c7a13f40158bab127a232c7a08cfb04ee0fe459f8d27124e21b42698c8318f23702002c011003e001400d802d009a20f40398c8f061e02d404840058002000c13f801f01de0044063863d04aa01cc002814d03ce0024007819709ee01ec2ef804912e601bc6af400f800603bc9558105004e38c441e807304da184c08c801d0072) (q (ReplayFast.packedGroup 4 0x9fc0008005000e000c00580130012084412a82b100b613f48d74001800e000c13f8211001e03bc00280070006002400580010026003412a82b109ee46bc623917503be271c4e488cb13020be4366400f800609fc003800300120004008800b000a004c006821100d609541588073002a04142b384c50116106c4cb89d304c61bd48ba834910da0744142891b047e003c1d18446802b000c0048013001601cc035825500a606440228d6c8027001c001814c801b001c060800a800f004400383b7000a0044001800900161c0c00384030026005407785950fee270447980030322100c65680cb0019004e0088007076e001c00887590f8e2044676881900ed001e00380170045001e00180090002002c00980ef04aa0f94001801304aa0014008864f0f96001c02580b8800f0024001800b000203bc27b870303220b7c2cf8d3b000e2c544e540138012002c0018019002e004c082827f04aa1c0c0cb84c508560024001800b00021c0c13f8255003617144e98c1b0042219200dc0d30021004e001801904fe000c008800504aa005c035807300260644131803b00fa010c03a40138012002c00084fd0bb61c0c009858f07be0ef44e0872f13a623cc2e2886d0a8a403c9104019823e004200bc0e1002302940028003037100260028003028d) (ReplayFast.packedGroup 0 0xc000835d00ed000e00087c700210006008804f0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474121 : (runProg 6 (evenMask 217) (s2474121,get4 s2474121 0) p2474121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h32 h43 h44 h50 h52 h58 h59 h61 h64 h91 h96 h114 h122 h125 h126
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2474121 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3184 u58 58) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1071 6),Z3923,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,Z2450⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3436,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u121 Z1252 121),Z4045,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1940 70),Z2623⟩,⟨⟨(R u70 Z661 70),Z3635,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1450 u61 61),(R Z4163 u126 126),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2081 57),Z2762⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3806,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u96 Z1622 96),(R Z2325 u125 125),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3258 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1105,Z3946,Z1105,Z1105⟩,Z1826,Z2472⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨Z1290,Z4081,Z1290,Z1290⟩,(R u7 Z1974 7),Z2678⟩,⟨⟨(R u71 Z732 71),Z3668,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),Z2152,Z2807⟩,⟨⟨Z957,Z3833,Z957,Z957⟩,(R u96 Z1639 96),Z2342,Z2907⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3317,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1148 71),Z3984,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1860,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3545,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨(R u91 (R Z1369 u75 75) 91),Z4112,(R u91 (R Z1369 u75 75) 91),(R u91 (R Z1369 u75 75) 91)⟩,Z2011,Z2703⟩,⟨⟨Z814,Z3722,Z814,Z814⟩,Z1513,Z2260,Z2829⟩,⟨⟨Z998,Z3873,Z998,Z998⟩,(R u65 Z1682 65),(R Z2376 u126 126),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u96 Z1194 96),Z4008,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1895,(R u50 Z2560 50)⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R u91 Z1410 91),Z4141,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2045,Z2742⟩,⟨⟨(R u50 Z860 50),Z3762,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1570 96),(R Z2297 u61 61),Z2847⟩,⟨⟨Z1035,Z3899,Z1035,Z1035⟩,Z1724,Z2410,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1077 6),Z3929,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1796 u107 107),(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3445,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 Z1260 121),Z4051,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1455,(R Z4167 u126 126),Z1455,Z1455⟩,(R u121 Z2107 121),Z2767⟩,⟨⟨Z928,Z3817,Z928,Z928⟩,(R u96 Z1626 96),Z2329,Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3263 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1118 7),Z3958,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1836,Z2476⟩,⟨⟨Z440,Z3508,Z440,Z440⟩,⟨(R Z1294 u58 58),Z4086,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1979,Z2682⟩,⟨⟨(R (R Z763 u15 15) u32 32),Z3690,(R (R Z763 u15 15) u32 32),(R (R Z763 u15 15) u32 32)⟩,Z1487,Z2161,Z2811⟩,⟨⟨(R Z974 u52 52),Z3840,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1649 1),Z2348,Z2911⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3321,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u71 Z1155 71),Z3992,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3553,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R u91 (R Z1373 u75 75) 91),Z4118,(R u91 (R Z1373 u75 75) 91),(R u91 (R Z1373 u75 75) 91)⟩,Z2022,Z2710⟩,⟨⟨(R u65 Z830 65),Z3738,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,(R (R Z2271 u76 76) u107 107),Z2834⟩,⟨⟨Z1002,Z3877,Z1002,Z1002⟩,Z1695,(R Z2381 u126 126),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1202,(R Z4012 u126 126),Z1202,Z1202⟩,(R u6 Z1909 6),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3608,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u96 Z1419 96),(R Z4145 u126 126),(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2054,(R Z2750 u125 125)⟩,⟨⟨Z873,Z3778,Z873,Z873⟩,Z1575,(R Z2302 u61 61),Z2854⟩,⟨⟨Z1043,Z3905,Z1043,Z1043⟩,(R Z1744 u114 114),Z2418,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1091 70),Z3933,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2463⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3471,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1271,Z4057,Z1271,Z1271⟩,Z1952,Z2636⟩,⟨⟨(R u70 Z677 70),Z3654,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2124,Z2777⟩,⟨⟨(R u91 Z935 91),Z3824,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1630 96),Z2333,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3298,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1126 7),Z3970,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1842,Z2483⟩,⟨⟨Z466,Z3514,Z466,Z466⟩,⟨Z1307,Z4102,Z1307,Z1307⟩,(R u71 Z1994 71),Z2692⟩,⟨⟨(R u96 Z781 96),Z3710,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1499,(R Z2167 u122 122),Z2815⟩,⟨⟨Z978,Z3859,Z978,Z978⟩,(R u1 Z1658 1),Z2355,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3328,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1170,Z3998,Z1170,Z1170⟩,Z1880,(R u121 Z2528 121)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3566,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1390,Z4122,Z1390,Z1390⟩,Z2033,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z837 65),Z3745,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 (R u91 Z1561 91) 96),Z2276,Z2838⟩,⟨⟨Z1013,Z3881,Z1013,Z1013⟩,(R u50 Z1701 50),Z2385,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1216,Z4034,Z1216,Z1216⟩,(R u6 Z1918 6),Z2610⟩,⟨⟨(R u6 Z641 6),Z3613,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1431,Z4155,Z1431,Z1431⟩,Z2062,(R u50 Z2754 50)⟩,⟨⟨(R Z894 u114 114),Z3784,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1614 96),Z2309,Z2858⟩,⟨⟨(R Z1053 u69 69),Z3911,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1749,(R Z2430 u107 107),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1099 70),Z3937,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1821 u44 44),Z2467⟩,⟨⟨(R u65 Z403 65),Z3488,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1277,(R Z4061 u126 126),Z1277,Z1277⟩,(R u7 Z1967 7),Z2643⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,(R (R Z2140 u44 44) u58 58),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z947,Z3828,Z947,Z947⟩,(R u96 Z1635 96),Z2337,Z2902⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u96 Z3308 96),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1139 71),Z3978,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1849,Z2487⟩,⟨⟨(R Z473 u76 76),Z3521,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1319 u122 122),Z4108,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3716,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1508 96),(R u43 (R u11 Z2183 11) 43),Z2820⟩,⟨⟨Z985,Z3863,Z985,Z985⟩,(R u65 Z1675 65),Z2360,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3337,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1189 u32 32),Z4004,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1886,(R Z2537 u114 114)⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R u91 Z1403 91),Z4136,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2039,Z2732⟩,⟨⟨(R u50 Z849 50),Z3758,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 (R u91 Z1565 91) 96),Z2283,Z2843⟩,⟨⟨(R Z1027 u5 5),Z3885,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1710 50),(R u43 Z2393 43),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4040,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u6 Z1924 6),(R Z2617 u52 52)⟩,⟨⟨(R u6 Z648 6),Z3627,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1439,Z4159,Z1439,Z1439⟩,(R u57 Z2070 57),(R u50 Z2758 50)⟩,⟨⟨Z898,Z3791,Z898,Z898⟩,(R u96 Z1618 96),Z2317,Z2875⟩,⟨⟨(R u6 Z1060 6),Z3917,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u43 Z1760 43),Z2435,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u6 Z1073 6),Z3924,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z315,Z3437,Z315,Z315⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4046 u126 126),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1941 70),Z2624⟩,⟨⟨(R u70 Z664 70),Z3639,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1451 u61 61),Z4164,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2096 121),(R u50 Z2764 50)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3810,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u96 Z1623 96),(R Z2326 u125 125),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3259 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1110,Z3948,Z1110,Z1110⟩,Z1827,Z2473⟩,⟨⟨(R u12 Z433 12),Z3500,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R Z1291 u58 58),Z4082,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),Z2679⟩,⟨⟨(R Z735 u75 75),Z3670,(R Z735 u75 75),(R Z735 u75 75)⟩,(R Z1480 u125 125),Z2154,Z2808⟩,⟨⟨Z962,Z3835,Z962,Z962⟩,Z1640,Z2343,Z2908⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3318,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1150 71),Z3987,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3546,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R u91 Z1370 91),Z4114,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2016,Z2704⟩,⟨⟨(R u65 Z821 65),Z3733,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1518 96),Z2261,Z2830⟩,⟨⟨Z999,Z3874,Z999,Z999⟩,(R u65 Z1685 65),(R Z2378 u126 126),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1196,Z4009,Z1196,Z1196⟩,(R Z1900 u69 69),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,⟨(R u96 Z1412 96),Z4142,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2048,Z2745⟩,⟨⟨(R u50 Z863 50),Z3763,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u91 Z1571 91),(R Z2299 u61 61),Z2849⟩,⟨⟨Z1037,Z3900,Z1037,Z1037⟩,Z1730,Z2411,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z3930,Z1079,Z1079⟩,(R Z1797 u107 107),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3446,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1261 121),Z4052,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1949 70),Z2629⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u121 Z2109 121),Z2768⟩,⟨⟨(R u91 Z929 91),Z3818,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1627 96),Z2330,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3295,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1120 7),Z3962,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,Z2479⟩,⟨⟨Z453,Z3509,Z453,Z453⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u96 Z768 96),Z3696,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1488,(R Z2164 u122 122),Z2812⟩,⟨⟨(R Z975 u52 52),Z3841,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1650 1),Z2351,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3322,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1156 71),Z3993,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z580,Z3560,Z580,Z580⟩,⟨(R u91 (R Z1374 u75 75) 91),Z4119,(R u91 (R Z1374 u75 75) 91),(R u91 (R Z1374 u75 75) 91)⟩,Z2023,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z832 65),Z3739,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R (R Z2272 u76 76) u107 107),Z2835⟩,⟨⟨Z1003,Z3878,Z1003,Z1003⟩,(R u50 Z1696 50),Z2382,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u96 Z1204 96),Z4013,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1912 6),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z633,Z3609,Z633,Z633⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,Z2059,(R Z2751 u125 125)⟩,⟨⟨Z876,Z3780,Z876,Z876⟩,Z1576,Z2303,Z2855⟩,⟨⟨Z1045,Z3906,Z1045,Z1045⟩,(R Z1745 u114 114),Z2422,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3243,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1093 70),Z3934,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1803,Z2464⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3472,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1272,Z4058,Z1272,Z1272⟩,Z1958,Z2639⟩,⟨⟨(R u70 Z679 70),Z3656,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2126,Z2782⟩,⟨⟨Z937,Z3825,Z937,Z937⟩,(R u96 Z1631 96),Z2334,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3299 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1127 7),Z3972,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1846,Z2484⟩,⟨⟨(R Z468 u76 76),Z3515,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1312,Z4104,Z1312,Z1312⟩,(R u71 Z1997 71),Z2693⟩,⟨⟨(R Z787 u76 76),Z3712,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1500,(R Z2168 u122 122),Z2817⟩,⟨⟨Z981,Z3860,Z981,Z981⟩,Z1661,Z2356,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3331,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1176,Z3999,Z1176,Z1176⟩,Z1881,(R u121 Z2529 121)⟩,⟨⟨Z607,Z3568,Z607,Z607⟩,⟨(R u12 Z1391 12),Z4132,(R u12 Z1391 12),(R u12 Z1391 12)⟩,Z2034,(R Z2726 u61 61)⟩,⟨⟨Z840,Z3746,Z840,Z840⟩,(R u96 Z1562 96),Z2277,Z2839⟩,⟨⟨Z1019,Z3882,Z1019,Z1019⟩,Z1704,(R u43 Z2387 43),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u57 Z1223 57),Z4036,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨(R u6 Z642 6),Z3620,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1433,(R Z4156 u126 126),Z1433,Z1433⟩,Z2063,Z2755⟩,⟨⟨(R Z895 u114 114),Z3786,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1615 96),Z2311,Z2859⟩,⟨⟨(R Z1055 u69 69),Z3912,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1751 43),(R Z2431 u107 107),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3254,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1100 70),Z3938,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1823 u44 44) u52 52),Z2468⟩,⟨⟨(R u65 Z411 65),Z3489,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1280,Z4062,Z1280,Z1280⟩,(R u7 Z1968 7),Z2644⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R (R Z2141 u44 44) u58 58),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z951,Z3829,Z951,Z951⟩,(R u96 Z1636 96),Z2339,Z2903⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u96 Z3309 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1142 71),Z3981,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1850,Z2488⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3522,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R Z1320 u122 122),Z4109,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z800 1),Z3718,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1509 96),(R u43 (R u11 Z2185 11) 43),Z2821⟩,⟨⟨Z986,Z3864,Z986,Z986⟩,(R u65 Z1676 65),Z2362,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3339,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1190,Z4005,Z1190,Z1190⟩,Z1889,(R u50 Z2547 50)⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R u91 Z1405 91),Z4137,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2040,Z2733⟩,⟨⟨(R u50 Z854 50),Z3759,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 (R u91 Z1566 91) 96),Z2287,Z2844⟩,⟨⟨(R Z1028 u5 5),Z3886,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1715,(R u43 Z2394 43),Z3083⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4042,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1925 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3629,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1440,(R Z4160 u126 126),Z1440,Z1440⟩,(R u57 Z2072 57),(R u50 Z2759 50)⟩,⟨⟨Z902,Z3801,Z902,Z902⟩,(R u96 Z1619 96),Z2320,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z1063 6),Z3918,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u43 Z1763 43),Z2437,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1074 6),Z3927,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,(R Z2457 u44 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3441,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4047,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1944 70),Z2625⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1453 u61 61),(R Z4165 u126 126),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2098 121),(R u50 Z2765 50)⟩,⟨⟨Z925,Z3811,Z925,Z925⟩,(R u96 Z1624 96),(R Z2327 u125 125),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3260 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1113 7),Z3952,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,Z2474⟩,⟨⟨(R u12 Z434 12),Z3501,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R Z1292 u58 58),Z4084,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),Z2680⟩,⟨⟨Z739,Z3680,Z739,Z739⟩,Z1481,Z2156,Z2809⟩,⟨⟨Z972,Z3837,Z972,Z972⟩,(R u1 Z1644 1),Z2345,Z2909⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3319,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1152 71),Z3988,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3550,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R u91 (R Z1371 u75 75) 91),Z4115,(R u91 (R Z1371 u75 75) 91),(R u91 (R Z1371 u75 75) 91)⟩,Z2017,Z2706⟩,⟨⟨(R u65 Z824 65),Z3735,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1519 96),Z2263,Z2831⟩,⟨⟨Z1000,Z3875,Z1000,Z1000⟩,Z1687,(R Z2379 u126 126),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u96 Z1198 96),Z4010,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1901 u69 69),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,⟨(R u96 Z1414 96),Z4143,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2049,(R Z2747 u125 125)⟩,⟨⟨Z866,Z3775,Z866,Z866⟩,(R u91 Z1572 91),(R Z2300 u61 61),Z2850⟩,⟨⟨Z1039,Z3901,Z1039,Z1039⟩,(R Z1742 u114 114),Z2412,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3236 u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1086 70),Z3931,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u107 107),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3469,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1269,Z4054,Z1269,Z1269⟩,(R u70 Z1950 70),Z2630⟩,⟨⟨(R u70 Z674 70),Z3652,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2117,(R u50 Z2770 50)⟩,⟨⟨Z931,Z3820,Z931,Z931⟩,(R u96 Z1628 96),Z2331,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3296,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1122 7),Z3964,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,Z2480⟩,⟨⟨Z454,Z3510,Z454,Z454⟩,⟨Z1298,(R Z4088 u126 126),Z1298,Z1298⟩,(R u71 Z1991 71),Z2690⟩,⟨⟨Z769,Z3707,Z769,Z769⟩,Z1490,Z2165,Z2813⟩,⟨⟨(R Z976 u52 52),Z3854,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1653 1),Z2353,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3324,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1158,Z3994,Z1158,Z1158⟩,(R Z1877 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z590,Z3563,Z590,Z590⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,Z2025,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z834 65),Z3742,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),(R (R Z2273 u76 76) u107 107),Z2836⟩,⟨⟨Z1004,Z3879,Z1004,Z1004⟩,Z1698,(R u43 Z2383 43),Z3052⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3380,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u96 Z1207 96),Z4014,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1914 6),Z2594⟩,⟨⟨(R u6 Z635 6),Z3610,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1429,Z4153,Z1429,Z1429⟩,Z2060,(R Z2752 u125 125)⟩,⟨⟨Z882,Z3782,Z882,Z882⟩,(R u91 Z1578 91),Z2304,Z2856⟩,⟨⟨Z1048,Z3907,Z1048,Z1048⟩,Z1746,Z2424,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1095 70),(R Z3935 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2465⟩,⟨⟨(R u65 Z399 65),Z3477,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1274,Z4059,Z1274,Z1274⟩,(R u7 Z1962 7),Z2641⟩,⟨⟨Z682,Z3658,Z682,Z682⟩,Z1466,Z2135,Z2783⟩,⟨⟨(R u91 Z939 91),Z3826,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1632 96),Z2335,Z2898⟩⟩,⟨⟨⟨Z141,(R u96 Z3300 96),Z141,Z141⟩,⟨(R u7 Z1129 7),Z3974,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,Z2485⟩,⟨⟨(R Z469 u76 76),Z3517,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1317 u122 122),Z4105,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),(R Z2694 u114 114)⟩,⟨⟨Z792,Z3713,Z792,Z792⟩,(R Z1502 u32 32),(R Z2169 u122 122),Z2818⟩,⟨⟨Z982,Z3861,Z982,Z982⟩,(R u65 Z1670 65),Z2357,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3333,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1184 u32 32),Z4000,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1883,(R u121 Z2531 121)⟩,⟨⟨Z609,Z3569,Z609,Z609⟩,⟨(R u12 Z1395 12),Z4134,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2035,Z2727⟩,⟨⟨Z845,Z3749,Z845,Z845⟩,(R u96 Z1563 96),Z2278,Z2840⟩,⟨⟨Z1022,Z3883,Z1022,Z1022⟩,(R u50 Z1705 50),(R u43 Z2388 43),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1225 57),Z4037,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3621,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1434,Z4157,Z1434,Z1434⟩,Z2064,Z2756⟩,⟨⟨(R Z896 u114 114),Z3787,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1616 96),Z2313,Z2862⟩,⟨⟨(R Z1056 u69 69),Z3915,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,(R Z2433 u107 107),Z3178⟩⟩⟩,⟨⟨⟨⟨Z35,Z3256,Z35,Z35⟩,⟨(R u70 Z1102 70),Z3941,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1824 u44 44) u52 52),Z2470⟩,⟨⟨(R u65 Z412 65),Z3491,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1283,Z4078,Z1283,Z1283⟩,(R u7 Z1971 7),Z2645⟩,⟨⟨(R u71 Z726 71),Z3665,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R Z2142 u58 58),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z952,Z3830,Z952,Z952⟩,(R u96 Z1637 96),Z2340,Z2904⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u96 Z3310 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1144 71),Z3982,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1851,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3524,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨(R Z1321 u122 122),Z4110,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z804 1),Z3719,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1510 96),(R u43 (R u11 Z2188 11) 43),Z2823⟩,⟨⟨Z990,Z3866,Z990,Z990⟩,(R u65 Z1679 65),Z2366,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3341,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u96 Z1191 96),Z4006,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1890,(R u50 Z2548 50)⟩,⟨⟨Z616,Z3593,Z616,Z616⟩,⟨(R u96 (R u91 Z1406 91) 96),(R Z4138 u126 126),(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2042,Z2736⟩,⟨⟨Z856,Z3760,Z856,Z856⟩,(R u96 (R u91 Z1567 91) 96),Z2289,Z2845⟩,⟨⟨Z1032,Z3896,Z1032,Z1032⟩,Z1720,Z2396,Z3084⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1249 121),Z4043,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1442,Z4161,Z1442,Z1442⟩,(R u57 (R u43 Z2076 43) 57),(R u50 Z2760 50)⟩,⟨⟨Z905,Z3803,Z905,Z905⟩,(R u96 Z1620 96),(R Z2323 u125 125),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z1067 6),Z3921,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1769 u3 3),Z2439,(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1076 6),Z3928,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1794 u107 107),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3443,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4049,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨(R u70 Z668 70),Z3642,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1454 u61 61),Z4166,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2100 121),(R u50 Z2766 50)⟩,⟨⟨(R u91 Z926 91),Z3816,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1625 96),(R Z2328 u125 125),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1116 7),Z3956,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,Z2475⟩,⟨⟨(R u12 Z437 12),Z3505,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R Z1293 u58 58),Z4085,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),Z2681⟩,⟨⟨(R u12 Z752 12),Z3689,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1486,Z2158,Z2810⟩,⟨⟨(R Z973 u52 52),Z3839,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),Z2346,Z2910⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3320,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1153 71),Z3991,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u12 Z539 12),Z3551,(R u12 Z539 12),(R u12 Z539 12)⟩,⟨(R u91 (R Z1372 u75 75) 91),Z4117,(R u91 (R Z1372 u75 75) 91),(R u91 (R Z1372 u75 75) 91)⟩,Z2019,Z2707⟩,⟨⟨(R u65 Z828 65),Z3737,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1532 u126 126),Z2266,Z2833⟩,⟨⟨Z1001,Z3876,Z1001,Z1001⟩,Z1693,(R Z2380 u126 126),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u96 Z1200 96),(R Z4011 u126 126),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3606,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1416,Z4144,Z1416,Z1416⟩,Z2051,(R Z2748 u125 125)⟩,⟨⟨Z872,Z3776,Z872,Z872⟩,(R u91 Z1573 91),(R Z2301 u61 61),Z2853⟩,⟨⟨Z1041,Z3902,Z1041,Z1041⟩,(R Z1743 u114 114),Z2416,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3237 u59 59) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1089 70),Z3932,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2462⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3470,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1270,Z4055,Z1270,Z1270⟩,(R u70 Z1951 70),Z2633⟩,⟨⟨(R u70 Z676 70),Z3653,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2122,(R u50 Z2771 50)⟩,⟨⟨(R u91 Z933 91),Z3823,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1629 96),Z2332,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1124 7),Z3968,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1841,Z2482⟩,⟨⟨Z457,Z3512,Z457,Z457⟩,⟨Z1301,Z4089,Z1301,Z1301⟩,(R u71 Z1993 71),Z2691⟩,⟨⟨(R u96 Z775 96),Z3708,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1491,(R Z2166 u122 122),Z2814⟩,⟨⟨(R Z977 u52 52),Z3858,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1656 1),Z2354,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3327,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1163,Z3997,Z1163,Z1163⟩,Z1879,(R u121 Z2525 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3564,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1389 12),(R Z4121 u126 126),(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2028,(R Z2724 u61 61)⟩,⟨⟨(R u65 Z835 65),Z3743,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R (R Z1559 u15 15) u27 27) u32 32),(R (R Z2274 u76 76) u107 107),Z2837⟩,⟨⟨Z1009,Z3880,Z1009,Z1009⟩,(R u50 Z1699 50),Z2384,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1212,Z4032,Z1212,Z1212⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R u6 Z638 6),Z3611,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1430,Z4154,Z1430,Z1430⟩,Z2061,Z2753⟩,⟨⟨Z892,Z3783,Z892,Z892⟩,(R u91 Z1579 91),Z2306,Z2857⟩,⟨⟨(R Z1051 u69 69),Z3908,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1748 43),(R Z2429 u107 107),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1097 70),(R Z3936 u126 126),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1820 u44 44) u52 52),Z2466⟩,⟨⟨(R u65 Z402 65),Z3486,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1275,Z4060,Z1275,Z1275⟩,(R u7 Z1965 7),Z2642⟩,⟨⟨(R u71 Z714 71),Z3660,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R (R Z2138 u44 44) u58 58),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u91 Z942 91),Z3827,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1634 96),Z2336,Z2900⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3307,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1130 7),(R Z3976 u126 126),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1848,Z2486⟩,⟨⟨Z472,Z3519,Z472,Z472⟩,⟨(R Z1318 u122 122),Z4107,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),(R Z2695 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3715,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1505 u32 32),(R u43 Z2181 43),Z2819⟩,⟨⟨Z984,Z3862,Z984,Z984⟩,(R u65 Z1673 65),Z2359,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3335,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1187 u32 32),Z4003,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1884,(R u121 Z2532 121)⟩,⟨⟨Z610,Z3570,Z610,Z610⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4135,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,Z2038,Z2729⟩,⟨⟨Z847,Z3756,Z847,Z847⟩,(R u96 Z1564 96),Z2280,Z2841⟩,⟨⟨(R Z1025 u5 5),Z3884,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 Z1707 50),Z2390,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u57 Z1234 57),Z4039,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3623,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1436,Z4158,Z1436,Z1436⟩,(R u57 (R u43 Z2067 43) 57),Z2757⟩,⟨⟨(R Z897 u114 114),Z3789,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1617 96),Z2315,Z2863⟩,⟨⟨Z1057,Z3916,Z1057,Z1057⟩,(R u43 Z1754 43),(R Z2434 u107 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1103 70),Z3942,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1825 u44 44) u52 52),Z2471⟩,⟨⟨(R Z417 u75 75),Z3495,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1286,Z4079,Z1286,Z1286⟩,(R u7 Z1973 7),Z2646⟩,⟨⟨(R u71 Z727 71),Z3666,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R Z2143 u44 44) u58 58),Z2806⟩,⟨⟨Z954,Z3831,Z954,Z954⟩,(R u96 Z1638 96),Z2341,Z2906⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3311 u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1146 71),Z3983,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3531,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R u91 Z1359 91),(R Z4111 u126 126),(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2005,Z2700⟩,⟨⟨(R u1 Z806 1),Z3721,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2824⟩,⟨⟨Z995,Z3868,Z995,Z995⟩,(R u65 Z1681 65),Z2368,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1193,Z4007,Z1193,Z1193⟩,Z1892,(R u50 Z2551 50)⟩,⟨⟨Z618,Z3595,Z618,Z618⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4139,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2043,Z2738⟩,⟨⟨(R u50 Z858 50),Z3761,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1569 96),Z2291,Z2846⟩,⟨⟨Z1034,Z3898,Z1034,Z1034⟩,Z1721,(R u43 Z2399 43),Z3086⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1251 121),Z4044,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1938 70),Z2621⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1445,Z4162,Z1445,Z1445⟩,(R u57 (R u43 Z2078 43) 57),Z2761⟩,⟨⟨Z911,Z3805,Z911,Z911⟩,(R u96 Z1621 96),Z2324,(R Z2882 u52 52)⟩,⟨⟨(R u6 Z1069 6),Z3922,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1773,Z2444,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474121 ok2474121)
