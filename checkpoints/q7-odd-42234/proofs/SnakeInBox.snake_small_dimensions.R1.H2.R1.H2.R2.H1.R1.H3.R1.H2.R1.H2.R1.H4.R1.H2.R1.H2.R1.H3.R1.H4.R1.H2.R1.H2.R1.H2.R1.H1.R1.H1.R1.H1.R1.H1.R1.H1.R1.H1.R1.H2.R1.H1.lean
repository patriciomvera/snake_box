import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 113263121064130) (lf 59380406698052)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (lf 4362543157) (lf 15906480331) (lf 61030211084387)) (node (node (lf 29140078370853) (lf 3309935) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 46734814781461) (lf 69826572574827)) (node (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 1826911) (lf 141303419347153))) (node (node (node (lf 1679517) (lf 141304358969537) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 114912455614601) (lf 61029808136231)) (node (node (lf 10537361557) (lf 3244331) (lf 10537361557) (lf 10537361557)) (lf 136352328261800) (lf 4058707078566841499718) (lf 130857723322570)) (node (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 778311) (lf 110621361578709332567638062)) (node (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 140202833862815) (lf 2023603))) (node (node (node (lf 5704687637) (lf 9482770506747171569856) (lf 5704687637) (lf 5704687637)) (lf 1378133375302656034) (lf 1663051) (lf 1108016365787996358)) (node (node (lf 53330676293661) (lf 3178821) (lf 53330676293661) (lf 53330676293661)) (lf 103916399648923) (lf 62128917192783) (lf 62129722662989)) (node (node (lf 95668787273890) (lf 138550545711156) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117039) (lf 52232909840411) (lf 140203773485231)) (node (node (lf 3984766962290204688420) (lf 139652607492186) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 55531042086981) (lf 53332488618016) (lf 136904835801273))) (node (node (node (lf 2214764553) (lf 3326217) (lf 2214764553) (lf 2214764553)) (lf 270246767524872212) (lf 981897982156300482) (lf 132506789388489)) (node (node (lf 2886000675) (lf 3342673) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 128104984289447) (lf 109963645616186) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666533920) (lf 68725718605909) (lf 508967238280806448)) (node (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (lf 1026937276964839618) (lf 1153045214162190496) (lf 17181941948)))) (node (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (lf 62126769446959) (lf 1646665) (lf 59380406452260)) (node (node (lf 1286173) (lf 3178789) (lf 1286173) (lf 1286173)) (lf 8120639541) (lf 1062963875027697860) (lf 59930565173291)) (node (node (lf 10773132750418941878306) (lf 3219847) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665325) (lf 46734747664404) (lf 62129856897103)) (node (node (lf 10994520702001000833058) (lf 138551351017536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 6510338127) (lf 141303419314353))) (node (node (node (lf 18120032302) (lf 141304224751857) (lf 18120032302) (lf 18120032302)) (lf 132503030833321) (lf 128107132035269) (lf 60480052314150)) (node (node (lf 12684861589) (lf 3211569) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 16040730831) (lf 130857655943338)) (node (node (lf 1026919682631049378) (lf 1474612) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298010295745849426076) (lf 136903762026697) (lf 140203907735787)) (node (node (lf 1053944579064422562) (lf 128657088397396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 1008928926708908190) (lf 17114783975))) (node (node (node (lf 117108525670547) (lf 3162371) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 12175256455500821782594) (lf 1108016365720617126)) (node (node (lf 123705863954589) (lf 3293509) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 62128917192777) (lf 68726792429645)) (node (node (lf 1384489) (lf 1638472) (lf 1384489) (lf 1384489)) (lf 864796144299262110) (lf 423388398255423514) (lf 9372026984762366017710)) (node (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 141302345490641) (lf 1121531562716496056))) (node (node (node (lf 50031738724379) (lf 3260685) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 1679437) (lf 128108474212521)) (node (node (lf 11208532131) (lf 3342685) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 1080987069898670284) (lf 139104396091597)) (node (node (lf 128104984289445) (lf 125356808634426) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421857) (lf 53332555767885) (lf 132507192107241)) (node (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 6778806307) (lf 69826438225983)))) (node (node (node (node (lf 145140367032329) (lf 1153061708313116862) (lf 145140367032329) (lf 145140367032329)) (lf 62126769446953) (lf 40136872591368) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3326245) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 6376005711) (lf 4058770143806306730026)) (node (node (lf 99517145063587) (lf 105564391079976) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 14497259716) (lf 69826438324327)) (node (node (lf 129204361732267) (lf 123158724870216) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 8523604059) (lf 8892402629997261095088))) (node (node (node (lf 13825851550) (lf 141304224686273) (lf 13825851550) (lf 13825851550)) (lf 1080961229026328744) (lf 128107668971721) (lf 131407277777063)) (node (node (lf 14966595743) (lf 3195187) (lf 14966595743) (lf 14966595743)) (lf 279256166205636650) (lf 14966972615) (lf 62129722712141)) (node (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 136354006204616) (lf 132507192058063)) (node (node (lf 4094009387) (lf 139652204838996) (lf 4094009387) (lf 4094009387)) (lf 46734143692867) (lf 1843297) (lf 141303956299993))) (node (node (node (lf 116558702747794) (lf 3227907) (lf 116558702747794) (lf 116558702747794)) (lf 33538661834789) (lf 129206509478091) (lf 128108608659625)) (node (node (lf 123156108132508) (lf 3342663) (lf 123156108132508) (lf 123156108132508)) (lf 855787295844221082) (lf 114912858317001) (lf 132507057873125)) (node (node (lf 252224121671548936) (lf 1867876) (lf 252224121671548936) (lf 252224121671548936)) (lf 1144019871287591070) (lf 122060489179290) (lf 9372022478413690945710)) (node (node (lf 12684992677) (lf 126459138850916) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 123709622460577) (lf 8389492828))) (node (node (node (lf 102815008792731) (lf 3211535) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 5436448837) (lf 136904835670185)) (node (node (lf 12013854883) (lf 3309923) (lf 12013854883) (lf 12013854883)) (lf 68723839311925) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 128105521225897) (lf 136351925076026) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 68725987057693) (lf 132507192074449)) (node (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 5302181955) (lf 7181459523) (lf 69826371108926)))) (node (node (node (node (lf 630813) (lf 141304359002337) (lf 630813) (lf 630813)) (lf 11216124835161333661736) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 4093878293) (lf 3309863) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 7449731147) (lf 131407546245323)) (node (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 14295793812) (lf 69826438324271)) (node (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 123710025195727) (lf 811091))) (node (node (node (lf 97866870849683) (lf 141303956119745) (lf 97866870849683) (lf 97866870849683)) (lf 1466419) (lf 8560226109437932765320) (lf 135805726941383)) (node (node (lf 999903581619609754) (lf 3211583) (lf 999903581619609754) (lf 999903581619609754)) (lf 279255615845777434) (lf 1712209) (lf 59930565189677)) (node (node (lf 96218610196643) (lf 126455917625396) (lf 96218610196643) (lf 96218610196643)) (lf 1432213954964701230) (lf 52233044189211) (lf 140203773485287)) (node (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 53332622934096) (lf 136905775325369))) (node (node (node (lf 270357) (lf 3350935) (lf 270357) (lf 270357)) (lf 270246767524986916) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 2617548835) (lf 3293515) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 132505178595529) (lf 139104127639781)) (node (node (lf 101716168335525) (lf 2031736) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 53332555817037) (lf 62129856716849)) (node (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 1013431976446263456) (lf 68726725247036))) (node (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 7315497029) (lf 9150634525732254580904)) (node (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 8560081976655523119240) (lf 116561118134336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 105181121531399715726983196) (lf 132507191877809)) (node (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 59930162520133) (lf 141304358953183))))) (node (node (node (node (node (lf 17314627618) (lf 140204310388959) (lf 17314627618) (lf 17314627618)) (lf 1450033) (lf 126457260597442) (lf 59380406698020)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 14027432133) (lf 61030211084363)) (node (node (lf 55528357437477) (lf 3342703) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 51132995510293) (lf 62129856929871)) (node (node (lf 58827831877675) (lf 128655746220096) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 6510338139) (lf 141303419347121))) (node (node (node (lf 1679533) (lf 141304358904033) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 128107668906183) (lf 60480052543558)) (node (node (lf 12684861595) (lf 3309867) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 14027448523) (lf 130857723322538)) (node (node (lf 810742502202319010) (lf 136350717116456) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808194401697964) (lf 6308905030) (lf 110621361578709332299202606)) (node (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 140202699612367) (lf 2015410))) (node (node (node (lf 46732801187861) (lf 9482770506746634698944) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 58829979623499) (lf 1108016365787996326)) (node (node (lf 6510092321) (lf 3195205) (lf 6510092321) (lf 6510092321)) (lf 103916399583387) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 126455112851618) (lf 139650057355316) (lf 126455112851618) (lf 126455112851618)) (lf 140200686117023) (lf 423388948615282762) (lf 140203773452495)) (node (node (lf 11879686315) (lf 125359358771296) (lf 11879686315) (lf 11879686315)) (lf 11953868503918762827842) (lf 123710025179345) (lf 1153058410315186392))) (node (node (node (lf 3825475605) (lf 3178765) (lf 3825475605) (lf 3825475605)) (lf 101716973740197) (lf 1053955576194228418) (lf 132506789388457)) (node (node (lf 3422871587) (lf 3178845) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 101716168335497) (lf 116560715481146) (lf 101716168335497) (lf 101716168335497)) (lf 292768064398032928) (lf 51133398294557) (lf 508967238280806448)) (node (node (lf 4228243499) (lf 138553901154406) (lf 4228243499) (lf 4228243499)) (lf 1026937276964864197) (lf 6913040483) (lf 140754468831420)))) (node (node (node (node (lf 13020446866) (lf 1153061708850118878) (lf 13020446866) (lf 13020446866)) (lf 35737416605737) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3195173) (lf 2214830107) (lf 2214830107)) (lf 4362543145) (lf 1695823) (lf 61030076801067)) (node (node (lf 10773348923201055662114) (lf 98967321215016) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665309) (lf 414377900465750036) (lf 62129856897071)) (node (node (lf 10994736874783114616866) (lf 139650862661696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 8523620447) (lf 132506789224625))) (node (node (node (lf 1433759) (lf 141304224751841) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 128107668906181) (lf 495452590436827174)) (node (node (lf 846764701413228692) (lf 3244337) (lf 846764701413228692) (lf 846764701413228692)) (lf 33539064487979) (lf 13893198023) (lf 1941613)) (node (node (lf 1026919682631073957) (lf 102266661453876) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808193998979228) (lf 136904298930377) (lf 132507192090831)) (node (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 1144037465621479582) (lf 139654621749478))) (node (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 12175328513094859710530) (lf 132506789404901)) (node (node (lf 123708011454623) (lf 3342661) (lf 123708011454623) (lf 123708011454623)) (lf 102816351084699) (lf 12396644407632502292552) (lf 68726792429613)) (node (node (lf 26940786663461) (lf 1736788) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689390) (lf 122610245001371) (lf 8855513644349823500462)) (node (node (lf 11879686309) (lf 136354475212896) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 123710025113761) (lf 1153058409375531192))) (node (node (node (lf 155035032059931) (lf 3293453) (lf 155035032059931) (lf 155035032059931)) (lf 103916265447589) (lf 5167996997) (lf 136905372803273)) (node (node (lf 11476967587) (lf 3162463) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 1080987069898670280) (lf 139104396091565)) (node (node (lf 101716168319113) (lf 126456320278586) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744829) (lf 68725987057749) (lf 141303419363565)) (node (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 5302198343) (lf 7181492323) (lf 8523726942)))) (node (node (node (node (lf 1376393) (lf 1148553160883421374) (lf 1376393) (lf 1376393)) (lf 11215908654132681343016) (lf 43985364631560) (lf 129757943210180)) (node (node (lf 2214830101) (lf 3162407) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 7449747535) (lf 495455339819909162)) (node (node (lf 125905424130211) (lf 109962437656616) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 118761551593620) (lf 61030076833871)) (node (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 69825364451407) (lf 9445818464107209818288))) (node (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (lf 1080969475564880044) (lf 128107668906121) (lf 135805324288199)) (node (node (lf 12819095707) (lf 3277107) (lf 12819095707) (lf 12819095707)) (lf 279256166205636634) (lf 16040714439) (lf 62129722712109)) (node (node (lf 56628003266595) (lf 119858847760436) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956079) (lf 136354476007624) (lf 132507192058031)) (node (node (lf 7315234859) (lf 123159932829786) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 53332690051153) (lf 141303956299961))) (node (node (node (lf 116560313360530) (lf 3260675) (lf 116560313360530) (lf 116560313360530)) (lf 33538661834773) (lf 120410282221763) (lf 136905372803303)) (node (node (lf 123158188531870) (lf 3162443) (lf 123158188531870) (lf 123158188531870)) (lf 855787295844155546) (lf 123709085573325) (lf 139104396091627)) (node (node (lf 252227970163589128) (lf 1884262) (lf 252227970163589128) (lf 252227970163589128)) (lf 1144019321196232862) (lf 14698496154) (lf 1974385)) (node (node (lf 15906218149) (lf 128658162139236) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 141302345441441) (lf 8389492796))) (node (node (node (lf 120407194837147) (lf 3244303) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 6241787981) (lf 9150666052579048063176)) (node (node (lf 12013887651) (lf 3342691) (lf 12013887651) (lf 12013887651)) (lf 68723839311917) (lf 5704933443) (lf 9298240007368016167084)) (node (node (lf 128105521160329) (lf 138550948364346) (lf 128105521160329) (lf 128105521160329)) (lf 106115691323553) (lf 68725718556749) (lf 132507192074417)) (node (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 6912794691) (lf 7181459491) (lf 69826371108926)))) (node (node (node (node (lf 630829) (lf 141304359002305) (lf 630829) (lf 630829)) (lf 97318524526761) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3326247) (lf 6241361941) (lf 6241361941)) (lf 105565532881064) (lf 6375989319) (lf 131407546245291)) (node (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 118761551593620) (lf 69826438291535)) (node (node (lf 129204361715875) (lf 136352864600136) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 140202833862875) (lf 811059))) (node (node (node (lf 1220629) (lf 141303419248833) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 8560262138234951729288) (lf 135805726941351)) (node (node (lf 1318945) (lf 3277119) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 53331750412365) (lf 68726792478797)) (node (node (lf 127004935774371) (lf 128654940913716) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 51133398278219) (lf 131407411994831)) (node (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 53332622934048) (lf 141303956185305))) (node (node (node (lf 172041) (lf 3211529) (lf 172041) (lf 172041)) (lf 270246767524986900) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3342667) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 92919941079177) (lf 2064508) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 68725987057755) (lf 62129722499121)) (node (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 954875284611965122) (lf 1153045214564909216) (lf 141304224653501))) (node (node (node (lf 102815008776339) (lf 3227925) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 7315628109) (lf 9150666052579047833768)) (node (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 105181121531399715726917660) (lf 141303419347177)) (node (lf 12819226791) (lf 127007083520195) (lf 59930162520101) (lf 141304358953151))))) (node (node (node (node (node (lf 1335443) (lf 140204310388927) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 126457663258823) (lf 55531914428452)) (node (node (lf 981871590655615122) (lf 3211553) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 15906513101) (lf 61030211084331)) (node (node (lf 55528894308389) (lf 3252619) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 50583239802948) (lf 62129856929839)) (node (node (lf 58827831894059) (lf 131954281152576) (lf 58827831894059) (lf 58827831894059)) (lf 141300197695649) (lf 53332690034767) (lf 132507057660081))) (node (node (node (lf 13691617436) (lf 141304358904001) (lf 13691617436) (lf 13691617436)) (lf 132504104607919) (lf 119310502125705) (lf 60480052543526)) (node (node (lf 10805813397) (lf 3326251) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 1026915284316102818) (lf 138549740404776) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401697948) (lf 123709622493385) (lf 110621361574202983892762670)) (node (node (lf 1053944579064430763) (lf 125358553464916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 3615931174303144902723) (lf 140202699612319) (lf 17114800375))) (node (node (node (lf 1243039680132513813) (lf 9482770504547611443392) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 12148170915) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 1297089473536073756) (lf 3227973) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 105015911276715) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 126455515512999) (lf 1523770) (lf 126455515512999) (lf 126455515512999)) (lf 140200551866543) (lf 423388948615282714) (lf 140203773452463)) (node (node (lf 11611234469) (lf 126458870415456) (lf 11611234469) (lf 11611234469)) (lf 11953940561512800755778) (lf 141302345490649) (lf 1153058410315186360))) (node (node (node (lf 30788473225224) (lf 3195149) (lf 30788473225224) (lf 30788473225224)) (lf 101716973740181) (lf 1053962173398221003) (lf 136904835899593)) (node (node (lf 6644097059) (lf 3195229) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 1008921229322191048) (lf 132507057823949)) (node (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 292766964886405152) (lf 68725718605901) (lf 62129789599792)) (node (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 7181475939) (lf 16980476092)))) (node (node (node (node (lf 1122313) (lf 1153061708850118846) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3227941) (lf 1946378261) (lf 1946378261)) (lf 66524816023593) (lf 5436465227) (lf 495455339820105802)) (node (node (lf 10773348927599370608674) (lf 1376296) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139100906021045) (lf 50583239688212) (lf 69826572574799)) (node (node (lf 96218878664867) (lf 116561655005256) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 69825498701903) (lf 9445818464107210014928))) (node (node (node (lf 1695903) (lf 141304224751809) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 119310502109321) (lf 135805726957799)) (node (node (lf 10805829787) (lf 3309873) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 14966972619) (lf 62129722712165)) (node (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 123159866671304) (lf 132507192090799)) (node (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 1144037465621381278) (lf 2039929))) (node (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (lf 837768498751226002) (lf 12175328519692063703115) (lf 136904835916005)) (node (node (lf 123708011454621) (lf 3162439) (lf 123708011454621) (lf 123708011454621)) (lf 7010609527555859234970) (lf 12396716465226540220488) (lf 110016382146554406048989228)) (node (node (lf 26940786647049) (lf 1785946) (lf 26940786647049) (lf 26940786647049)) (lf 1144019871287689374) (lf 14899962058) (lf 9372026984762365821102)) (node (node (lf 12685025453) (lf 138553498501216) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 141302345490593) (lf 2072701))) (node (node (node (lf 155037179543579) (lf 3326221) (lf 155037179543579) (lf 155037179543579)) (lf 103916265447573) (lf 6241755211) (lf 136905372803241)) (node (node (lf 12013838499) (lf 3318163) (lf 12013838499) (lf 12013838499)) (lf 35738221977645) (lf 1080987069898653896) (lf 139104127590605)) (node (node (lf 128105521160357) (lf 128655343566906) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 53332555767837) (lf 132507192107217)) (node (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 6913024067) (lf 8523726910)))) (node (node (node (node (lf 1638537) (lf 141304359002361) (lf 1638537) (lf 1638537)) (lf 11216124826914795126824) (lf 43985364615176) (lf 129757943210148)) (node (node (lf 4093911069) (lf 3211559) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 5302214727) (lf 486447590205374506)) (node (node (lf 99517413499043) (lf 116559507521576) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 14497259668) (lf 61030076833839)) (node (node (lf 129204227498147) (lf 126457259802696) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 8523604047) (lf 9445818464106941382832))) (node (node (node (lf 12013707411) (lf 141303956250849) (lf 12013707411) (lf 12013707411)) (lf 1080969475564880040) (lf 8560262142083443769540) (lf 135805324288167)) (node (node (lf 14966579355) (lf 3277117) (lf 14966579355) (lf 14966579355)) (lf 279256166205571098) (lf 16040845519) (lf 68726792478821)) (node (node (lf 1324083581899038754) (lf 123157382692916) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823216705583) (lf 1794139) (lf 140203907735759)) (node (node (lf 3288703013) (lf 125358956118106) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 53332690051105) (lf 136905775456473))) (node (node (node (lf 954862087519248530) (lf 3293443) (lf 954862087519248530) (lf 954862087519248530)) (lf 29140480991253) (lf 129206375243971) (lf 132506789404873)) (node (node (lf 123158188531868) (lf 3195211) (lf 123158188531868) (lf 123158188531868)) (lf 846779546229620890) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 252227970163572744) (lf 1917034) (lf 252227970163572744) (lf 252227970163572744)) (lf 1581121) (lf 122060489179290) (lf 62129856946257)) (node (node (lf 15906349229) (lf 131956697071716) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 141302345375905) (lf 8389361724))) (node (node (node (lf 102814874558611) (lf 3260687) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 801734203301724323) (lf 3178861) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723839311901) (lf 745555) (lf 8855504637150434525356)) (node (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 68725718556701) (lf 141303419363537)) (node (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 6912860231) (lf 106993846205060452603936802) (lf 69826371108926)))) (node (node (node (node (lf 147339658756124) (lf 141304358969585) (lf 147339658756124) (lf 147339658756124)) (lf 106114751783085) (lf 110514274869385) (lf 1892455)) (node (node (lf 6241624093) (lf 3162411) (lf 6241624093) (lf 6241624093)) (lf 136352328261812) (lf 7449731143) (lf 130307900137643)) (node (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 6376022087) (lf 69826438291503)) (node (node (lf 129205167055019) (lf 138551887888456) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 123710025195679) (lf 679987))) (node (node (node (lf 3557007381) (lf 9482770506747171700960) (lf 3557007381) (lf 3557007381)) (lf 3557187619) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 4362346525) (lf 3309887) (lf 4362346525) (lf 4362346525)) (lf 105016045559963) (lf 53331750412361) (lf 68726792478765)) (node (node (lf 127005338443943) (lf 131953475846196) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 51133398278171) (lf 131407411994799)) (node (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 436900847076114464) (lf 141303956185273))) (node (node (node (lf 466965) (lf 3227913) (lf 466965) (lf 466965)) (lf 252230719546621972) (lf 129207314800843) (lf 128108608430249)) (node (node (lf 3422855203) (lf 3178833) (lf 3422855203) (lf 3422855203)) (lf 35738222026797) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 128104447402149) (lf 2080894) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 53332555816989) (lf 62129789829200)) (node (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 1026932878649893058) (lf 1153045214564843680) (lf 17181941996))) (node (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 14027432139) (lf 9150666052578913616040)) (node (node (lf 29140078338083) (lf 3162479) (lf 29140078338083) (lf 29140078338083)) (lf 95509714830349899919622172) (lf 51132995625029) (lf 1957999)) (node (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 105181121517887267174711324) (lf 132507057856721)) (node (lf 16040452263) (lf 127007486189767) (lf 55531981545509) (lf 141304358887647))))) (node (node (node (node (node (lf 1597587) (lf 140204310257855) (lf 1597587) (lf 1597587)) (lf 62125695688745) (lf 126457663250626) (lf 486444291670442020)) (node (node (lf 981886983952621714) (lf 3277089) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 15906480325) (lf 59930565173323)) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 50583239802900) (lf 69826572574823)) (node (node (lf 58827831861283) (lf 136352327729216) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 69825498701915) (lf 141303419314385))) (node (node (node (lf 647215) (lf 141304358772929) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 119311039013061) (lf 56631426072614)) (node (node (lf 12684894365) (lf 3178801) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 14966989007) (lf 129758144315562)) (node (node (lf 1026919682362613922) (lf 139649252048936) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401632412) (lf 136904298930389) (lf 132507192090855)) (node (node (lf 1053944578930204834) (lf 126458065109076) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 1144037465621479630) (lf 16712130791))) (node (node (node (lf 99516339626131) (lf 9482761497348356702400) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 58829979607107) (lf 1108013067185733798)) (node (node (lf 106113677910173) (lf 3260741) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276699) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 126455515504802) (lf 1572928) (lf 126455515504802) (lf 126455515504802)) (lf 140200551866527) (lf 414381199000682522) (lf 9372026984762366017742)) (node (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 123710025179297) (lf 1153058410315055288))) (node (node (node (lf 1269787) (lf 3244301) (lf 1269787) (lf 1269787)) (lf 103915996995733) (lf 1053962173398212802) (lf 136904835899561)) (node (node (lf 6644129827) (lf 3277149) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 1080978823360118984) (lf 132507057823917)) (node (node (lf 97318121808009) (lf 123157785346106) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 68725718605853) (lf 62129655382064)) (node (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 4899528771) (lf 6778806339) (lf 2089087)))) (node (node (node (node (lf 4899282953) (lf 1153061708849987774) (lf 4899282953) (lf 4899282953)) (lf 62126769446957) (lf 43985364631620) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3309861) (lf 4093878299) (lf 4093878299)) (lf 8120705081) (lf 5436465223) (lf 495455339820105770)) (node (node (lf 95119098552483) (lf 102265856147496) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 119311307415701) (lf 69826572574767)) (node (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 6376087631) (lf 9445818464107210014896))) (node (node (node (lf 1695919) (lf 141304224686305) (lf 1695919) (lf 1695919)) (lf 864788446912544936) (lf 128106595131529) (lf 131407277777095)) (node (node (lf 12819112095) (lf 3162419) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 16040714443) (lf 68727060930667)) (node (node (lf 56627600613411) (lf 109963242962996) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244527) (lf 136354476007636) (lf 140203907735783)) (node (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 1144036915530023070) (lf 141303956300009))) (node (node (node (lf 98966516703378) (lf 3219847) (lf 98966516703378) (lf 98966516703378)) (lf 1482805) (lf 120410416455883) (lf 128108608659657)) (node (node (lf 105563922088092) (lf 3227975) (lf 105563922088092) (lf 105563922088092)) (lf 855787295844221098) (lf 12396716473473078771788) (lf 110016824881924623630434348)) (node (node (lf 252227970163589156) (lf 1835104) (lf 252227970163589156) (lf 252227970163589156)) (lf 9371810785588751483038) (lf 14899962010) (lf 9372026984762097385646)) (node (node (lf 15906250925) (lf 139653010145376) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 141302345441489) (lf 68726792364093))) (node (node (node (lf 87421711769747) (lf 3162383) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 7315497035) (lf 132506789159081)) (node (node (lf 11476983971) (lf 3342687) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 696403) (lf 139104127590573)) (node (node (lf 101716705222793) (lf 131953878499386) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 68725987057741) (lf 141303419363561)) (node (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 6912811079) (lf 6913024035) (lf 8523595838)))) (node (node (node (node (lf 368669) (lf 141304359002353) (lf 368669) (lf 368669)) (lf 11216124835161333678124) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 6375989323) (lf 495454789460115498)) (node (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 118761551593620) (lf 69826438324303)) (node (node (lf 129205167038635) (lf 128656283091016) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 12913288357932669026382) (lf 9445818463007429755056))) (node (node (node (lf 12013756563) (lf 141303956250817) (lf 12013756563) (lf 12013756563)) (lf 1080969475564863656) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 14966841503) (lf 3162431) (lf 14966841503) (lf 14966841503)) (lf 270248416591036442) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 1324114368627269666) (lf 125356405981236) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1432179870104240174) (lf 52233044189259) (lf 140203907735727)) (node (node (lf 4094042157) (lf 126458467762266) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 53332555735073) (lf 136905775456441))) (node (node (node (lf 116560313417877) (lf 3326211) (lf 116560313417877) (lf 116560313417877)) (lf 33538661720085) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 1335331) (lf 3244363) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 97318121824421) (lf 1966192) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 53332555817045) (lf 62129856946225)) (node (node (lf 8707709976289488486564) (lf 136354743648356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 1153045214564909264) (lf 68726725247036))) (node (node (node (lf 120407060603027) (lf 3293455) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 6241755205) (lf 8855486620552901755048)) (node (node (lf 1351717) (lf 3195245) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 680003) (lf 9298240007368015970476)) (node (node (lf 8560118009301034123428) (lf 109964048269376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 105180088500219139439820828) (lf 141303419363505)) (node (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 12027736546106405347394) (lf 1876069) (lf 141304358953199)))) (node (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 119311039013063) (lf 61029808365639)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (lf 136351858458792) (lf 7449862223) (lf 131407411765419)) (node (node (lf 125906229469349) (lf 128654135607336) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 680007) (lf 110620845065368920025317422)) (node (node (lf 129205167022243) (lf 139651399532616) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 140202833862863) (lf 6577340466))) (node (node (node (lf 5704491029) (lf 9482770506747171700928) (lf 5704491029) (lf 5704491029)) (lf 3959840803) (lf 8560262142083443753096) (lf 135805189808295)) (node (node (lf 6509830173) (lf 3350935) (lf 6509830173) (lf 6509830173)) (lf 103916399648939) (lf 62127843434569) (lf 68727060930661)) (node (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 51133398212635) (lf 140203773485263)) (node (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 53332622835744) (lf 141303956054201))) (node (node (node (lf 270345) (lf 3293449) (lf 270345) (lf 270345)) (lf 270245118056103956) (lf 129207314768067) (lf 136905372803301)) (node (node (lf 6644080675) (lf 3211601) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 132505178579145) (lf 139104127639757)) (node (node (lf 101716705222823) (lf 105565599039546) (lf 101716705222823) (lf 101716705222823)) (lf 292768064666533936) (lf 51133398294605) (lf 62129789829168)) (node (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (lf 1026937276696404162) (lf 9445746397715736690848) (lf 140754468831420))) (node (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 13758980293) (lf 1925227)) (node (node (lf 55528894275619) (lf 3285391) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 51132995624981) (lf 62129856929895)) (node (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 105181121531399715324264476) (lf 132507057856689)) (node (lf 16040583343) (lf 127007486173379) (lf 59930162274341) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc0144c2f8c96184a616c7a9101530ae22f8a3505961552614c6bf0c01309e16c87d4984b0b9c3ea4c2390061a82610c6bf0fa1307e3a786a0983b1bfc2f5862298370cb43af8c198dfa203260bc04b04f13056150827698270d642dd4c11820a2aba607c6ab0c012aee55d8028981b010412e4c0b899216e2604c10504b1301e332852c980b13bc5c94c03820a0982600c21102a52ffe06185ba97fb08443af4bfb8dfa1e425fcc4ef0a092fde2c185b897eb1c043f54bf38bca1ab43014bf185b21f925f7c2970f89212e425886f0051218e00e844911a6218a5f6c0c3167d2fae2f2860297d3118c2a64be788c615525f2c8170fbd2f8e277850697c3205c3ee4bdf88c6154a5eec7110c452f6e3808ba897b313243b34bd78e2218925eac3bd0c012f4e1d983e708212f4627b8a38979f16042a64bcd905e1f725e5c3af0a312f2635587e4978f1ad43e94bc58ada2f0e2798a309783179435b83c10c012efe41487dc977b20543ee4bbb8bca213e3568600909b213c1dc884c94870304452ca4300512166452844910b2236a5dcc1bb036a0d925dbc4c90eb92ed634b868f08de11225d9c03d04b52bce0208af297630fbc3134baf826a22545d6c84f10992eae141823b05b609625d4c58b0fd52e9e0208260974b19743204ba390c600725d0c27d14ad2e7e2c085dc973b00242314b9b89de2e660208506972f0cb41674a37909603fc51b4b95865a0b641c64b9387de148a5c8c6b50fa12e3e17887d4971b1abc3e84b8b877e18025c4c0290e3e21dc4768900970f060c0c385450a8601a4223844314611fc619887f091a7241c4694325875211fc1f04323864a007c1914b7590622dd2597c4e1165d2b5618d8ad4970b1214241861297071ccc5c0c13f0c852df65be8b7f8dda1f725becaeb0fb92dee06685da96f3202c407834315392dde399879496e71f7437686ef16e52dd63ee86eb0dd22dce0128b7186361f825b7c28516db003c0324b6b895e128c3ca4b698e6a13643ca4b67862e09d25b2c3fd0c812d8e112835296c319543214b5f8f2e07cc3c64b5d844e05fa5adc13902f52d66355861296af160c2dd4b5587ae146a5a9c72915151d8e355876296a308440aa4b4f80520cdc5a6c87511fe22ea5a5c11f0cc618525a4c5eb14452d1e08f86630da2185258bc491162d2b6e1498ada91d7241c4754b4584860c041394b43852608b41c348798052216443c4b4185ce0aca59fc4c90b7d2cf627a85830a892cee3ce850896731c6c3f54b3781020b5a59ac6e500492cce18b87e096630f5c3094b2f8dca1e5a589c6e916252cb63838b2b8bc6188a594c3ef164f178c3134b258bc61c1c3124b238b161fba590c74310152c7e0fd8030963b194c3e14b1b87ca188a58cc58d0b7e2c5e24987ea962b0a543e34b138dd60092588c66b0f8518ae388862a961f0f4c288487d920e21f2586c67115a12c2e05b835096131fbc24f87ec960f090c1684b05805201b4438887f921221fa581c6bf155d2c0622f855295ff148c24e87ea95fb1c343f54afb861a0b4257cc2710c312bde39a84db0f252bd61ec802495e713bc2844af185c21f52577c45d0aa92bb61e6851095d71bbc0124ae98cb62b9e14c87c495cb1cbc4064ae390721f0a570c2950f892b7e19f8a1a95bb161c3f74adb845a0e4256cc2db05612b5e18887e495ab0c640124ad3905a1f1a568c2970f912b3e38387ec959b156c3ea43ed87da188a565c5e30c09225e48288969593206c3ee4ac78cc20f5c21f4ac58c9a1f0a561c6d90fbd2b0629487c2957f0fd4291849f0c452af614a88370f892aee43988cf920a233a55cc4f50b1e2ade1fa8522956b20d43e14ab384760b9c12c4ab1877e1812557c5e30c052ab61ec850f155709e4554c315154f0c4c0124aa5872e11ac22483c51547234c48388c09543185c30a84870dce009254fc6170c2a121c1ed4a9d89662a3254dc19f0d512a662f286ad0d1d2a5e09d865b0c8d2a5639386a895271e9c3d14a918bca1ad43464a8f8d6a285a546c1ff00612a2e3d2881d10152a262f28696950f12040e48024950b1bfc4e24a838902154a540c4810fb929fe160854e94fb01fc0184a7b831e0b4a53cc34714ef0d140184a75808224d2508ca11000529ce01d850694e30964537c0f70c3129b61688a6b816e153a534c0810a9d299e1f284b694cb0ee43004a63877e1412517c0ff145d298616887a11019297e2d28a5d8b4600c252dc7a90f452136426800294b3186430986670245295e020825a945f000c0838a2e94ab0c445104a53862229461878024949f0924526c24b0015292e35186a903aa29262408024948f115c0124a458e7e00c2521c8711483007451fc84f10c928f60fe803094771bfc3124a39909628de4248002946b117c3534a33808628c60018a2f803a21244838862945b000c46e8907109128ae01484cb144f289c4374a298f4a20544064a27920e2372512c3e50a45288e1f7862294431b8436f8024943f117450ec5a30a99286e121830105a1286635f8a1785e21f4a50ac3f9142711641d64a11805221344848870941f21c40144a0d807600e2505c3a90d41282609d8646940f044413b4a05823e185a4ffc9ff13f9280e141894693ff27fc08f8a01928e0a3448649ff84fa09cc4fec947050624a24fdc0a10049) (ReplayFast.packedGroup 6 0x36de24a83f7000623426dac5691b670f042824db190a2235a6d7c5e30f3d36b64d18583134136ae43f8a0e9b53283c458844a9b4f369c14682831215369e488828712593696486828712512a5e16d8a969b47368c2c585911365368e4e78583138136860c886a49b3f129c258843c9b3b0b841af4d9b833e2cd26ccc9cb13de16ec2dc80bf1b2f131c26088a49b2b109c21587909b27013418a82749b230a444864d8f92aa1ad44a84d8d8522003c0aa4d8b939e156c4e04d89816203426c3c6f3004a0f6430c4d8583f207f407a4d83827e19226c0c19f1a0a1a8a6bfcd050d4135f628a8519079214ca6bdc02f095a35e63548905034135de32a86409aeb12c425683ac9ae7129c2754d718962101a5ebc5eb17ad35be4a28d6d99661fba6b0cd611ad727b435a89da9ad3255c5fa89549acf27b44f989e51acb1bfc3464d63816a020a6b0c9ed1aba276a6afcc810d6a18026aec5e50c01354e6a989e70d6a2752636c4c918d916ae25a874f005616b22d3c5ab005a169a6adc76f0ef61a82542ca85138d356612287a29aaf09d413d824502493556145890c9aa71abc35f89d29aa30f4422f85190d4224142a986db13f5353e4e1855b136935364a88d39125123c647887d10fa60b9c49a855b1265352e11881cf1a93070c3514d4787520f3469f4d37800a091c69b4d45984a1f4435f89369a87190c32484230cf9350601080829a7f1a8448286fa9a7b1a8c69dc61911ef03ac47b4d39820a2aca69bc04b1a5709dc13a81d10249302622f845707ba1442478c8f10fa12df629486590f912a5e11d827f181125961e8890988be0eb2483c6650f91241635081c90d5123fe061828b06c923de0e2812291e7282c1ec84610d4123c64b3855b12c923b60818aae91cb20cc5be48d98f4e2a5a45fc1ed1a55007645f801c800722fc0014891917e224244dc8bf1135218645f8860805323b4014485591da215246ac8ed11b1217e476885e90d323fc434485791fe215a429c8ff10a5231e47f88c690a32414428488d920a223243dc90510f52176482885c90eb242443a48b7921223da459c90911c922c648488d4913f242444f488b9212222a436c90710d922be48388b6913b241c44e4893920e224a2fac8f30be921de47885f4848322cc120487591620902436c8af048100a643b802890d321d4014401d90da0072433c8670039215e434801c8007215c001485590aa000a429c8530005214642880029a6b00dc3d14d338dfe2d22315c5eb0c552b963d48ae495cf199c5734afb84862bea574c7a715d133560e28cd49a630a545a24cc78526331a63ec47f18f934be33387c89a5b044408d81a29093178c2f685ef0006042c4248907111134ae0e182329a53030c14083609a4f008c1954d2588ba1532691c3070fc1348629885d69a3f11743504d1d896a129c3ca4d1b8f1e12a43cb4d1988ba1cec3504d1788ba12da68ac15b0871344e2c085d89a2304b41f286469a1f1a742a94d0d84960b42685c09f071533de3d4880c90e31e94406486599f61c5c01488711212219467b86bd0d760072684c6db0d4211fc3094d07816a0b42682c6d50dae0092681c197059d340622886a099ff07240d14cfd8dfa16044084cfb8ae233e617c87d499ef1f4c3e882f905ee15bc00e4cf5807a0be412d4cf38136096a678c0eb059d21ae00e88ed10d533be2c88ced89ea148a675c7990c0133a6355861899cf1abc3e94ce58ab62682671c5d10f2d33863c784850f29337e058838e99bb03341c64cdb8bc626925a6cb4d0051232647688c8947f084c00e8a3f1151336600e83c310ce231648288c4918724244614cd78d5a26a202ac0330142015266ac0eb0251334e07880ef059d33462ad87d0999f1ce44094ccd89021bda665c7110fd5289e2668a27005133260cf82ce998f047c5a24cc5815a027c0684cc3819601fc05c4cc1897210da65fc4f5134132f641d84e30f2932ee1ea8612966b0b5c16780a314951bce3738b348de31bc401186f29973084c437c02910de229a466c907119932de30186090bce0f0a65ac7ed19670cc44a34cb18042007c37a4caf8fc232b62a7854d03aa32ae0518a8100490d362c1893286970d34015834a995315c43ea80950b75329e20084a509661e42652c1f90345328e2c485bf1943123c2914c9f8042008c1904c9d89921bfc357875c993709dc13980a900a132664b682e11305325e24284e4992b178c5c54c4f862e313a649c66d17dd32460898614991f1cdc646c3451019322e11187370f2932262788a62990f197c30d4c8584762512641c00700123142640c5e30bca277263fc0a30aa521be483886e98fb0ea42314c7b81522c4a47ec90711f931e611d825898ef03dc5574c7580b216ea639c5bb00b22f8a635c81518d531c63d2881d0f8531be108876698db003c2094c6b8f4a202a634c7391015319e290841298cb20843e34c6385361f22630c04b04e9317e196838c98bb00dc0414c5b8bc6316635f8b8a98af1bf43514c5581861702629c8170e5e30b2628c24d0f45313e1868348963b1e9c58e4c4d81860d82625c0c306c5312609d8642988f19343214c4589ea2e4a621c3ef188313242074c3f848e1e8a61ec661166130ee2c387ea9873047c3288616986f0cc43f64c3587de2caa619c7070fd530c6328861290e7)) (q (ReplayFast.packedGroup 6 0x31e47118ed501f2290443582b7141e228c2c6818b10ca1faa76ec3d70a213b6e63c8e231db303e45184ed787a2144276ace231da7215c768c88300d93b3e584884b184a15cc2ba8e2317453b3611d82e70fa60ac43f686ab0d0a060437e86a3138d3b2e73f806c95ff165457f4ec98b2a2ce2739c28704760b9c61287d31c8e31e473f825b08f603e427f8ba310ce21443cf887d113a17c47394ec78ad63092745c58d1d150ed642583b5141d0aa615489289cab1f743f08e5519593b166cb85b89d872e8c1dc8a389d831e9c3244ebf927a1c1c49c4ebd92761c0449e4ebb807e0192426ca0f1c923aa442685049d73212c5078e491d723aa42834eb9807e0ed65d183b517593ac624e85229ccf016458c4caf8bd2179c5d642a985520a8c65789cf139a246475889a318fe32b44e58581050e399a758c91904763ac44be8eb785b609fc52b4eb590fe01b2759c4770a113ac65b989c3020a1f746df86ab17d6271a757c9c90e02271a657ccaf12b53ab67248b991d5313cc5d64ddf81de0682657ccaf1bbe249c142892704760104754898b05b6096a755c84b04162e8a754cb7313b63a9e082825c9d4b0efc2844ea380ce153a74ec1df03d2053a43bc79f0a120e6c43b42578fde16343f68e7f01f208ec74e810101f2041411d85691c922f0c4358a0f0f3e1c6438e81e510ee0e6c15882570a113a7674e84f30a0a3a861cd879e9d3b214c428888310e601b474e4e9f96e6275a74ec1e505713a6e3f1854f05b23a6603382b29d2f212c4398a0f1746392442883b589e60ed42824e95875e1862745cb170b712c161598b050561377e6ef82851752377c74587e105b231e2748c3bf0c113a2e0828e8b020a162c7484e938e0e2602748c7ef066225fc3ee86d90dc63a3e4c18bf513093a364bf8e410cbe1c1c4c24e8b8fba2dc45b98b7514423a264ea870113a53a1e4c1870113093a163af875d040e365a6efc58b1bbd3a0e0ca86a29d0315b40218be29cff08ec1728e5b8086096a657c2a91cb632bc4ad4e7d81620e3273dc00f02a539e6368867a9cef1a3c23786969c53185c30980e91c5139d643f889f1ce7062c738c06d056d39be44f8a0e9cdb1b446e34e638dba186272cc00f0829371e3258614995f0a8c6578927136227dc14387e10fba32b416c81d51cd2276c5b986d91cb20c82657ccaf1b8d38f636084c70eb937a608285e318221c7471e4de38bca1c646f44caf9cc632bc143827f130e378c5b98b7513ae27bc735c10517e532be3ee8e670b0232ba733ce630fc20b6415187ef0662399c7348b731b7e2dd44e98bf513a939a60828c789ccf1f843ee81d50d560c8465680a30152154c28c84ad075e31f436c897f1ccb04143044e5586362b5454084870aa6395428c4e63995a16046ef4e5b8552396c4ad4e6193e21c1c4f14e5f803a23a42be4e5b8546396c63f89b09cb7396c6e3c9150b16371a582c1e5160932b63f08cad0fb9371e6e389a516e6397671f89789b8f041454b897916ea26ac5f98dc69cb70a8c63fc7e10fba07546578c7f0db21bb40128e59814602a42a985191caf12b463e4c7f8fc21f740ea8caf18fe02a40128a810aa639560198d6298ff075428a85190a52121c1ee8025075231fa729c64f0c2d394627885050a861fbc3f5846b09323792727c7190fd9393639386409c97271438389c89c9315b42b48a409c8f0a1c711c23b1c45140612e87990a0218125e1c0f902022f0a722c4f31471390e2b48e2e9c8325fc32689809c7f0cc43f74e3d8c0a283c23c8a409c771b3c00e88fa9c731324380875c8817102c2dc4e378be238d627c879e9c67212c4604e318ab238be26185b89c5b02ec1c64e2b8c2e184c714c1d30245389e5c284e49c4b08441af4e2385c6388608082589c3f05540a980d9026d233646688c091ff084447f4e1d84221d9270dc9e70992265a70cc8d31745385e25c85b89c2b26a45fa89aa970f2e1c1584e1389ea3812708c3af01ee185a707c141001203a454f4e0d89de148a705c6d90fb9382632f86149c0f084413f835e9c0b17ac3cf4e0389661002700c6fd0fd537fe37187dc9bfb13d46e44deb8c9a1e9c320493396ea2602154cda3055226fc4e68941124a27e427a823b1bd50aa61548943126a24cc6fe8ddd125937f66df893b16ea24f43808c3a85530aa44ae4dfb87ae267a6f9c20711490aa64868da3055237ca6fcc3d1075937de3598a40855325343f78331066a1fac154897d1b7e271c2f885f30e2e2842154c7ef066a1fac3cc8523074212741544df589ea1e7a6f9c23b0f3e37c627a894c9bdf0cc4694c2db1a5137b610387649bd71e7c29187ef0fd612741d08335055321cc15480f910a137a63018a0f0d6e29026f3c2e51bcb0cd44524de39b7e27a26f0c6530f8937663d38dd88383040c16e820b030607026efc7ef066224446df891f16ea2fd44904ddd86622c8a6edc7ef12b90aa619a87eb093a212c154855d0ab22e8c1718dda855315141548ddb850a31e26ecc6590f85375e19a87eb093a2aec1fb4dd595aa1f7a6e9c6251ba304c40978a109b9f160c4a64dcd878a372e00188ca9b9308ec3cf4dc79b7e26a26e2c7a5101d36ae6d5806a8117022c03541c18d7207026e1c5e9175937062f185e91b6d36fe3ee87e11b7b0c6c5104dbb85b21f826dcc5571735) (q (ReplayFast.packedGroup 6 0x267a7b3c5e313c93cee5e58f3a9ecb3cf428c4e5f9e56153a6fdc4fb1cbe11dc23985191cb237ea775c5e7118a0f0a073c0e71dd53d8e65786029ec30b9c11d8f509ebf16546f24257929e095c4864f578c2a186433283da9ea30a1452b425784ae3d42779c4f70a45095e2c582569ceb0834363875e84af3bcc12b82a91cea20dc7ae87ef0fd61c347ab4f5d9e0a26ea7adc86b11453d663d389529ceb14d412b82a9106e3bcc3f587ef12ae2fd43868285156603e471182e704760cd467d8e751e353d5e19a8cfb05ce30943e9884b0ade1b1c5d14f5589921c1c3ae4f5387420fda7a8ccb316452df63d38b7c9e9f0a145d98e2314813d3616d8e069e1f12942744ef39de6256a784c4c91cb13bce7798f089e1b358c2a94f098552095c4168d29128d3bce154825712b620b46594edf8a523b72766c4ab08c535f66be854c84af095c7668923050a3b7a777c6d10c253b7e4e589231dbe3c144de4ed5975a3c6a766c2571daa24641438ef30a6a3bbc4d18ecd066a39ca779cf091e193bbe27d82870a6a3bca76ac28904ae3b5478785351dde2c8a76aced504ad3b7e76f8b229e9723dc3534f4991ee18527a3cbc309fa131c2dc4f458a1a14242b48bc29e87192c37186149e83132460580970b7d095e12b894e9e7f1314358875c9e7b0f5c2994f3b850e39a473282d917913ce62a2846d0a91095e12b89589e6f003c208425784ae256a79acf2b0aa5095e12b890c9afb02d42a9425784ae162c6be82a89b3316fc23985ba9afb35f46cc4f19801e3c62765c4770b71366614387ef06621fac11d8d990e2e2c6402c825b04ba0b6408287e51d9620c436989829d97279c79789d49b330cc41438bb31c8e3c6c5208d991d9614cc2618511075e39626cccf1b050e2ecc7238331066a08ec6cc83d70a3200ec79a4d7d850e391c3f587ef0ea62fd4386884517663c6c11d8f35007635f279ac25d01f23cce5d684f70f3e3cc61d085229afb3c6c52084690a3235f47984dd78c3e375a798c3af066a365c78d85b9148211ec72c8f3107ae39944a84f3187ba265c796cad51e5d366601489011b3227540828de91bc61c7a6ccc287106236644bf87e505b239a2795c0a10066013a765c97710622662762c5110a2a153c2a6803b014200cc04183a908fe096c01682d908c6385651087e499e708ec6794d9990621b8c369897f130604146f1425784760aa412b89cd1232272c4d182871b321fbc3f5833112fa20c44e48bf50e1a271c78d8e471cfe29042348ad5008209740828f2f1385366648c8287134608ec15480411e3e391c12d825d05b20b6c082897d138620c44e48be31e5e1f944e386ab0e021fb43ae849110ed2c1611d8b0490ef3c6c79584731481095e1548e1504ae21dc48b8db9122921de3f78331066a1fac1428877135e26b44d089791062391c4d5870d17663c6c5208d970ab216e243bcdb91b3226f42b6856910ed095e2c389171342095c4de4e15855214d4762858b0fde1fac19a83311c2a24944918915122220c4490870d141e21fc724828905c608ec63c8ecb035e0ada70ac7ef06620cd43f582851e5a26bc4d689791c8e20c44d58e150e1a2ecc5078a4108d211ec23b8ad51e5e39944d24f2f8db21f92796c2850fde0cc419a87eb0ada15a443b89f5130e20c44f7870d141e388c724487780820a143f783350fd608ec723825d020a03e4791886b16721c5c5e1887699e70b946794f2b8fd23c6c3ae8f2788f6290212bc58d1e460cd412b4ec584760aa42c587ef066a0cc47628925124624544888289008220c44908e7f04b616e41718d969d8b1fbc1988335050a36644d789ad12f2391c41889ab17663b126ccc2850fde0cc419a8f2713ea261c4188e231b313ca607c825c9e4f3a2c7914f258db218625d9c23b05ca2eca12bc041050a08ec12b825c9e470104142823b1c8e097407c8eb89e4306043514f1f850e39fa78ec2e90fa606cc1584ded8e1e37b278dc335141d3c6658b849d08253c5e36588ec9ddb0cc477642a9855224a278ac04901553c4e3f783350faa1f442dc8e8b05d211d44524f1180da0ad2778c47d09c93bb61708c4c8553257477682a91e220a147784ce58ad63392778ceed05523bc4788c9191e1f3c1448b4ef19de2253a786c9b305ce08ec61282b30a721fba785c56118493c26173823b1c4639a44d98335054623c4612847b0ace29044358a0f11f2164c76d8e3715fa1b32778c2a91dab3b5467d8ef10fdd3c1e2ad894c9dab3b54782c55b18493bb6776895c9e0707740a94f01897a0fac2094eff8b12283a1cfcc2519f615bc17389b11cd2276c11d825b007614641d783d7133e3b6c007841107420e7c3cf4eed9dda253a77ec23b05ce30943e9847b1c463bdc04882b29df708ec1738c250fa611ec7118ef999ea3bde2bb8ef590ae239a779c2e7047630943e98cf31dcb11ec11d82e70aee238c474887d1dca0072776ceed16453bc62c68c250ade388c5208a0f0fda08ec17381e505613bb6776890c9c5f15bc7174eef866a08ec1738c2519f61f4c63c856f037a162c5208857174621ac3f58a0f1106227447c88650e1a01b436682b701fe062a776c2a9050a3b7a775c68903153ba622b84e49dcf038415b4ee5836639c2771c3d70c353b8628a89ac9dbf14d476acc250ade33ec19a823b05ce) (ReplayFast.packedGroup 6 0x36fc4e98f9d13513ace73f85951d6521de43b87ec9f3b39a41df82d91cca3d8e35587e29baf39546df89b89b771644143823b0546263c4c98e55020a30344c640e5855203944ac4ac38776103a072c0e50fd61c343f78f9d12a121de7ce89a481cb1fac38687ef066a2fd456180e5132d15e663382a90af23b1443b89f11f62262243bc8771d8a3ebc7d887eb17ea1bf4383898313023da46dd897e8af3319c11d82a31bae3d8c2bc89f50b2226f472a8e9f135a231e0828285181915e6154857905520a1c11d8581081216c47d484ef0f3e231c7d685e70bd23eca463c287047613bc3cf8e7f0b22231a7dcc7010fd9231e2778041173614241cd8477078a15ec46388e69f530a1c5b98fa91b7626927d4c5250bae13747d44f6393de3d8c4f84fa782aa05440ed82169ec70a1c11d82a30b223d8c4dd8e5516e626ac4ea8e6905b21f8c3cf86ab0bce17a473283c11f65375e6338dd71f4e256a7dbc4cb1f6b00744704fb39c4639fc5184fad87821b047324ac395860c6c4724fa79f4e0aa27d4cad50fc13e9e14287ef0fd62fd437e87070e1a3ea47ce8285176608ec7118fa71d653e761428bb31c463e7478d4eb3934a01045cd84ef1d6637927d3c2850bee3e9c02084ef04ba14243cf80f9073617d600185f49f53149476e8fa39f4636ee6dd8e689f4736fc4e94dd793e21fbc204823b05461fac7b185230f3e0e846eb4f6389de13d44d58e551375319e1548f631f5a147e28f8fb31d8a388c5d98fa91f46319c4bb4fa9866225dc0078fab1f513ece762823b13de261419882db1c462eac12d82b305622c243f680f9011a07940148869141e2eb44518883031638dc036451f9d8a3ebc7d8851f130d3ec61988fa28a3f38fc28f89769f5f38fc4c24fad906627d44f88f9b933a3e6c1438c669f572c5c24d841298cf2ecc0078e230b2a3ea43f6870f141e3d3c2628c669f531fa46f284c50eba3e8623c8e589f3726744f889f50a3f1fbc3f583350e1a039650782870476003c7a784c508263ccc28f80f90f3e03940a84f6385523e6c7b18877107d3b16143827f130d21de7d088770b021fb437e87010e0e16447624fa385b63892762c28504760a8c7d18fa91d8a3eac7a8804105b60974082897e9f5725e454b89a49f5325ec54b89b49f470a1411d82a31f463b147d38f5105b20b6c79789829f4f26a47b489a69f4726e47b489b690ef0a1419889871c8e2ecc198858104760a8c2ca859110ee25ec5cd89791d8b14947624fa193de0a1c4c282db1cd2275411d825b1ea200ec4d58b558a4a2d527b1c83313ea27c42bccfa316121fb43878287176616c42c88879141e23a47a78f6313b23e8423b8af30af13e9602085089f47391c1438bb30b2a3c6c43b8de51ec627647d0cb9b135e3e7e2928edc9f371fbc19887eb0dfa3e6c4c489871b4e26145fa87070e1a260c4c08f1b1ed225fc7238e6905ca3e767b18de49f3720cc4ad4f63820a1b047b14f9987de3e5e31187990a453e567c58f93174615bc36287d09f2715c47c8c2eb0fa93d067a08e2f11493e3e46288669f1b32a47178ba29f170ba47c4c6c70fa53e1e1d98bac9f0b077c0f481529f0706f43e94f8185d21f4a7bfc33510f2379448182e90e3e3df635e87d29ef7017c0a94c4b8516312a7bcc6c30ebd3dde2f7812f0c493da636c864f1e933d243514f458a223c8e1d4847f07b937ee4618dfb14810aa615489289bf7040c65b4bf19e5614621cfc64f16610aa61548257124e2fc41428927073e34e44ed439f924e0b9c11d8f231bf6249c4e7839f131616247a2856f18493d167a78a0f065e34a21cfc39f13ee273c41b89f304760b9c12d803b1e8937ee493839f13ee0b9c11d825b007637ec4cf89cf19ea30942b78f731db53d167b485189bf714a45aa439f939e0a1c763839e97e3095c15489f917e237ec4e74f239ea226c275bc3ef081d217642e88669bf720b44c582db124e20a447f89f297e3095c493823b13ee0a1c6fd89b117e2276c0828c0c97e3095c4fc89271bf626c411d82a917e220c475b898a97e3095c4fc8dfb1e46273c4fb8bf113613a5626384790eb9394e07b8e9497e327e44938f1f1c8e0a1c11d8e5300822fc412d4e53924e08ec35586d9008227b44f9825d01ee3d141d78f770a0e1e645e183bb08d6267c7298d669eef16cc724875d093e3dd63828a0e9e47095c79182a89ecb13c42824f23939e249c4fb8f2313613d1e03382b69e7717c44284f238bee3c7c7238287047601047a8825d05b20b6c7a2898b106227cc7a38b990ad23cbc43389ed118a1f943cf86ab0be20f14264875d0e061c147914dfb84ae249c4fb828713f20aa479d883113160b6c73489db1bf6262c16d823b124e27dc143825b00760a8c2c08da31eca3b126fdc257139e249c4fb89f905523cec4188dfb13153dce1f38ef29ed7030404d85ba9bf70a1c16d8e6913b608ec5ff80c31c8e096c5d985bf06c200ec239832f1bf63b6c7a784f91946283a79dc257124e27dc14389f904763dac4ed810504ba00ec79d4f6b84ae273c4fb8927050e27cc11d8f691ed63dc616c8f6f84b63db601d85189ed7095c49389f313ee0a1c5d98e470476273c49389f71ed227e414385110a323cbc3f2803b13da1aac12e80f70c2e249c4e78e850dfe279432785329ed30ebc1eb8f099e12)))) (q (q (ReplayFast.packedGroup 6 0x15cc3e8508784ee0d9c13c50858932420e1cb8448a1030dbc2ed42fb90ae22d417d507f8b4a153283ec307059d41ee18082cea0f30a2452b50778e1a16543f9507586c602541af50739032202a838c47108e62fe2049d06f06c2025c0498be2a0df027404c8be2a0db03fc754506b8b2a2bf2834c2210401419e2cd880ea0cb20cc3f0506385ce1f4a830c10705da096282fc19d0d45416682c87d0a0bb17f4284505b8a06097282cc79f0bf2141282bc4cd017e170282acca911492fae0828beaa0a704143015051816e02d41694b1590722c52827ce4511120422826c6412097191c3998140a093179c2f48a38a08f05ec0bf81ef04654116108814ea0871c1c3af50418bce17a4518503f8bba1eec2ec503d8ae628c281dc659080140e619f8821101d40de6e88626a06b160440750338ce21f22818c10701fe40be0218ec387823b0a816c0bb0b7540ae39d8d78a05312b42a9502781660d22812c0d5019e171c057880ea047162c6b750218d960bcc3ec501f820e2faa80ec6dd0db6009280dc021003e1be280cc0f7202f0b6413c501587e60fd45085013863a0c7c0125011890e1f72807cc7f0fc240363ee830f0622121c012500b80f2154a804c4e30879401e1d38406a00b138c2f050038dfa1e3a800c7a11fff0b4416b81c706553ff616881c705ad3fee05685d883c3078407081889ff32c1c16a81f719fd3fde08f86149feb3f843004dfb899637ec46f4ff385ea02f41b24ff18fa61f4417a82f308e63eda7f7c6031fdb1e6c12c4c098a2a3cac60485529fd71f743f081d51fce009424285d70bc20dec7f4c0b1019d3f9e05485149fc711ac1e14fdf823e3f3636e86db04e609dc7d5c0a900493dfe17b86cb0fa53d862f4823d0f3d3b962f187071dca188a799c477013a06ec77d4ee58e0e1fac24d83ef0fda3b942f186bf0eba212c46e8601093611c42c584ca9df729047394ee583ce2c92762c2e704b539ce24d8a0e954f364c5534a3b8bd628ea728c60d0c1e1222563cfdf1f8e0aa45638ee51d8a1d4c72889d7050a34e2728c5b11c8e39cc7288efa9d8b0a8c3e683231076256417387d30d5608ec72382870b62295c76284e30cc21e3437e8e730fd53b967bf8fdf05ce08ec7a88ee512b1164e2c98b389dcb3f1c15482a31fbe1f3456383230b623b1400982e71f8e0aa43e986ab1fcd2b1e5638f611fbd2b1e7ef8fc70ea60aa45638ee51df539a61438e689df70b9c11d85b1050a3fac2928efa9dcb0b9c11d85b1050a3eac4d68e471ce630943e98bb315661fac77280f91e653eae2d885251d8a3eaa7e0c7270c853eae1428bb3184a0b9c55980f70fa6388c355847b1b8e379476489e09d8b0a1417383351c8e30943e98bb315661aac23d80f71b8e3b140078fc10fd63eac1738c250fa611ec7238de49f833c644524ec5932a37947e08b38958f3f7c1988fc705523f34762898706620b9c734897f12f216c40098ac712ee391c7f14fcd9f9a3dfe7f48fde9df734e4711825b13ae264c77d8e731efd3fae73489a49fd30a146a64fe79076138c330843d0bc21e5c3c684b301963f9611280309f9b0aa47e382851fbe0b9c11d85b11566388c12d80f700763f3428a8fe49df70a1477d4fe5850a26b44c68fe39ce61fac6128efb1e323eca7e6c32d0cc23f3430a4fdf9f8e3f7c4ad4fe1875e14427efcb7519653f761ec8c2e9fb720bc6ff4fd98b261faa7ebc4e10bc13f3641d86f3019a3f327eac22b07193f4e27885449fa30b643f14fcf84561e4a563c4e3158d3cce27a85231e66127478d4fcd871a1e142f04fcb842e053a7e4c82f0fc13f1e072890c9f873bf41584f1f9612283a77ec0db035e062a02ec05d04bd3b3e06f810a81cb03941548f1f12ae3f0c1428ecf0b623bf27e1cf61050a3c7c7e189569f8b16444a64fc385ce16c461287d31f161b146798fc19dee164c6f24efd8b223bf278fc7ef1e3e255a7dfc03b0a293b3e6eb8ece9f7b1afc3ae4f4f898a1d72739cc2505ce1f4c23d828719e60cd46f285931ce63b9278fcafd1e360b9c7a786c50fa5394619a8e471e3e39cc2b08e509f7715d42b98de49f6715942b38de49f6321f40364faf8aca22927bfc4f5184a148c3f5809b0aca0fbc1f58f7e81cb03944864e9f84120d7a633c28114ad2dc6277891481cb03941548b711d3e3ebc4f88c6713113ebe2c082a310563ec47d7852b1f661f743f08c9f03aa0c8405180a70aa2177425184e69f671644633897a9f6308ec4c282db1f5e149c7a889aa9f5f20ac2c082a30bb61f743f080a703aa0c8274fce9f12b53e8e20d83a707b93a7e4ab88771d3e14ac41c8595050a3e8c3808dd71cd6264c5078f3f1e9d3ea627780411d493a7e41c85810fba1f842eb848515a92b163d38ac496e32dc474f4f9b875612ac2004e9f9d3e255a759c5db0bc2129c2734e9f928e319e13f8fb096e30394154895b1ad220e46df48e58fd62fd438389dc90ef20e42bccb7111c90396072890c8a3f00ec28440e58af2147c2bc8c6712ae03947cd89f481cb0aa415180e510ee16042c889bd1d3e395469084b91b7e27a43808de78d5a1d726ebc3351b771c3c3f64aeb8dda2baa43bc2871c8e0a8c2ca859116e636ec6eb87010fda3cfc6f38e5510ee3acc7cec3bf1775379e14389b51bce39a26ebc28716e616441518dbb1bae) (ReplayFast.packedGroup 6 0x3cf628c8f3d0a2949062c68b38a47f103c2d98b9294131004504523d852609ca91dc0f1028148e632687a70f9148de0758124916b0c343f242ff916a0bfa58dcb1b086d48d66cb8766a467067c351523186c20d940ee8214a45f1ca4412833f101948b63848cb90ecd48960029224a457206c5994dcb9b960f0a914c52f086d489e00280f1244b03a464d4ceb99d61412481c5e901b2180a392c9030e49488e356875e96c31ea43978b609bd31c6c6f45221917a0cda90fc71d0fda079c905521d89821c343ae521b81ee180a464c8c91159486601a87a2a42f001c02752158ad61f42909c58b1c1948460618d98a41f06e40df8364a41b11ec23a85c0a417178c31252098d6a17945e392078c060b6407b8272a40b03a409252038d862e8a900c70117f947fe0bf817d01d204a28fec6d30fb947ee3878764a3f3025c1b051f789ea47d62c88b92a3e7159c2b28a409a8f0f446a351f1800a020a8f7c6fd23db0cb43f651eb85ea47a62ba87d4877715cc1dd8504a29308248a451e78d8e083c3af51e588821aac35051e38c9a1f12477c87911de165a7c4c2f31f113ac624f8eb0a3c3046413c4b51801e0a2c5a851df80d60e5c2a351dd8fa2476e1d78b58a3b30b843e951d780a209e28eac491093e1d7282ed05d1819474e22f854c9837306c1af51d184220d9259dc75b0b7d295e1448a5700822cea8e7c1b906bd473640c87e0a3971aac3ab87e505b20d7a8e4c40708712f363698bcca38f14cc28b51c581020b528e1c6b50c051a0e2a186830fd547066b88438a37f14cc28851bd9f6a13328ddc561171946e616c8260a36f15ac5c651b58102154a8d9c14702f146c61448c78a35f334c0a04f29847a3ca2120c853048146b61d78612a3571c7445251a9887a401c21f51a78052469644c8134a347090c4a391a185c225128cfc22d0f1d456e328915aa33b0c348cdc243059d442e3d4910aa3331ab43465197800e01428cac19f0d4d463613b8273015246328c9c24304e64646184830b0049463e122827704e6185430b80a9090e46360ea8024920721e4481518b8b161fac291849d07ed46168c2854d0a9e117403f8031230f067416781ff0d4546168c2819d230e152c22e82d1231302dc01851878d42154c25a8a7ca30b0b542a586a69b7707746dd51838cb62b428c0c7d10faa1b141758ba2a2ff3e5c291871b0f3213dc81b517d852e004a8bdc52d22f3004c21c5177852a2e6c494517583fe0d4c016874c9b573b944ae44f989f221422a4c5490a8602446d551738fc21f741888b12a2e3288418f87e0a2df14643088278a2db138c29285d6a2d704f43214bd58d922f528b4c83722d20e2c0638024a2d320dc1158388915f0b9c17b8337115e2e8a25ece2f0b7216ec25e80951149459e1a1880ea2cb206c3a283411019458e4108ae89be71d7473a875f1e7e12fc6f951618b6a0d828afc7ed1612077c507515d848e1e84122800b048635e424083a90756190432481411872456e32b86faa2b3138c41d85e0a2af11e48aac01d11f61b328a9c5fb1fd94546025804d010940a6814854ea253131c2b49128a29f03042b685baa29b02a4027514b8dfe24ea8a4c20f11493ab61ca8ef290b70104061911522020194756885b0021451e0278518a06340c45f151458f3e1f4467d83990ade15ac66c5143890e0f728a0c5910fd544fe2408462a27b20b46df513b88fe118289cc0a3010544de1ec8518a26b07140d05133814a0e32898c491141d312e1088c4aa25f1ea4324512d84ea09e414b8124a25719c429651298b1616e2893c8190fb9449617887d8945f0f041dc8a2ea13b079c84e51238e4e1912890c5e32236446488f9120a2332abc4769118a2433744507814f0372290288fc1311d3a189288ec8331b7d446e081911981f628c288bc4ef0a12041488a83b904ba09843cd906f0c0621440df8866a22b03fc11e825ca20719ac88151138a56376287ac04121e9444633687caa21f19b455a510d8e7a417a885c7391019442640b880ca18f237c0078e59218e1042883c59117e944163b685dca20714ac3e1510185da041c13050ff87de2d3627a85830a450ce65a68338a1fb0fbc1df8f36a1f70be401e8260a1f3032c1c750f787160e1c3c4883ca1eb0414753879b156143ce38887eca1e30ecc2f38604a1df136c3c650ed8412365a875c56b171d43a6293881f0f8d439e2c887eea1cb205c40750e38ad62fe2870c82d0f89437e39586a0a1bb17bc42850db8a9a436625a86a0a1af1cfc2d18812a1ab204c3b7880ea1a7010485e50d189ee2842867c3f31ba1433606585d8975f2ebc864c1e72191432e07180d904b143260ed835ea18f123c26750c5876228c2861c3bf17161e64284475b8eb60d92860c30d04f142fe2b087d4a17b13c42b08506a17720d458e50b9842213243b24e2185da388285bc345059d42d61768259216706d41af50b18cae190a857c815065542b6446810aa15707fc1a850a9833a0d1416b4ed985e20d7a080c1011db1396e1778e5aa14f16541f58522a14b0fbc5c9840f0b0212e42eb50a38b02202a850c65b0f91427e1dc8850a13b2eb4739509b85e2295a84cc66d0535425e41b866b0f9542560a08642a127050432450918e2e212a847c6c91cca423623b87d0a1170bdc7c442fd85fa22d642b88b4a113)) (q (ReplayFast.packedGroup 6 0x4b7e8c892dea7eb07ec1a853f393c615844db53f184960b5a9f7c11f052609ea9f6c2450492250c1738974a7d704c49f4c7150c493f2e0978fca9faf20ec7eb53e78d7e180a9f2c22d0cae05f29f1c3bf178213ce558850d09e61412860c24321814f868148c7d0aa54f7e9c48278a7bb1f843ee86d915d6028c05493dba052154c63e8518a7b31e4c3c681ed0386198c11752a982224aa29ebd3890f454f5632086490ca205029e9c65127a3044c54f53cf84222f629e6c11b04f54f2e3288642a79301a45184e25851a38929e3c1fb02814f1635586a31b1d4f0e40b936aa78321f403551098e6e44229dfc2e719cd4ef6068838ea77722b491853b98b8a14429dbc59f20e542c639790b0a76b0bc41b053b39b120e329d8c1f10f254ebe3ee91f31f912a3625a80b715194eb651c83b100893aee05e8ebaa7571e543c681cf045d4ea64468866a74f1cbc4128810a74b117c98753a3814e033a9d0c55b17fd0b7e16f8d96a73f0c54068539d802610f29cdc02507b214429ccc993133a2f1c4cb53978522003c0a85395839608c29c9c4a508014e46090918d0c314bfe2ce92fea71f1cb49c6c2230f214e2e07880ed02f14e261239387848a002a848c71921212b0e8388ac2a70b0d0c4064c138b1615ac3ea8c1316454e0e2b085469e4f1e243bd81d6948f153c2a68079148d3b661788ed906c2285c5c781b922be025c7934c4d851e31329c0c9051bbd4dfe1878d02a6fb0a3c4a3537b851e260a7f4c5e11fd2175a9bcc5290cd631c25fbc55717ed4dde0e381a4a6eb0a5487442b585720ad411f82eb05d228c29b9c7a70cb243829b8c1130c2d4dbe36d864d1bd6190c98180ef0d514db60888272a6d71f843ee91f38dd2404a701c6431c06191a7d9cdd723e63ecc9b4c70d1fb13ece7c58fb3109646028f9cdd71f162c244258a0f23e646029b3c56711494d9639a8030a6c7004c21b5361833600c29afc0b70b3e49da9aec6490c86193c200535b8e8a20329acc5eb1b914d5e3c385daa6ab0b540598084a6a70c141818024a6a3193c5b2534f94a61f929a6c7e10fba4d2e1888aeaa693205c8b95347854209ca9a2c82f22e54d0e3f68b091711473e0df91cea16706ec859534183260b3a99fc4b500614cf6164930aa6771cac99cc72d00614cde0df82faa66b13bc3cf5333820e2abc0df8258a663195439883fd0c894cbe6b6895ca38717948e1532d83a204a2995c1d304f14ca62d280309c432eb4520823d1c414c9e35a8c94a64b121c28c5323823e3fdc30b848723194c860ea81d304f546f62b58b989ed716e47b591bca63f19648bc531d94421a8a98dc02508a61532882c76b2209341e05b8d06a6331e8498bc6470c824c560fe8140a627145428c852507b94c462c18bfea61f1a9c35081f903413de61078f78a61b2014350530b83ee0682984d1710fb94c1e0e98024a1431e9c85053058b1630ca632c7a518c9444614c883722214c0e25583ab08c14c06004845b03454bfe22b92fd804a4bee039854ea5f31e9c32d8642a5ef092400552f58e8a204a979c5db0f021762978c0a5019d4bbe357893aa5db192c32152eb865a439a974c5610fa14b9e1df840ea5cb17945e386b517221c643018bd5013a06ec45252e38c9e190a970c09f0bb94b7e03c82d4a5bb1c4449d52db816e4b66059854ea5af20ec8cf52d585c242fa969c109026a224c44452d185ea47e43ec4f5b9eb60782967c52f08694b360358546a5971cd440552c98cde1e5a963c12d24154b162f2879ea5870d0c93b52c1816e177295fc6ab09721e3270bce170f294af60b78012a577128c77852b9819600c295bc4010c814ad627385d6a567032c2ed52b19dca24f2957c1c3045d4ab62e580cd1a0a1e4a955c0ad019d4aa609d817aa54f15ac5c852a5821228e4444506981d241a409552a383a20b3a950cba3113a062294fc711165512663f787eb0a8607ac24c8b88a53b117c200529b89c614ac2eb529983b6405294bc4ef12614a562b58c20a52725a4082890e9a9b3534486529184fe2432947c96f0d7e25a2620c3bf18814a2e94589a6a51b178c300528b927227148758980a29724f48a5893899cb33944d18561136513ce27980ff14654a261d58406a50f066416752858a9a4a0e251847d09d14a06192854ca4ff02a4195527d8e7e202a93dc741101949e60ff874aa4ef0d04018527583e205f280fcce50fa122be17888ae958f093c56340e5829203927e3c7e71f8d095e12782569abf19fc6af47498d72407a3a3c747005e1d22457c2f9115d2b1e0a48ac681cb1f9c07251998d7e1d7a7e3c24f1f8d095e3f38256a13717948cc4fdd8502426a710c27f1c4137063728fdc9b6f0e746db43a3874637026bdc4b51af52f762f58bdca1d31e94874512f8e7244ba7f1c3971fc506ce3d2895c81cf06cc0734ddf83ea377a89ac0eb226949ce69489c4a4e309fc69c4b6596ca00c2937c56b0fa949b60918618a4d717b41f98622a4d30f5c28c5267800a046464d526587de3cda931c8b7141d498612487a2a4bf3bec207525d905a1f7292dc7d5037e12f292cc5ef147147ee6dd91faa4af1af492ac6bb1149494e007828b02a9494626486ff0eb9493e28c924d84d21e8a925c6290bda3742924c56b1735491e002804e95fb163457e5245800e020a921c65f1579) (q (ReplayFast.packedGroup 6 0x25ba15dc0a10105069601682bb005e06941a95491855225caa15c11101e92ec64f28bb1133d0696a4882bb005e00b400285a3143e1534814844f095612bc0338083003e0284051809f034a1f94a1594b388561452a4dc23b168150ae00483af07ba183c28a949b293e50ac3d287bb101550ae196867b296608e43d0824501e2202c1a4837506e205d400694b5285652e6a118b4112c225aca5bcd3312d9508ea118938a96b277c4cc83ef082152ce3d180f50ff605940b083910691527e3d4864901e21e8aa4dc6630c96506c3d0880b104a0d22a48c2bb005e00b400483af2922183ca4d844f08ba128c25683db0856193c3348353293e175c4138348a96324744b589811e9a24e2a57c2110dfe52b6357875ea93f527c5648348a95717ac31254a992de261449e8d291391527e0a2895b293e08e412294a3294f13bc4a554a589de26aaa51c79f294250bc53a8508a94326a42f589a6a93f001407a81a5003e020c2a7549d93562bcc49e549b857600bc0168a1d06a552664d48bd7134d525e56a87e4a92b13bc4b15493834a506aa48c2bb005e00b4004800507c20c940108083283a0d4aa1cd4391349523e3f2836b0fb950762d18550857700bc12482bb20520b24a0e860f0cc6192ca0d541d85760024a0e866b07ba11fc50e948d8a9a522e2c09489865a376aa43c02f005a0d42a42d44b28e1520e4e989d1132651fe1f78bdca8e318146af893b020a247aa0ed41d20520af43f2947f095a46541d782bb28e251e42c09481865a1fbaa3fc2bb283a51c4004854d089e0f7432a943ca8fb1ad4829547b93d243cc4f054799ac227e2a3bc9d30e222742a38d02900f2002450e844f07ba10ac3379470a8eb208c2eb5471804a0cfc28a82a11e5604548c9541d85760024a0e866b0cbe0f7aa0ec2bb28e2192ca1e86610b461cd4a0e54718576002419283df0caa51c2a37d46f128551ce017941aa81b50344f14d6b9ad627e2a38c54d0b4650f2a37c92713b60414302546d845e21043c9540d938a269c92489389ad7249c4ed8d6b20a6250a15dc249005e503481482c915260aec30794338cce506a15dc249281a2a4c15d94330b0212b48ca946b92ae23944ae5469a89a50b2a33c29726d95136a269440a8ab0a5c139544193e6277c4f389d528aa4a7aa19d40d286640a415e807905920024002854d089e0f74012842b0ce21454a208115009d51964fc858b1399518ea308ee5287d51862c589c4a8bf27cc2c589c8a88300bc0eb82351a62013aa19d40d005e0024a1986650c1e193433383db08fe5102a2ec62907de265aa2dd4550a4551664cf89b1180a2792a2bc99d1726278aa2ac9df07de2662a20c2490aa60b24a0d5433a81a0aec00483af07c20c941ef80230906106c32c8671288250caa29cbbb13b9512e64089d30bd62742a20c5990b020cb42a982c9288204ac45a944aa88300bca20484f93e227ac42789d8a8a318044a854418492506e0a280f4a81b0aec124802d281a183ca0d902907ae0f6416482bd00f21e8c07a80250c6a4fd40eb82270cf5506ea06860f05760924a0d84ad288250eaa25c95b0fde50d2a20c2490f46154c31a82c901e9506ea0682bb2836193ca1e5435939e438c4d85433a32a1d1c25b541b8c1e0aec124800907b6507423f91950aa21d1c164863101e9503615d80092052512c227854b09460f74215941b0bae17641bb940ca8370aec81482c9057a512c004844f07ba01e4012845d0fca09241d79433283619d2a19c65d286a50cc4f889eb13b225047358924a867354c1969413286603d407b9440a89f279c49089d517d624f2a25d029057a1f9415d83af232a1534a25940ea89b23946b0544b8b020cb4a095435822a50d2a24c9d317b6270aa23c7e50fba0c1c42254458ad6253aa21c9f113d62fcc4ec54419ac21824a1fc58b138550f6124943b8f561e8aa1cc56b138550de2f28604a86b03d4a19c6350f4550c64d289a9177626aaa09c7ef1ac10aee2d1941305761e94930542f8ad61412a09d3b5089e4d3a9dac551057a1f9215dc2492826183c15d902907ae0f6416482bd00f2296c33d80f5004a05840eb42bba826183c2d18249005e0aec59093b50cd2051407a82c90a9d4ed6307833f0492002419683db0cf611fc24191950aa20b2415e80f502ca09cca1085dd0176509c9da942d93e250ae4ce89e31a6627aa9dac95913fe4ed4a14c98512ee26046998982a84f24e4a12c93d284724ec699892ea843256c4a4895712aa254c64e894ea83f24d44a0893d127646dc49842bb8c1e168c19f8249005e0cb43ff8847283a10ac214864f0cd20f542ec8145017603d415d8193004a029413c892912b625646d393b5128d5076307824900120f6c23f84830aa212dc16484030c6e03d2a09d413057a40a2a09c5a328262c8433a86732502092481483d3059201e4012941b821e075c0b080f4a833354ca0bca170fa225e4a0ac56b12f92c863d48b20a827168c19f802d0012211c2a6844f09460c941ee90290a4a01e4a08c0cf0bb1503e4f889eb177627628ccc6ff23315036124854f057a1f9441f940b8f5e1e8aa04c3110049501e24183daa80b090c7955403836e3bdaa00c4731ded4ffe03c80a905a94ff68b6852509c620ec28a92f10bb14fee35587d0a7f3009422b8d7ea7ef090c35186d51a0a) (ReplayFast.packedGroup 6 0x50843ee87e5061e0c44183802508fe4ed44008350a84306941a7836728420f44ab2d50927c15586871894aa84306941a7860f06ce5524a9f832d28425584ab185812a060dac0058031079e154c2cc82c9057a01e401281d704561fbcaa7556394d20dac2a65561a84254fc1a85549805e07dc0f88c7d236a154c00582bd00f20f3caa45503806212b48da548fa86a27e2a10c34514be0d14a9f8a6906d6540a1b3d421291e0d9a9dfc97113d24efc4fa555f93da267c4f98d3313c955765548c17848e305aaadc9e9133651fc4f055598e22288a932c997123e49944ee5557a91a2572aaac7d50ad626a467389aaaaa727b44fc899f13e6279464e89cea91b24a47e3894486cf0d9ca9f8353005e31f4a464b4192ea2d044fc554faa9e27e2aa8c27b29f6154aaa7c9ed136227cc8db89ceaa9b0b9c11d90789d7b3af44a1508186e24202aa5c47f07520f6a9dfc9ef277e24faa5cc96b0e0e25baa11c97113ee3f1c49f4b4193da27cc9df894286cf5084a9f834f0c1e069419683af068206a45a083d707b24f8403394fb2a961e843d488050f4a201c3fd8aab028e153463e84a306d601dc0128fcf0cf6089c0eb836702ea52e40068c85284652d2aa5d53f28420d040d2954a96830d04a9f860f065a0ebcaa687a1100e1fec2a6854f18fa11fc1d484a300ce53ec1ed842b0bae256c555894f21c6258c4988c8516815536a9f954b94ba376aa10d421069555260eb8024aa8f25cc4fc8fc7128155160238038aa8725b4357896eaa8327b435789f2a9ff25dc4c18981130a32744be5421a9fe201c1a788092a7e168c58f952f0c92166ca838c7d10021f740d287a30aa600dc1a481f100161e4c1e59420aa7f00b463e94beaa7b08ec16d82b2aa7724f449c892f126a327449d5539855225d2a94c2db20f154864c190f3130153fe2a7854d016631f4a78c02f0691376e3d1854f0a9a00dc1b5434f869e06949f0808106d6153415e87e525b60cb41d78ddb29e1534642087930ce5376e1a2950286d70ea4005434f9bb64b6ca6887e527c21f74a7d836b0a2a10ac791854d10021714a75834ea9a34b6c19694d12a520d4ca9083af29fd54de949892aaa5353446ed92db2a6e0d4c0ff81f12a52548296ed2dd127154dea6892db06a600bc2d69520aa6b53eca99c5330a2954c6025800aaa5f106ca8e552d8e023262a95c96f20c624f2a94d5232a4f4f84a92d4fb0a29548e2e185c50f255486017951f98fa1532a8ec3a70801546e4f595198e22278aa89d5070f261eec42054d1834a4f8405994d10b462024400859b100e2c7ca838031075e07c43c99513074e19244ad95179aa65456a259450aa2734d40054e0785e2381aa88c93d125e24d45f6892caa1f14542158532aa0f10a424184e4a9a3376c9f080b329f6153423f83a929a1531e2cc80309bb7376c19294c72a0d51be4ed89ed0bca51baa86c5532a13020400550938cb61e9c8495507aa0e5424192832d075e53c42a655079bb60c9419683450aa6153415e87e52a0d542e07f8a309407280c4ac5507875e53c2a7fc58129fd376e6ed9506aa130c94a5f9502aa0f0c94a5f8353064a540e50e803098b3276c4d889ed133e27e44f985e518b153c62c094bc9bb7539c192802f0056154c2a68d410856376ca7895030b5a20cc3f183690bc154164188792aa070c942a68ddb29e20d2aa80d1390fc953fe3f794fd93b627b45dd89f2a9e320043ee4ddb864a1534a788ddb291553ee01982baa9f3027c0674ddb83f607fc2cd8807075e376ca7bd44b29eb213c6a98601134a53ce90a89c29bb7376c32454f1805607c40ff802f29ce1e4c40094f1298a16b2a78c801069553be6a987d2a9db00aca75c02f0b5953a64a08989152e24926a0c3df07c6001c6a054e78852120c1f154db8042008c1934ddb88360e9c1ef41a5834a4b6c0188ddb29ce528ca6d54e78c1e5362a72c97f05e224daa71c11503ad536e6ed93e1057a1f940d28c7d0a9a160496d8031068a0cb41d794bd8fde51e26edc1a51bb64b6c01881f703fe536c30783d707b21a8c63e93e10a9a52f403380a30fca538aa57c94712aa52bc48654e3963e00c40fb80f50f4207fc12282390d460cb4a71858112b61fbc4ba8b411285538e0f881ff00120cb4400859b09ca10043c98d83297350b4a5c896f168224f2a70c21112fd537e0668024a9a7354ca6989d8a9bb1f4c4b482e7126d536ea51802b1bb6002400293e101060aec01094d1a9660f726edc1a50012376ca68860f14f25364018807f016e154463e8457033e0f6c351864f0cc21d3aa6cc24903f6535e0cc80f4a9ab0d1c01854d19bb6069419294d10a99534e4f586ad13e1534605b8031068a522aa63c7e5057a154aa60d44b0c0a2542a29d45313bd376e0d294c1075e531c307864f1bb631f4a518031016e528ca67d2d9006153363f787ed28be1c1ca3054cb92e241e44b154a383fe07dc3514ddb865a52f42a68581016e2a340188b1f0d4207dc07a8239048a154c03380a30fca528c6ed54c985522512a51c32d0b36256c49494a316825252a63c00907c20c9401094bca333249c4fc89db13ca27b44c589f304224662a62c83b0f2551eea3d89f6a98747644c554c180120f6c010847f297b52f4a5fc0b701661542a5ec0050106154aa5dd491055225d44b4896b1dca))))) (q (q (q (ReplayFast.packedGroup 6 0x50e43008d5d0f3226a4a1789c6acff046c139567d907e4aac2ee567b92a659e64ad967792a259d67728956ace73b944c25671ac3a503ab37c221071159b68318934acd709d40b68278acd320fc7f45667a9fa5976afa87eaac5326ac77289a6ac1b58a4b065659895e31f2b28c1c704f1592613b827929b60df41bdc37b0bc1549eb0693e10a2a1694a7d54e3aa4e538caee847f1afa4cec35054e3aa4e58fca718be123fa1f943b7882f2cb20f4c80994c8ac671faca89c58b129d538ea8996332a4e0ebcb2e8d7d08ae0c9479195dd08561954b2487730d3e5994b2894e30a2959960659158a9c701340258aa9004a538c0055649aa4e59746be8f230caa10ac22b95dd064a58ccb24565daa2658cca93965d2bba19bc1168021004611fc1ef96170aa659146b18515000a4ceca9196638d4a53ac0d0566185ce24a2b2fc2e7056d5976a93933b2a4e58fc214842b2a2658ccb2c83d32ace1454b22845d0b5a20ec8ac8fcf29bd596e9b086a2acb30c94350564f848e00e2a89d6332a4e593caee866f0042008c23f83df2c2e154cb228d7d1ac6001499d86a50342145401782232a46544ab2ac07300fa591ab27d6332a4e58fc32a842b2c9e596437e8d7d064a1454b2d85810b3a56f4b2a565b8a9e028401987ab27ae013ab2cd64f2a4e58fc32a8429085658ccb2c83d32c93592428a565980560f8419280230a9a1674a36564faa4e4ceca93963f2c6610acb2c83d30a2a591422e964eacb30c942a696578b02589ab2ac2a90fd625d2b29c98b175225f2b24c3af2c861674b249651855225a4a9b8acb12d5593e35193612c9659360c88030ac9758dc0125649809a012cb23d641004959162a6960f0aa558fe79186790e4e1a82b19d5270e52069450f9633085258fc41288110f2616947f2563fac6619bc214842b2a4e1ca4b1f86a10d46115c19285152c861fe43c981ed255d590e2a789fb00665906741800aac7f58cc21581a52a4e1ca440687a31ab61a8c19280f32c7b145401a800aac7754c428a5639a9f609e2b1bc049001558d606980aaac673c8c1ef96170aa641fc2cd9534ac6328e47c6562f990a24a2b16c9c72c0e2c8ab15cc7912a204144865629a7c21454b07c0b529f5549eb11960f0b02549c5ba96279ade2572b12ca031251588e1d7961eac4310ac21485d6ac3b58744a8561f92a2256cb0ec9551b1e3572b0dc143034e0802b0cc969066225fa9fec54d2c164ff2b0bcf230a9958564b983311311584e3888c36ac0f25b41988982ac0704144a0552797c2580c215842928ea0694a9388252c0e297c39b9611844a1e4ab03c8250cde4a0440883d30e6e1cd43b98c7d0aaa57f401880ad053e0e3aafecaa9198a0e32a3ac59b28e9549eafe960f0b4a549c4ad83af2c0d583e940960d8a9a559cb05c02d18f9581eb038d5f2c132694a1c8bf8ac0f3264b02c9a924de271ab01c1a52bfa3c8c1ee86790042120c2a98a1d20fe153404180310e6e088c3c996018ff234d2affc9d9133a2ca44f155fd8caa1ea43978f2307ba204c01085530b4a31743d155fb820a50daafcd58b0faa2e4464c55f5abea1c1c38089dcabef277c4cc8b4913cd57d64ef871113cd55864a7956112b557ce14a8274abe3166425b55ef8c02274c4ea8d6513a1574e12195d2abdb197c33583dcabd71ffc25b55e983ee07c40eb55e78d5e261299fc3a90d4e528c50582c90aaa02dc99f543197f250c2af2cbbb1351578e31687a2abc325fc5c78936abbf12dc0184c2993b627cc61489f8abbb198c33783dcabb7162c4e355d9949e1e8aaebc6bb0e322292aead0f328c1574e1248126aba30a8413a4d178b461cfc68b55cf8e521a8aabcc2432af15736a5181970d461a9c22e874eab97465400555c983ee0cf401855c792aa1abc4ab55c5971a2612ae1c6ff17f957060c9800aab7f2e344aa55bd8f564f5aaddc7a527ad56e65788978ab6f0d0c0184b73905a2dcaadac9271ea2250aad7d5af2a861f42ad9cc3f270d56c627789aeab4f26a4ad389b0ab5f3094ad6c93d171a24ea5a0cb412b423f1c5fc8930ab57010428655a997f226baad3d0f3134d55260169548a7df2aa49f755a583fe202aad1c9911d6e2712ad0c963292a1412acfc36f06e2177aacec0f50015566e4b189b11f8e24c2accc81b16e555ae4eb89e10bc655aaacbcc3f001556566ac800aab270b9c170892cab2300e4005558f8bc630a2ac6cda71aaa261aac5c96915e225faac4caa904e94ec60ff93b0ab0f20dc7e755858c92512aabbcc7d0aa955ae4eb89f5185227baaa4c02f06a5514e5fc89a4869f514c4e841a5834a0d3cab59549294655dc1e892db2afa540c005557baaf6202440386a32b070b143d1557b948e153c0cb82c70d4620143d15577869e5524a51956b034a55ec05b95032aee55fe1e5800aaaef55ecab5834f2a9655daabcd19104f15526abc92db2ad655ecaa49503069e0694abf95818792002aabfcf232aed55f6534800aaaf706941a7956b14d255b2abcd56b069e0c942a69577951a55d635282c90aa555ce42586c5174555c696c956f9a4a00c21b3d54b06ce0f6aab6d1d3001555aeaa492db06a60d3c96d95492ad3287c01855678a9a153c79194fb29655526a51834ea8431fbc9dac975128608ec12d436780464c3a1a7c1a5069e183ca9f83672a92) (ReplayFast.packedGroup 6 0x5bf64f296fb8bde4052adec0a318b93056614860f29b60c8cade864f0ca20f6c9c487a30c5a1a8c0e38025009a3052adec32302c256f2b7cc2d907ae19a41ea8aa92b360aa4aa3926f12cd5bdeb7a859d2d3e153ab7ac45d0b321532b79c07700715b5e3518a3d2b3943362ce90ccad87523ca66968b066225cc4b38c1312c55a2e4bc898921c625f20b0cc2902c21f743f28be12d165b5cb6980a318ba1e8c3fc854d08fe404c3d496e507ae5b0ab69c54f0aa6168c63e56c385b224a4b1796c2ad1730a40b087e505b21f745f095990c1e069450f96f30ff21ff4a9787a30d421a8cb45823908fe22fc0e390131bbe5b4ab79ca1f185205843f282d90fba2f84acc860f034a153c667854d014611fc01290132d36071c0e68031263a01f43fb800b0f4608e407896d3ada619ecb78c015053a05d2b69c3d712525b0e4a5907912b15aa6b698956a9971d940dc875ca96b268c579893483170adc15981e3031505860d296a90b4a30a4b6596d7199e19fc015802d0c1e17dc1d7907f0a9e11fc03980ad00fa5954012800b0dfa1a7c0d594b50f421fdc07a941b025a058433481d709ce0b642ee94cb188727c44e689e318862672a65c94f299625844b5969387de18a2a65cf930fa61f5423d801d11f65b4c36654b5ad5216942a7807d0016035c039907f08fe00940d581a518525b2cb6b80ad199e19fc1d785350f46203c9eb8239299613ec1eb867b296a16c4413895b12b225149be95930fa61f544ab86c51dee33cc49454b5908e5a4c00696d32969532e23f80250356153c03383af2a9610ac21485d92d46532cb6182e72dd7259c8718962a997532c15b82b30fa61f540f1818b08f6228c44e949d10d63e542ba89a2adaf1694016951ead971694016907f0a9e11fc63e87292ca95aa661481a52d960f641eb96d70b36153cb758a1f2d525bbe01880772ddb5a6c01256eb8b361534b6f96812dd31ea4b7256e785e2257ab72c94912ae5b8e4a996e19a662552b6fc59b10465a24b6ec72910215b5e61496cb07ae5b5c50f80310e825ae4a9956d39292253c26496d2adb7203cb60880c9c4338845074d0b8146342ab6cc7fd07195b5e61496cb07ae54d6a9a93e0adab25245c98952ada7252475b8952ada3020c010809f07b610ac21485d8ad975b2c2cd854d0a9e552c21584292c425b3e2ec882729f15b364d38b9313195b2e1d79560ad9300e4899c0a922655b1e0238aaaad63596cb5896c580ee002ab61c93121c624d2b60c74114bd5af63a080309847308c2a656b3aa965a36b5b8030ad1331f4b2c85a31021598e16c895b2aaa253ab23d62f2516529c70254e3ac5e0aa4a65d4cb125553869d48108a843142404d85049ff7538448d4e5f8062360c0054c299852538ca10802d1afa31f422b8f230fca2b5421584290fba397c422859d1ff6153a72fcc29284235f41928f23085614540168c7d08ae1f9480985a51cbd508661494e32d7a598cb2396890fca1f74ab3911d05b217142c085150076591422b90132d1a50844b88d6d13ed50869be96b328424ed465994b8ad671fac9da568d98525a24b5e96632ace1f742e285152c8a115c2cc96b2ad135af4b31964718520c942a68581223a589ab31d6bd1852538c1d796890ce6598c3f283d32ace0b64a4b85812d19598e1d783250a9a1604b3187e515920b64b46c95926fa255c4a7895312a2251c9468b3b81862ceab44d6bd29c6069468c96892d1a19f4ab3841b2d1616b2b5fc2a11a555796af289a4ad7b538cb5dc3af2d6b25444aa8bbb12ad5a3e2b589c49ecf020c9b084b50aa130a67b38c290b3a585c2a7842b08523fea614d4e31ece591cb4796b50b020ebc6145629934a58a44d756b9ad6e115cb2d86a30322592ab5bc6a103f21a9ab5ad6231ece5a3c2cc94e32d125a3433e842b07a65ace01896a58e7a596c35181912c961452b47c54d2ace0c92b23c59b2c2e15342a7842b08520c942ec80ad2acd3d9eb1194e3075e591cb46968f0b025a94614cf6718525aae4a9870712ad3d9e3f58c2993b63d9c614566387c20c9401080230aa635f46b180050b56598ab52d4e32c46591cb4686730856106c2148d172d1e1694b5283d30a2a5aacb58d6ad00495abe09c80f4ad5b5a6c01856ab80925aa601887412d4f596c00556a587c20c9401080230aa6358c002930ead4726bc5798940ad43043c07a569f80561d3cb2a56438a9a117428a95672c8600ac3a7569d92de309449e569b8e825a660c886a2ad2f00c4b4ac07d00155a4e11380f3021e03c40eb837d02e95a4635f9062ad1f588c2a7854d2c8e5a34a71867308564a041e985152c8627ec01986fd0d3e002c087968f0f4203d4096816103ae0b64b4889d92416278ab48c7d312a2482c35f89dead1f4f5c795568d8cba346479196170d42154c39e80b500615a2eb478ccf8f52333ab23d62329c619f433a842b08365a241e981a5075e5a34b47968b0a2a4f5c025804d0c5a591ab47cd19221616943fe912f0d4607d4018568dac46153ca71867d0cea10acb4483d3075e1454b218033001618b439c8d592d17551c154928f12d254dc30456899a320f8419280230d4e35f49b0930ead0f25b4831893aa9bb534ca07860129b95a163a2813d0c915a0ea6987d3281d5a0640996590a9950bea6983af064a15342cd9431281e)) (q (ReplayFast.packedGroup 6 0x10ac21483d70c9e19a41ea866120262b5442294232b360e14b96973b0e0e5c14a58573bae6e5ce6579892aae6f3f1c689cc3712590e166d3897513e62794493964d1286262c7a68c7904220cbc07c8365202a02ec689852286cf058461483af06ce0e14330864b0cc6257493289532e632f741f78948ac2727144b3961312f95ca62c58b92adf325841988976acc7025c1b25649933630144d656058fd654d438889e3134e438c4e2553593d6271c87189a8a67358144f54f098fde581c3889704982b26c4b268508870b30541b38161070a30a26edd55519ce27225a0c27706f209e21c2d73116825be4b988385075e3c221c2d7312672183c4ae85b109f614d46ed96530709376eaa3972b28065cb21c2c3d92aba0e145568be98f4209146ed438595521534a9a8be909460dac2ec8245070a09ca6f9c4731cb12d06b9896f92e620f6c010954b0c1e0ebc4ae8b412e5235a42c0855129f63174b31827896832574b2983af0c1e5cc44ae83db09060084aa5855129f63174b24959b2a8e2d04b95972d2de21abc2ba870112c237cc48756498a62592299cd73126715be632896e4aa6b5cdc2eb5339a6720f64a9a895d2e665be4b9bc4e70946153299cc3db09064ce4b68883f2e663482b9ac95f142e24aab99c5811add5cc6327895d2bea1fac4ab895312aa5cbe2908c1cae5b25bc7e3893ca8071abc6738b8d0e021d7c3ae809d08e6500ab95c96d1f8e24ea977d2ef12795ca6acd954716820aa42b58966ae4f25746598944ae4b27b44f285eb1761523ea4797238fd6254cb90c71112a95c664b989670ad6258ab83c5310bb15c164b58331130130561b38c149e133c24b7ed5131ad13c264f989cf1e12249ab68c97513f2262caa091d8ad671abc8ec56a58cd25b92b29c5811ad1593627789b0a673553cb13945f2c5a1c04a464c15805a31f46be436782c230a430781a5182a0d9c1ec90db2da2594c99c86a32cb659342a796a521b616b2b52c83b2d65594eb688c2906ce436c0b08c150c1e5a94a839652ada330a41b383d902c230543258663219a1eacb685653a6722104b2956b3ad663f3c0e3822b2d73172c1c656b38342592c11295230a295a9686d93392d495936b62964d1b0d5a9686d965b0d4600c400596b903da064428a95231b0e5a7e03b854eaca74f64351548daca630dc5d48966a19b16742a79655015a1dbc68cc7710bb90d9e6148c150cc2552c1b386a10d4e1cac6be9360982b0584614860f182a433432786511a325acc1ec84e72d3e5234b8287a32d4a18b42d6965b2dfa153ab82cd190c9e1e84b8186a3006207d42008648ae071cf401856a59a32139cb4f87a30c5a596cb7e854f00625a94b8f96b90b8e02ac01256fdad8a0094b8f8030ad875574005548d9852183c0b08c15219a194468c81a50c9e5acc1ec84e72d3e523441e96c30c5a5b469eb94c8ad8700acb2a96d0a91b13ec29a85b10b3a153cb2a807d0c5a002c3d193d72a8e508c6d2948d2d855bc67e38928ad8725d44a196c319e63092b4fd69f2992595cb7c569fa7124d1a9f6cc371289497e2ce8551015a1772866c161182a30a430781a5075e433433d8f6707b2436c92f969f27da20f4b7887ab0f465bf42d6854eadfb027c62e56f1a1ee05c41c653eda1b6497cb4f96f10a9e1eac3d196fd0f561e8c2c090db2b2a0934b2d80310dfa07ccb8f8025019a5c141c3803b04fa08e43f5970727da27e2b78c5b109f614d4a7d93ef0f561e8c62e808912b65c0cb308944ad8727e49f69702ad3f436c01596f72d3e1d3c41e87ab0a9e1a8c3d180b101e60684113838ca4bf5b0cb7885ad2d865bc42a780670f561e8c9c4925f2c4d5bc6b7a84e72df21eac3d193892de25bf601a80310a2a171cb8256f1849a00c4078965b03e65bc2b61c02d2d3e595c2a750cda19a436e22e90daa19b06946148161182a19a4b6190cd107a0f54b7e85ad2e315c7e0c8821d843a075ab8ccc290cd205840d2854f0f561e8c01b8c5d1a16565414f56fd805a00acb4f874f2da3352c1c680b10a9d4336b618c2907ae19a4214842b02c24334b7a96d10b021eac3d182392e32091c018959b03b25bf4b8ed6ab0fd55c6611c8581270e566c126965b00621bf40ec87eb2dfb13bc99a96fd0a455b4661483d702c2153cb6887ab1a695b0e61483d702c20ebcb8c96c2ae374d84b6b571982c220fcb2b9620ae2f4d8407a50d988ba436292fd46524be5184a2f94cd0e0e594cb8ac3312e27162c4b3525f92ea27cc4e789431316267c8ec8af11f123e4c2d9949b065e11ec92f571192860a0c4c54e939d262612b87d69f29f55c16b5b854b015600940c8821b03ad5be641f854f0bba027cb3e4c1582c230a460a96f90c9e194468c97052d660f6455494c8ad67552c6be96b2ae0b3464b8284fb07b22aa4aa394231b4a0b643ea962f0b6214d4b81809b04b624a2b82c3db2d66120c29890ccadf3058461496f91ece0f64b82970d8b025c2eb8496ab12b95c263f5895cae0f1fac12d8942ae0b15342a7845d2d3e56f4a1d57038fa61f5423d8ef70d8e255ab80d14d0a295bfe6798ef69ecf552c1ed83670d421a9cb5b8021000a3d9c016874eadf330540b08c29085610a41eb866907aa5be455490cd2c5e566c3d584ef266a1e8cb7a95bd0a9e1604291803103b25bf44a9861f0fd5) (q (ReplayFast.packedGroup 6 0x376e07981a502c246d445a8be90c1e090c1ed802123ae0b6424183af2976572ca9a8ddb188552ee0d281610cf6331c2cd85510bb201fc0674be98c1e0f548c89579160e2ef603c805082c3090c23f83252322183c1678b072af202044fd819306d503ce0b080f317d22ef43ee87e5105620b4a5d8c9f07ba19c4a6454bb977a05843f2831f202611fcba8940b0fb92ef65f48161177a196479183dd00425d4454954639c72274a5dec161177a2fa4a5d866b2bda3c8ca3154bb82c22ef45f494bb1e460f74a31c02129821ed4bad544da8f250b4a20946328995306b228514a97753045f480f302c219c4a5d8bbd08561454aae94e8ac871e843db975d03a209d2aaecbbd07a610ac28a804d004a012ca608be901e6590c00585ab1d0553060b08bbd0a4e14545f494c10cd6555a6a6cd4d128953060b08bbd0a4e14545f494c12aaf3c8cb2254c182c203cc3389557177a0f4c0b085270a2a0694026802529820a545548839162a0e243d081cb04e553060b08bbd0a4e1454025804d08523fa43d79594977b2ef40b08be907be19c4335955c977b05845f483df0cb219c433583e101e60ebc0118021064a2ef414a97512ede5304139576f85b2307cbb6d4d32ed71f4c4ad4bbd80460084a6d8bbd298303dc09280eb0d4e53027b3c20100612fa60b08be91ece4f743f283d928161eec8098515015200d40275769921a3d344a34f6797d20584332864d0cbe03cc92e8f6712ba5d864a295f519695d763d087b704ed2fa65f481610cce197caaec0f32aad53a6b2293e118fa49c601694fa97d349c41ec81610c1e2fa414a955d15524e1c1394be9a4e20584326865f01e62fa460f94e8ab6724745fe8980a9d3183c9f08d7d2c8a56ccade85150f8209ea60fd6b721b6307a5f4c16101e6183c32f864d0cca49c41ec94e918fa00b425684a317d25d7428787c104ed5d7628a804d019e1764b87c95d2bea5232ad9d3e10f4653ec3da8514a9d3117427393d70f421ed43d787b70a2a09cc026970f064e3fa42a781c70b561a8a938c1610c1e03cc7ab80210cca552c333865f0c1e49c4aab86652a965d4430782952c8a09da938c0210cce197ca6d9557177b5d44b22827881e705843d28bbd01e6193432c94e8977b2ef40b040f3834a05843d2975d01e65d842159271104256cabb3c9451a8a27544908d3912795d863d294e99e460f74b0b80210aa634d46b1527181e606940b0975d2ece5d84338927129d225ca938c161034a5d740799270ab1f274448e8981152e24e2938c6712ece5d841d7927112d254dc4b58b0312dd49c6ac789d1123a26049388938ab1f563c4ea8921130a2a5c49e558fab1e2542bb3c7a5103a4354bb2c80d0b4a168cbb1c73700615d86bb08f2307ba19dc01094db052e5d44b228274aec310ac3d285152d833564a9840f382c25d740d287a50f4603ccbb088210f825b04ba88d0b0aa55d863d28821034a56ce406880f0b46169428a96452d7a5a22079c1610f4a5d7432f86670f460694ad997612d825d442a98077049a03cc4ab86a712b652bea578952aec308e428a803b2ec6243c4b9892b12be0bc4bb05763aec6256ab60c7a50f76203c40696c12d115d8eac9803b047224a4bb189112522096abb1c9472ec309fc12d575d82c25d741f083252ec153a6a7489d8aec30084ba8975f8f4a1e8abaec1610cca1e94aa5860f1eae0084badd7510f455baeb758972aeb35a3c4d3575792b65d56a22894aaea727c42b589c8ad1f5a3c4f157518aa635f462e50678f4a207c833574f8b4a168c3a28030ae9b2fe44bc574b93222714b73cb49138d538e4f1899d169227aa9b2c73726c952c63ea8c29ab265b9c4954893a85a0e163ea87d119321abc1b3c96f15e226120b0cc2902c20d9c3ee87e52962538c3258651070a211418b953905525cb4b958bdb12cd0e1661494e30ca2192c0b083670fba1f941c282d90f9a20cc44983d920262574ba589589127194432582d9075e552c1ed846911262562ba2c7012ded224e29a861d0b62224cb99854c912725d44f989b1124e267c4c5964d051a08445fc94210af6238c7128893065e57560078e1ea9c70584a588c2906ce1f743f2838529c657541ec901315aa2114331953905525ca64b6896128fe25aaaeac385075e5b945ba923f2c5a5ca4a4a95d509de25e2b94d6132e8a57544b0972912d55d164c0972912ed575619895d51c7d48fe4f2899f139e26c4b268bf907de48faa71c161296230a41b387dd0fca0e1441796e4a9632564a588c290ca2192c0b083670fba1f941c282d92e8a2114a4b831707b2538aba2c7e505b21f74419974507b2404c4ae974bae5a25147e3892d12160cc47125745aa961a8437e895d2def32d44a254b1985205841b387dd0fca0e141d794b10cc63d9c1ec8ad52dee25c44f089f713de261cb9fc707186d5bde3ee87e515aa2114b7b90db2026052416c973f2e8a5d264b0896b12de00c438383ef03b23e5c2ca9747944618a48d2c0290bde4692ba2c7dd0fca2b5442296f70f561e8cade854f2e8716046b657419c7e3a4c3f5573f92ea27944cf89432e220fbcb9ec23b04b65cee02d8410a9631f743f283850c1e19ec3b7882f1ab61a8c23f954b038e404c6c380a30a9e0aa44b0890f12d625d42c08b931f323dcc1f787990e3640da1c2c2d9075e) (ReplayFast.packedGroup 6 0xb641d7949ca9eb09241d7940f29de0b6416781930332009401883d30b3253d2b41c54d0a9e0c9403c8673085600140278514a96b52d4a39959d17c20ebc4ad961192aa357c4a855e58e6e2094b0854b581e65b4c03c807f2aca0924a39959d02c206941d78673296a168c0188199059e0b64b41830f004a0f4ca4ec92912b2527452b95e4ad070924b69807f296a168c0188199059e0b641d79682a96b09241d797a32f6151ceace860f2aca52d43319473287a03caa47c5810b32523aa39c0f304921e8cb6594730b46166c3fc95072ef551ce124854d2f6231f40c99472a96b03ccab2959d296a50f2bd8c54d0a9e11fcbd7c079004952d6079956504921e8c307959d02c206941d796d300fe5ebc2a685a30b361fe4a6b80310fba334c09c82d90cf60f5c4ad955529695ebeb6980790492183c23f8c7d004a00bc0c996a528355596ab280f2af5b395ca8657abaf0a0092bd4c0312bf701fc16b55e384961e8aaced59d01e60694afd82492bc6366abd3c59d006157ee07981a52bf6543423f854b2ce21e8416882d7038e5e9601280a92b2159c652687a2abf755f4079559dab3a59c40b086572bf55e7e4aa979b92a25df6a1b8d5d0d6a580aafdc3af12aa254449495fb121959c6ace80f3034a0ebcbcd93e100fe0204bcf800b2f4a1974b0b977d288e59c2bcec4b1096a1922bbec13b04921664018979d033205a4bbe57a584924f8403c83af0cfa0f4c01297a383260b3c16c830f2d055e7e3d496810b4654bc01887451cbd5e6eace80f302c20ebc1f083df064a008c32e91b51afa1534095979b00165e7cbd0c2492f395e7e2cc944729e95e76a6b813f00615676079860f2b3a4f841ec808100f2009497b87a30c6a58140055785861e1f92b02c19301e9567632780f30c96183c0b083af07b6552c23491b50aa635f4bcd92f70f4618d4b0287e505865672b02d2f70f4618d429a96050916002cbc280f4af374bdc52d579985b21f4a92fc12d24bd5e5e326865907bd5e5696e8ba8af272bcc4a5579182ba0802b01d60312492fae4ec892512822fac4f554f5a9ea5822bc7cf3b10e55e2e41d8d20af0f2d244a4578583025a8cbc289a915e624eabc2d49d2f0a3af43808af313615e166738b8d0d5e02743af868f0d2606dc2f88862af035d4c4d5563f9302277cafec2f119cd57063888ba92e9551a6a9a8c4328d253464d389ab1a662632a34c50521c65d4cb478d33132147464f3898323a2247a5f4c19f05ad0586079824317d205843da87a282c303cc5f482431526058428a804b00162fa41d780f302c222d4a6881a50a2a5e54b0b85811e465dcc8ca94690cda25449328d5f12b55346121860f07b21e8c3db919297d32fa4215853302c22fa421580f30a1e5344b0b83dd0906008c7918d7d236a22d412183af0b325704afe86572c7e5e040928d2b04f20c041505781af0e03dcb0e89d9286e27aaafed79b0cf957060b080f317d210ac28794d104863c8cbc2943aa9a3183c1ec957897d303cc45a8161034a0ebc28a804d00965e045f494d12f1e570432b963f2c3d57060b08515009a5e040d280f3116a2fa4a68804b2f1e3c8c1d7800b232a59c2a68c04d0486183c1ec864b0ca2296c8c99191004a0a8441e82cf160e070cafe4be982c21454025800b01e605840d288b50a2a0134025978117d2570423f854d0aa633141e980150cf235f4241978b04860444bcc9195143a12d4bc88b4304e605c4a685791af125e3616c8d8f0fa5570612195c097d35e2c121860f07b2361c8c88be8af17090cbc59790af03058428a804b009a03cc0d2978d2f265e5c32a8f2307ba585c6be848300161664bc080310f1208947f45797834a03cc0b097930a2a5e3402597971e4619f4b0b8d7d0b325e6e0058243022204eca6b57938a2a5e3402597932f2e3c8c33c80152c2e35f42cc800b2f33090c0888031033204e411182cf04da05d2bcbc5152f2b012c026978f84865e3abc9d78d0096013412197918ce65e3e1e995c0af1b012c026978b84860f64ae0d191004a2fa6ae082ce82c32fa421583df0c1e03cc0d28161236a090cbc587c119355e2e5f4842b0a615e264fc89e313d651fc4ce57878b321714bbd57858b361532bc1c94f0ad626a2a7ad4f50bca54d2bc0c243006204fc0cc977dabc608025f4cbe901e606940b0977caeff51dc3f5577d916a0ebc8da800b232a587abbdc03129ae36140f78792aef31814b04d60913b15dde90f88a4aeeb40545ee566980fe16742a84be981e606940b091b50486183c5f4865f0c9a3d5c010966923ad5dce121975eaee3277c4d389dd2d1e2e32b34d1b50486572c2a982c324be553e096959ca4bf25544a98a3b12ad2fa630780f3034a05848da88b504862fa46e3864f07b6008424195ed14b6497cb34824302c2296caa7976faca61532baec70112ad59a6af186a0a4bf183c6e3883f01e646d42eb925f0b3258163d186350016535ea6b8030aabb46d4ae54be981e6090c0d2816117d246d4307866107b60084af6955d287557b6121830123ad5576b65866107b6120c30780f3236a1e8c2a688030b461fe4005879327b200c40f780f49bb71ca49fc4be981e622d430781a502c246d412183af17d219ec1ed8cc70042120c8eb82d91bb659a4ae5954f285a5814a2f8ce72a6952ee35096b70e9d)))) (q (q (ReplayFast.packedGroup 6 0x35a44ae523f84420e1c0b2820094a30f4400480070752154c6b1801f034e027c6be9139075e192ca47803114a216044ae8f099e121faa528c6630c9608941c6876f109f050c100421b81e60ea42a98079109e22d4528946902c235f41d38009034a0ebc91f85a300624d2410d87a90e8a5a14324867d024e07d40f783c7293a5e94012421ba69219cc33a83c7004a0c3c10d87e30ffa3f9a91fc84f01e60ea40b0855300f251a4b5d80f32bfe0f1c1d4855300f2213ca348a51116a05841d7923f0cae1f9418382d912aa5634bcf89d7133626b449190f5127d5e7e4a894372efe295c494577f9262041448a4a518fca0f34528523f8ea603cc1d4855300f2213ca3488b50f9a05846be83af2bfe11a41e383cd0cf20524bcf82d9060e48fc9a285acac9359345c9523f8b02122c2cc923f2c92278291fd77f247d5e7e3f2884eabff03cc1d4855300f25eac4275469879e5eaa427c0f3075205842a980791afa0e9c42785a30b3600c4a8394692bfe50bc1e486732e3719f4b46c7a92d0957fe07983a90aa601e40b0884f0b3635f42d180312a0e51a41d381a5075e1cdcaff86570f5219240fa968d2c125c6c16782d926725e6e5e3895aae37090cbcd9534ad1b195c57283a90aa601e41d783cd004a5a348c8979ead1b5a3479355ffa8d216041d7944b2bfe5de407b971b078e5eb4bd9c9af09de515abd6d6092f47357c86d571b8e6e00940c7971aabff51a439b83af07920f3433c80250436063c100812d2c3a57faa34c3a7075e183c1e583d1079e00940c797a328d2296c3d48745058219240f781d6a8d354d4a34867b1886529410d8ce72f4b0b640eb57a3831e183c39b971b843e1e4c0eb87f92e030b043d1484f81e60ea40b0884f2bb95b5e8c882cead1b574c16755ddaca62572a8cc303043952664d5978117f108760c7821ca89b264ca19cc051349436e86d8996a4bf357ca8c50db935230144ee4fe7831e5e440eb484f81e60ea40b085531afa0ebc427961e975f129c25a8792909f01e41c981a5075e183c1e583d10c96198c1e78025291e06ac018818f043e075c16c9191109e27944a1972513f230544d88927025e2fe4021903c909f16043f586fd25ba0804096949914ae556a0b0cd7d21b65a32079cbaf01e605847f3884f24be29a42a6854f2ac65ec453f8c7d05862a4c0e8802f2866585ca268324a4bf213c7f38baf01e6160472b85530582497c3ee881510522a4ca35559da906276a92fc0f3109e3f9c72b855305822ebcbaf925eaaa70b64bb6544d88565c02943c7a5103a323a92fc0f3175e213c7f38e570aa60b04bd68a93058616041d7928724be4d06b2e9682a4bf183c326925f01e94a1e7f38baf109e0b642c083af0cbe19ac33686532d06256c3e987eb28ee1ad4932484f9fce2ebc0798161034a1f9442795632f6209249a0484f9cae46d46be884f0b46002c12492870061213e72b855300f235f42c083af2b3a5eb41248cd3059e064c0cc8025006212c425a85991d82554ca69944d289619c41e9884f0fa251c4a1c55538cca5974aa9559d8b02194ca5ac95312ba3ffeb9087ea9fcf03cca5a8fe714d215342a78a4714fe01fc0e8845d2e36002a7f3d4b501e60694aee8fe706220c3cace80249fcf52d40d280f32bba54347f381a501e657740b0847f0a960c9479193530856145452680a91ffd3f9e0d280f32bba2ebc0b0866528e6552c526847f0a961e8c9a987b51fce4002a5ac0f3034a3324a5a957ca9eb293c16854b5834a03cc66494f52a1935ae6be8030975f2ebc07981a51ad652d40d280f3175e35acaee950d175e06940798d6b29ea57768ca854b17d1567623f950c99930924664546fa8e6152c5f4946eaacb52eca7ac54b149a0b42a5ad47308fe152c5f494730a9651be526946ea8e7154c16186a697d309245f4546f85ae065cbd254118b4a092c04090a92a0535ae5d780f3034a29a42a6854f148e11740cb8d6b032e01fc5348a7f03a25b5a6b5d2f7059d2ebea7a87532b3a52d4ab280d728e6512c0798161034a0ebca0885811cae154c6be8d6b0f9a51bc0a4866f2bba11a43f28b75201a0b6416193450ede1e245d8803109162ebcbbf89e9130e2784a3d8333234e2f5abbfd44b0fde520c3028601037a1facbbdd2dd03d65b2c3889263a4c61b3ab65c9c513020a0c42588a5114e03049184baf93ee262cb888bae976304e41004baf933e16045d88f73175d51bea08959d296a51cc0b08581075e51bca2587eb2efe4b743028105297b2474388891e9ad703cca088e571afa1604a7a959d296a559412480d728e606941d78d6b0cde5b2c167819900621664a3c94bd2f125deca2594830fd618046af81eb0d961f3c4cb84bd138d5b2ea7a8d6b2bba120c01194730cde52d40b080f32822395c2a980790b025674ab280d7075e0b64195822d2d065b2cbc4977b8fa6520c35a86cb132e271c7b99630ad07276c4f68d5f13f135aea5a947302c25044ace944b1ad616041d79682ad973804a625411a9ea52d40799565049251cc0d296170a9a153cbd8842b0852596403f807903260b3c18781cd06061e4ca088840ad07512cbbf94712c061812a7ad59d28e619cc079956502c20694b418e570aa635f403c94f50fca03cc0d281612b3a51ccab296831cae154c03c86731afa53d4187802507a6) (ReplayFast.packedGroup 6 0x265c4d489c70ad6496c90a525781e646fa432c7eb0e32219281bc799206d37ce92b80f30a9e29a42a685191e56186409081192f6a27ea1acc00f052227744c080bd06b2503484888e30aee11dc6f9540d8fda1fac199835b0b2a21cc44b8e1e86b31f543e881bf06b21fb458495d6a4af1984aa892572f6e5e24a0689b1139e250cb2691bca81b5034ae089c70b16436abdbca690a9a153c03c97b72bd95f165ee8954af87116400557c188b200c2bdfcca527b15eae6d397aaaf7b2c1c16a81f70345554653486610cc6495cbc584e10a9e01e40129551024257b2ad3cfcf0049495e330866301e6569ca8a9256af730464005525792ba5ee44f089ad13ea27a44c3893f28f60ccc76491eb24ae285abddcaff11495ee66d397ab2e46254c3f49787af0e2552ad3ca690f4218642a6854f00f2569cbdbc12102320094bdac4530015569e07b88f72f4a0b3c196947b1b4e569cbd589e513da249c4cf89f9128659344c585eb157e43ec88f8a1707de2b0cbd6c6bd11495eaea9087ed25ba5eac8798ed913c55eae76c89eaaf4b0744195579f8102286aaa8c83b2aa20cb419d833d12ba1fb437e8fcf2ef3136c018577183a20b4a695c2951a555d96018807f0aa95d3639b8810add7261c178893eadb3162c4d156d79552475ab42ccb312b93f567ea8024ab435684578974cad07268c264898cabcf117c00555ad8faa1f44ad695f105e2579aaffc0512af157c649d8b8f1305554641d822b26a654ee14f8388aa4f2fe44d354ab97f226a2a2ed4ab28b9545e26d95f0aa23073410054f78806577aa75d57904860714b6b54af8e52282aa4cc1392d41523e1708974a8d7162c66554639326518c4e15419a6a60b4aa05c91513523c364d28e6b1261310e4b08963180a25aa53dc9cd133a302c4f8484f8b4616949ad8030869f0c3c53d421b854209ea0d2d68d14bd03ce07980070752086c1a781a50a990f1e2939338869f1f943ee85531afa502c1609138834b3c3407983a902c2086c00381a5075e0f1c1a790670b461694018884f18860f24a7b4e3997fa2492621d6d31ac6008483383af07c6549c3dd935b2a2e310a427c5a52da6001c6b1802120ce0ea43d28009075e183c1e5864d0cce1e8c621824d109e3506a578956869f0f1c78680f30752058410d81a5283200bc015834f0b59342ea698e3913e1213e14a8aa92aa10d3ea35941907520ebc4278d0b0cb20d3a685c02b1a81213ea0c83a90012001c1e583cf005e139c333864d1a161d1c2a98d63003e069c11b884e9a17154c41c8d631a16027c3e085e0a8d75064015802f0b5a0f44a4c54198b0251ac9a0c4b50e9949962cc97a6878f4d0407983a90aa601e46be8f0d0b02058410d81a5075e0f1ca7587a50b4600c4a4792652a2219c432d8c43283254eca8ac2430f455066a0c8c42aa2349941d7951129ef1964a7b5511a9a619dc9ad940b0472090ca889417135e249446389d8a4cb1e941d783cb0c9a199c3d18243188654ec93289570d5e505aa47c3a7075e0f441e483cd29a60094b41865b2a290f1e9a080f30752154c03c8d7d1e1a16040b0821b034a0ebca7585a3104200c4b06935b291e57fc1e386711296310c27797710a460fbc4c98d5f132d0f1ea478009024e19dc1e3821cabff208443881f907920f3433b9353198a57faa75d34101e60ea46be8f0d02c2086ca7596849c7327ac4ce8e3913995a162c08031096a51ae1d38009212651aab06c24306020a54b06534181e60ea46be8599006205840d2821b20ce154c03c8f0d0b024d048338581075e5a142c08d6928f158e6b1c8d5d12755a2eafe897e869f2574b3c834ead0b0f2c3268d6928b14d061d383af07a20f241e6802526825a0e0c786770f4e1e8c16095d303ae591e0f981ef1d814d0632d9340ac733574732891eac1b0b3c0f68388aac3265c48f893b21ea26a2a47c60f079e08769a9821d00493c3610d8bbf1e19497e112838c9e1b03cc1d4925f043619ac32f80071e1a069407980070752086c0b0925f2ac2194c32f8581075e58343dd87b52eca523ab06c21b034a03cc00383a902c2497cab086530cbe16041d79527291d5586335865f106e5584786c3e300423c32ab0d4c10f82154c685cd0b1ac5497e10d8bbf01e60ea410d8d7d2ac205841d7925f12b955862d19501a50e00c292fc6530cbe16044a887eb24be2552a4cc5272c1935066a08552a85f1604a5a421b81e60ea410d854ca6af44e4b1c5339a6ae1762528c1d71e4e1e2c2ee421b81e60ea4003821b14a2154c6be950094a3086c07983a9034a35f40b08a510b46166c01893392ac2211c9ad94990ce60f24a175499875e0f2c1e894992d1654d4b7596b318854d6e3d4935aaac30ea46be85a30062166c00480070aa6358c00f81a7013e44e4aff9561285e0f2433e5561875e0f44ab055ffa47e0884b6c550792b65276baa8b8ca67329442cd85a32a0e03cc1d48d7d006200240b0821b000e154c6b1801f034e022401091392c8a0e4c0d283af2bca5274aff83c90caa19bca2597792c124ce44d78925139a56a408180fb0ad228c299ccd5f19324ce2affc3e30a665832a4ec73700120ebc30783cb07a2192c331949d101a1e24427549d8f4209e44ad964724c929461d781a501e6086c1d4816114a2587aa47cf092d0529462c08a5128d3)) (q (ReplayFast.packedGroup 6 0x3792a3fc91f28fe244abffc9fb0a9d5ff610b8d8cae63254cb988954afe3182c07957e3961233cc58257cf8422410a755c2432322343c16a474786b21d1c36e8eab2f9d4bde8e292f6afab291c2a9869d08ba506482897f0afa31a7416a57cf92ba5c742c08a46af8f1604b8e567d8e0e254a81bd67d0aa11d1ebf187469eb757d43f647479d560d643058f5b206e19a43a355ad860651ee0e482ce8e8f1d1c4ae97c728f61bdc24097d50a9951ee0118303039e07248e282cf2832092403f97cea06f3aacb724f5b86b2182c7558f5b0cd21aac4ad9427142e50a27adc6ab054619ec7ad95f5206e1bdc0108481090a46d48a387eb0b021544b3e87eb28be51943ae95ad282e16cc49a5037839e07240ea90369eb73d6c4fc50378e8e2574be395f505a60b3c03f82492fa13aae1ac860d0da2198c33086e70dca1bcc3bd877f00f240dcbfc97fd2af2286c026832d12ba3aaca3d57fda6a601e4a9d80b706765fee8148030a4b71f444ad503780f25fe42c097fb04864644abc97bd1a0e0b5402681990062166492d9036aff71604355972313f2262c50b8942a06f40dc4cf57f980f2153abfbd1ed2fce5d628f6d1ed13395f9ea538b92afa7118c8da541d80f20caa945d28b1296507470657bf875a002aa0ed7f50faa0fbc8f6c98d0ad626425d7c35901e618645d7811923da0d141a3941d2acb540c534541daf8600c28f6c0f30c322ebc08c8121048619841ac91ed23220c04ab28787091250743d187f90a9d50768c8844f0232020403f82c3283955961ac956505ae5efc23e8552aacb020403f82c32f865076331814300621cdc005820108a61e2c72851ed84865ef404080792f86009400584532fa52ebe07986190cc60d6447b8baf024609248f6941d104a5e9403c82d71002153aa0ec12311ee55941a2833f057a29e4117941d0e6a128c3c9556581d2092416b807900fe5e94aae80310b465f9aaaec737044a08028f6c2492aba0b3c3fd87a2975f198c47b83590396074408b91c52f8629e48f68baf0ffa5592be1d7c314392ebe47b9771059e47b405a87a1175e323c01852cb8b464b2abfac3ef13395fa639a8792afcf1cd4408536580fe4d94408555d84920b541678079068a0cfc53c8025045e1cd426a8792a3db0b3c3d090d486b303cc1ac91ed0c3222d43ee943b2fca5f9c7978311004a115caae57e783a23cbaa1dc6630ede23dc35151ed92ba0d6407986192fd247b4089811d0fba511c3f28311004a5f9c005824b28755f9ebee84530b9239428f6c35901e6186445a97e92bea1d1c33d88f72fce045c07487dd288e1f944198311046e009426e8489089e47b4bf557e78c3222d4bf357f3867a5fc619d8030afdf1604b9157edabd200c2bf4c95d0cc603cc1ac8619116a23dc9a297e9022e03a43ee87e50f0e1dbc3c48311004a122422797eb065a1fbca3090f32bb55fae12482d7040229f2bf4c359116a5fa28e2c24b23895fa607983590c32198cbf3c12303a21f92be9c4050759559609181cb11ee5dc403f97d2a8df4644168437f9a0e00c21acc37f06b25f9c86c946f29464622a37d0d92976117c2a5845717d251bcab257e781e60d641bf861914d25f9c08b8a46afcf03cc00597e588be0eb435084b329750dfe1ac837f13f20a8cbf2894301e6186408f8f5b924e27b44f289f30dfe17acaa08b8d19ce359c3478e750c4a02742368f5aafcb27b44f289f30dfe17acaa08b8d19ce422c6b3868f013a11b443588a303c228ea1bfc37f2fc7090ca1d57e1afae1a321bfc37f0cd20d64b7257df80165f762a7854d00f2114c01257db92ae339c4aa57d98d5e1a4cbebc4410a995f562c0965c86ff0d64be3867b01e60dfc30c88f72faa01fcbeb57d58c3223dcbe397d50246092416b82cf00f2152cbd293530912129c26e94ed00610dfe1ac97c701e60dfc03f861911ee5f5ebb8824905ad5f1eafa91ec86ff5f3407983590cf65f540918249000a23dc16782d701465e94012914705b2048c07488f70cf61d1cbe3803104020e041bf97b72bea5f5ca3287eaafaf1f54aaa978119ce271abe3c0f32f8d5f5647b95f50e8e072c0e881172fa15f4e0a18f66afa347b4167824b2f9f050c1008031142b285400557cd81e61862be4c30319a65812be3c4d1089e1222bdbc5dd0862176a945d28b13c55dc647b977102450d66bdb83590cc603ccbe482430c320484be38d0706164644be5d3f908ae1dc424457c9a54637cc69d8a350d4e152c01880b717d2293416b57c7a54637cc01857b786b24a8c6f99648af5b1bf474157258b1625f2b24c0312baf01fc2a7555b949e0b3a951c72d20bd437e95181229be7117486f435986b219844cf8663124e27b44f28df30b025c941f78f971ee61c4c6e8503793ca1604b2443599be6198433180f306b2556a75dc33b24bd0d662c08eab206e278c48e8995237e16043f586fd09f614d42d885990b3a144428c80312a4600ec148800f044a0d640324eab8b020a8c92d85990b3a40dc4f1891d132a269c01884ef03b22bfc1dd87ef10d222ec43988970522003c19b8e1f1d763aaa81bc7eb16721c444cb891f1ee60fbc81b8b929efb0bdc7be55c18fd61c4486d525b8fd61fbc92d81eb0e2e1c444f18995134e271465492151c865eb2aa8c2f70fa9503635e8a30a4b71fbc3f581eb13d6) (q (ReplayFast.packedGroup 6 0x43cc09781310e2239cc1578c370a3a21d2157c49b026200a445e83370a3a1e7c1578dd1073a2a226f1c3591bc6246a8dcd3fd0a21378e388944b2a0521661ac944b0ea621643e68de313a6277449d891f20a6041414386ab01e646e44d48f8f820a0a1c30283b920a611e488f8f8f0e360a1c42588f50d9e005c8904f8f820a18141dc86230c4a1fac24d8dd09bc70d6442c944b1f1e247449c89d120a6041414386ab0d7203cc8dc89a716ea24e448e828713a20414ac78de312d546e628c87e5007646e26f1c9812ec21c5c6f1804305de0982bb0c7eb268a51827c7c85916ea3e3aa81cbdd27d648867bb9014a19f2f7424d8bd70e922f0487981e71df600a473f92209f1f1c4442c83590fd616047c78cad0a9e1dec0798bf09f1f2f5c87981e70e221fac5ee8da7289614d48678f8f121624b44988e731eee0cc4754887590ea1e7a7c7c1e709361d247c78915109600a45e08ba31132010c88a81349f1f1d240f3849b158e414c082976090b30d6442c83551f1e278c4ec89eb124a546c4a087eb241604c4c058bdc9f1f21641aa8359289619e420497ff09f63e3c4e989dd1276247c8298105050e1aac36586c901e651c469c911f12da51f437e980d2a06271c67d980f803a3ab446583c2aa0720ec27185252cca4564a62916d0a2603341129503009d60362c0858b138e20ec8b6547d8fd6188c739839511860f0a7c7d44b28fa13eca2584090e226034a3891c317222f1c5488477037602747c78fe2b01b1c4448d89370fd62f749f5980ba1e6126c5638b4eafff512cbff89d31276247c4d4828720a6041436586c928e20ee499a823d21f628c2a3ec91d127251f44e850cf923626942778aff17ae433c5ee57ffaffe247449c89d1300b04148e157ff8e221fac2c097abae922542bb0ce730c0a1adc44f88b1072a07842248a88ae935f5c54853398a9e149499c9737815a53e242cc3590a6a2162b30c93913022a3c4e84859af56512c4a89723196625544a9895b28e2487c8e187e90d6a2f5c5ee8b91178e0e5423b81bb01b22a44347849b10b206229c8c02327213f364b5871112d939d6025851886b30d644ae4747aec23cba1acc7472fe239d41ac96610db218647e689e113de25c43839749022604749878457292e5cdaba4c9712e924474bff82a8ae9325c4b9bcc37130d3f36bf887472cc21b6430c80f71cea0d64b9b81490cd2047c089811d261e115c7979497004a028c987845d1f9a1bf475f8e930d4606840158bab2e913f367e687eaae6f5fc43a396610db2186473a83592e6e5ffc47b86a708ae525abffc3171e5d5cde07b86d90fca0b640e897611b4e23dc09186a30d4e035c37e845d0e9e0764b9b896b12563fb4bedd0150c455d860e886d90232404c22b930eae6330dc4bc4d139a2624aab30d6611cea0d643a3973115d60c7c3f0976110665bf2b98d5f50fca0c5cb7b572592ae24347128946acc339d41ac96a52bea60144a256138b3a153a1acc74706b22bac03c8e750db259747e6c5810a9d39d63a397f10dc60d6473a8fcd0c32048408c930f1e5e115c8094fdf8b16584a7e6c7470dc60d647ed8b750cc25ca478494612c5a1c4461b97251e1139d63a38fdb0dc60d6433197f11cea0aa44b5896d28d6259a73ac6e30c3250ec3ee47478e8e257269ec5750ae62e8a3a3c74712b122ee08f8fdf0c311d1e45d87471a7a5fc4b3086691cea251273bc60d1f9939d673b895b2d561fb43f5890d12ae254c19a8e751eee5cc43e987d10eba475417584731bc95cc64a989570d561b1430c812102324c3c22b80250112219c77d88510bda188a73bc95b128a57d4b2e8f5b12aa255c4a995c70bd6339c8ea8e76acc322ec3a38d3d2fe219ecb728945023e398c30c86db2d561fac65a85812ffe4fba7ddd5c712b539860db8efa91771d1c69e96612e6219a4aa388bb05523e7cacd95472e5a3984277833515fe3e2c4258fbb230122ee33497f12e5a25ac383890f12560a1c3f68ba91d92259c7cf959b11761aac3e987d10ebe15cc10388ae9177422c30c80f711ee43ec35186a708ba1d3c0ec8a0f10d2290445d86c5142e0cda730c7ed1cc208ec75f4a6fa0c62acc3558a6eae6334f433d81492e62255c4a991a5929230cc3838595234939863f68ebf1cc20b9c83186ab18ad5cc63a38944acc31d1c69e9660a96f25844b594b712dd59864a2895b2cc25f6a69ec7472fe25cc43688d3d301627e44ba86630da25fc44a1823b05ce18644fb892712860a1c07b8258b01718640908119261e115c22f80252fc7002c12398029a7b5fc469e97310da21864090874702325f8ac03d5450015600e03b9544afc74c3c22f87ab2b2d3ad602685189a7b1d1cb9886d10cc634f475a89f4a49721e447098029d6b24fc4b8823b05ce248c5638c5785621fb40c08c569a7b1d1cb9886d10cc2198cbf88535300e34f44f1891d12720b9c6128ac7050e5f8c3f64d3d8a6a34f4492891312160b9c612823b1d92469437e86a30302602415b8f1b01223ad28d2c3ef0fda288c3148335234934f669e924ab0130b9c11d82b0a4971fb4563924b125d601e4b0896b121e492c69ec6fd1a79492e76483ef2496288a781c1311e0560163f6890d158e24a2c01c411082611c42675731ae622572c00c0bd11495cc633097309cef0ba417582a71cee) (ReplayFast.packedGroup 6 0xabc56b9491185603cc78f85bd20aa249448c98590552243c3f587ef0dfa0cb4c2558599952423490f8b39114a06acc2bceb50049415656b8c2b1e3e4152c25d49126a66104664824b305b579c3505055b05e256c4a78f17211a2ce482a45bd8b7a249448c97db122116f6204982d1b4e1fac38d871d0b7a25f4496898919f6423cc1ccf7f114916f6507884b11ba256c8468f17148216f417a89350faa041404d8260b05b2ce43f7832d305a59048468f17307225f4c24895eb07338fc4b397db97fe1fac2b8856f0e361c74c0f88a4ac83090c8c898409e3f03cc1ac98150cf130ae1ac8679055e2b5ca4885811e3e30aca3054918daa115ca36c4df07a61222615c2af15ae160461586d70a9e27ec2f18c0f0a3130ae1ac867915ae160478f8c2b307137a6846981f243e60c2615c0f30bc60d6433c82af15ae160478f982f28da30acbed87ed2c820aa4a48892b12ce3c5c6f456418fda1bf4c254c2b8b024d4cb2086fd0fda0cb4c208c2b149d51b6c1783590cf22b5c2c08f1f08121d4ca36898912fa3c5c846858d141e212c52088dd0ae213343ea80950b8151b607983590cf20abc56b85811e3e51b4c2b87e92919615e14687ed0dfa612c15494911db224aac25c5810577153c8e98e750a32595415d547da322090c1969840a8db60bc2f183590cf20abc56b85811e3e13ec204946d065a1fa4311851d0f3e08e4c20919128ca3c5c846947d30622b2c0828934a8db0abc2c087ed0dfa51b2b20c58128db474c99cca692c82291a78fd16d10764ce256bc9531e3e0d64157867928da2b5c4a84f8f94a61b4c3f24ad78da603ccc2584090ea62f347c78ad7122961569468a2f155d2b5e48c85e30fd62ce438e983d0ad215b4c0588a5055206ac4878ad700493e3e36980f31f1d614e23c8e3ab0a3123c3114f8f9f1e252ac25c6d33099611e4188dd4b07b16e442588dd099a0f0423a86009f1f178c36987cd0cfe1d4c7c7984d301624a2a04d84126fe5022c05d0130fc951b61ac89511e3e51b449289150bc6602c48a87eb0e361c74c0f8f7aa8db51b4c1e8f1f06b20abc33c9847135e612c4bc584f967237943f7584b8bc6303cc2586d5309b115c26f8488b097268c3f5871b211a3c5c3f7984912c60cb4c1f89311bd333ec6f458499f263792c23d46d0bc63c7cc05c7eb0e361c74c05584385d63792a36d83d1e3e0d64157867908121d4cc17946d135e268cc0f908d1672283c42588dd0b7960ee2478a26a8db0d5442087530fd660ec37e80230daa115c26f946d0f2607b4352583d855e0d6433c84e320ae3c7cc17983d0fd62ce4c2186fd135e25e48468f171076611404488a4b08b3414ad3583f9552090cc1f8a1ab07b1d4c4a5983b86aa178c33f87ef307a3c5cc1d5843b05e178c59c980bb0161fbac20c2d1307f0b3c03c9824b07b0d54c1785e30cfe2ce43f78f7b307760b47c789409ef742349d74f1f855e3dec78f58398b1624627bdcbcd2a253c7ec0d8359055e19e478f891d13c63deca3058379d3a1fb40ee81e7029d3dee2c0983713020a347bd583789c6415c41d98290e5660d6396983380625b6606585dca0af1b5407998209ef7607c4d3859520ae5d84102833306c61fb40f48f7aa0af269c1e085732a4d3c7ec0d8359055e19e420487532db224544928f1f123216342b5908d242a487c3658a0f1096290446e90569e3f245427185e30b02303cc108f1f122220ecc1498270dfa06acc0e87ec9e3f487c84691eb1e3e607e365980d85e61f4ab6cd80d30365194c0f96d8b06316345078a410ae20bd43ea4f1f9482607478f580d86b219e4c0d85e3055e303cc06895ab05f04c438e920ab05b0cb4b0a824323220b3c66482d1032e04944fd8278ab5326bc1e095a9305711ec300580db03e6032c14c4e31076609c36b8fceb04f009406697b6b04b065c0125823832e3a0c51a800ab0431b54a29580da11a487c78b982105221fb437e8b0909c6283c52080891a0a47e44bc883b1f9e60328fcc2f523f21f52c10c5e32fb71fa47bb97daa11b1b24846928cb03f3c5cc0e8b090bc64ff490f9760b03b178c9fe921f0fd2188c24d9760b0370d644a85819979a50fac06c02528a7115c24451e9934a5d842b99453237311e43e8485985f247a2157c3590cf2512c42c82af13a6247c8dc980d30322dd49b589830ef638fc45a896cb03327ac4ee87eb0e3a2ce478b8c0f302a271c65488a5302f15bc36487d0b02b14942884c0f875e303c07945bd948213342b880c10b79603648f89dd13a6512cc068b75130638fc4b687ef04860c34196919d15f6604e03c808123ae60460e29236b01b26a44f58b390fde1fac38e8f1727fa4ebcc05d33509de148c45ec029202a22f411f8336afff48542b58ca91e264cdc3ea53afa3d622928dcc2af13ba0d644e98859289619e48dc8de32bb546e64f58581123e4ebcaed852523714ebe4d493fd243e3c5c9d78b092ec3283ca818a40a75f26a478b93af2a0715d483787d4a7fb0f043648600a75f26a43f486231df60f042b994aa855f0abc4a94f33974642443f54de3905e4eba43ac49721050abe42c835928961c446f182af0fd621d45ba891115131c449058bdd21e6126c1998029113204d428e80e30f3d21d649291c31abe2e445e38bdd243e3cca157d44b0e22093c90587eb17ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c9734e5d97aa1e641dd48f58cde513433f866f0ea6178c72e899d135e61a44a083bf1562041c07f987b08f61b3c47a88f91c8a621a72ec5e30cde1d4c72e908d243e2ce4c1e8f7b134624c465498389ef72ce484685e3077e2ac45c581bd1ef651f4bff8934b07b60f44c64e5d8cde415c90f8b390fd61fbc72e86fd3132252a9ddcb8f1dee00a404b93bab1330cb484685e3077e2ac45c581bd0d563deca3e892d045a4d4c41d94c50d460e3426d819d257151f642c80ff174639143cf923d84aa142272ec98d125e42347bf88591149390e33f808f06b20abc3378753247a39744f189d9133a26bcc3489730bc62ce455881bd0fde0cb4b0a8f1b24c622dc4e68e430d9d397691e808f06b20abc337947d1cba26544d3896b29e61fac3f7832d03d65c14931968f138a12f43ea547d849e19bc4c989a512d21fbc71f832d2c32498c4e18e432ffd498e82b95269cbb48f4127808f28fa2ce472e908d243e1fbc93189a312c66086a799848a4c71fbc84685e317161b2c7bd97ff312e259a72ed47d247a023c157905724c600940448b390fd61fbc38e832d2a4e608472e8962b043178c8468b8b0d963794c10526383562ce43f587ef0e3a0cb493198211c7e25e484698979bca3e462ba8f90b043258c7bd895ea4c708a4931547d8bc648f4127808f055e19bc4b0947d20ae38fc3f78977065a549e116829310762aa41c4505789c2415aa3ec98d23da264457893fd2ffd498e149831310760e2291ec359055e19bc91e899d135e2764c3489e30bc62ac40de867f011e1d4c59c87eb28fa1c744e68e4324c548f6157808f06b219bcc4b923d132a269c1df87ef065a590436a80f330425a3ca935897849e26943f7832d2c8211a436a80f33042270c60997fea47b023c1579897247a252aa3ecc0f0fde6084a3e523d8bc62ce4121824f156203dc8468c0f1716487c3f786cb065a3decb2097ff304225f4180923cb12f0abc047866f131a178c3a98c0f243e2ce43f7832d2c826084c1ed1ed307a2642c41c06d031513ce1df84f2b0b71b5cc2d52e5832e4714c41408f86b20abc337808f28964b944e89477312b288c4c952e5811e0d64a2582af0cde052429a92e513c627ac4ce951b31272f5c5ee90f303ce126c73983e910e622c444b8bb501c204d2972c08f25ca0abac48c079009d623e184811b048609cac46c4810a9953ce3658f80a5cb19bc4aa85812e921c4438b92e513294b1e11f82b0a19b1ad43e7899713520efc52b408f8b020abc3378359219a1aac3bd877d1a0a023cc4689d9134a3484a79408fa19a1b5468286d70efa1dec35592c70b020d64157866f0292023cc46c54f0a9a622e05098859e461462047c0890b020f8c690808f30d21f448319718811f023cc4287d30fa20ba48f6988b138a32544d1588b8b1a15ac2b79777134d43369638581219a4e94c45854eaa9b553449b588b8a9a115c012807300ee413eb8f800a9da35a7c0054869847603fcc3d879f1c8a11ec47a86ce811f26bc4ce89e30bc62ac4c3481bd077e25cc33f87530a6a622c4e6858d011e36d4a108e3a811f1e7482780d901b6482c3f4871d05720ac4434808f1da1622e4d7899d13c6178c55881bd0cfe1d4cc109879004a11ec0448e3ab113153c2a6845713f61462b8fcdf32e3d621ea10886ab10b25844b1971912d63254c4287d4a74b00249d258858d9225844b1896712d60efc6f4850d01324cdabd6c00b2e3f00c4396965aad3320ec56d50cda58e16041ac82af2d322764a1f8969035619fc3a990cd134a5c7c49b8c2520c621642b99154ae3f25a48e9971f2f5a25fab4cc3590b024b1cb4c90cd01e60abcc3fc66f237d60d64b38c2512694336011854f23a64334a7d9312ad331604c1a9465055e474cc3f800b0a9e01f499d96992add6206a53879eb0ff08a4c4082d930fb5d543ea57adb0fa30dcbd6800ab06b4b1c157987f0b0261f42c091d30452621441d800b1d0637cc3b89834b10b0c8cc41c00b3103043c0ca81d6b0ff1604c3f971f8236008c55498732e3e55bac3fc58123a661f40058195048a3a0cb5086fd025a1fb49059704b0fb153cb7a807d00624cecb4c587b933a26bc4a083bf2b5561e64ce89af30ef0efc5fc587592d62bc44c058739076032c56d55b9ab72258ac38c96115e225dac37c247006609e2963c581258e61b636b8a46b0d72764c34c9e3133a32544d7585d814e1772963c359258e1604c2e943ea32b115c8ca585d8a9e5bd403f985cb0cf0cb416b5865849600e2c31d2df08ae1a9ac30c45f1be64a8cbb2585f80f2155296fc24325be0092963c9530b020abc5238581032e28d4534800b021e092474180f50dfa4b1ac2ed2a3006160862709820b0b70c2411481970236075ac2cd0130fc160b62dc8a41091e283abead82d1b3709246cd51ab99f62ce48d587eaa0ab4654664845726a53c7e76c8c2b86664eba56bc71b07ea188a2decead07850abe4ac981b06b219e41578ad7292216f436991fd01e61f94c058519105e02a4012830f299116f61ac8679055e2b5ca48875318563c7c35586d70ef61df4682905529660aa42de89e3127225ac50b97d5130116f61ac867929660aa435585e330965f542de584b9256414c48757d580f20c14bea54b39d6a0134a5950558a4a178405285149e3f254c1ac87530cf2) (ReplayFast.packedGroup 6 0x27c44c489410e0e2cb47b087ed0fd60fcc5d683331ce54ebe2f18ee5211a487c43493af130940de2d8805b06b219cc204903713be27444f189a7130230842b986bf134e13bc57f981f1fe21d743879760a06f016c1ac91e9206e016cc3f98931dca423490f896f130a53cc61b871b2ec1624e4f889892e7e25ca9ffc0a5014e09d281bc05b06b240dc8f4c9d513b225fc38389a509de2bfc8f387ed066647a281bc5e306b2016c33a867327fe0b648c8830b09ba40dc220845729a657d4a77868d13d54ffe534824327fe534c7ad8603065a03dc583807923ad4ffe534824323a6002c088819f23ae4ffc13c588789ba175ac3fc9ab1dca26ba279cab1020e13cac3dce33078561a607f98829de31e4c77886a4b0c7303cc0a4cd9a1f63362c2ecbff018615bc2b885bf1482237c266849330a1613e07f8bd0a32b1b548ca5849837615d417d5847824a03acc31583d877213f4c1cc79f047e28e2bffd7ff0fc1606645280c1144e1702bffc77b0fc95f5645a877b22e5016e02d895cac0b0924b0257cb847e5f1606d8e70af3f1c5406d92a0aef7092416a56cb83da1e4aae0c77d30ba2c4a73ec0b71cf95416bf982d0a7b707dc16852e1a5c2153a836c44f20da1222955c2250e5a4ab2931c1d3231941b63b484b69f0f063c1674f33845a415c931969930e62c7c06682af00492f163f091fd0fba2c4c63d80a327b524ce95597b68a034d4c19d838c858714043cf42bf800a0142157c293023605d202dc05b12b1023e44e81e080b70d64047805b055e19bc15f94830b020b0c5ba8f08858716043e6866f02921d4c4998b7522e64d143bd80f3116a1f9428c82d914a600ec23482c3178a277449c89810e921fbc3f583330e2e5b2a5e2cccb130624ec141911522021fbc3f58b3906665dec5078f87251924ce4a985812b810b0e7808994857f016c04782bf05862dd4656882f28c23c22279c23b01fe13cc5e2879e8587023c1ac82af2896052416189330a6a1c44c498cca9267023c15f805b16ea32b4417962c8587023c157866f00b6265c6658e9b105e32b215fc05b055e29a42a7854d195a01fc3bd876f0f121f941878a5305860af4bee844f00162ec4018408f811e016c1578359057e24cc4b48b751c7e25fa499c6d301e63e3c01080232f950afe79982bf12653cce36980f31e662dd43f287dd0a321e1c0549453004a0c3c6b74f338cde0afc36980f3179a5e7c3698f3312c638fcc2389789e671b4cc0587eb0dfa19fc68f87eb0e3a1bf459c87ef0bc61f343a984e5141e22dc8368f332df208b4a8242bf8da603cc3f587ef0dfa0cb415f94092f3f115c24487870fb90afe35182bf0fc924ce4b58e3f126541b64c8893525ca0efc83657899b36002a836c79f20da1812047c35900b60abc0479818aa9b019ca9e547d85b60a0c1af408f8b02023c36980f30a9e15343f291d30fba146422b876f13f6595418794fa811f023c5e69460811f2f34337808ea5cb259c11d89349d37162c4c8408f811e143661a8948898702b4018408f8b02153422b845d09ca1b4cc05854f00ce474c4a485e3011e19fc3e687530dfa1fa424f871d2caa143474d8ab1171606f443c8a0f1c9223ec2614e9b8a9e019c4b18931047654f474d883112f13cce2f18ab1171606f472484c28a1b259c49a80312a7a088ca82897c8987178c1df8b8b0a1a1b3c261920d00c21052047c6d330c2291c187822925c9016e02d808f06b20abc33797892906512ca3e899513ba2f544348b91178e0274799547d9e024eee1f797c4a5cf025c9184f019996265a434c6cb0c0606ec3e9405b92b20d644a8805b25ce21a404782af0cde1fac3f781eb277651f44f1896b138a3e4ca798e2f114a3c0402f8b18a8fb178ca26cc0f237d4eee02d808f10d20abc4a9895b20ae1fac37e867f0bc62ce46078e43125251f44a24eab925638fc4964e438a2214640268d05004a0aec114952280b7016c4348359055e19bc9dd987e91eb212c7c6405ba5ce21a40478359055e415c47a8e4313c625042d887530fd62ce438e83ef0512492c4398f7300b644544284e438cde4eec82b85b109f605243a985350fd61fbc37e832d03d61444755944d127226047bf8289171e285c23d8ef71c8633d43ce8afea89b1fac3f781eb167242344948f7f0b6213ec0a487530a6a0a247218946a77703cc791900b1a0923d6c2d88f4a5cf0abc33789489ef74d4cc204eab845a20ec9a9838d0ba20334c224e4385e24eea47ad64125be00941648eb51d5603ca434c67f011e0d64157866f0a6a21a44f089d7133627d44d68b3911ea24fc1df85e315624ff47bf885901fe2e8c43388d31c8a113442883e9074923d64fa89ad11ea26b42f1897116724ff4a7987ef1c7e0cb4c24898724c6272a47ac9f50cde266c2f18b39077e2ac49fe8601037a1aac3f587ef0dfa1c7419693af2faa5e7c4c348698cfe023c1ac82af0cde1d4c7218f7b11ea21a44ec89a52a9a25a2434c67f1ef6178c973899d135e61a44b98941156206f443452e78cfe4b9c59c944d12c624c4a3ec23b05ce423461294f30fde3c6c6f2889f0136024412f80ff031551362f18b39077e2ac48468b8b0fde1b2ca3e989712554b9e4b0898d125e4234a798859309d3dee4ca89d1134e278c49c8f7f10b21fac3f781eb1cba2e8c47e871f093a)) (q (ReplayFast.packedGroup 6 0x2f3c3cc85e71576462a5e7c939138a48743018601020e51846cb8ecb11492a26510808912721aac43089a70a4a1454c0a911d0152029402483c91d3250f400548618512010443087990f364172430c603145e1802217c35900b619d433984091fbe344c35581490a6a10bcafa8bcf15125d8467584fb10c128b628a8b1b0a21218675c8a2d00324a345968289017e00f41ca80650786004443088ca99d757d42f18eb9145a1d74675856d0b66332c4d44a8980b60d6433988bd1fbe19d42048d13085e57d45e786ab029216c45448a2d9d460064557928d0eba2cb407f848f09960e545164a898bc62a2486788330a4a1454c0a8d2329d12c6e79593e0885f0d6402d86750ce6102445e8fdf1a261aac0a48a21011210bc58d8eb98e0e3a8c557875f0eba2c9408381db1b2d2c6e75c805b06b219cc33a8149117a3f7c68986ab1442022421785e30c0603fc607928d1636146479580a928be153c81485531d5a2b5c2d6869d20a225bc76a94cc96371aac3018a2101122c6a75cc05b06b219cc33a8149117a3f7c68986ab1442022421784090b623ae4751c707155e4a343ae8b2d020e11c47514eb98bc6303c557928d302a2c6e51789aa885f178c49e8ebf085e24d4301875f1c7a2c940da890329c110be20485b11d7224c42929815085e2c6a75cc5e30c064a343af875d165a0f040da8ea3891e3eda675c14919d6433c751894a99d757d449e8935127624c46758bc121361d7c596965d15fa420c6dd88b11ce5344e7ef88bd06b2016c33a81490ce614d40798d13289657d475c89df127227743568bbb0eba180c3f58471092203fc84d9083072e36c275cd5f52e622f3cbb08eb90a323cac2a7858111c93ae67e895f51d721ab484d875d088212e424494969d732c944e389a905123a8c02091152bea23947ad8afd0b66079ca658eb89fa321147e8909caec357d4a2f87eaae6357d4c0a8bcf0fca0b6484e88330fb942768678b2d164a0a24865973114ae0ee4472909d1eb5433eafa8a8913560d548674bcf927a2f3c49d4ea39d462cb2867c9e70512433c3f5573192f2625c4d44ea3973214744724d1381e63f7c45e835900b619cc689893905125d8475194972e615d86c4c9815134e2bcc277934f12d608ec6e485fd18195cc64e28981108a37bc3f18a5312d5344e079835900b619cc6898ea388ae514c26894ba9a270d6402d86730cea052445e8fdf01e6525c68998991d45344e6898ea3908a1f72689c5e3302a1f9416c8a531d461c1c5928d132e62525456b9760ae6308ecb984ea39d4624f2b98d0792e6162ae00598a9832e4712c53c1f501de051a5e7d09b17ea11045e758a183a207340ba4ea3930a0b64c4c8a5312de0cc411d9741056616047514e99930224e4b82896b05060b6c11d825b00763a640554b1b8e0e1d7425c85e30e0e303c58d589f93020a0c49c4c5786620b6c11d8c56abb703dcc4f4fdf917a0d6402d86751fbe0c5c14990653142512cafa87e50d5632c490d8b4504e65d44220868d2bb635a290dc6ab2435628645e8fdf062e41941ac805b0cea0a4c33984090fca1aacc5098a381ee626ac50c603155e1e642f389df138a518457e87eb23161c3c55d589b862e09cc13d8245062e1f9436f8a210dc2343cb16c0472bce5912687c0791a1e4b7a7efc8bd06b2016c33a814931362114984944b15121f84186962d1fbe2392c4dc8bd06b2016c33998a10a4a1454c0a804d3136512c60758a1917a0d6402d98a12bea628c18696f6b14b5f5c84d58a3abea512c3f286ab1962180c07b96f70486475c00280811ff162861ac805b0cea19cc45e989b0042602c3559409313e03dc0888aaf2e0a1fbc2c091d31da1627eb13858123a64e248e9802130160c7c139827902ca011c050800b0aa21a7407a54098042007c121940925be291c0fb9264b13b113c2298406b137288407987e52612404c3ed989989ba514a544d5f513be26144f38a890fd5625e5448ccab0c7241452351458fa609448a2583d851e262a45ec8bd12b960863e987d10376027423b8de91ded60763e991eb0f3e0bcc43380dd2f8f22340844de98fa61f440dd857505f660f45d148bd80b60d6445e97c7117a016cc318de912b63b9435f89c5127251843f58afd0fa233ec7bf870f21ef15bc4524de986b2016c33a8de9052622f4c31895b1dca1afc4e2981d0fde2bf43e887d3065a15bc16c982121ee25ac6628b06b0c727c44ef89c928be178c8468ca910d22b5cbbb581d93c6271435f858d184216cc2b785710ece1d743e981df036e2292c0dcee5139122f6c0d8953117a256abedc01d11d215eabb0c7ed0f3e079c07191a6917b016c1ac867330c637a402d976106aa487c3f78b391dca178ca528523117a1e7abb0c05b30fe423490f97610bc61fb4434981caec3178c38d88692ec140de0cf80f49bd3016c1ac90371bd25f1e4ea89d1275f1c1ca1f87eaa3d315bc3e84de99bd2277c4f18981138a518435f981f0fa21fac57e856f0ae21c3c4524de9a3d23b944c289c91bd25f6a8f4d4652e3940de02d883f06b219cc81b91e90b025f1c9d79863312730cc4ea58638bc6618abe3c5250a2a144402684291fd147a6b109814a06f016cbe3805b06b240dc8f493af93be27444f18939143226028f4c05b06b247a481b805b30fe178c56b84ef275e) (q (ReplayFast.packedGroup 6 0x41763948825213a3f3c26c96ac9c87016c394833f245e390c3d086a11bb6115c18298409fa3016c5f0817320ba3f4433c80f300b66134012921d0b36208c27192e0a43b256cbaa94b112b53f460b9905d00b6376c03c8df325463f4282ec05b17c2016c72187291d06049c191921d18464b2c405880d0b4a5fb2611c7290046308c6f986a32d36117c171905d0061487602d8e4306461ca4741812700463c9c0c8921d14be55c486a521d8e521fe46f991d30a9e59540184e4380b6086e39481970d4505ce02d8173043634140268eb529661454791854d0b3614ca10dc17301e6086c75a866f01e6016c72192058046376a721c729004a616c72191be843705cc33c949104363b56a5980248437016c0b9867901e65244394821b29221ca428c8a1f1cea0aecb2285a508be5eb210dd1913152608a0b9c05b0e523b543bd877f1a0a1b5c36a8173213a0c5410d829315b60e2405283411a263f7e3d0827484371ca484e821b240a48dc354845d00623d9e1a0955c8437427410d8db1901a4b2c93b421b8f422aac0509133100e153a0b9c05b1b6205cc3948ed50ef61b5436b8d050efa1dfc355821b0cde3f7cc3587d305b2487400482450222100c68b8f67101a202c2d28b1f2e2d3d9e088824504f24634b2280a102ca1a747b3521dac5a4874406880b2616169406980ab0a961aa290ec7a12c5a59aa90dc99d23da61c27efc24300f259048548fdf100e291a7efc3471a25086e02d81731daa1b5436b8d050efa19e47ef821b00120f84009852f24353d9e2a785a5100e3d9a10dc125002614bc90e845f2c8a154c051821aa43b0f8490dc437143e101a89fd1d912f13f7e36a86d704864b7c91b82a123193b560b9805b0e523b54412909d2e3e3f7c337822d0f2644fc0108a1f09c944fe3948825213a376c18980d115b542761a1905d8b4a20427efc05b02e63b540798679309a3f7c009905d003e4e9439481250d464c2c84e800b0f425b1a7efced501e619e4c26805b104a1ca4c2284d9227e009455487290f421a8cb4d81c51fbe5b5a89fc825270a49dc406505d867e48bcc1f845718453b5602d87291daa4174010801f274a5f8cb8f85a52caa153a867d8030015417602d8ddb00b61ca4741905ca13b016c86a880d1ae21e1c914505d9be61a8c350969b038e071422f800b1fbf61bc7e8c0311e6716942a742e3900e0b8a76ac05b0e52090c76a8021003e01e4b2092df21520d1caba819f2aca579a76ac24300b6376cc2d830931520144ae84db1902e4c226b3d8711339344e9658030917b25f45788966885f200499e855482e7016c394859b1046415c408880b0f4221846f994a30d4610bc19f8aa9305244d433c827302e63cca430c77d1a0a3484bdb809f0a9d10be41187290b360d664058811261a528c351845f05c7153cb2a82c90691016e02d842f13e60d644ed89e50cea0524689835505c627b46d889b11ace21846588bbb075e1464795804f2052154c003913e90c310bc6b38943117a0d6402d8675029227944308d1306aa0b8c6d889b113ee03cc3f294470a320b6401d82892769359e45e842f06b2016c33a89e51a260b8c4ed89f313da1ab42f1831705261f94658921b04e62d14ba884411acd36c64f989ed0dfe276c3568bf3179e53f43af8a3b077206d410980d91472229a171cd1306aa10bc43089cf06b2276c4f285e300b627cc45e8675029236c44a182e30d5628840448603020e2f3c6cb922d0eb92f3e385920b03b61d7a171cd1310c222f402d80f3179e10bc6d8894310c2016c4f9835913b627dc4f288bd13620104144944712ea4ed411d8bb305c661546eac6c11746445412e8e450bfe14226d8cd13085e0d644ed89e50bc622f402d8675062e0a4c3f286ab3146180a689c42f10c2273c1ac89db13ca178c02d89f313ee22f433984090cea05244c588451a2627b435686ff1b62250c5dd86030eba03fc08384c709821d7c60e8209072a2134c3d4db193e627b437f89db0d5a093c75c89b117e653f43af8a3b0772083c06c92a49a27262c4ed89e50bc64c244a19711181e1f743558a2114aa180c946808912ea0b6c9da803b145e14644d8486186b210bc4ed89e50bc6016c4f989f7117a19cc68988331666250c1448c0f302a26c4020911510c227b435686ff183a28ec94c875e90c337543558a2101122182689c359085e016c3398d1313da27cc4ed8db1302a0ebc5dd4db18a6a26c44ed89f313da1ab44f285e32c9a53f41e083b917e61e7c6b380dd157e36c42244d13885e0d644ed89e50bc6016c4fb88bd0ce6344c3558a2101123b544a18c0f302a61544d84ed5917a0d6402d8673085e27dc6898a210d56276c4f285e30cea5024aed86029a27262c0799815313226c4c0589432e22344c020897505b64ed2765cd231ca93ae63f087dd061a404c24384811d47591428c4e9985c606d463c442f86b210bc4a84dd5906603ccc4c8dd49a2703ccc4c934e91ab23544564ceb8f3a396a217c42f12b1295652a87e0979f1464a23949708ae5912544c4ef1b9110be02d83590a6a344c355842f13be2a24a2595f513ba18043ae875f21362fd42388b171b76420c458913095133f7c217805b06b219cc45e8d1315122f3ca3087ea979f22f4217805b1a260d6433984091fbe277c54486ab138a487451080890e1e) (ReplayFast.packedGroup 6 0x3bd43379432a87b1ad48e194172efe4a9c49a543392aa0a8c4a8821b12b61534220944b28e259845e386b523865d2423b809d0d2a06ecbcf421b8436310a77ac05b102e1dec079882302e6512c8df8ef512a247ccbaa922ca8135e0c4f5408f84364f8c49c892f128224b449a8bd5178e1ad42b883ef05e61a545d1808f0c4d4f8e10d895b0e9259846af8bc70d6a2a448e1847705f21a5438a80ff25414ed60619230a3e72e44c3c4ef593a626a44cb83bf2a693ba6a258c431dd257c44f54ee9972226bc4ce986b12821ae49f14c43abc2276210dcb9112b5070602d81c10436310c2cd8cac9887016c0e0821b02e6310c33793b50b022f14a2591f31dea512c4b4896b12da257c4b38963292a3ba4487914f17822afc35c93eb11493bd6494823b1dea4cd44d24ef584764cd448a8a9712f1310e02d81c104362f140b9944b0a6a4ed42c090db188647cca048ef5206350cc4e84ef59886502477a9030a8132634544892e9deb1f345f086ab162618045c5808908ee24c42be87491de947ce5f091f32ffd40c66219409131a25dc4978bf920622eaaa04cf7317c21aac58986030c022e2c04483bd12621d24a8553b5838232b410d533db12a2742970c9a7186a263280cc02d005e1cd41a48810909b5f04231421b8382016c10d884d1267166cbdb854f013e24ca426c95b00b6086c2cd854f00b605cca2581c10436166c42692e1276a406499e8810a03302cca7d895512a21e848e19019178d4ed62cd880b267b1dc42989474a5c358bc3cf94951b1e308a94cc0b30061213602d821b0b3607042a7916d0a9a3c8c28c94fb016602b468c8810843705cca25884d0436256a868c23b05060b6c3cf90cb21a1086e99e866f0812086c2c0817328961d4cafc92e1181e4a6428c84412c894cf60b9944b237e03cc60786ab261b25fc8ec89688437016c0e08173289625442a684410a9e303c28c94fb0166204437e8a9112a907060b9944b00b6205c411821b0b024c3490e89e313b226244b989cd13d626bc27795a9229e48b43cf85230cde08fc1f9892510a20704433530d80b6205c4ad805b043616040b9877b01e6208ca2587532bf246fc28c84090cde5914220929925c327444bf89691386274c8ec92a58d7a617294cd2a525321ad46af91c3178e2a448ec869508ee06ec1758981030a1c4c452529993ba260c4e39299123d4a964b5895f12ce243c94ccf1730b948de5e8879e843705cc02d88171046512c10d884da43a278c4ec898912e627344f589af09de1e7c55f823f245a19bc49293eb03822132916c9e3135e13bc55f89d917822674c3583ef14460efc35c862703d25084452521dabf25c64a1c97830d6a47644bc92a712f9086e10d805b102e1dec079882302e63ad42a78e750a22020c059853321aa19bc3d084f38542256c4aa920912a1086e02d88170ef603cc41181732896086c90e89d9131225cc4a089cd13d626bc54b8bc109e62494337899ca43b57e4b8c943918461ad449d89c71d8e26a210dc21b1e4f26244b9894110c30b6c141823b1edd086e6c78db082e7016c394817304361dec3bf86d31a0a3c9c43052058b36413e06685dc9e4f016c84e86ab1e4e168c0188341209e415e16c976aa09f0e241c6953b013e05942a9869d04013f46899950f0a313c9e84e8811068255a2430c05b04361dec4308d0500f2390c36b8fd09c8742a43d08c8e95ef0d14bc4486184361dec02d8af71c86166c4304e4395ee086c369817324392bde10d8d0501121b4c355817315ee1604721866f1dd2308c4ad4ee992d225ac2f1984a9c8736c44f189d9131225cc4ce894128ae178c301928d050608ec99984f701fe0ef45184db1ae6a308eac987d295ef153c0398359aace0b8a10dc21b1c86016c394821b104a42741ac80f3209e287c171859b15ee00c4af284310a212bde02d88250e5219e4774822d0f250b8e57b854e84370d646d88bc50436016c0b983591b620b8c2d2859b0b46413c3948f270cde00c4b8f8127064605840058c23240a376a611c3230e52308caf4880c9e4f19e42728793044600c2171c05b05c636c61ac80f302e6016c394881710461e1c10d832320ae19e46d885a30b4a2004b8f816128a600c40058f27004a01248e34f278f123c9c0c897909b63086c3c3835901e6016c39491d30a9e514c6d852298f4200e282bc05b102e05cc10d832310460d6433790570b461694b8f812702c200c4a48800b1e4e0094902c077009258d2793c1911e4d415e1ac9491043603cc02d872923a6153c6d8d65515ef53ec28c435980b61ca46d8866f06b220941168793209e2bdc774cee90b461392827c02124093ba6394880b10224c346f98ee895ef1ca4412859b15ee4b0c408435980b61ca48278db10cde0d6417185a30b4a00c411187931de213940c880211bb50b8e394880b10224c3435194a308ae0b8a1acc05b0e52413c2cd905706b10b8e22f82e2a09f086c6d8866f02e6016c40b88232436413c2c08f7320ba52c4b8c94392b261f4c3659445126225e44d18283156628dc7c6505d93c630144d7416188be0582827c7291be61a8422b845f0a9e5954b77904e8437016c394821b0d4606747e8ca5f148d36c602d86791fa2390c3948825213a41746d888251bb64e94394909d2e3e1e84351930b03425b1411296c90015)))) (q (q (ReplayFast.packedGroup 6 0x2fc42a74c27984e54ea843c54f0a32177482ec0ad29f51dbe02d808f0cc2208c3b7908712b641748f9d75526c943365f1894aa0bb016c843895b10465d5482e508780b6023cbf88661104646fa3b7c08f2fe2016c69090d50ef618643b787a10d461a84a1d81c501d6117c8678dda9a43256c02d808f2fe247cc95090cd0cc2421c9d68343068234842a684e109b621329d6c5b12fe24a8433087e70a6a25242a780b3069207644a9895516925f9c38988eea6cb4eb4952caf11289421e866805b23e6023c952936506860d0468987a10a9e1534a7d97c1210e048408c800b00ee00c49d9c44f00494eb612789530fa21f540df89550d7617ac4a58bf920de2f8c99a886717460bec11f887b275a25229b2d7f125421984196921b2eaa1f443ea95a130ea0b640df8c9908f22d2437e87150e26202c3d089ff128e47e445252a5afe25d54b1792a112aa252c2778be31c0a010449c52a18e521b4472151f3a3e6256a916c28d1756391c73f80f91d2d47ce866805b011e5fc43bd8823104a1dbc3308e4324365d54c3a87d50fa206fc64c86bb16921c54389894b20de2292890c9310ad624d2866c08f2fe23f4282ec05b104a52c27e8c54f0a323ba605994fa9c87528c710c6a3226a186267ed2a30ef6341403c8e42981f1174c314ac38da62f82528cd051be50b26446887282e70b848ec82b10d563c82047c95912a2016c047817314a2166c5ba82c9067e303c4aa42c980b6023c52882c902e6512c4aa8ac30cde20942cd8c0f12b6166c8e18bc701ee0b64bdb854d06de110454886fd10161e84139962f266a5dfa561c59b104a5e2c3b884e109b64274408854d06822132528c08f16ea023c02d8a51067e0b240b9944b0a6a2554561895b210a470c6af8b910472090cbbf84fd0f3d303e4128e2112b52b0e19f88250cde252c8f9968f23da301467e8b4894a3023c5ba82c902e6512c52889a913d6271ca04953512da4ff427787d107723e4c82c86cb047e28c2164c2c912a113ce1968810859313cc02d808f104a2b0c2cd854f22da153479182c912670cfc9b242c980b620945e2893313c626741648b489587023c02d8c0f09e620945e2895b00b60cfc4128bc705b22b0c710d7490dfa2042607c05b011e20945e2895b00b6023c41281732896303c2798bc712660b64561c5a30b4a00c402d8825068208947e893b292675d24164c6fd0437427417141c1850e34e2047c95100b62b0c04781c1126619e20e0c4f3158616c40e0821b2faa0b2412782a302e6512c29a81490cde47cc71089af20ba2672710cbc70d6a470c6af8cd988ee06ec04e82fb1dee13f4c0e4ac389e60b2402d81c126922544528d47512b50b2610d808f0382016c561859b0a9e45b42a6807f00f219e406785dd0efa1dc423e881123220094164811b14a12b0e279808f178a070410d824302e6512c561866f12a20a84904895a958751344a844f382e6255210dc05b038205cca25821b09e616042cd8ac30cde38849a48cd89c43369ca2589d313ba24ec4c189c71352247c082914f09de2b2c88f8abf1b6a0ee47104ac380b6086c279859b0b0207040b993490f0d13ce02d808f09e624cc0e084f30cde433410d805b02e6512c5618cd99dd233644ec50cda692016a66ccda71dd25df44f189af12822494ad483b909de445c55f804322412b0e9a4878889e7086c02d81c102e6512c29a84f30b622b0c9a4895119b226744bb8a8f125d33668f98cd9135e4176c3595a9077e13bc35c8fe7a8425f6a66ccbd51abe2f1c8e183bf013a310e0dd8ef69587512c4e989dd127626a44cb8ab1077e13bc1f78107295650845c58ac3219a5f6a279c05b03824d2410d817328962554916821b038205cca2584f31885086e02d92a10b364a842c0905d0cde10240478bc509f605cc66c821b13b133660b9808f178a417433784fb08124a842c08cd928961d4cb3092a512fe270c7f38936a54b4a945c852a1a0ba19bc0478bc5038205cca19505d80b6023c5e281c1054605cca2592a10b361534220895520ba27649f18940a543016c0478bc5038205cca2592a112aa256c2c09661287a264c4bf89c3126e3dcc1f782f10506285c31386bd219658c2a1ec5a50b4614d40188345191e1e8484252a1811e2f140b9895512b641760e0817328962544279cb911abe11dc950408f838213cc82e808ea10b2e446af8bc70d6a470c23b82d9013a06ec1678ba30302234c34790850d294176121805b20631fe43d1408f80b613cc2c08817104605cca258753011e1e1c204866f1b4e1e2477489e313b226244d789cd128256a4492977d09de445c3a48abf0a063daa774d43d188750e4621478993d624ec4c19409171d1e1e86d8ee923da40c482e97a30d6a0efca0b8930811f016c27988010b4a168c2c088170ef61e243b78787104607040b984fb011e102433789510437336410d895b254b512ca388bc708ee02745e391c30376603ca384fe7a54a285a66ccda72896274c4ee89eb1276260c48f94711e2e285c0828ead0d923362047d44b12aa25444ad80f30546023c22084890aa65ebc33c8bc705b23f9c0184ef5800e118a279c05b038205cc77a84f3288951d6baa8b90a5432e445e391c30376027435a82a32e921534220869501b6079495044f3848619bc40b84f2a88b016c0b981c1102e) (ReplayFast.packedGroup 6 0x28c91f48bb852622ea68bc8471022390c67ec6ab25a12416017845d0d3e1aa435081a10db6002427684031a2d1e267e888108863015404797f1120a0b8c33497f10862253c2a7854d0a3201cc03e8f2b0f12009424084532f7218623c4c1ab0f1204842b886190d56254c67e89569a4317ac6b24cfd921a255437f8e8488633b742a78431084633f2482c90500aa023cbf884eb080a153c17196e519fb01cc80e896528a65952482c0552fe234823c4c7d10d56186409095ae8d3f11744824433ab8e1f4202ac95b00b6023c3398055086619d43c481650dfa1a7c0a48cfd1bd21d0401880cb2f6d37a6a2594d32fc225526a2c1ff2b6d33f62d885351bd2559a3c4c05b011e19cc02a84330d3e16c433a814910221e246a28cfd2acd351629a8de919fb427493b478980b601544058811011e19cc219802d005e0d2450f94d312aa512c34f94ef05b25edc2a7854d06de53ec2208fdf0d1a58bc8a5879f20c6525234fc54f2c425edc0568cfc8867256c02a808f0cea052402d853529661e8483f9475288a1e2437e88050e7e1d046a28433006244fcbc0943923a6153c2a68b03241601f434f80f72a9d44fe3ea87d1184a0b64a3889a5126e2f8c9d6803b02d22d026a2d44512a237a4a5597812e3215ac35f913e8f13023c83f805b00aa5114a5994750f4219d4408832d143e153c2a680b329f6115c0188d4529461aac37d81d303aa1f4c13c95932c4a5c643c4507f811e533caba907f00b652cca6795750e8200c43d086fd011e19d44a891d30a9e153403e807308ae1a7c00580252d4204b4ac4d20b12a555d602d805510224b641ac54cf805a0d62a59c05b00aa203c40581ff299e0596257854c80ab256c02d8055104e059404794b30ce955c64b482e112fd52cea59956793be27444c0896b2abb1afc8ec54b38b620524a5943279496071c1934de99bd22542a59c9510a6a37a62f188d52966255c35f8b03251a476483184771bd225e2a59c8d512de257c50c94b2aa77255ca87c6bf2a1747644a354b38bc625bc9478b030fa6336494654abab1623563e887d5251e1afc170898480ab05940478675029214d4423835500aa512ca6994ab13e2278c4ec897313d626bc37f8bcf281e2f04346868f0eba1d7c24690830306235410954ab811e01540b29475a9a62554a2287d12f0250e437f974880ab256c047867302ca015437e884706aa14d4a2294ab28ea5e04a1c8f8b0bc61afc58187d320c64a345e7875d304202746cb5475881251d43ea54abae324a3c3e8547585d60ba43e8947113aa58243628867118a0f141cd83950c4551c635f8956a8570a4c088827a91370914a15405580aa256a214c2932b110156047884702ca226c33a84290f42153c2a68457288a351402a944d93f60a4c189967ea88b277c4e897591841351621994450bc62754a1c87d51a8a0b641498274a88b10cc4ab895127ce308435f80f72867418c5559120886725a44b7843312cd4a2e04c82fa88674a544b144298852016a0b2c08f0ce6059437880f3302a023c0b2843313e2278c4ec89eb0dfe6292219c08f02ca226c219907f8e96299e01583588867023c42381650de203cc33a805b06b20d0c40987a129de0b642a78519015a3cac149838702d209ca214ca6710250596047867302ca14942a78359015a1764214981482cb256c02d808f0cea19cc44d884714ce05944ef89d112d61afc3e990630a9e153416c893908ae0a4c76a8cc5044e0e1a0b2c1650dfa1d0401891d30a9e41fc03e807308ae1a6434f800b004a03cc087822703ae0df4219812d175f482c4a84433b14210cc288416590261e841ac91d30a9e35f4056807d00e6115c00580252caa0654b50822703aa05941c34a67a586211a44dc08f0cea052429a848b175e512ca69928b14ce1bf4a1989f113c627644f5940f14762a645e795a92136420c07081351136236aa19c08f175e50cc02d88272899299e02d808f0ce650cc26b8827175e534ca25944513e2278c4ec89eb0dfe426c60e844114cd5136a69944b288b1534220943d0fa62604170896aa87b1f4c64c868d0dfe50ee4b791d9130950ce945808f175e534c9f1c95b25a35d543e8528b811e2ebc37880f31a4300b41714cfd8a9e1494a7d8512975f287c02d4789ad3a3514947958b1256258c4af92d130a9023e04789588edf205c5e247698e6e0d04408408f811e198402d876f0ee61e242c085a30b4a166c9f18cfd1a422ebc37286f30ed201e4018834514c20b648c89353251533f667e8030a7c7016c2cd86612fe246fa690c05b0ee634823c4c05b011e1dbc3c48baf26735fe43794d218ef62eba3c4c7290da2618499c476f811e016c3b9805b0ede166c04786610b4a168c2c097f11a421e24bd993e324ee00c4bfb82250faa1f4416c86ab071a5794272802101a1348602d876f0b36023c3308581104a256c69093e3a4365f9c843c9a72d1e61d2690c08f00b65fc4330876f0f13166c8df476f811e016c3b787738dc62f823b7c08f0cc2198cbf8805b1a421dbc40887690ee21dcc30c908712b6204439a87290e6e1bf43c491f38a9e130c2ee478981ee1e248f993ad04d60e3c261854ea75b0e34662854ea3e758bc6d2974b23e61f5412c856b126147ce16c953a8f1325248f987892e9652c45a4856b134d421e84391bea6cb)) (q (ReplayFast.packedGroup 6 0x4174b5656c7923225f45428bfcad5b252c4a796a5a54e255282ec94512a20f1c82e805512ba54ecb30c7a510423714405944986820d0c522505d878e59da553d44913a90f1e4a9805520ba2d4c4ae80552cc20f1c553969d928a251c6ee894e954f251402a883720ba59841e38b530cda197c15482951a6e474c2a783590a9a002c66280b308ae0914553838aacc30154b3096978cbe2542b30c0550cda19ac4a4894b21fb43f44865635852a2aa44a494a70bc6252cb16d62d2c6308e43cf562d84e603dc558562581d2002ab10c96312c257444b34f018186019274dce9b1e0157462c58c04a90b0efca42505daba2015432f866b2c36254a1e3c54f0a4e0f1c82e8514ac37512c4ae97212c13288c4a455f1a5ba250aaf0c9970e22267aaedd47713b5574602a881d0f4a202c32f86fd0cd656a64a9850d12a156863949593a13a00c2aa7d167213944fe11f901499fb474c89f48919122042202ac05512b110c6090861885732ff4496405580aa016c047843119fa566415c86fd22ce553c656854f0a9a1fdc22095930fca1aac4aa868d0bd656cc4ab5593ab7a1e8aac5c96f121e2ff44af5575ac5e2554c4094f18bd6254a5cec93b1756260a306c4af08c50ae602a805b011e10c467e95992fe232b42a7854d2a9e2e7415c87a10ff618343ed80a3063a404c30c82372636113c08c8143034e0804b4b460d8fca2bac30694f0a927146475a8aeb0d172be43f242b98a9a11042a780672b325fc4409832d25b63f443d182392b7a1f94355894512aa0ae44ab894b1a424cd448e89810d162ff25cec54d0a9e32b4acc97f1173a1e843fd95670042007c051807300ee08dc3f2860d2aea118c01794932f8555d6004961b2f81559e57587e50c3207441904b9d8a9e1534acc881325b638843d1803718ba09340108b9caa9f023c21896a519f953c60508278a99f030c4e354b3ac5e1e7aa3ad0c921a133f604784310a9a11044aa895712a633f44a854539a42254aa22ccb10fc950ce016800708b2020c2aa5223926e452c911893c99fb1bfc84d443383a2028c012443180aa023c218867500b6566436c97f10c3203dc3a389450866251a218c05500b610c4bf886d919fa566430c811f1e5e0c849d6c0a30a9d448640c8cac8863016c2188055195a153c2a687f708ae1a643d180f3301608e45f89120a6c7252c97dcb99125149de40d8dbe913711dcc15443180b6015444d8055086258bc890c94b12a62544613c5e32669226e2a791d3143e153422b980b14421a740398077001600c409c889a88672eac49444318a9e0d648e9854d00e6115c510965480ab256c02d808f224219ec02a8431184e0da4413894522ce1bf44ab854d0a9e5edc22084af013e020c003846308d210cc4aa8f8b19ce1abcbec809d0d1a061c5d185f114710da64a2895712aa1abca85405580b6023c02a8431224219ec93b92fb104e2044405909d0a9e5edca7d836906de3f7a97dc08f184e255c2a6844112a625542f586af287949de4a297f11b4a49da91fc4b3095e5efa8b3c02d00561d2a890c0550cd2309c04796e49c4300b4a784d65904e459a613c05b184e1d0421880551a4a5fc40188ee91a2e18640e28117146a44fa613c43100aa3594613895a9acb5fc40158e210dba345a613c05b086201540478c270cf634946b287a122421aac306901d0a9e53ec04f80a32f6e09e44138db0a2431a8422b845f1d0b5ac42a74d6580b610c402a808f184e5fc44058813104e0cb472186ab1aca474c3d1854f006e56526b2cc2312de243c495895f05e2389268fc73f1a3d345e97f854c984f10c402a97f119fa19a40478c272dea15342a7845709ce009404f9706984f5fc47cf8e850cf510c6613808f0862345c4ad44318862023c6139363011e359433d843100aa5fc401684a909664bec8904d65984e0154bf8808f0cd23594218808f184e48fc9b1c74b0056015497dd7f105c548fe02a8669184e5fc4047923f1acb50b46f48d64a47f10c4257802d00aa19a4bf8855529f6471a890c52f26c5309e4ad92fb00aa48fc334843100b61d0439f97f1011e4eb43d087f7100a00c47748619226a4e5451a86a708ae309c08c81210016009403e9544984f36948908c26a75b0154218805b0e821cfcbf880311dd2186489a8a3527594486b8c8a6f22414eb63d180ed227d4bee02d80552fe210c439f8741247e00c47748619226a1a9c22b936502423b52613cc27296149de5378928a47f015421897f100b61cfc3a0808f0cf6101448480311dd21864089913f801641fe03e854e9dd3407434c80730aa13a16c448cfd823a398a218c95b011e33f42188d17aeaa10ca67ec05b00aa10c468b866919fa5fc474292c310261e8477497190a9a153c8e9845720fe00aca7d96b10d561834a19507f9c42407403980309dd31f4435586a10d46388430c845708be06440cd802b11ee5ac4c0380249d0b10c4047805500b65fc442388111016390c3d086ab0c1a1f4ca0b82d91252153c774827899fb117467e86a09a2f10c404780550cf6345c6f497f11ac937a6bc091ed2eb234cca044d658fa21aac30c811f2b5d345e02a97f100b6023c48284311a2e4b0c02d80552fe2023c2188d171aca00ac71092fb20393596bf8808f0cf6016c4828405121200c42a6854f08ae5ac480e869d013e) (q (ReplayFast.packedGroup 6 0x4afab64c055106e57442a7854d2e1e3314b64895aae1f20dc3d7822d198a2dac1c8838f014602cc1948b1f03a205dab64c56b13620f1c116838f2c430cb459155d1906e015455e82950f96153c2a6852d2b823f7c55484570902137c227878d0f2e07cc3a855c18066028402853af93f25c5c4c45023a04625729d6c95d2ba225223d7c3c7055252545cc892a878f0aa44b1405580aa0f1c3d78c7f0f7614542a78511014203cc51094e8a5c3205465647af878e1ebc89083c700aa1ebc63588151b8a07fc970866d2b82015497087af0ce20f1c40a87a505324eb2970c3c700aa1ebc63588151b8a07fc97093af2b8350cc1a480b3102a31ac3ee86990aa1510649b86ad12750ae615c890aa75f4b843d783c700aa20546e28c6b1b7e5102970d2e1078e01543d788150f4a19ac5ba829b275b14b43e352e1878e01543d788152dc24c24bc894328f5f01541e392e10f5e20ac3f087dd275a2baa3d7c3c700aa4b8432f86670cca1ebcba597d52a721c1c154896112ce0fbc2c58f968f5f2dcc32f97f116fe1ebcb8786d92d912dfe3f08b7f20254b8602a83c7275e4b8441587e10fba57040ea9621193e0c8437a80a3014e15442ee845d2f6e139ab10c7e115aa2a042a6559d9286231c49352e1a75e0f1c02a959d0ce219b44a9962f2c42254497097aeac43277c4d58c2713a956769d783c700aa567433596212f465f54bcf913d2f155886b1089deab3b4ebc1e386772b3a2dd4bf1d58f12d537be4bf8969126e276c6f789c2a5c31d4c4168dbf284e51e497057d99446267a970d2e10bc630d45448960afab0aa44b557a38ea625a449b8fc713b55e7ebcf8943124e39ac4f6579f8ea65dac154972b1cd6243ab10d3af00aa5674335896f13aa24f4a5285e31b9156761e380550cee20a4ace8fc92b821f72aced3af2a720aa4b1053af878e0154bd1979f0ce2254c9d797912b395e7ebcf8952af470154bd183c6ab3b5ebcace53afaf464c2489e882b2f5e4ebc4ed57af92ba1c1cbd68c3512c15eb63838cb4af475b844ab579f80aa0f1cb70867712ae5e44bc5882b0a561f84c439012af2320b459955b583a64c84ada8272af1725144a7894712ba1c1c2c587f0adc320a49b555b5806a01421e3c3c712a53a6e6578600878f0154b7095b52fe23a6c1e347b79fa237121e3c3c700aa5b84ada87b72f16419c3d2881f101607fcbc881650e955e4602a97f10cce419c3d2881f10161cfc0ff86652f220d2477480af0c3223dc353845709ce1772bc8c7a51aca00c2bc5c95b0f6e24a44a2894f1d8e252abbec56b15e15dae154892aab6b0154b7086672fe21edcada8be7299156d602a96e10cce1edc1e395470f6e0154b708667078e58bcbb589452b6a566abb5c92b2de2250aadac2e71f8e56d2b70c95b12a20f1c3db80552dc219c44ab86bf1252304448656e192b62544bbe80552ed65b843db89450d7e308c4108dc506860d62bbec3c712ad5b861e396e1078e5ab44a8576b8f6e2544b178c2712955d8635f8c22ae975cb44f9573583f6051ab98c9f10e0e27e2b90c9d50e0e276ab8bd6151a515b864f889d9133a27e473bc707186924164ad8ee512a11ede02a89050f6e5fc473b8e9b8f4a5b8273bc055120a1edcbf88be71d6a0f1c73b8e9b052a5c3a74dc7b72fe2241402a9717078e1edc48297f11d6a015473b8be712ae51e428885190a9e3f443dd8cc50f46099c1c5948d12b939debf8901d1cee5b223dbc90500aa1edc3388e9b0f4a585cb70c5111fa21eec40754338f4a5b8274dc0550f6e19c448283c728661bc40798be728965c84afa8a231d355c864f9899f28f2288aa19c0550ce2585c02a86711d6a50cc73a800b1ab25c5e3da8510a8672424a198404adc337144058e2124f1590e14a8c648f6f1edc48255bb8de203cc2885479abea1bfc4f647b7878e19dc02a947901e60f4c1e486fb03aa074c60b800b048a35643db918ca8f30f1c02a867724cf14a42884be78a4e1442482c95b24ce01543d28be7078e2414a3c80550cce19941e395bb10425b82addc055078e1e9440594411b89241693380550f4a2f9c33297f1120a207c405873f080a24249eb4905a4ce0f1c5f389050e7e0154bf887a50cca252c4a78405121215ac3e886ab2c861862482c0550cca5fc44828405121256eab70d6e12e2e5b1e37f86af2d8e244c5fe8976ad8f1abc64e96c6ae2f3264aaa89c6adc35e041c253ff95524e469ff838aa4cf499c02a8be70cca0f1c9c88948adaf128c23e84e6a7235b844ab5267878e2f9c4ae80551cee255c8e989450e0e30dc4a39597052a433e12292669cef0154bf887a10f6e474c9c88e770c3204649878457219e0092b64c6192fca590e08c9596a0bb0efc4cf4be792b641741e396c92c862f9c4a8564380aa1e94a3cd067103e202ca20c16524f12f9eb6483c700aa2f9c33894791dca5102a3cc9b1133e46661df947897cf0f1cb64905d00aa19dc5f3967523312f9e2958839052a2c54c4387a1304e2aa400f964304e6072c1c483912a92032c02894fb000e2f9ab64c95120ba0154b6b86712d921e9440f850d90161bf4286571192ae3b944d88c5b133d5c1e22b854cadaf41741e380550cee14acb6487a520ce207c58a880b0e820d2405797b6ad930f1cb56d67512b9417682e895a992b32544a4505d92a2) (ReplayFast.packedGroup 6 0x36d4c3c8a411c9261fe0218506b0f31b0c0838aaeb0cb0924c3251819f1646029b7c7a726dd480635692009a3f01f468f5069a0d204a27f5c82b1fd54e0e2789382a8f31d4ca3c4579906615e2c38c7390f4a207c405859b0b3e203405b8b1f1d8200c40fb86a9294612049814dd58d86375242dc28110b52c1624f8b04b0cb2a4ca0d561b9076586a687cd0f00495bbe0409864a91b1f9ca464d1f9a3e5bba834ccd520d12b1e3f38ac69fd7149c7f557bd84865ef2be4c2492f914ab62e692aca53720dc94d4ff984863fe2072c24f01c9618e2f79862a5571734955560d86765832a75c02329d5535e12494d6a7a700249e953eb8bd64faa98cc00926314816413920495ef1d0457b4d658b423592157c227055d51e630e9478a8235044534565f8476597aa33c24528cd42c63d490b0a5eb1ea497a4f29850e3ca21bbc37716651da6412876890eb166c890446b88d621d2adec4b108014c060179300a10711ac84151658f524592160c2c12b7944ee1d4913ab0df29045d18a0f30c628e274ace95078961ae36c8614a8eb0a0c16d89a71352528460e8a3b07ea51d2c31c70b02661892c30c70b21921892c2ec709141d60ae199871d0fe55fb61e38958ae731b446f956858db2184ca54d7ed0c2949ce36c8613075e44f4a5497392d0a3a4c75f8707066249cab9cd73912c55a1689e8cb4a99b2bcc49454a9a95225ba970c6d90e8e18526d5d44b0f3d0f1e4a28dab25c20f1cc15882b105a5a14a66895cb09b120437a584b8b76030c4a354a9930a0cc4a54583f9286609c4c5582b995a0f1ac0dcd55128d5f964ea893d118e2482aced59d13b55d6641491fcaba320a46ff539d8f2e346c27252e1878e20a46564d299a5225126d5d2e1078d34a64a389291a52253a666c613199a0eb25b5d18f023e05fc0bd8221028d0f1e1e380551b562dac14a939d10722b843e587a10a565744554854d2a96120430955d184ea57042a7539daba24e74bc9518f8232463ab78c7072c65574602a8dab16d60a546a2895ca4b317b492c5575823e4c8ca6fc61707964e229cec0551b562dac14a95d11a8b1e9441087c496f35d646124b6b9b560f1c5b58b791a8a55d44a2805510722574b7882990f9614acb8391d32dea2a7c273811d29be17726a2cb7900aa20e43d290671aca202c3e2834106de291493c84a90bb92de602a95750da23ba46f986130a56138c80394f927392dae4ad8b6b16f235144b3944912e935165b58b791a8a5e4e4a79449ad562ea26a2c9cf13623b1c4a14b7996d636ac1e380550f4a20846e2880b0f862b9c5bc83410a5a5124009874b125212a421c83af2f252dae6d583c700aa3514b9f8b6b12a55cfe36886131dd25324a7cc837222208b4213879696d758bc5b594951c0a25b25b5c055078e36ac6a282a9106e08b414c854d0a9e2dac6628c7d0722184c05186f29a8b20dc3d28d451b8936ae6d5895a9dd3606cc224dab928a251c1e397d529f236ac774895d12a65cfc4ab5003abea30da774cdab00aa20d46af8945128e00548018ee912b9400e08f8297231e05fc0bd8223028d3ba66aa833105c20d7c8ec87ed04061aac8014dab8f4a419c40f880b03fe3ba46d58348a3b7476c4d854f9928e60fcc1597d51dd20f1aa19c5dd29f21542774c055103e1e943e1852b20ce202c0ff943306923ba430986152a965f92c15d82b2fa9611636886130c2a552c7a5582bb056251cc1fc94512ba32cc494582ba0ce2a2c39b9829a5b20d22bead7d512b5609e16d98238476319ac10c4c918a9607636886130c2a552c0908119261d606e36886130c2a552c08e8113261d603eaa58612a3b72bcc8ed9062b00714b463857f992ae32764a78955193a2522bfbc119153d5fb6aa597e7ad6e5f9689a86a6afab2514bdbc94b2f5f253c2b597a395e2251abcfc9632e322e6c495578b8f5e59d44be89351966273a3d7c7af13455d9e21e843f200e12ccb88ce2110255ab696c8812a57f02ac05780d2a1fb03b430a4dab903a4b646e243c7878e256a6afc52b2c6923561df8d5e8a1b567c26b8030878f25444a98dab11aa0f1c286881f2e2114366d588d512ae3b944ae87a50a1936ae4a983c70a5623546d5881f2d5936ae46a80550f86255c3d28daa984f4afc49c48d592a625441e388d521fa252c6139635906a138c2eb50fd878e23544a5852b184f309cb17829721fa252246ac8d512894afe4ca891d21eb0a1487a48d5a57e2352b0dc22d02fa05fc074932d02520e440e98ce2a57f254c4a88055078e20d43e5852b257e586c4a58c272c5e5c1cb1a5717845a05f40bf80e9028e07f40fd87950ba20e3a95fc8350f4a419c6a2d2cb258532ce19892be91ab0f1c02a883511aa1f143d084338866153a46ac8d5125225744a38cb3257d235641a87a50f890f1e4ad88d51a8a0f1c13e829505325d54bb343c7878e23543d2882100aa1f1246ac95b12a2253c6a2894b0ad62352b3ac56b296135161e387a5103a2a2c6e292cb1a8a256c1e38b5324390f1e1e396752e1f27344e189c53036273ab3ac95312b60f1c4ae96752d935c845d454dbb0fe269295fc2811db10f1e1e3894ea10f421c4f14433ab8209d413b94db08651ebe4d88ddd12f10f1e81195d1257e0a644a783c712b615ac3d752bfad92253a75bc5e3077e30d475b86010dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x55f23ecc9c9130a5d4c17892a70fb2279c3558a1f14f2617c018874120bd617e01585a500fe29a45f4800b2ecb117cbb24af78e82067457b845f0d5160765f4800aac53178c311912907ea38ca894c5e31446188c71e83f307853de6277852307ea44a4c15884b1ef22e8a924d70f303a4924b14581dae1e26c44c589db13e615ac17886bf0fb15fb63d68a732f5a5f364149172af6f092c6838ffd24fe00e2bd6c92912b6252cb64d6c9129d5cfe3f787eb065a1bf46cd56c9a1d6251aa6ac7a5250e2074965932929a959ce22e985f14a1535640e928729aa3712a24c52b0cca1f2a9c8c3c70b3a166414a88390b36197ca2487cb303a171c2e19391044a0e3c0ff8794a7231d441a99390920b0f1c2cd967312a65e4448254dba9b626c2b39c95312960f1c2cc94490b0262c2abacd05298947768ee8944a89319ac9974b7f90562dfa9cfc0472c9d4cbe41a852b09c61f2c8be91a8a64f14ac483526face625fa482c957120a25728eec3c70b3645ee2c0932e9ed715ac8ee90e2951b047c8c78a888e8f1b643a397cd25c12a260bf817b03de051a539c95912a62a34544917b317e256c5448a8d22f63dac5399327317e17ac937894f078e1604b9f85ab29da0a54332918f289227b4aba8d4b1af634242d68aa9016e02c41c3526f8bc65c3cb64895c94e72a24546917b1ed64e7c2f1879912a20a54921894f0ad649bc16c8a731fbd4e7e99385e3052a0f1ca5089a50da25ce432f86130b5a60741ea80b7155245a2993c5e32c860a546a28c0712a13dae8bd83c7127224ac49a8f6b0bd624ec99389431d7e2ea2993c7a50b461694410903ca4f749ec018517b92a64c9c9cf917b2d2d5cfec499458ad2f5e4c4ae53ff884e184a8bdd79122f6256a9c8c65f106e0a5455e878d0f421b949ff86f2a2f7252c9cf917b0cd64eb44a7517b92965cfc1e3939f29da0d4c2d684b5094e12c441b8295157a337c3e58d1d0f1a1e84115917b2d2e121c16c939100495cfe4a588372f220a541e380b701620e2c16c895b2d2f49bc4a7539f878e168c2d288210f4a0a540188341101a07cc1c7939f07114c9ebcf89309ed762e4154866d19bd123e2478f6a951b254c4a28a8912962a3499389572f5a2572993ca8d078e4c9c2c087a5102a24a49848b7f2d2e251c4ab895512a2243435695c2ad2f0a5c3e2867131614c9ebd7895a951b0f1c2c08a8d264e5b84755ceab12854c9ebdb895a951b2a34b708928951b0f1c2d285a3264e2a34b4b9802951b0f1c335895b0b46169440e87a5151a62cc0184a8d951a0d240f894150d561e3a993c81d0f4a5cfc4ad93270e5220341a481f103ee3bc43558c94a64f25549938948ae7f20743d2866b2e7e1ca4406834903e21e3c355895b282b4764a0a87d0ae7f256c2fb921c96f3426c5e08448951325643d7d7ed0f5e2a245bc89449dd320ac7054b798b3616642c08b7912a6178c2f5894b12ba5cfc77498929ea33d4449058939866255a774c24f3126197c7748954b12730144c9573f907214acb9f8fc72e0b0a6433887ca96f3166c2c08b7910561f74c5e97052e822792b82c5e30bd6476cb8286d9315d5c162f19892a3b7276c36c89ec96f3166c2c08b7913ca5c143f74b798b02166c12785e30bd6476cc4b974116f162be61989e696f32de4602899eb12f625cc57865f1dd2581c3f758afac321fbac4bc9db13da197c77451db8bc616042cd85990b3a625cba091dab13301dc05551db93f2276c33291dab12f17ac2f1989731322d7c35586d113d647644c14b5f96be00c2c4cc5e313b232cc4bf58978062276c4f686d116bd60fe16d8c66af3f58bc99a578b8d56285abacc29b0f9540162959004ae7f19acb0dc52b09c6444400991a8a75f0a64b0d911096bf20d433584e316bd3f76111989696f325e471f89b08f5f5fb454487af16f225acc5f8981304e269a5bcc7af12d62de44f147af8b02093c2f185eb1fba1ebcc5f93af12ea25a44b687eb0e0e25bc32f973ea75f3f743d785e30bd64ebc4a585812eb25e4c4e757599d8e27e4b9887eaa75f2dd412793af0cbe5cfc4aa4cdf906e0a641168d1d0b5a02dc66f53af93b250e461247af9fba178c2c0824f0f5e25d44b493af186625ba9d7d5d12f3d49ce36c986b1bdf44d435147af9fba5d643d785eb0bc64ebc12782a9307e37bc3339273304e260abaccfdd275e5744bac944aa75f093cbc593ae8f5f1ebc4b14fdd8bd61e942d185a51fba2084c579899317f2dcc89e944ab15f40f44b658998f4a20842f58031068220343a089eb2812309281ed8bb00613f762d285a30f4a17ac2f1894b1fba2054c4c896912da40f40185899902a1e942f585e30062609c4c1897f207b1b643a094a310193f767ee894b313262bc76389c912fa40f42ba8c249fbb252c2d285a3317e17ac2f1879b1fb963063ca8c97992e1e3ac5fc81d317b57448fe944a9fbb00c44ad8955317a3f744bf58bd8f4a62b4c5958bb868249eac5cc5a30b4a62de01898b58f4a0d04c59c81d0e6e2032c58cc05129162bec13898895132a244a258ad8da2528ac52c9491d6e25429d7d3af13992a26544894ab147121427458a19b2e16fac4cc9632e322e6a769cf1d1da5625e336878ea07b17bc2f68f8b207a2e3ac4ac6d110461ca4408878d0d42390c271954ab113010c2b68506b103) (ReplayFast.packedGroup 6 0x1b4486c800b315600c282ac1e10f5a29cca5f883720aa55f63d298b5317941560f094bf0f5a29cc82a894f12a653e64aa94dba8d6257282ac65f2e72631436892a30c2a536cc2288f72ee60f2c9a991c50062002c19e9054a9b720dc32f822d29f2389c3cb54bf9296253c0f08b73267e256c4aa856b171a255a99fc1e10f5a29ccb4b87a510420cfc57b985f21ae00c28cac079203943661e7933f2c8107864a594bf03c24654b7090d9299f256c4a79473ad4a2542a2ac7d10d6a2552994c7a5103a324a55bc44908d62ada8cac94b12ae43643d68a7303c24654994937f929e256c9bf95bea3a3260ca6791d0a7ef27444bf891b2b86274a994c30d102a1f828cad0d9297e46549fb4e39931238e44f8519592ba52fc8ca81e10f5a29cc186894f21b2001412188b51962475c075919d065a4ca28cad0d9297e46549fbd4d32e1e519c90a895aa6ff15ac4ad53298b164dfa8cac7ad14e6078418690d90486465404091c50f465ef47fc81c50fbe1ecc13951958f5a29cc0f0830d21b252fc1219195265201e48eb812503a622d29bfd5f50fe54ca612197bd05aa008c00f98112bfd46563d68a73061a090c14b945504ea046cc6c50d98f5a29cc0f090d9232a4dfc3d28af7103a4ca45a951958486067cc2393f70e5600c403f82d5232a46429bfc1e121b252fc3d68a73308e51ccabe80812aca4dfcc7094db25b62c1ac70d19308ae46d2a39c7ad14e6078486c984704860a5cc2d957d2aca62aca2a91930daa115ca3958ab848662ac1388d07148d62ae0408038aafb1eb453981e121b2611cabe800ab08f1cb40ce93f6aafb117c0f090d90f5a29cc6be803106a229440109640a1b31eb4539989721b15436abe8030a9b70204121950ca6ff604409281d12389343e18698ab1a1d4366a5f87ad14e6078412190d9000a067c9bf80f529b605140fd81fd1669536e3d68a7304860a5c64d5467a9b6269a9bfc7ad14e60784a5f90d926fe067c0888115308e4b7c3558481153616ac2a8807f2156415c664537f833e0014121830d233a519c16a80791442475cae69846a1b31eb453981e104864dfcc7190d904f2570416a8b07033a4b6c1a850d9a3220c2422b98e100160204541855521b252eac71c7ad14e6090cc7181253022074c0e895cd059d638e3d68a730486046cc70800b01022a0c52390d90b5a52ec683845723212a0e54186fab1c3117cc7086fb090e474c6be8d750b59638622f8c1ea6ff090c186930926fe09ccc6fc7b30f454dfe12198df024a074cae6937eb1bf046c687c8b50dbe343abb9c6e5197552fe3d68a7303c25dcca5f55c580425712c6bc6150c2e121caff95c5803e1bdaa5fc7ad14e60784ae298d70cbe52faa86c26d007152fec6e950d001204645508021061601e496f8b0703320d440168463297d5436c6e950d31b5637600f81211541636e8c8802500f25ef2c6cd5c12f795436372861308fe5432c6bd5c531ab5bf44ae58d3934626ac5ed89a8b17f162c6b455c58f5a29cc0f096970cbe6314368861502320484ae29641004a4cfc00580472ddd571622b950d879e5432a6ac6db08ae307a8edc667052e4c8a746c61901e618520f0c1e112a51d8e1af836305b216dc3b187e494b3030c65141e1929e1eb453981e12b8a29644a591db13123a343d294d5085e261437f89829d1b17dc4c58e8d1ed54ca69659328a3b7252c8ed90eb1251476e3d68a7303c257144ad8a598dfa574477f91db13e657d436c8a58a3b73bfc37e85f70dfe1c1ca3c91db14b3634c35086a32a96065c0cf8a58ab8b252c0f087ad14e662fc4be98d5131215ac5d4898b0f4a10bc4c194d52b8910be7bc8a790b461cfc34f845d10162a6c21786a89ef32bdc7bc58d592fa3bfc5d4898ab1a71b6433298d18c260f549a758bfb17e253ac67cffd0345600e32f9802b17f24a40f0894b0f5a29ccc5f98cd97522572c65c4c922921d92c5fceff317d632623b8dccb18f162c4ae4c6d87de31b2c62c65f1ddd630e03c82d6b17f43ac4ad58bda59662c6018985f8b4a5fb61a3880ea49345245ec4f79a1ae617c0184eff902a4d320f0c95103c2251a2b6c56d017f02fc2dd435b86b616fa0f0c1e112a50d6e3f9835b0ec907860f0894e9dcb094c5f147d9b0f2229213fc3ef188107864a5827f03c225742c58707229e3de213fd7ed12ad07864a889290fb21eb453988150fba295435597ed0a6a251c4a7894b28960a8c4ab8953102a3b9477f8b9b2492130426384ef0b6e16cc2b687e105b209fc37f875f0a46083c0f0427f923e09fc8e8524998de1d7437f891e9dff20545cd85690ada1f8416c8eff249162be104875e9dcb3b9460252498ada15a427789970dfe1d7c3ae820f098216ccc584eff8f4a19c43e2827d1836083c10480c314823bfcc5785be9dcb160461a86fd18d51f66bf687ad14e61f6449c8931126a24dc4a0893d1dca250cc4b92a712751f66bf687d9249262e64f1967913f11f66bf687ad14e61f644e689e3135e26244f8989713d6534c37f875f0eba083c10498aeb163148c0f0c86b003a0fcc45188db08921a440f08624b15f13bcc448d969aa70d1cc2f47d9afda1eb453987d912fe50e4c4b8d532249625e50f989394f2617c854c03115ef2bdc125808121511f66bf6894b0f5a29cc3ec86bf282d55f601585a52eca)) (q (ReplayFast.packedGroup 6 0x50bc9a982cf0712092413e800b2f82545c1f2894b12ba512c4a48c2713a2576c5114c27984e4a7cab0542f804650ba836c4db106a561c07997dd0bba100c066906d0049516e9329673303a00c29d7c1e10f6a4d1441a9265275e330c01884db0f2a1e3411586f9285f5f742279904a75f4994c0e803109b661b43c648d58cda00549d747b583c220d432f80150f161ed4270935311aa1e3c704822b11ee048c7eec249059d235627093530de61e140668079226602aa3dac78d0dca1bcc9a980cd00f202ac2ee961300a61664c78478b906a0a64b8b91108efb1d3c0f09345106a1ed4bbc878b04861df439681f903fe0b3c8c884e128b2160446a477d83c21d3c41a87b51fba1e2cbbc934528b607c40fb94e7308e50bc270877d23224b7caf480f7289625444a48ab1129550be3a781e1268a5de43c587b51fba20d4a2d9847276250bc12195a927b65e36b9b85dcab53464415e84810aa1539e670878f23224b7c8e2801f2bfd516e017840503c252d48c884e128b616049f888d5af665c8c4d8899f13b623544f654b584862c1cc0982ce8f171ed43c586fd2b511e2e3c58581291252d259ac7a1033a2cd2a5ac78b0b025de401784050e9e1ed4a5a93f1833a1a8c36a8d0507c601e49f8991a8f173f743a781e1268a1e2c196991512b91e2ec8e9779005e10147ee874f03c24d143da8a6928b61e2ca73991b12b6239410081432f1a334ac8ed7791fba1d3c0f0934512ba64741969915928e24a49489914b23b0784a2d84e1268a20d4472854f00f2009410f878f04024cfc6698142b237366c484800ab233643c01855ff83a657fac89d90f06a15de63a7991303c25de40f0926528b5645e67f8a87001200c4c82c4032a2d629611781c3039a0b3a9fac02d303a1d427eec74f03c220d43368015314a16642ce803104463f7414b87cb02fa170c0fe87949fbb1d3c0f093450cda62942cc859d0062088c00a87b527ea088c2ce85990cda4d1441a8fdd0f86170c3ca8797147a64640bc824903a604a27eec2230cda1e84c8c8fdd19c2646c3d0900105ae067480d58a58e9e19b400a99050446629414b817d02fe04e408d8a692fbd4fd619693f5322e05f2c52c74f320a078441a866d0f6a4d142a78079323a3414c528a8eb23b078441a866d1fba1cb4c8e8a8f92f226a44d789a5151e24c2c8ec835314b62944a9591b80f2009499f8f86b23300ac01781f9147a0b5c167817900f25e92c82c1e10e9e20d4c8999050061645e13e895d322b256c4a38ed91251644ec8781e0b2231fb44ae590f80fe584ac86c1f10f29642e0048e2a8f6b1d3c0f087b50b3a1664018942f0da24a8ac82c4db28b1516e41a94598bba5cdc2a747b58f6a1d3a472ca690332063cbef47b58cbe153c03c86f30c26552c2a6474f83c21eb43da87af23ba24a448281e10f5a1ebc8ee8929052a20e41e3859d0b32160400a90cf316a252c3a7945909de2394a2d474fb20a1d3cc8581f129460e44066901cb2170e2c1c480cd03e607b480e86a28e9f0d4c3a78d4b07116416554831308ae1b6c987566f853259bac20c82b14a91ed6b8687b4ab9720ac9a6503f802a05fa524d9011492184a3dad6e503c263ecb3d81e1207e20e4a6a91d307b6465422e84e70bba175cc8280cd0f6a64040125195a3a629a4ae591950aa140fe0f098fb2cf60784c7d95d7207e1e84c20854d12ba11044ad95f512a6255c4aa85eb0d5e1a32c84c1212bfd6106c2083512946641e36e8a46b083535453498412c82474c0058be900f24074bd28f56a07f0784c7d903f2cf549be9378980af9f5f3c486503fa4c2558c2a780790a9a29a4aeb81e10016116422997dd09ce6404067903eb20b474c5349903a4c2002ac80c61703a6184ab3dd67b12b963fe3559056b03b63f403f8a69303963f6015802d2ec963ee41587e10fba348c1888a53090a2a042ee9669019d63e6a6993f7a7ee2752c7bc9f30d7e276a958c939128625049588936b1eb008400f86fab1e707f435458f18496020401898ef807253e49ed58ed853220dc33687c4a7b74f6c16a58eb8f2e1e340f9822eb1d326bc4a089d9124a43d44ce58e78faa1f4ca0486b528716396111817cb1c704a454458e180820192c6ccb8f125162f621e843b090613a2c1fc967134625f4c1f8934b173222408558b58cce0a5c54658abad4a260ac22c9c3139226447ce89c6a817502c4d556a5938e279c5f68996ac431f942448a52a883510449e557d92a225543568956a9f302a402b43cf8c261f941e78a52a7f3047430a412b83a204aa9d6c1f302f94cfe0ea832aa2ef07545415055890e0f8a52aca550fb93deec0895c105a934b6696981083c3078482a88370f5a29ccabe89531ef653e44a74f7b92a6252c4a7905503c22dd43d68a7312b6631c41b93ad0cd63dec8bb87c49ef71e842b5895d17521bf470b822b27f20084b108f7aa0ab07843d68a73267e41543d28821067e203caa7880d0b461d2c0f990d91296253cb52895b22ef15ac8bb56a590420cfc1c4838f060a034286cc8211a45415682a933f2d4a534cb879467242a4362b52c1e10f5a29ccb3bc82d1a45570e50f8af7316152fe4ae967712a54366c5c905583c21eb453990551a620c0408c8121297e197c41b960d21b25ef4c6d80810dca184c1e7800aa1b3048408c9739318a) (q (ReplayFast.packedGroup 6 0x59dca4294d52a2e002cac391af0aa201e41ef865919c6334c16c98e712b50f7eb3b86f1149e31641ef8d0b19a60b3c0c98025091212a42528ec09a175584685559d932226645ed8996a35f00bc3d384af1a62113c255865b26a646bc760558783c21e9c3268d5eaaff339c4ad5485879e07842a6854f00fe55fc0189485149e2a4aa42c8e52cee1e9cbee83ab06064774a4282cf0c9a574c3789518aaff0f3c53491d3148e0c0c664800aaac30b64c73555b9d22265aa8bc02f005a5f042a643cf83c20f3ca6a98d4a9cf26c44cf8943124e43d44ed54d594d21cec8e99788a98f6074a3dd10d00610f3e0f087a728f60f3c32c91dd296b0fecaec51dd8c8e19040fe874c879f0f3c200906d875615321e7d1dd079e51eca6981e10f4e1e8c2a78239048601fc018906d290b1e9c32d813d0c8d51ee53481e1303a474c0059433ae06366a98cc3fb263150be38089a89d5f3abc4e7541d8c8604fc07797a8a7eb1e9c7608e5f01de57ea836d06d28164fd44d587011361502e4c18d5519854fd6ace87012fc941b6a05906d2fc947760f087a723ba63529c8cbdb12a947763d18a4714fe1b843f2506d929e2edc4a44f7b8c8e28f432048d98802236400543cf83c219343d383cf108629a43e291dd005a00bc6718f7b07fa41b45b288d901d21cecc6b829aa3bb078432687a7079e210c3e291dd05364d2e1218a92a5371934bdc98d6a3bb29a40f0864d0f4e153c03f8031027a49842a686471fbb0eac0054f7b83c214b45624f578012558a1e7c1e10c9a1e9c1e78d5f8a9a34c625784ab0c81338e32184b30c8d2d7e7ee934b0c250f3e0f083cf0c9a24162a7807915d663423d7c3d514a50f3e0f0864d0f4e29a42a7807915d6185430983cf2a3a589432343c794f2135c2eb41e183c205142cd83c720ce0d1c3d29039103e202c53c84af095250ca3a7d5e1132914360118a4682df0924bf582cf05ae0734a0e414583c21eb43a781450f5e47744948839052a5124482414583c21d3c0a2816f0cd6586c2cc929a82df07840a288390e9e14acb82816f048634c4180829528923dec13a416f83c2051441c8d230e9e05bcb3d833b067a20e42959449298e0cec19e850c82df0514b3b967b03c2051441c874f0a565c1433287c300261e840b785990b3a46a426e85cb26a60e3416781ed006105be29588390cca1f0c3d09705310e4d4c2a78fdd059e01e41e588f7004a56b47ab414583c21d3c2958145106a19ac2718b5f02de4cbc2cc963496bf338c2ce878b815e177a0b7c78b03c21d3c29581450cd620d43e187a10f964d142718b5f1abe16642ce91a92eb219ac0b780310f2a1e5c0fc901b267e0b3a5afc8351abe16642ce8b5f0de601e480280a705a11e2e0f0874f028a19ac41a84e30f16357c2ce8ce3a15664341a8478b83c21d3c29581450cd620d43e584e319c6357c2cc91a92eb219ac0b780310e5a1e520a2c1e1028a1e2cb3d882b25ef0c343f0478b828a4bdc3c5874f03c2572c9c895c527ea464437b9909039247129fac74f028a4bdc3c5939112ba1204bb753918cca4fd23c5c1e130824e443c5942f23221bec00f98a92bfd50be22b966921560d440fb86a8a72353543c586dd25be067434e966906a14bde97b8145272252d4186967aa7234bdc0a281e10e9e14ac33295cb27224fd4a1784dd07aa516e009843ea85f090c8c8947b0ded4fd630a8613023204841ea98daa7e317ac3475391a9aa590297bc145048607843a7852b0ce20a5c3e591db105659ea3c5d4a32b9a0d442ce8a468efb114c24441458efa051419681e12b96256c4ae8f5b322607fc0fb94a30d521aac80e845f00f25e643bfd2f727b505160a2877d8e9e0784b3d852b10561f841888a5309ba3fa20a2c1e10e9e14ac33295cb2722004cbac8145005e46a42e48a690ef905169c881e12b961d3c332878b028a643c018859914d21dfa3c5c78b03c14e463a7866527224fc4125808131dd4fc6015802f27e2002c09c811329ad4fc61e599012e1a5f729d7c9392c7e27729c8c74f03c2572c332878b321e00c42cc8a6920da4e4408995c5232a185c66983d52c0a00929c8cc9120d94656ae2933ea0db55fc50a478b99c600c42cc878a99c71674c0e477d99c609240cc82cf05ae1df403c933f0c292cde1258b3699c755fc715478b88ba46523bfc78b19c63f741e583d50c221dfc0054fdd8c2e38ac47b8fdc99c7184c30a83cb11ee556a3c5c78b0c2e184cae297a48f170f2c1ea8a4f00161df430a877fac0a1bda3bec8f731865e923a7c1e10f5a1d3c3be87af23ba24a49c889048efb07843a7877d0efe090c6988301052a09d467180152b820b54c08866d0f15338e1808d3102320484ae097bd0aa6552cc62477f8efa1d3c0f09345106a1dfc19e833b275e23544ad803124ca252c671872b30da41b494f53af83c220d432f80310b32059494fc4db0b321e543dac3730bb91dfe3a781e1268a1df43bf87b511aa63a44a5929f0e5a338a94fc74f0efa1dfc3da81e111aa00bc9a2894b31d210149f88ce3929252144a84cdd986a274a3dac22503c220d432f87b5165e07e49a98501059e03343d086f319c61f0a3bfc1e10efe49949fa81650061330eab089d2984f3374379477f8e9e07849a2877d106a1ed446a93af28b649945348cc3006241b43bf901b322e) (ReplayFast.packedGroup 6 0x57fc59b541daf36255296fc249006229e43a2941ca3db04f47154e07868a4d6a631d4f9024e0af470385a303c21e9c01887450c864d2c09e8c629c0f049c15e85a303c21e9c0188c9b8e8a002c1fd8640857b53e409381e10f4e57ec53482bd0cb6193432c9635001200c4bcb87431642521463588130f7a1bc41968e0703c2049c3a18249193603a407581151d824b7c25284ab0911381ea6998e927ea502c4a891ed12f224547038930a3db1f447ce91ecac6b07843268a6903c2049cafd803103c2002c9408a12abf70d1497a42bdabf600c40f087a7024e1d0c4098ce301d234c412496350aa201e415e91d6ac6b57ec01881e10f4e049c3a18ce302762d94a7c8c638a5a318aafdc12703c21e9c00595fb153a4bd401855fb8e860ffc32054f9824e419c0f0859b103e42565908a789abf349cbe94cdf950246d23bfc1f5166d049e02b877f0b3a078409386530582337c05b807f00561e9c6af872717d242526afc1e10582049c3bf802b00ae167403f80b70ca6337c6af87a724c250ce01596729abf20dc32987a70012050432383fb0a5a2c723bfc1e10f4e015c093865316020b0441b85ad16025e9c399822516ee33842e58500824f015c09382c1016e01fcafd8be914361dfc005824b007253e4683477fabf6117c6be81278582049c89e805703c2357ca19864d0efe58d4a428030ac6b078402b82c1024e44f46af94330c9a1dfc018913d0c9a1dfc32d87a729cd50ce3d38b010b59357e0f0913d0f4e16646af864d0efe00c26afc599153a50cc2cc96352f4d049e160967703c2576c0f08d5f0cb6015c3d381270b5a53b4a73c1412f39049e0f08d5f0cb619349a581270de2196416080570b3200c419d951929ce002c2009779166d539e16081e10f4e015c2cc803110724d2c6af864d0de203cc32c865b0b025bbc1d5855300f2009424485c30f8e09f49fa8cc317ea539ab77c33b2ef20eb48bbc54b08a650626afc1e12bb607843d3805716022a7401895ff166e586c7bd82c1001616b41d588391abe0e342e387c29abf07843d397010aa50b0602b858103c21e9c16086531602357c1248b83006202dc8bb941cac8f529c2914d5f83c20b049a597cd00ae357c03f970d0016591c0f0805705821e9c32985810c8245de37e97089abf1e9c3298b01006216b4399961b106a58343ca4b01896212d432042c183c2576c0f087a722ee578c6af82c1005601fc0058b010e9a5bbcb239092ac7f529429142c183c2015c3d395e30f46002c2d6882b0fc2294c16084530aa545de0f095db03c24d2c6af80572c7e1934bc4877f2ede00c23bfd10d0e7a0674354854b08be45dc3bf578980ae0784b1f864d26961604494895b29a6285c6b4898aaef307d40fc8ec0ac7f58fc6af80570b5a5bbc0f0934b00ae5dbe03f970d2edb002cb8bc45f1af95c3605b97b6addf58fc6af805703c21e9c8ee94ed1abe015c018807f016e591cb39ca4f2cd3633c16b5647875635f2b1fc1e11abe015c3d3859d153a5e9cafd96358e7a06743548b372bcd586e0f981ef0c8558362e185c90f8557fe0fa81f90c8557eeaee80569abf015c0f087a7005e5e7425884b50c82196c1bcd23b0f45015e0f087a700ae0de43298d5ea7eb4fd449e542f822a27ea9fac9ab13aa248487a8998a32b50bc4d5437983c2015c1bc8d2531f61e9c8ca864d0de203cc50995d8a5370414489519583c2015c3d38d5e9a172e6c4d8405786f207843d380570ca6342c5c199189a17078402b86531a1529fe0cb86d70d45015e1bc81e100ae29fc004919510722ba4afd864d0cb210049fa80312f425834095929aa7eb0924004800500560cf43a693f4abf71e9c8ee87c30a5610028caca7f0492002402b81e1232a196420095fb25365e84015807f0e9a0b540778ec0a537092407480eb25363b02afdc2d903c246541bc98fb00ae1934bb6519594fe092402b81e10f4e4654afd97a1005601fc3a682d501de190aafdc24901d203ac321929b9fba0b3a8cac1e10f4e0de453f800900ae477420098fb2aa60de42958009000a63ec0f0929b232a185430997a5082e029c2ec555ba386556a53fc37931f6078402b8a69001657ec32d864d2696049c3788a7f2ac2153c03f82cb00625f742a681d70756591a53fca7f2ac157ee0f08d0b8f4e29a468555e984b224a2af0c7e91ad13a2674489daabb7092454954c78dfa531aac3d47112a1531e19699108a1b1afc4a84057ab0e0784a63864d06f263ec286805714d25c0c005845f1a7d015e523801f03c24d2c02b54c786f263ec0f087a70a1a291c9a5801f298e015ec7e800b00ae5bbaa63ca9d14d2531c00586dd08be00c439e8d3e87e30fc451c4d278042349a1bcc379065a57364ae95a9aa261fbaa42c45d2909561e124956195260782a6ac5e50e021a32a42c73b15354c7e0c982d4a3330ffc1d64a9d9ef62c7c54e86429fbb07fc3a64cd38e02426a1e7c5e50d190de61e797cd14d2078432987a71fba00b4017873119c62d9432083ff094a002c1248d9b027603bc66982d700f2466441b879506f21f128ccc3e50ca6629465386f3235e26c44cf919913b546be4a59213129d3f760f086530f4e3f745c196489fbb29a40f086530f4e342e2a6854f00fe3f747bd4c5987fa4c7a509c3ff14250f7e4168ae8879f0f3c0f087a714d2)))) (q (q (ReplayFast.packedGroup 6 0x303c87490af1d6a34dc6b18a5f001610bc3a287a524ea1eec9ad81fb1d820eac2a95275a50e154a87ec5bb0b7203046cb50af8b022bbc87e8c7f215d43f65778815215f251c4ab94d329ca5a9461195fd1255303e6078511085e4d2c2d285a3085e2bbc3d290fd04960204018803927b61d141a28049101a3ff485750fd885e576c2d287a514be0d149ad800b0f764a1c86bcf350a31401e3d2865b0f8a1ff40188f79827a4be261fc72f1515303e217934b26c91ffeb7798b089cb401cc5e442f89ca20544ad842f1dbe1e9461f926124ea43f44a9442f8ffe30fc3d2842f0a5214441d796108fff30fc272881d103e2bbc3d290d729fe3de440087ff181e29e2942c5a30e7e303a86bcc3f0f4a10bc86b527595ee287ca8650d7a1ae30fc272881d15de43f44ee89d1275e090c14b9208a1fb139440e881f2ff1435e272881d103e255c7a4c94f1292254448684c90d7e31ba61fc4e5102a256c272881d15de1e9461f8edf1e92435c4bf8d41130a5d844af50d7987e3b7cac34f498a525e5c02a84e5103a207c57787a500264a14bb34c3f95de251c00a979700aa139440e8aef0f4a561c61f8f4924ea204c87e916721ae1e8a87ed7970f4a2bbc2728055002a561c7a49275102600540b2805521fa4eb293ad2d924ea43f63df95250a9d3d2661f84e5103e2074bcb805515de1e9449496c70f463d243a0873f0062435e2a7807300fa407487e824c9e935ecc7a44c3f89ca207c40e801515de1e94c5a8d592d8e30fc86b84052f4d30fe61f8d591c4210144b2800aad8f255c4a996c712a9561e272881d2b0d4eb60188a3d275949d67108349163e49d2bcbcaef128e139440f894f09ca20744ab8aef102a1604ae18edf24f5570e4a3958712b554067918552a4f7030c721cb3f129135062948b0c958335044ad44e595821e94ae184e495831e942728aef15823714405874130512b063d284e50b46169493d859b15de1e9472185a501a631fca8083232da60054272880906922b040fb81f10f461a8c3549797203a152c01a80aa958331fc4ad8aef128e2b04ac3d58720795b6e30189509c871e9427295c309ca1e94b6d87a515de5404bdb8055158213944048e430a520a6c3e357b785361f12721cc7f1252256c14d87c50cee5fc472197b38d565ea68318944aa0313943d296db09ca1e946ac8c7f1582540429487c300aa202428885151a8e54c2a80caef1c4213943d28d59080a5404bd3c9652b2d540627295012c2e3f42a80c7a51ab22bbc2d28809069207dc64e92cb92123bc673a800a95831e942728b530b4a4b2ca8084e516a6166c9bc87a50e5220349658bc515de2b040fb81f11de25dbe355953f928e256c81ed1d91289327679186a889cb1e9481e84e50f4a62c427280310b4a3714a9f8fd095831e94545880d0b4a0d22272caef193a2b045e293790f4a323c39b98b303e2630432f895b00561e8c27286ab20363174b448035009e468c3e944e5b1821e4c07984e50a3211f4b2257018d564ec264ecbe70b36547a560c02b0f4a2b044068b1f03e20d1457787a50f46327429487c30f8e1454338826505353276b808aef18fe5dbc64e979b92ae2554addc6ff12a52b063d297012e125e6c2948ac12b761f0abcdc02b0dfa07fc51e81f303f25c0420280150f4a1e8cb84880f15de3274bb782430492002cbcd86f112a25e9c0798511075a1f042a58175265a0b4abd3d70929a6512c00a817901ee04a400f804f0a320ebc303579b8cce0f44c808cccaedf5c2400a87a52f2e534c378976f052e2fbc0ba80f304d21462bcbc667316a4e2c1265789a29a0b4abb7c94512b62bbc61157099d721f84807914d0a315c063d287a3006a00dcb4456d38a5219c43e15689ada61462ad9d5c720c532764ad895712aa1abc64e95b295df208457796892ddf168c590568990422bbca12966fadde00c2a12c34126b52b063328ac095df5bbc41087a515de00c481ec5a302ca202a577c7a510425bbc577903d0f46092463f80ed048a0014b80834120ce2034b3781f32e1a5c243e18529284a185430b95c52d125d42b86d133009d40f6c5d80310b4649f2577c7a50f4640f401b90290f4a2084b77903d0f4600dc577824b18fe00d461f97010062153c2cd966f2e121f0c294942527c238aab84c5192fe24ef637880f295df62ec01885a315dd40f6be187a52dde208481e96ef277a0a6487480312cdf0a6441087a5068259bc110880f071e029c6c453bd8f4a1e8cb8096ef104200c41a0800b20ce20340f99709277a2b8412690d9284a0f44715542592ae2544a6994251232247448f925112255096b868c1128495c364ee8e6b12714ef633b97f10a32144489987c127795c261e49266ae035bbc41087a5259662dab77c8210b4a0d0c6e25677848e2a4ab39c73d22d558d62008f7aa9f320ac3e152879a620eac7bd5039877e3572799c6ab0c26534a689c73d0d510af609382bd14bb01fc79942bd824e07843d382bd103a4a1c68942bd857a049c0f087a710420cfc81c935b14b953964c4899d17da2732631c009006210043a28d82857b049c15e81e118c6196432d864d0b461604a7c8031068a2bdc9ad88152696255cc74940b29ca268c4bc8bed13195396a698ce729ca3e74aad9485922604144974c63824e0af42d181e10f4e4b7c6318031068a) (ReplayFast.packedGroup 6 0x11042d881a509f614d497794b7285a279c49d898326f63e2483188930d8a5bfa977d4b7285a5ee42f58893287a4bbc35d86bd28520a0cb7f574dac462bbcb08854f00fe1534411945909c2136c23197c1068a5d32a2cc82328b15ee64c089df2bfa24e2bdbc42f12b15ece114811b02fd2fee25c8bfaa1a352c44f1899d13d626244a089730bd60fbc5a486270e2a4342bd3d76700155e5e00a8178aef327745c889d099bb33744cb5525a85a2e3ca134aef95de10bca924aef834a10bcb08808f2c46153c2a6807915de3c8cab197b10de65d9e08b8614aa4b5494577576595d600943f281d10c295d8640d8cacae235c44018574f93c626744f58973128226241f785eb2e373e5c8688626ac47588c217859b2a4a46fa868c71321a15c4639b8825044a6302b11d611034a10bc04797112c46200c3fc87a12c22166c2d18e270f1a1bcc03c9689981e5a22b11d6110ede588c77f57119dfe395c8da971107a2640ab88c3af2c22587e3b7961ead8f59b40054c0f80f202a4607566d849200c40cc8a79059d58460d296e4a9ff53fc4c455e792720b9c4f1558b9a6a44e4a228d629cab206c72a553da89618044e889d51476274a92bc7d314cf27644a090531249069653381a50b36153c50f91d3199e02cc2008d51963e44ba0d2d25714ce06946a88ccf23a61ce43d48a1f1fa21004bf886409aa3299c52d87390f52168c2d2953d1aa2100472f97f1006a146292bca67034a495cb0b8fd1199d495e5338739034a1ea421785a30b4a297c92b952f2bce3d22a97c7392a5e117c200912f163e07d4885877b0d4554be6898d5b03ee442a92bc5a30b4a297c0d2842f24ae1ea4b8d8f7a94cf06943d4952f14ce5844ac5966d22425b1aac5c7a90e5e562c40556c78a9a5ab66988c7d0c265714524566d94ce54bc3d4842f0a9a46fc6988c7cac2354bc0d287a92c2244842a684411e463f4440788131046209cb63558b904a38e43d4881324ea2a7271cc7a92d592826504800a94cf299cbf887a90f461944325952f034a10bc27d85350a9a153c01b8fd105c61464288881300e61bf4b36800b08a600940d585330b6244846b2804f02421864355958b1c725c443e991d9193202744c289771e7e3bdab88c38512b559b600480ed0c1a120430c50d58a9a00bc0158c7d05c5299ea9781a50f52299c39790d510161dec0798fd0a5331ea43a292f510160d044234a67aa5e06942a6854f08823c8cb08912114ce4a64413966d2d8f1bf4986d4d3213653bc64c8a912619426e4f889eb21362762b36c7a91fa2204ab08d52f0a9a3c8c57752998f525bbc94c880eabcf4a1c3209645074e471aac3c825284956063d4874522d554f63d48eff07a23d22a97c42f0b36069477f9525a9d254caa86d66d12cd29eead78a7aa9cb499c9deca1720c6257a933c9732a7a262292bd5bd074e0eac75141a58f52069439793bd24ce202c411842f24ad4f3e5098030a77b1ea42d285a30b36499c0d28031085e323c92bc77b24ad0b2e1d685530c6e0b2c10041a58f52069493087a90f46090c12595630a9e4eb6c488518834b1ea40d287a3049610bc2cd85a50b46318c00583d1237d06962d19267085e19f477f952f0349499e3d49267275e4eb4b0b53af87a257629d6d2670f52168c2d28c8ca50b43a42a652679dfe57ec2a7854d00fe00c4874c7a91a61293693099010f465f74526509385e2096a807c13d2795401e9a982ce9dff166c577c42f237d28764c989c3279e246a427c9c71816265a3dbc93520a62462217c7a50f6e14a42178659109e1ce452d86410c860fec078963c909f1edc427852924ce53a428a484f8f6e14a421795db109e29a4ac08510909f213c21795db0f4a1edc29486590b4616940188c9b010223669f085108f6f10bc57787b70e72213c50e85a30b4a2364018951d2ef237ac64e4a1d8e721e94667927523a610048978641293e07ec84948d98f6e213c2178a5b0f4a168c2d28c630a32591401a95e6909f10bc52d87a524c22bdc12592850016297cbb247b7885e2bbc3d2884f0f6e19343d18a1d1dfe0f447a492750a9e5474b1a80370c8e00ac46c923a9e93168c2d296349dff185c13180ed0a323b0601a824c943b1e9421787a30c9a576c77f934b0496002c1e886170c2638ac0ac85192162571402747b7885e1e9450e87b72c2e213c3db8f49085e168c2d2951d1d813d263de80f3201e1bc2760c7a51ef53236a8e8f7a943b2074329872f14391ede3db85108fff04f432247b78ffe213c21787a50f7e1f04b778a1d0e8a00c42d287b6943b5bbc405880d0b4a2a723ffca1d0a2210bcafd884f0f4a1efc3ff4a1d909e28742884c0fa7b6297a50ec5a50b4610bc3d287bf2e9e3234018484f885e1e94607884f0c9a0f443d193e1006e002c0788ce32a3a191a427cc0f085e42bc8748aef0f4a3c8c6be884f0a9a168c50e87c518fe4ef250ed0af200e160440a895729ca3d244a3484f981e3c8c21790af1d82576cab18a1d2a3a213a760c7a50f8e1f2440a93bc909f10bc3d28a5f0e8a0d1442787bb0c81303e21790af0f4a303c760864d3202184c3e288150a321bdc2409644a5f30eac3204ec1885e42bc7608c0f0f4a15347e8844110261bf44ab89512136255293ac7432e2142be3d2881d1bc13b06288842f0b46169480387a518c6)) (q (ReplayFast.packedGroup 6 0x13a401845138bca613c6e444e9834a13a428982471cea012c92b83af07a64f8403b80251daa534ca284ed5b016404c99545138a264e1ca6981a509d2169476a83c929d24f840059139048a09e492b80f72db53b569c394d30de213a428985110a3259142208ed512ae254c69089549dab069421787a921ae1e8c6a1824504ce09a40f781f50016326c0eb84531da94e1e27485130b4a3ae43fc93872b164f829c3c1a509d23ae43fc85130a325914220858112a225549c38944a8330eac6b853878bca10243d182670fca1aac3008695030e13ec3d18239048a002c3cf8393129e45ac1e18bd1118145ae23b84710b71435e32e916a946f512c4f589f1139a435c2638a36a2f3568c4f14c8187f60eb2274c51309d245e41d793e1006e320292bca5b289532064a8957d0c02296c6405179834a001c2d184090a32591401a846308d2120472a8a5b289613ecb178a37a9a653743cf8399078623044628a372b5e53bca86857110ce0ba417b892a946f510c4ec8a371281395672a8c51993e1f92274c5130b4a069427483af079253a49f0800b0a2a358c89c84191962527c3f2944b29b913a62d181a5206213a4289842f0a32451cb2280a91962110423183ab0fca0024a698c51289619d412687a30ff2201c8bc82212e1945e64a9943d1e4d19d633a917898a31ea4628503180420f4c8a345138b4a168c0188513048640c41a28535228b296c83450d793e2278c4ec86ff1bcd41a6a25895b181f254484289548a2740c41a2851320d2435c3fc914526a6303c0408a60a28b069401083d3228e0204aa98a60a1af41a428990d72bc6303e0d285a30b4a4d4cb36800b0792512c81894d3068a102428c91470076029403c8c0f0aa6506411c8441030207b41c3827d0d2a27744e389d313d64a3449d8f6f04ba06ec8a250d7a1ae06928bbc93b127a339c4a050d787a600849c35069885e144c81894d3068a0694423880d0f4241a486b96892001435e0408079004a063c16781cd040204b48a383af2a7941a601083d3200202048a34513a0620d142d285a3034a10bc3d48cf7108e45dc289846326a6435a289c84729a6008c1e990692f42002c1258081166e4f6c0fa81ed05b20df48f98513127624dc2f292568a2736940fa94d31a86144c01d825b0f36495a8bbc3c907f619241d681f522ed40c681881a50fba22d43f287f914a60c441e99387abc6451a8f9c65d02ed40c63788cb123e6090c8188eb8a40b0044780c94f1e02251a8f9c5a50b4606944498a4708c6294c86bd1b52d8d291e1e9848121ad224e00383c9228d16de1a0874110210c4e80e969a834b16dc189854f143e474c2a68457034a1ca4b5494e32c461b44b5841a5862616dc44991d30a9e06948f99205148e0154b7f8a47062616dc2a6845723a6287c2a782e3295e1d049c354afaad20c4a9c3d6b1203a184403b938726ad291e18985b70a9a115c52396410dba55ea902d1f3062616dc44991d30a9e0694a578055240a5bfe68b807d0dba5e9a902c313143e5af444985b70a9a52bc2a791f322420c4c50f845723a6256c27396b10d5640749028db0a95f16dc1898a1f0a9e2bdc53e51f38626224c50f85b70a9a115c27391d30a9e0694a57802b1a2e01f48f981ab0016035c0ca96ff049e356412281150fee03d4a0d89530d4604b40a486ab12a2178c301920b164e042424e888910961c2c4ab4b29933a2ca44ec56ff8b6e585c9b255a393be24e44b5969113a152be2db96230626287c85448938b6e0c4c0d2842f11261ca404796a92b461b44b9c8eef1a1252bc7425651a26a5942b54d1d30a9a153c22b80731a0a5952ad1c8932b4616dcb11d61705c558463688def0c29568e18985b70e52538e53f8a46a8b30484731542d80fa15529c7d0630d561a848e9854f08ae595299ed82910214bbe37097849267212c7ca45b78b6e10bc2cd81a50b4a168c499808f2e21259635586a48b6f10bc189859b12661ca40d285b712ca297a577cf2307ba1a942418aee92cb27844cd83ef237e0ebc4f0899b011e259420784b90f223bfe0f686a292cb1aac368928d13ad16de4a3859b085e0c4c2d289330ede16dc4ad8965098640f4355971f0016012ca994965834a0c4c2d18eff075e10140b089651c5f1aac6b3c95319bb4a344a845b79dfe0ebc18985a30b3624cc0d2842f011e1dbc2d2858109f6130c66e8e2f006219fc29a81d90b6e25dc4c8892f12c236c46548d67175615bc0de886b10ae228c4418efd00da597a2dbc7290a6a251c6d892ef0d560fbc20784b929621e449c787cf0b6e080c6d38364a5df259c49a98352b462eac141847319e606f477b4e2f933a26244b9894107de0a0c16d973c99bb14d44c08995138a24e44f1896b2bce33746548bab1ee638bc0de8ba310fa5f2c51c4cdd9b62278a577c1ed0f2124ce2cd8893885e46fc0d283af2d511e2629994c089872bdc52f431395de224c41396230a9a153c0d2842f2c22023c3b489330f121cd4b2c84c323e60b8c270877900e60d0c012838d06264d923c4c8270a9a1e24408929f18f924ce4138932912710bc4ac962315de15342209121034a5d3402a88932dca208ca2c84e109b631f475a8789004a1bf4c6e944b29c64cf45488cdd13b9224eb118aef0a9a153c449945909b631f45f84893ac462bbc890974d0a9a) (q (ReplayFast.packedGroup 6 0x516409581a5085e19d452f88618016064412294988627008400f8d3f0df6117cb5341af94be0b2428c96450256115c22f81af0b4a168c0d2842f0e8233343fc880710c23b14024831300493b1628c803b228e453400580a52cb61aac72a829f07162564b178da51e4e24a4831909312bd3956334937090c3333440387f902561d0430382c90a325914a0c928308ae117c0d281af0b4a168c217867510c2066402482211b1200941c681d52d353336095874105921464b22845f035e16942d187a3006a002cb2d86ab150724a4bd4895a94c3278c49c906312d52306144892890c3146479591471182002a303c12b034a1ea443086071cea5652303ca5f059216943034a47ac5e27f449489451d8a256a460c01f1506596a430c45f1901181e09587390f52069421785110a32296c5239645006a117c005938701e2350a164c5a50b4642a409541af825610bc28c84c32c8a115c0d78eb51442602a0d7d277033325644a2892910c2251a095c1a50256166c292854f0a9a066463e802d09ae5b3c2eb4199825660540d2413993ea5bac3e9412b834a04e41eb81990256181c16483d3035e0ebca2594d30a9a1104af742c9834a0f5c1e981af0de203cc0f2c54d21d231f20d7d4e90a9e1534b0588c08273181c0958199035e04e475a81a503ca0154524854c83cb1ea472a8d591902565a09cc1e5085e06bca69812b034a181c0cc854d0a9e39d41718fd10a321104941802d0272459c40887a1108e0b24a7782d914c24a2433a4a618526513413981112f690b264f589f11a42278a0f2c7a9035e534c0958607033210bc2a6854f1fa214642208cc5101e204c3d188470dfa099413383870406426c3af89e72e9227520d7c607049e04ac0cc842f0a9e5d84171854d1cea43542208ccd02721e84a49925712a22554abe8a610c061a5407b8181035e0524a0d93472f6a404a0d7c69503ca036c0d7895302121c4c1644ccd8a9a110428c8fd10f52204ca4987a30dfa099c3f286ab14c325441e789548c0f069430383d72d75213693389408ffb193cc80460783324d9209cd1670166204a095c199027204ac0d283d70c0e29a4121854d0a9e146403f8a6100460c2442f87fd109929864fd84812fbe08d608c861882735edc09581990272333437881a507a6464412195632f6229340c98115059e075c8c9833f14c208d2666c12b034a04e41e983c9075e066445a854d2ac61aac23184af0956527c6b3485f868a3e1a09cc85f0de210bc0cc812b142a0694121854d0a9e39d4941807f0272008c1848a4d2f82002c2318193022a12ac8c981d70cea29860af96a0949b239485b41398a9e01fc2a692830a32069473a8243085e27ec227989d0cea5f7c01881390222239407a485f885e066409581a50486495c12784090a9e5d8418688b50a32153403f937d0d5661340e481d3007606ac1679347068a0524be089511de2180c06b8109111e217c9024a158486296a24ac743006104ae0cc812b034a0f5c24a47fd805e06941eb8a153202045c0c982490cd2506a303c1a507ae1ea43278a4c892b153c53493ac825706642a780790a9a29a48a383af2ac65ec463e96590326092401784ab293e1254a69812b2d4204b4a9e412ba9a6092492b941b01ee04ac30382cf067e63e224ac1a514d2153c03c91472ac6092492b83af2062294c3f286ab28a10666bdb81a5092a0f5c28c81990ffa2984b2284411caa25544ad89570d5e514a530c4950332090c52d87fd034a0f5c73a8eb50a3216942d18031068a29842a582d105ae09c4543861894c325544ad895719ce0b64b36800b1bf20f9460e89528ffb06941eb9492833312540d283d70a323cac2a984410ffa39540cc8a61127627ac4b6823b05ce0a247b74a61999a298476a89f1127a0b9c4b74ed59a421abc4ad4a61abce25aa0ccc495034a0f5c28c8f2b0aa6297c3fe8e55283210bc1a28a610332092c9ed82d9199b2554abf895683330f5c55181ed0332063c28c9147229a002c0528387199a19a414f4a61885e211c0d283d70a323cac1a28aa303f2203453080a9200139563d4864f2d591ff624a81a507ae146479585530b464f743fc87fd1caa320c2314e558dda3952523c64f0c2e4b8c0748a468ffb255c4aa849527ba1fe4af18495034a0f5c28c8f2b0aa611042d293dd0ffa1fe49308a4710022a8c0c0914d0fca1aacadd86929d7327f4334817d1a6b00347804aa3966e3ae2523c64f25c647b49a848c1b01632c437a8c5d1da91256bdb85a50b46125401844e99fc62a8c8414495834a13a4401849511820f2472b85531a6a565251bd1912cd9230624a842f034a13a43fe8a470e8a169475a80d103e6202437e85350a322304b22844125065064986867505260e3a460c24320d1125627481f90e8a06943fe8a4710121bf420484fb0a6a230459b8494918313a43a2944b034a1ff452386fd0b4a168c20484fb0a6a23041d783c907a6002c24a966d05b24d4ca698601281e45dc4e9968b13a923062748745034a1ff452386fd081213ec29a943d092b512c51b94dd08ee45e43118395078623044699443092a420aa21d4d30d1a5a1c84d543d89d207e44048eb98a323cacbc44a479d721f743f08a4703aa1bd25c0c7a917014e1e3d490d6946f534c3e88973128208ec51b532b8fa22faa274c5a50b46) (ReplayFast.packedGroup 6 0x12ac0058439004a464406b81150326004c0d5822903ae0524261c6ab12b625544a889532e921a5438a818923865f1c450442b8a9e01fc53b854f00fe090c0d28e750a9a04ac40987a90062293421591910026137cc4e84388857090c4728a4d04462ec4bda9190835f1534412965918fa13645b4878d04561be20ccc1a5033206ba10dc12b104a086a136c7a90c8106be9b28139834a04ac2d185a5027200c439b826d1cae06bc1e993e1236a530403b8025043e21846ca441b8caa023a0d7c12b0b46169409c8031034a09b41e993e100ee009410f81af1cae1cdca608427085658043ca426d827239d409c826d0b461694018812b034a198439b8007000a06bc28c80492c8a1bcc231861b0046137c9c6812284db04e473a826c86b3414c486426d8256168c2d2813900621cdc003842f035e09b4ac38825044a023c67084631d4509b62d181390b4a00c40d7812b0ede0c4a0d7c00702561dbc0d28081236a092c1a282d108c6137c24095e51a4d04e62d285a3006206bc09c85a30b4a06941e983c9001628dca7482451cae0f5c095876f085e4f846b1913929824d5c80d8275084e0444af282a0835f297c09c8eb5025606940d786f3187906be09c8eb50b4a03440958519035e20941128341071e09b41c641af827204ac3b78535035e0c4e4a8895512b6251435a950a835f0d141219144827304e40d2819982560f5c1d7961e8273297c2d1812b034a06643308b310c2e5dccc8086ab0a323cac8a6855308c600240918223027220941a0970c82731464217812b0ede06bc09c8db11e4d06be09582231e5600ec217876f034a0d14169829d03ea3ae409c41998256168c0d2842f228e40c428c914d0142154c23183ab035e06644128225068244ca0d7c553088204ac39b876f068a4f6c55187a1030207d4ac2895112b6255435a8694825706bc2cd81a50a9e149409580330a2904ae09581af0b36153422b81a51f3e44842a791d3143e14941ac9815075e0c4c00592db015a356466785db0fee38bcb2a4313862600c21acc1af0b3604ac0d2854f1f3e153422b91d31e564c4a189c02b0e820c4c30341af834a06bc1eb83d306b219d4095841b09862ebc43086fa8987001467e84c28ceb06940d783d708362cec1ac83d3079204ac52586fd182e002c97e8245032a045407a812d0ce9305e0d783590836305cab7812a949706bc1ac841b182e04ac0d283c907a6349459d80311aa6002c97e8055048a007c0ca8115149609cc13c80f52836143c0b184e4982f04ac0d283c907a6305c69283d700562bdc3a0800b2cb6091437d81d326ae153a60bc42f2ec2602c8098a2100160134122827904ea0444150441b86b206940d783d30256168c2d2841b048e012c01887410072152c03b80251b4221860ea81d3182d130e02592773016404c06998991441106e52f812b034a06bc1e483d306b2106c2d285a307ae10bc3a0800b2cb6356412286fb039e07540e983130ff2201c8c6886101a20e34150441ba612002c3fc8d5886b306bc1d781a507ae0d642618b3b0256106cc4b83d322f22ebc3558cdc975f347c2a74b3b834a0f4c1eb812b0f52333c39c8a1f25b62cea1acc4c3083600140d281af07ae0ebc095842f0a9e5d8467e941106b200dc0198a5b0a2a10b45d74b3b963e2a747d18648898706bc1d781a507ae04ac20d8b3b098635326b3c9250d7e24826a6c9571ace254435f895a8987168c2d280310e82130a59dc12b0b46106c2d280310e822bdc2c08005035e0694217927709862564b1783d7075e27f46b386ab0fca03cc16c8baf167610b4666cfbf04b52cee49e8935167624b25d7c29d12b227f46b386ab0fca0b649968a891d89130e0d287a914b600d428a84190856190220dc12b0836349421781a5035e0f5c20d84c307a60f241d7812b199a398c6a9800b25fa007cab5804f07a64bf402a83d7075e45e476a86fd175e04b44ad8d4d1de210b428a4d4d9b223532778c10f02f205ec113829c9dab3a0c355928d126e25a49c789d89cc733340d281af07ae106c26183c9075e04acc49800b00624d843a08e630d45333621781a5035e0f5c20d84c307a60f240958cad0a9e5d84666807f00e6002c02a802514421f94b2a82d9039a07443fb87a301e20a740bb958d1d8b24a4b158944999b106c2a781af098606941e983d7075e04ac66680a31d89333601292ef0105130e0d283d307920f5c09587a9199e1ce450f92db153a3e8c72f441b825606bc1d781a507ae0f2420d8ccd098616942d18a5f0e82002cb2d8e638d5633748bc4ccd885e069409581af0792106c2d285a324ee130c66696bd075e0f5c76a85150792398c51096a69dab4534762c95112a61f94355928c9cc70f241eb83af0a1e10b414e8959006227f4b1780d30016066cb2d86a90d56152c05582d91cc603dc5ad894512a24a34ac74e638c12096449b4ccd835e04ac0d283d70792106c1d78e2f01e52e069468952883716942d187a90e72397c52f800b08362e02164c9d91656278a15dc0f72af106be0d7812b034a287c8e9854d0a9e115c94182c91d6a39d4012860714fa3f440058ccf048a04540ca8055080e398ca0d80f5087204b40b1918d05761bf433ad58912a1181e0158af701050b269b281af859204ac30381af1d6a39d428c964508be115c9419419004a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d47bd86490f465fc458f824726b6397c42383ad0a96114cc0590130d562bac044894f034a15a44a4878387d649223b7ce0d07ca1d144a7914f17da252430389510d232fcc5dd8bc10772446c48646758c9e3dec1a7c3fb27ad00de4ac8957006e0d3c041867512521a444c1982712d91a4627786910bd637244a246919302609c4b5467592f224c4a3a8962806f24a44aa8083069e160401b83e30a06253c4a386750bd6140c2c08e0d07ca0d14afe86750dfe256c9a687f90f46293c1e583ad0882152c2298a53269e0b4c35581810d2119d6afe85810812278c9a687f909de296470684ef03b2498455d83f707263ab400585090102092c50645038106252a1f1d44b03b20f8c4d589c9294a279c49e89d513be3a046da8abf09871d2445243e387c624c449d8935229624b449c8937244638f47cb914f07ea45221f1c3e31352271c4e989dd1d0213bc706987907ea36d445243e387c625445f98bbb129e3a0451743e3934626944d38bbb0dfe58a21a7c959069e1ea401b80830b4a168c2c083e30c9e034c7bd43e387c652944f3893d13aa10ae4b783f18bca37221f1c5810e8a0f8c21783f1127624dc27784278bca52ca1f8c1d9084e274c4b68b9d09de3a0470680ff020e36d45d18a4107e2283a213c1d90856369c213896912fe246c8a78e23245a365c3818e1c884f17945f98e6b25262dc46e443e383b2268c4d4897912622694213874921f90d3e01b83e3069e25621f1c7a90b4a168c32792df1936092c52d434f81061d1401b81d90b020d3c4d589c9294a279c4c2893d13aa58fc6da988905061d241f2982d07c6181c49043e3820a445c2819436869f020c2c083450f521d144068847006e0f8c213842f0ad20d3c4c1893b13a613bc29183e50986247c303c65d0ffd130e14181050422445c0a78503025a5614302434f81061604213834f17762bcc49b434f868a1ea43a2834e885f04ac215c4ef0cba04f429183e50c89109e20489a9126226942f28bbb11362fcc07f8ead1b950f8e01b87a90e8a0d144068847010650c41a7c3af14b6092c124800b07f63204324854b08a607d452982d28257271c4e189351cd6246201bc0830b0204ac01b8a73296e50a4a1390db05b608ec83c94d086272664205963e84db26645c589d4806f168c3d487450256020c2c08037108e203419681fb283e192420083ab0aa6019c426894f14f653943e79554806f00dc3a285a30f521694631958104da1904a8e8e2a84db560404193f5281625443568312806f168c3d485a518c604ac13697f12ace1e8c010824d000e00dc5ef426d8b461ea42d28745025619f409e87a30c9210041d580070aa65d4489c9444825704ac3a296e482575ba4b72812b068a168c1368007166e10040fa864484db168c2d28c63025656041a2880d108e020c6b9800b04da4a1ca8e958d16be588466193f50d560c4e4a58947143a3e74a428bf282570d14041812b108e33dca7f8de92a4904ae09587a90ff24d34339412ba4c235cc09580f3269e1df4b3842cb938a268c602899083cb61144d1412b868a20343ed812b01023432095c345101a1f6c041800b03ca2bac095867300460d3c0e7885f07c6152c16541e5868a01e42a982d3075607d432496e4834b2f8c01d902d015504ae041858115d60094c268487075a034e1f296468107069409580830b36208c8b640838106034c09587292d5255a40d281e5085e04ac069854f0106474c394841b05c62bdc1eb83af005653eca488515062601dc00589512e3e1aac5c042e3805600bc3d48a9d199d07960418af700560b8c069c0830b4616940f280d2843708ac3c741e5825610bc0d2841b006204ac41281a529221ca4112834103ca1e548998519084e1452069ca5f0106034c21781a50256106ca4887290ede086c0f2801f009a3ad428a83d7084e1e3464586ab0542415c6ab421b81a6069421780830256106ca4887290ff2356410d83c90016091c02585152de60c4e6828025043e365210dcd5915ee069428c8e752596591464d941881a7034c52f41e59a0a009410f878e82731e0c77f40d3af6e1694095808301a61dbc09c81e5034a04ac04194911a0a5bb20f2c323148e00ec055854b2d6e1aac0d7cdb112b5066603b8f14827316942d190a9010704ac3b781a5085e106c09c808303320f5c1e981ae833304e40958083104a06940cc8eb5085e106c2a6854f198a079410d8fd10e5e0c4c5548fd48627137c240989d0f2e10e4116801283cb069409588250ed20cfc180807f16864e9c408838d2f82004c39a87792391020e0cc8139085e0694095841b0a9a153c1898c7d005a00bc21594e90a2a10b40f2808306925a02041d4e918fa00b40d283d307ae04ac21787a101060a847ef8d372271020e63e802f005a020c03b836b02224d5a041c0250106046c1148005236510ae2178199034a04e42a6831318fa04ac26c876f07ae59641e98441049e106c15182432ac65ec48c8928524ae035c08a81ab268e052411484c30f210c4e0cc81a50272153c2a6842f0256106c3b78eb508561cdc39a8a7d062510ae0cc81a51d6a04e42a6842f0256106c3b7842b06272924189442b8332069475a81390a9a10bc095841b149204e40cc82430546069475a8e750a9a1104127842f0256106c3b7925708561364a8b844f250a) (ReplayFast.packedGroup 6 0xdc07c858103b204a470684ef006e03e40d2959928960764165c9450f3e08fc80a8952834b206c691412986aa020c29a89a3135252844d589a70dfe3e5c1fa83f3025256644d786af19522e34673868d295a15bc0db886282531bfc4d286ad17e62eec3af8a3b225206d40a588c9042503e607c8129006e1d14ac387a90b4a168c2c080831c1a0f943038f7b22ca193ca69895b29de1f44837975328121a44a1c412981f200dc8b295870106160409440f9806e45940d280832b0e07642c089a3135226ac4b189af01f2102435780830f5216942d1858119523e2c5c690630ade24c44338675118a26942de8bba81f31abc4d1898d2d063e2c07c875c834b140c041803722ca1d14ac387a90682160470683e51b0604a40d28c9b0efe19120d2c5811c1a0f9430384ef05460d5432786f129a603cc0d2944f17d60b2c49d91bd085d0b2e90a82ca834b360c1218a1b01020692165c9c9139a270c48c8b8d19ce2fcc7358bc1309104a609489e72812213a094c12912b615ac8718b8d062504a64e4949d139903e63818f40806f168c04180370e6e03e40f087a53166207432981fb03e22c7432298c1083e2dda07cc129010603e42c085350596106c7069087091e271c4c1896d2efa27aa247c3f309de17ac3cf848f0986144e2b58c728987076489f8972891f25f44b389cd117a505411f91eb0ae6503220dc9a3135252844bc89a712c626bc1708ca923b21af435d8ba308361e7c291823f0815106e43e879d17a2061c73842cb92aa020c2c08037025203e4539881727860b2c277848f0bd628342618dff0835130e4af8dc91259106e70683f509de0764494914f0bd6372420d8968891f24e44b5823b1bfe36aa165c753134626a44bc896312620b2c6ff89a485970a0c16d8bab152e1d2428988a7276903e61658129006e023c041934901f227a44e58987135a27d4875893f091e4a9c4eb40f9810600dc9a482cb0252023c2c0853501f2123c1a282430986512c0ec8e0d12b61a141fa87b7138e260c4e99409229e4ff4810982c8f6f42144bf89c3287247ac87187d522d61e1e17988a48d0b5a3cbbc44c3935252844d790851349123e2d285a32ee6637451b98da81f3020c2c080370ea604a49a480f9059610240ec8e0d129e123c2b590e30b7245acc1d448f806e4d244ad441b9782130a07cc9a3135252844bc89a7126226bc17882830fa61af435d8ca910d62e8c45680f90f3e148c11e840b87e628e207cc79d17a2096407c93b4859714d40418581025200dc20d93c30596102c277921b1726421a205c9a3135225e44d38963131a26bc17083ef1f2e32a43e996cd0d0a1af43ce82b71f623e32165c50308360a8c04180372786093c09487530b0213bc86d82cb1c1a515c2b590e319521f543e885b917c645ac20586bd091e4cda20dc129010607642c0841b14e61e1c3db974f21a25024b47856b09de17ac506d2e50f3d1ede20d80370252023c39b85a3102e63041118dff148d1e1e4d494a112f2269c4b1898d12620fbcb8d441b806e106c04193490b0204a44a5808f059616042778f6b28ad106e0418037269204a42c08786825300dc094864b0f52020c2d185a51ef60f942c0964682531ea4041803702524f0c3db841b1706326c52c8737068a020459b8b0703da464426f8791090246d23dbc03702524f0c0418a5912a2020c09485a3006e0d143d49109129616946318737141a32343db4a0d810604a42d18037068a1ea4884894b191e169463187370ef603cc3dbc4ef0486160470683e5034a020401c8b0700760b6428483bf273106960058649075a07d42a582d682531ea401b85a30106069420d8b8319361edc0948a0d2c5e25144a88a771496260a53bca4b12762a5c48f41298f522e0c111813d02520a748f941298e6e3354094820103a620043c747b7800e0d14040824b2212357c9ed41a5810600dc0d287b7148f020c5068a472c5e502c52589d7126e54a44bf4a4b8bca4cd2523c96d12d22584a9b85e5156128364bc8963134a24c454b89148f6f1ea41a29109151e502cc7489510bca1ad43db856b2655069632b9580806f00dc0d28a0d12ad069604181e10e8a1e942d1864d1bd60694321813d027e38aca8e8419053648e2506c955006e020c0f082bd0a0628345238947129e2434525935b102a296690e895a94970cb46254a47806e020c0f087450f4a435a50ed1d912b528364a88f9d12912246735897e90c325444948a9712191fe640a895a8edf17944a841a5810607843a287a5057a16942d1864d0cea37ac54e8f492a3a4d6c9438613102a2a4cae29750806f25544ab81a529e2069428185811c1a1dbc01b81d9129e254c3ff89452a2a1fe49a6884da36e256a3ffc4ef10c11dbe4aa81a50106160401b824f0ede383427781d9289621344e489df13aa4a9c4f887ff12de218689f879e8fff2754a25830d116a1f8435587f90c0603dc3ff484d92a206940418037049e1dbc277944b0a6a2f043568bf3177603dc1dc884d128a1e7c11f800312a6236c55b8d20909b0694a2580370a6a0d14121908512b60c343ff87f90fc11ffe1a2808315f64304af18bbc8edf268c4d489791356269c4d286ad17e62eec37f8a3b22522ff43af89031196083c44841a592aa255c4a380370a0616043d487451c1a0f942d285a30ede)) (q (ReplayFast.packedGroup 6 0x140c0418037046e314c16387a924ea077401885b3129e2554a5380930f3e1a44464890d2e4a084416e890521722ff43b189490d562fe432791ac920b1c1434092348d232414bb489288b6717dc01b87a9065a253c197881312aa1bf499a85f10d22232448690b917fa387435984c11b2e16cc8a74691920a24a44868e811c8e1a42506c2c7128923263288ff71192153a482c6510a9e01cc5758c512ec923260398aea83bb00dc629895703ba25622c4c5891c19077604182c7129625544a3937d03ba093c29a88c90dfa25443568bf31776379c4a7875f17fa13040da820910e621e444688db0212420c06d8692919300dc3d4881312a20cb44a78bf321662f042778093141a29041f8c7051d62283a0eec0832c5e27f44a588c90dfa24a44aa83f11cb6077485a890487e325fc1f8895e920b24144a88a0d8d5a379c876875e920b259c4e183f189de0fc20eec94f12a225543568de70e921d7c0ee8d9691931ea411b8037102638e41a442ff8d621acc17f47ff81ee00ec86042c7806e1ffc2a782c714b512861f584a08fff1ea401b88130e8600dcb248237806e020c11b81e10e8a1e9497a81fb098600bc3ff82e3207644ba3ffc02f010608dc0f08745006e4bd40fd87a5057a130c9ae8c6b068229622d2c32525064b3a165c56b2f46251211bc083006e08dc16585a500aa1ffc45ec94b10c3256c427cf6b129d1ffe01b85a5010608dc3ff87692fa91ffe281823712b61ede4a785bd92a24a544ab45a5859608dc01b8af70a0616f404785a5005e153c2a680790d0b31f452445a595ee512c01b87690ea613bc0ec80830b4a2afc34289c72a6a50244f589d313060efc1e0902130311a1601b87690d0a25f44c492a712fd1a162778af72896169455f8345006e1cdc40987a103b214d44ad91eb0d0a15ac3ea87d105e64952342d085138519d68378ba3037e06ec30145bd846e0b2c57b85030cea16f457b89548b7b16f427782a3083627c4ba98e050faa2f8c3e8906f04a61aec99b4675846e2bdc2818037068a0d54423880f10221e840fc82cf05b2255420d89f12ea61f522dec9c513be278c8db89dc8b4b1a144f1448d95420474012442f9352269c4d586af0dfe2e34aaa8d210ebe1d74935856f0ae206dc24688628597020c11b802f006e1ea497a92992bf61d141a081fb09864d7452c92f503f600ac01782e316c254ba11bc0370cea08dc1659599128d0b2e01b867512ae10bc28185a5006e19d411b82cb24ee251a165c955289613bc0ec8953059630722d2c0370cea08dc4a3834510360c1c40787a11499052e5f986ad178203643af814b036a084c51f88a91d020f8e4458108846f10bc01b823700aa0f8c2de85a512ad16f6015802f0e821b64684969b274a3a122d2c42f0a0608dc0ec8953128a2554290c5eb0ffe30721f1c957085e140c11b803700aa0f8c4a78953005e09fe4a8827f1292020c2a69283064a117c20392ce87c7255c4aa850309de10bc11b944b0a6a254c55f81d90dfe28ec01488791132236c2de89690d5a240c5fe8134846f0f8c1a2803706aa08dc0fc919d0dfa140c57b842f0f6e169442789e70bd61484311484f95ee255493584ef0bee07642f58b49157e253c2d9c879141e232c74a8bf90b66532c72445a583b227744e289df1272162474087f9132a16943bf891c8ff33cfcc6547b795ee25544ab8503085e2bdc4a7914f006e0f8c1aa82370dfa0764b7285a5121a1dfe5fe8e1d0d66365a348cd971c3908de9a68345005e204c3d08a69149a0c443ed830f11ca5ec498d8619001603a4bf58113046d0f8e281834515ee0d54217808303b21dfc0fc919d07c6512c2778691157e253c4ab84ef141e2544c4089288d2327744e88bc10d211dfe57b834506aa076401b808310261e845268a53061a11a41f1869112aa5cbc4ab469193ba27144e889390b121d2474088a48ceb205c65645bd8dfe30749358bb5030e40522d2c669120910be8b289470f521d1401b92f503f657ec261850318a6253c21789590b1200bc3d4874503f64d74277832d22ca07644ab894512a2283c6da937d0126168e8a48a4105ba0d7a261d06d0c9110be281803709de4bd40fd87450f5228943244313ad3e4c7207cc64d1ef500de52f842f010600dc57b80f903c20c4c88588210a06123ebd78944885f00dc07c808303c20c4c3fc910a883f196cb394313810607843d287410b4a168c0fd81f7153a44bc3548659253903e6281803701f249dc2c0894f0a26256a07cc083006e2bdcbea8037158603e428189470626020c2c081d9006e2bdc5398945129e453c4a983f512ae4df45078bff018615a4724914905ba0d92189c5811c1903e607c803706260f942c08e0d0a050c4e3d487410b4a168c7268d772a5d03e601b808315ee160407c8847221607eca51912f0d560f947068979135e04a68ec896281f325642818957006e1ea43a08af70b4a168c2c08e0d07ca44bcb46812d03ea1a8c35486d908be1e8c72f8d91048e251c430890f2a6e411201bc083006e03e40f08821284903e607c8037068216040948b750e6e2094112808f0f1e1e5435584b906250ca61c4838f26a62aa40ea80a706510c4e4ad894f0fa616fc16c8e2c825303e4041803703b216040948313083e2724bc08c72883f541c4e3940918e5106e426894e8627) (q (ReplayFast.packedGroup 6 0x132c3ae48c9840e212a3bfc77f0006208c4ab477f846e1dfc04188758d5e1f4c7c482f505c2258ca4a87f7174621d438188bda3aa32843ae4875a292212c42fc70529591dfe3bf89548fef1b14844477f846e1fdc3bf848b0006209c41180830b6214d442f8875130a260435785eb0dfe188c1f98b8d19ce34849f885750ae611240d88e1890eb000c4118957000616c411b877f09161fdc20dc6af0836254a42fc9a7135625e4357841b8dfe34cc20d47f792aa1dfc001882312ae052c11b802d2aca5f0c0018827128e020c2818ce705b209243a180030f52122c01682a3104e16c429a95fd0fee24a44a8935102324f4c9a347f7abfa2e3467386af0bca2fcc7ce8d5d19b23fc4637477f8296297401844c38006166c2a74369adde00c20a5c0030b36052c11b836903f60154261877f0ed2255a3bfc7cd02de1cdc40881f10f1e1d1e3558036898725540a580030b3607ec11b89530d5e000c2cd97d71a410da60a580030b360d144088737046e255c001859b068a20440fc880f0f420b3c4aa82d919cd08de0c7895a83f71ea43a2880a831f21d4001414b800620644138823029605be1b4895a8297052c3fb80031032209c41195151252256c4aa89472bfa255a0a5c14b000605bca2583450b36204c3d08535181e07ea0b7c3450006166c40987a1103229a4411816f03ea0b3c0c78e8d03aa623437b418f8006166cb1282372fb905be1a280030b36204c3d0881914d2209c017818f046e5f7400588e5023205ba11bc1d110bd063e1a280030b36204c3d0802b005e535c00597dd10be063ca8841fb800620644ad414b800620644138823005e166c3d495fb0e8a4bd40fd84c326ba534ca9f4037a07a251a001c08300060af411b803703c2052c66787a50e72202c41098288297020c0a597570106000c0f0814b006e30fc7dd814b24b51b9e32d8bee8b4b0eac200414b800600dc40a8dc525b2020c00181e1006e2054590814a885f1b9c3c8427f8c961902001c9590006287c0418003085e09fc2d2874712b600dc11b877f00aa213c4a548619f1634f48c0477fab6e333a3a3c5a504fe10bc3a38083006e015445e4747800610bc13f85a5046e00dc3d487391016211c32596108b4b020c13f842f046e5f54adb808304fe00dc001842f2faa1484281894f0b7a169233acc2112ad169613f895a8a432094b6e449581de050213fc00304fe00dc692427f800600dc217827f0e72015424a95990e8e61acb1789fd01ee3cbc16c95e8892b000c93b8003006e2b0c13f8739046e10bc28180550dfa251c4a7895312ae251401889510a4230d490585e31292188c1f28495065e2f3c9be86c309de36d42f1926b0a42024cc374495806e000c27791d3129e25446da8957141e21cc42588970cea169414684948b4b020c09a85a501ae50b4005449584222ff41b286c30182290213fc27f000649dc11b842f25b60d2213fc003006e2b0c2178083046e333c02a894b24e6254c4a7827f12ad10be0018a1f085e0d1c0a5442f8006287c01b8003303a052e11b8030800710bc24a8003029614d4281895b0efe2552426c0e9028d1dfe2778355129e438c2b58be30fa21f5435d86bd0132290400e88db12a617ac7028521190a420c5079337030a1c5434b4495810600dc001814b085e252c19f8a69046e213424a877f12ae023c41288110e6a547c43093390c25218619f882510221bf440787a1010621841808a1b059e01e469695ec90c315ac277944b17c61e7cbd587d504a624ea3bfc33f046e00dc3bf89c8892b020c001814b12961254426c33f046e00dc4e689eb109a27c43bfc82510221cd4b24442f806e052c16389570a0610bc24ac94f236e2552217c00312b50b1e3d4872f104a202a0a5c2c70006052c4ab808f0a062184a6742c7829608dc01b87a9058e255c397982910250b1e0018083142a5eb20a5c0830006052c3a9853526fe0b1a20dcff10eb90b1e4d1842f135d07765e788a48297000c3a980830296252c3a9841b28120e144f5414b8006211c01b87a9101608dcc2f849480070b1c0018b7512ad000e041823703ba0b1cacc881b0ea6553c0d2803109160d5429a800312aa1d4c37f8a3b129e252cabe8951179e052a001c9a7000625aa3b1d0751b2d000e4ee84ef13a236ac5dd823f0772000c42888db16f21c144394691838a068a163c95912aa0b1c0ee85030d22254c4ab85eb27865e7a348c2c70b134d244ab42c7858e2552290c3f50b110b1e0ee80830a6a0b1c4a584ef12a61bfc2f5926b157e25143cf823f10a2235c5da81850a410bfe10786b30ebd0b1e16381dd0efe251c186824313fe020c4a584ef049e0a8c3e687e712a61bfc2f58abf0ec6024c348986105fe16ca348c0930d211dfe16381dd128e1d4ca25824f12a61bfc51d957d12a2180c5e78bfd0ebe240c10792d2858f251c0ee89fd006e140c15182370fce592424582c70ec6024c24589530bd649ac2d986b10d6661ba3b1c9531476079c19c4691941e16cc3588df68b671d7c3ae907122910b1eadd81dd846e00dc3d481dd10360a964078b212b6d077601b8c5312ae256401b8237058e1ea493a81dd00620a944fe88c914010a964a38a0d006e08dc16387a924ea077401885b32c5e253c4aa88c9121a312c108832d065e0a9440983650dfa03043bf45b3941a) (ReplayFast.packedGroup 6 0x1348b74d258f4251ba68fd1a91b3e175a259c7a70a5619942718835265e5124017829522fa4eac259843c9a2f1114389868c9a1b20e4295970499fb0f4428c4ce18526623a66ec497089533662c5858319ab2574661c003129932fe4a9895d19431c1c61d4c73afe22f9a61fc5270a29303e166894f181e31cc2c08c3f12b9303e607858b194132eea8a8d6e99430b34639894e99370b344a790af318e31ce32987a7157a31ccc254c93a5f234c495b4c8d9b1627e2639c2cd2dc231cc4ad894f00063c1a639c6530f4e2af4166894f12ba251c2c58e3f18d34d2c4a24c63a91e262a628c0091c0530761df8948982f305c15e97cd059a296432987a7157a368cc258c0e982f194c3d38abd2046303e166894e97db2c8c4ae4beb89de268a166cde305992ef62c88e0c859b1e9c329883517de0b34004904d07562ef43938643028257fc3544bdfac9a000c5d74bbd80ae2ef402b88350ca61e9c3e1852b0a4e252c4a88949166e2e2a5dec951176317944aa4b79928e46844ad42cd8f4e194c41a8bef157a1f0c29582cd16f12e7616a82cf016642aa5c1c32d059e5c9a166c401272600bc1664b798ca61e9c41a8bef1642413259dd41d12a12cde6c7895a964309145494af7929625444aa90391291098e7e287ea80af194c3d38057001204646e3826304fe1dac3e18af70a56149c54f4af78f4e098c13f872f0dfa2adec66894e84c70f9455b883504c52ade32980570232185c12291db0f4e2e0c0048abd0f8610649c98401059b1cc49d5426380ae04646e386e30ca6463c13e8aa1048a1e9c5c18009157a20743df876b25da03bc13182c1809a1452131c7a7153e4d444ae894f04c60b040388da329020b32131cb21128e3bb44ad4057966e2bdc1d38c390f4e098c32986130ed64bb40a08829103a0f945ce8835157a53b459d8057156e2de44ad4ab7956e098a5bcc94b0ad62c7259dcb7912b92bde32987a704fe2bdc59d4baf89de32fa5cecb370ca663746e083d130ad098e59b86530f4e2fbc3e28b3b074e185c1318a92970337c42914b7999de25325b4c94b0ac2256a5afc9890ac225e25a0d61b16ed2cee825827e966f1e9cacb4b21a426258a58ec947254a256a166c30b05992c46123806f2a892bde649876b1fed2ade41a894e95473ff493f82d08fe325544ab8947128a1c043f84a8f94a653d2124c249263d29f6b3f802494f73cd428a4a778d82480a539c0f704c1297e2b08d0a94bb20dc58840bf8aba02fa52ccce5137e27342ab89ae949b3d8411e86cd0be61e7a525cd3108c508161af8361040a6002523cddf31e528de1fd83cb0871287e0128aeb197516a62d480030b592856157802480b7000c02d4a0d827a08840be44d187fa134421c49ff95524f340124905a38603fc3a485e517222f1c44d825105f21e7c43384f91ded201632786128eff1f7424285e08bbf12a425a85de8b370a546c9450390561f72261c24304ea464c0269306889b28bc28443698fc21dac3f242ab8f4e1934671935c846f2514831892883f703c43d08ce30c861cf434c8d6a82e720cc76541658b0235a4047c00312b9020e6b489ec80ab26c482e89da8007023c02a80030b36207c04181e12dde07ecb37408f8106000c02a81e1057a166c40f906703f6130a02ac959011e287c047816502e6000c2cd80550b6e56844ab4055811e05940b980030b36106cc4980550106255c394880b10221e84c4a818f1a2e376c58f83490a9e07dca5180770d5655b44a980f501ee2abc4a8418f8dae35243c74173811e0594041818f0006166c20d989300aa14d411b82ab06d21e84b8385b7089a1dfc4028503006224144a9962f02e52416001859b1a2e032c0418aa9071a072c5a095c1017121d609086148eff000c2cd85350106106cc498055031e0aac2db9592889b624c4a243698a6a020c001859b0836624c02a818f055662ec1b4441b8f5231a20b2c08f143e05920b9c4ef02e621820b7d07102de1d720b2c0031046023c0b289570006209c40c98930b3601540418535055719fc4ad8947128a254c4a594a723b221843fb86ab0d7e234c4a881730f3608fc55f8a39089a0fcc30983af074905ce92c879e82df11e423d8bf882cb000c4118957011e000c41188271032624c2cd8ccf065a1ce44ad8947128a0b840b991d92c5e5c9435586bf12a2052e3288ff6811f255404780030b361dfc0a596ef00aa05940b78735253e20420b7c77f02965bbc11b808f12a6140c277894512ae571c37f82ab1c09059604780030b361dfc0a582370f9a40640b7414b92aa023c43a814b0efe059411b80030b36015401889470686553c84e86fd12a617ac001859b2e92241420d487582ca000c0a587a9128e0da66b2803082cb08dc047877f02960594001859b0f9a0d540b7805506d21bf443a89450006166cba491d9120b254435586132dbe153243ac3550987409c26143698006166c1aa933c82cb08dc041877f011e000c2cd87a910161cbc43a8956811f25540a582370efe05941b48a5d0062255c001859b011e136c39a878d0f2a073c2ee854d0a9e027c9d948e58d761af4433441b8006166cbf041658006166c52e80310836251c19f81651021106e00185b114ba0da4018848b08350da652e83688eff1dfc4aa42aba7e20aac673477f8efe000c413894691af)))) (q (q (ReplayFast.packedGroup 6 0x20a0b4c7a70cb618ba025c29302d205cc2438481090a39d4025831704e604440058c81075a00541ff8227141a00c41bb91bf0f4e18be4168ae086ef20cc06592c107150ca638089ee82f7195c1168176809763fc0b48173090e1204149827504e6012c088800b075a05ec113c6330f4505ee0b48173090e0a4c2408c810a220eb400a8a0d07fe00c40bd8a5b07ca1aac3d1863f1afa05f4101895d0f7a089c3af91411375089e3f48b8082f70a4c64d98730a6505ce1498d93155229f20b4c293048a091c0b4800b02f605cc11383d1090e406c4ff826906ed089e0b9816902f6091c122800b052630e4378822d044e1204640851904d240fa113c17302d205ec61c86f1045a406c3d08247048a002c1498aa9004a5ecc00a83fb19021904943876b065105ce0b4817b0f42091c122800b05262dd48708173187218bc37a81d3044d18be2408c8116b9089e37a822702fe05dc00a813d07f632043208d310e9a000c232417385260f442438cb10dea074c1bb41698cae19440b983af0c5e5ad47d881688c5f1974328848707ba195c378915b1a8e18c400a82ae82e7196c32e8247048a05cc01184810a3209a400a8b5d2f7e194432b86f1052618dc3178175044245725aecb33106646fa0b9c6510cb6197432b8247048609141498aa916ba1bc465886f50016089c00a82af0c6e18c41d68b671a1e11940b991be9a1f00b4aa48387071220cc0684b678f42000c40d84651aea202a5aecaa90cb6197412382450f420a4c0b4804d004a005411382af027a18dc0058909075a116c0188b5d0686333c6b28d89070d0ca61c880af06512d768df80cb1a1e0e1a0bdc16904d209143d0804d1442012c149800b06ee05ec012822702fe00541fd8c81147b1a643204377890e0f24012801516b905ee3d09673004612048ae83ad190218f400a817a82d305a45b387a12ce60ddc9928a3c96cf4c942144a3d85264c849f784290df61c9c8ae437782d20a4c36c8a211b7a1b7c5b3827b1fbe50ac2618247001644d428c83c9074e3274323873b02ae28f406380ab01660e1a0b4c2931af20ddc86b9277144236f436f827b0156130c0b4838701660d4a6bcc6510cae0a4c990873d027a43546de86df1fbe19247d1851886ef197432d90d1052600c439d90d7144236f41bb8b67013e50ac58382470016116c6bc50d78ca2195c149932121ab4c9437d50d18526032c06389ff090e471a867c7270daa1e4423ec47d0d4142de0398552a1671b54270878ca1574d4c19e838c9bab02746ea484d8cda0054426817ca15326b42b089bca13b1ccc3988030a13717742ed84e30a61424e39888250f52106c91784ad2f3a4e0454a5089937624f44e489f1210f156c5c741c3838608c2842d645280a154a83cc04d004941d60748140a0db262c001897aa0d32eb475483950a11419e6ef86a88d0f1a1c2a1505d8006417435186a12616008c981505d80061b6c36e930326161aa282bc7a10f8d41363f581eb0fdd412e329865b1f8d41163338d44a07b19a4598503b8f4a359440f98bb206300c42cf927ca05b07844a6895d1bb6254a813d14112b934466008d110821408614a88390f9540262c88cba8eaf1d5c1b24c85a23a20ac3f082d914aa3214633cc67128d40067e3895c9fe3388440684b5101d3f5614a8ad29e930f242884f359e924bdc40a87b31faa343e1968f348f671ecc003800525ee20540938a69236a39d46878e569fab1ecc0028243061a2bec01994eb225922fe108828b029d1ece97b881504860c3445f87b304ea5704583832d057a3cd64ae87bda1ce25323d9d2f71e9222fc15e88b510522054416882b04860c3414b87bd0f663cd413c91d72b8232c416a93db0d36067c0a0864312ba3e366d1971c9e6b090c18681d3302204948ce82d5173a3cd400480b3004232c41a886a9005e11827a4cf49116a1bbc36c830d048622fc97b95c12f7a637c8674f49861a090c97b98df04e922fe45a92f7061a22fc57586ed009a130c86087bf0c22146a45fcf49116a3e3445f92f7116a20a47dd86f51fa3121c2884fbb858228827d8c04d144122fe97b8829105a22fc121830d0f7e1eec29482730986005407598110dbe068c0fa817c9f1b4bdc7a488b5102a20b44158243061a467416a80b31f1a09d4261915109021534a7683509f2f273c4f989ed13ca49444cf4f8d84860b543df8f878a22145424389fa9e9322d497b8243061a008cc6f84c29e6b090c186935523393c9e4aa8f9d12a13c5635f8cd09ca7494c7298e589e03161c71f4eff93261ab44cb4cd799ae2692778c5731ddb1aec3e842fd84ba096404c81bf05f93b568b585049d97003c9254ec58f3608f44288dd110e61c743124eb98a4a402274ac7a91d0b19443234e6381fe13e43cf4233839e08ca72fc54708de1f4271cc8e308f62e8c2bb81bd174d38be27a85910a92148c1ce844a9c5b0a0c76c4e23817a48c270cc1c302f137de116866f197937a632b91229bb716446194da181521f826cfc52914b93656295866b2011362e8e681d5224d10de27184369b0720e479582950f9535ce8f285429ac7007c0cb931c9abf0a5c64d484d909a05fa6abc4830bb9354e4d8856b13f1325e5a0961b0e66325a6a6d395070d35263d38deb262a191a69ec11f0c22516a69bc7a105264c8a696c7a11a4f) (ReplayFast.packedGroup 6 0x53a428a87bb0a521ec4516800327c21ecc4ae9003128928b602794e90a2a14a4791854d18fe20b42c0814500061fc44ae47b387a20f6470197650f4603c4b6242af809e31fc41681450006262c415897d13062f6c4c24081930a260c4c58bdb12f9013e4aa804f028a255a027ccdf10561ecc0018a2d0f620abc28c93651e5653b481485ad25b60204027914d003e0b4c93081a2810300140404a3d809e4534a2242af99be28b43d885290f760abc415814500064f8403c807f147a3c8c2a6858129da16a49a084b10c825972516c7b314590abe3d98a2d0006337c41581450f7614a43d8899f1a662794aed82ae9eaf279c4f68e1b2bea162c1ad4a3d87b22bac9a742af8102002c3d1824b074e0dac7ab8d7d1479092e00580030a320abc1d590848103000c040824b14d240a4a7685ad23674b6cb344cdf857a1f845298cdf2e11425684a8dc4a35b199c9e84ce599ca2e3a8d0d26f131112a625485d6a2cf459c8b9c0af0bb545be3639042a2cf176c8b380cea1331f0c84c87c6a21301c416b4feb9386271c35689c89e9724f48b789369d6f1b64309986b2d0a552c79a8f4a9a53161c6654bc5931225e4b3a897c977f3fc42d448298a4e3fac3e34145adc25f3441481450cda24344a28929152e2dd44a34a8b89f61fd2414d5d112a11fd64a88929121a252c87a89488f7300b401587508dd71c6450841458dd620a49b581450f8a2efc58987e106360a6a0a2c6eb177e2c4c41487e1014e31ec18d936b22e61b4c35595d10f4a5c9c0a28bc50a2a149c3fa895c828b1e9ca2587a52e4e0514bf1895d0fea40144a489510c063adcbbf46eb977e20a48b98a8b26d6574437587e118f61ee4589831b05b234a23dcc7a70a2a14a428c87b9002a450c00498e295172efc58988290fc20c6c8b987c326d60b6454585271a5358bc8d6894a95172efc58988290fc20c6c8b98a8b2e4e4dac6944a8b90524dac8b98bbf16261f840538c7b0636574454591a126f214646419142951744248828a8aa2134344b068c8aa1cb442486890e4a3431f9c5ef80032342252a8d6cc6712514686b17983f26c6155c4a65199901a02dc4055189806216a439b8a8aa3030d0c1c6517992ea08ec4a148c79252254448688c71295325664a89528feb1e946d187f512aa1c447ac41ef83fa07bc3c7516f925e3e744984e6f892e06267378188a2cf008495a515d8cc25dca8a8c22506820e3a8a5c2891215451e2f7879f01c6189a16fc999132e5be47dc42dd865e0b7416f514587aa005286dc24521b51f7e18f87de869b0d342c580031285411e14b811f029605fc0e7811f208d44fe00497f6a2735f9c698913aa25344a42c189baa253000ca2f5123852a4dca890c22f0f21445e8e6831f15d6449a87ed5c12181011e023800aa1db105ca0350d18b3e4342875c8151b8a20348b390e9896a16a2871c7a5103e1f0a86dc243048e0dac9874e098da2382286bc0a521ab0e2c1c881f1046143462d08030a18b55dc288504fa27612bc3514045808a0192815cce30c8e380ca8e990a9f634bfc6be4dd5a202445413082ef1d85295e02082890d863ec42848a570f3a37527d8c041051244542ff8261013a3b0a384c70930a21d726f0c7a71bc10ede5d683b714813e8e12182d49cab1ca4a634e53982224a271ac6a30d5212042304c01901620346479188974f0bc45d3412d825a30026e7cdcf0a450d461088c6f0d56394a059c2d5059e02cc1a847df99621f7a70cc5272736145476b96369b7b13c485e8505077600fc8624d79833e5dea69bc71d066a1fb2687c83b209d2e062f68e3496cf0f5c72a410f821e3864b50443587f60f2421a4201806204fc9b0873d04012d7609f8d850c852bd630a861302422bd2588c5d726121f7424286f494fb539c0184a3d96023dea4ffc65126451ef63af89568edf12049818a3c8ed73204296463f8fa227e231bc9910b0e267a319c9db1386161c4da46318f4209ca317c13b01e90dde19e82ce864b1cecb81415d8c8205743244313ab924c2a157c641247e47720b2c64319c61d32041cb331036012c0418833062e0a4c15781650626368c13d815d12ba1fac37e80d30c910c4e01d837682cb0abc04188331062206c18b804b05260c4c13d95c10a9e626c0b243138ca2074c088815d064a1534c26845f0d3a1a64189800a864b53b40b287a32f3a091cbb68030855f206c041865d002a19444198831062e012c14987a10c6a3f7c3198273055e00ecae0811106ee154c2a78481064a6134a7684ad004a24243174083906620c440d831700960a4c04187a11fbe34dc139803b2b82074c08883770aa6153c240984d29da12b4012845f0c5f00c4588800a86ef2ebc4a58507044f25340b4c557129d020e419881b062e0a4c0418a212ce6089c13d82752856090c123800b02d2031c05580b300e60e1c6d1815712ba38043214227810659cc510881b10660a4c0508047014a1e8c122824304d2002cc4d85a71b4625740b49481017105a601892872055020e04188331062206c18b804b052605a49918c392712089c1e5951d23b9089e6988b010a9a368ca344169996256d437a4083890e120404187a323324e22041c04b02d21bb436f84850902121c419852f103620c4041834f0869020e1498015141a00c43d182391afa368c5d7879f0ede)) (q (ReplayFast.packedGroup 6 0xba42b98ba31a6e29a442542ab80720aac4d380390db2278c5b9896b203a02243fb8f8b000627946eb85cd0e1a22922e6c00313ca1fac7af87ec85571b6400185b116e614d480e80890d560aac4b189af1362147e383875d0fa23e2ca0042ab8d561b4436c901d0112000c5b982aa8647463c023827485570aac4ad895d0e0e1ef43f58dbb0fee3e2c77d8628855725cc4ba87070fd61ef46dd87d30fee398431441af806a000c3d580398db21b445b98039035e117434e8699055600c409f800900061aac9ae87a101ea04640898052855706bc36e92fe835f00e40d796f51ad506be0cd8d1280731b745b9901d00723e7cb7a80d3001601dc02485530a324bfcbf892292c69034e22f83d11d4500e636e8b730072002c8e9845f24ca1604523873d01a62424bf8864480731b74b7a901d00ee154c34c86d90da22dcc36d86ab0072456c0018077273e014e11b9546807301dc2a7859d0062000c2c080530f4255140698645027a38acacd83af09de147c01c40538062000c3d18f7b201e091c1f28e0d2b3500d636e8b73203a1b640298005000e01dc2a796f51c3216740f087a70c9a59dcb1a87a3222600d441c85cd064602aa029c6dd00a6002c8e9845f24ca38640f087a70c9a57fc6894053a03a06bc0298b2103c2013461f41af8dba1b6c4fd8c3f03c21e9c32681fb0f45014e36e85532dea4bfc34c8031035e07840298c3e835f002409f82aa80a7407405296f516e61b6c36c86d10d56014c76f852709ce178441c81ae96e7000c4ae9907203a01e42a98581166d2d966a9894e966f117c34e8a4f29020b5a58dc6d912b529a62778afe94971f9430d82d914e528f6018873b16c9020e04187e489fb1e643e884fd0c01284e2d89128941b07c49ca4a09812a02742dd48d98096052a3bec77d13e51ece2ed85e10b3e139a3bec00313751dde7918d4722861a8231ec7a723c50dae05b8a9c82af055c33b41658cda0a648888837045a14a4426802f3181057606085be82af013c001967b00fb014402780030f4e196c03e85290a4e00541b58d5f17de0a5c95494d30de2210c506815702fe03dc0ae82d904e214641d781650c1213ae4e18e89175105964f689db178e27e20aec15d048e31820aec11b0006002c51e81650a320e9c2a6934102b90596026850f004a284c275877c82af000c1c0816502ae09cc13d9389147a42121b5c05100fa000c3d3836b009e63b4293895d0c7a27ac4f8946517e918f6001895d0a4e18f43b5cebd175224d231ec52709f662fc4e389051385145e84e8644886724a4140894686d7013c4ad8b371252057e50b8946824f33644a7407d80fa014432d87a70f86428414c874d009e000c0af88430e62427428b81270ed6191a093c4330276049c83f855506d61442093c07f024d145e03e865b0f4e1f0c027800321420a640af88430eea145c0b1863d0879145e32d805100fa1e9c3e1804f0006428414c815f10861dd421a8777213a191c28b87a320fe002c288841d2715145e32d805100fa1e9c3e1804f0006428414c8843213a10ce05a88d882bf01f4028874d187e2f9c79596590aa501f602890a10532013c3a6865b0f4e1f0c00184331ef21ecc01886430c8204ec0af83fb001601f428b859d2189145e00580030f86013c4ad88430a2e105c3c886ab20364cfc67f91c5046d145e00592190a2d1ece1fe864502c610f426b84d9108510ce7bc80510cb61e9c3e190a10532013c3a680030496256c42186430c8204ec0af8433005a1daea8e8510886700c458083ff0016329c53486ab1b61092e61f8b1b17cd049e016907f19062822028c1e10f4e092cc7680510006049c027892912b6363c9de42af8c86057c3ca424b80a2000c093804f0496534c4ad93bd125a3af44a18c371255092e12588390f65092e57481e080a3078432d87a70006357c3a682970866292c0288b0123ba14b421283fb2552002a028c43300a21dac2a8405183c2357c32d87a70006092c51e802100a20aba3b5c43303c2357c32d87a72b820abc51e81e1086657041578a4b0e9a4a043b542afa7120abc0054a4b852e07843a687a70cb62fbc6af85c50a560054954800b0a9a28f60018453049510ce14b81e10e9a1e9c32d8bef0006049c0278247147a171441c8432947b013c4ad9757140f25545c889508feb26c44f687f513e51d363d39182809f013c503882b0e991fc64ae894f0b161fc2503c1450006577465647f5933e3e744ed404f809e07840018b7324ba20b43f08b33195a2b545408487090a35f45748a0715d21fd2503cc59222616b23edc0211962602a3d9c00331a91d36001804f024e1836b9395cc855f0a5c5034267930635548e8424b84964be4525424b895e1d34306802b250d013e0a28003009e31fc41587b30a2214643dd85290f62591413387e50d56092c575804d26ca1604a769341192659747cb424b809e1ecc28c964504ce1f94240814504963cac66f8a3c849705143d985110a52013c63f87bb04ce1f9428c964509021bd40e987bf0d5611043d882af1056000c73a918d1ab2092c4a8895d129e255ca6a8f5684cf1ecc2888529009e146463f87bb105a051400187db145a186c7018267152625744a9895112ae39dc4a44e03ac8a3cac51e8c9f19bf40a477a4a2d8152074413883208f670abc0278c7f028a) (q (ReplayFast.packedGroup 6 0x1bf4b04509792a6425c88c8948a12f14a484b8295247f60144944c9b92a225542f28d8f193648fc14d890d24a2303c4a99119129214a47fa5119929e17943008bd50fa20ecc2b89118a4a3149c2f28ff4a4931c445ee8b4907ca36544a4523f9936251c6c7829720af285c4944c9b9b1e25444a38a1720ae326c494505792aa48fc4a38a17125225542f29249129e20d42939057241149264a4895312aa43fc4a69559011d48fe33593790a522df44ae87cb12a620d43889632a46b19ac271852b0f2e1f2c95e8d1e83d3189c0f48622a4631c74774522f804248b62708fe8a45303cc5f352239a1a2352504c5830ab61f540df84f514121e7c2a28ba3055a4f0290ec83b045a138c9644cf98ace33e2901c4db2405486e4118c8f21a2202a3bcc0cb10761de427090aaa3e716848f95219812e026c5b75215896212ac2a65205a13a2c7c3225203904a5fa28f6c78f1a361d42877c83b213a43bc8f651f386864e9a8f6d09d006208943c7417b822205ea8f2c22b0049478e868881099ef2094397833f19ed07be97681ef20e9477628884172a3946060659180a3af16e42dd8475148547462b287d0a3930efc3cc86051716041c07f8e45174611ecad551c58ca2016a8decfc1031e377a8dcc657045a467c3c8883b257546de2f1879f160646d612887d2a0b70bc485f45fd8bfa416a817cbe3205e14128d6c82b222546ae29390ba95c7149c571518d8c2a048408c8e18a3075b14ac8515b8a523762818cd7b2061453607481229c230a2c0078d111c222d42894c83922252ad632f8ab4a1d7628c59850c5903e1e9441448f5b03e162c47a50a18b1646aa844d7e71d19421687f8960a0ff20ac4144b918b0e2e42161c0ff05863d82833c66f1915127e24f81df109540c66be85a8a05b13c40358544a05315d401f8506a00715cc8dc8bf89f2f47ac7788ba318563de684887ec9ebf4234bbb4f579dea229279ec6c305da041c7f74ef58e1e3ba619987ec9d673c544b742c38f321e741614ea3a1a2203a1dbccaf0c06180407f83b69cff407457a4db79b6e17cc3474e7780963fda102c28b04092c1673f8b0480931f340244e758f9a4872384c5e30e1139860a290ea95df1cb45774c1f8006307a3d6c7ad158d055e0ab805a9c0700248d64ba785022e9a68bc5eb1a2d04e60f981389b6301eca1947bf848a1efa6b5c7271afd357e39c86a0810b3ba40274075a27a013a005c075001501be037800a80f701ec00540338066002a003c0070109021e0038086800b00140424d55923a26544ef8b511301337e4929397133932b65af897a8b9b00d436882470b9931fe974894c98c326fc2c189cc8c4318844e04a61849a199c01a86d114c2149c87185cc94c33b7c5304c5989ea160cb6a4c0793be47dc4cc4b1b93762c6c4e04b918fd65d04a5c49b3814e027c6bc4621937626dc4d98f55131d093631082470499188676f86d10db640743108c07048e00d436c86ab1721301e41c8527019a3aca5c8cb9113e2278cb98899d176e27325c8c95d12ae253c3e8855b16374c144db46218da2091c355895712ba254cbe78946848f1f9c58d8bdf0db200d4310824714b24d8a5adc07117d12c86844898496373b7c3108a61806a291e0938df12da9283666889c48c43235c81d86d92edd091e36c86ab0c4228341218247207654fa123ca0d048a091c005901d148e013467e4a478db2283412186210f4a5f544109643180e2b82506d75f0c41235e3d2881f0f7a0d1c1a290308f7f046407a47bd903e1e946e2880d0e8243423c4c3af17f1188601a86d10b9b25744a685ad8b225c7228fc5d90f7e17721fac6110a310aae2b0894a849b1b448168956844324642c3891683f70a540d7d72701a7034c4ae4199a7e6269a069d6ab0fd901de1c88a0d0715014e61989e280935c648ec941512f100d658d800312ba2dcc4a286d1006a255c4a78afd00a500e6024803904421b745b980d3006a000c80e87a70c9a3b7c3d181af03f6093403b854f033216b2024c00316e600d4a6486dd044200e401a8b730db61b648ad804903f6044c09d861701ea0f5c34e878880932dcc11080d3006a407400580491e79088636c80350d564f8a0d7c45d0e76419c6714199a03a01cc85b854f0d3256f46f5416face628f2029cdd7126500e636c86d116e61aac01c952b13e100e601a895300065bc44ae403582de1b641fa86d1203a2dcc01c80d30556000c3558035001601dc024854f0a2a16042e3819905b229843e98c3313f100d636e816f2dea3ec401883f50da21b645b9803500723e7c02d80030d5606bc0768052835f06bc3d14053802a014c5ad829d04424e2a1facb7302de034c01a8039000640741fa800b0f5635621fac04d00ee593a155c6ab13e225bc8ec90630fa6261449e82d9019a34b40cc959482df000c01c86d90da216c45b98535203a022435585cd02de258c4d789b10a3e269a0b7c6ab0da21b6480e808900062dcc01c82ab0b9a16c429a816f12ea27e44f287f71f16218452088eb11be0fd48ea859687eb383460283f50c42235a0b7c4ef15fe05bc4b589e31bae1fdc7c588a482df13bc57f8707159e05bc3ae875f03ce212c43988dd1746225c265820d07de451c09a42ab800600e436c86d116e6407404486ab055617364f889f31356277c4b787d30fa2) (ReplayFast.packedGroup 6 0xaf44a287c1909621823ddc9e71d46000c4f6870d0e1e055c32689eb0cb6381c4cb86f101e6534c2d88e1b0fa25e0c288858b0f821eecb528e870fa60b642df8f41017606ac86a4ea392aa256c7518957129a394c09f894e9d475d744ae4e0f8a4e2c52693c5671f5d26de4bd855b1311055eafa8957136e000c0ab49b7a8f227920abc1571c0e255c69395f51c1e27944ee89b7027e2a14729c55b1719383e3339479027e2a1437f891f18da394a0abce0712ae055ca698d272bea383c4f289b7027e33445424e0f8dfe51e409f8e0f1509394e4ca86ff132d383e4e98f151371381e4ab89550cb256ea6ecce331fc5349e4f189f10dfe27aa67ed73113c53306326861298eb1c9c3514a6d94da4f6cbfd4a6d80fe29b262dc2f71f063fb2588c7a9104e50947514ac5909642447ec49179e562a8a3dec3d1271109de3de827691af160c2c5906c903f0f9c1cd973a90130f5c3328529087e10ec25290ea8fbf293c52d47bd99fa4e22345c68b0f172bac026831f0a3218441e893de8d171ef43c5868a8f7b14643c5c3d930151dfe9c4877187a218623b0c243116a349c575474b8b0631d22c2c55b2aa112ee2c28559097616e233bc90d129242e44a344d780461bb493644a9a1a25fb4018436f823a05e2123c1c905a507ce2b38866827f091c254903b103e1e9409f81f30f8e2b1455a880b1b8a49e41b785de895304fc0f982470f4a40ec40f90e30cca2b148688341101a1bf41e3d78712a5091e0f9813f21c6199440f8ac50f4a2ad41e388d70f7a091c71094a321a2459a1e3c81f027e07cc562895303e604fc8718665129225540f9813f0f4a2ad4699895686f71c2cc2e41f38ec204fc40f81f30e8a1d0c84a90d122e600c20f9c761027e207c871837b1b8a07fc0f987350ee21e2c01841f3903e1e9409f87c721c607cc3b08677053212a48b3437b8ec2434440487410e6e207c0f99035027e512c4a890c529a63fd20f9c4d712520dec40f813f03e61d841e390d10e821cdc2d089511c0e256c3ef80cf0fc21dfc809437b903e04fc0f98761078e43440fc88090b420dec12182cf23224e8c26e85e089af093c1bdc81f0f4a04fc3e38e5303e60a6a10ec2ab129907ce09f87a5162a1d841e390d10e821d14a2581f30f9a436466094b283e71d841e390d10e8a04fc40f87a50f8e5c1458a874103f207cc39b88090b42000c378821d2c5e245a10ec7a3149e574c10e8021019a140210ec007043a0b4c26e837a878f1d8409f881f0f4a0f1cb3087c722063764407959f09ae49e21e3c761162207fc09f881f0f4a1f1c72983c70e960a6a1e3c13f103e2c441e3881f0f4a440cae14b11903e37123b0c7611622207c3d2813f162a36f44a28951128e383c4ad8f271296425c5708c5aa12f207c001876112921e946f8987112a6202c1f785810a453c9e4a4800324a5383e40f8b110ec2051486293091e4d33060018baf218a13d44df4761903e1e946de813f16222c5487187c7052e440c32c89511c0e383c2c0917d0006254c4ab890d128e256c6f885e30422140c98486ab12aa1bfc29183e50c020ebc66087609c1f31ac4ad4e07aa76251262dd55d12ad2c4662d895312a2381c0018df11b5d245e729813f21c619ac4a880031252245ca258df4922f2c4448b4e078f4a207cb178dbd901a202c1a290d098b704fc85d895118b661c449489551cd6255a62dc13f21c6196c4864b11937639ac4dc474b9e6a207c09f87a5162a3fc4281814521a2202c8b38b11235a1b843a5413f8a4e316cc38813f1b7a252c166852b1c1d36f662d813f059a381c84b852b103e1e9431e864d052a36f209fcc5b2162194c0a2813f1c0e2514293852b103e1e94001894b129224a488c90f512a142c609f8c5b30e2149c2958f279296383e4a4957d12aa40e44a8413f98b661c470390970a4e14ac40f863d1e4e383c710829b2162256c09f8956a163193439790b11bd60564a8e86169c1f19343d2834115d2383a793cc5b0c9a207c31e8e07212e14ac3d281450af236f67108a9d06d602bc28f8b8509cd316e62d8e07128a1f9c2938bdf0a56207c001894b129225344a98dbd12aa40ec4a392d51c16256a6dec003129a38146de962f222e256a62dc9510a4e14ac0018c5b028a25244a5894d24a2256a62dc9530a56149c3f38bdf1c0e255c40f894b1292178c3cf8c5b1e4e58bc984895a9c0f425c1a383450062207c3d290d110161cd44ab8e0711ae5b8c92450358fce2f7c81a525597be5b52786c939136e3c2c4d3498f850a24a209fc7cd128a1e9400187c122321e94001814924aa263c07cd02b1c1e00bc015813f2c6a03e41d38e2a931f263c4a68f0d0ac261dc78589369c1f383c815498f931e24bc785898ca4ab26e44d48f0b1275494ec3b8561129949462b09876a49314ac4a45097a12e425640f90949b7b1584702823f1b7a0ba435e87d6a12f254c293852b103e425a91fc0411341425e3f38bdf212d44664ad894d129624347858bef1251425e30e90358f4a40d4b6a5095a6b643446e24e07903e425470390d09ca714ac33890e299373f1c4964ae19b1e25444aa8c9b15c2394c84b895c9ca7149c888890d2356254c9ba8e52a12f2b842939111002646ac924895295c320dc84b87a70ca62ba4570923f1219425e4a985e5212e243488881650a52))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3407b8a7504bd2e861428bc52d22390441b82852d222e84720c7cd2f0230925d0c23b05ce13740f0894b2d223d442fb82850f4e0b9c3e682a320c6639c3558727237a1a8a142cbc509ba07843d3824f10722e8414289a522522ba432680f8850b2e845e2824f0bee5a444d592231e3a0a1448a4ba1978a13740f08e412d222e8441c823b05ce3d443d387c49ea3194c32d8f509c832f1426e81e1174220e431e895097430b9c11d8ba0978b13740f088e905ce1f3411d824f05462f144bc8e412d22261432988351f522e843e54fa98a563ea44bb4e4192f207843d3861d05ce08ec151897f1c823f144c2906319ce1aac4c18cc10c2a03dcbf38c792a9609f49934fc5906a2e846f04f1d85ce08ec12d8ab3049e0104bbf4ed394b2309247cd0d3129523a611d8a1706622e3c35598092936060481f88e90bee363c47c8c751da6269c0f085e31f8a2682769c331142e3c7411d949b171e14d4048847b1da53c7611d8a170d560cc4c048181207e23a42fb8d8f05ce1a8c353872b227640ec28c48f985ce608a474d03f0ea62e3c198949b0122285c23d86ab04763c743e68281156621ac07b88f90d9a19fc6c78dc711d213ec0f090f3033123a650b903f0ea608ec1988f1d171e11eca4d8091050221ac47c86cd15666024344888f01b6042c0a4801d11d22e3c198949b0122285c23d823b04ae1e7c2d8853d0aed40fe50b8b8f08f60cc4a4d809104763c74c04886b111e2e8c1408ab301b603942fd9236a07700ec140825a9fb344443368299045a14a481f4fc58a7a1e7a767c657233d3a8601d825f01ee3a322fdc5fb1d9d0e661cc8ea09f57159c3ea4ea38c12180c1de8fed209201940db8ba29bcf0eb4ac84d2b8a0200c23e1c7c31d19347e6be85a90a993236327805a95f30f5c28c804d15d62be43f148cd87ee23341e14c698bd208fc3cf4b5d89821c0c6f34a71847229c2560c85710ce220c8ef8850956f32343ea89f8812b02a485b845f2b21019604a809900c926fe0e88faa90ef1e8c076963c8f87044c08e8ed100491756a2a8aa68a3f255c0d786591e0e5584042895b12962534126c50d25d1034e04280d3107244a4599967a81a75e440698659035f0214b3d40d3810a5e4406987a72cf5034e04297912cf6021478382952f222adc37e8643244a34acab0803b14b24332042c95d0cca03241268085035e034c28f8da32cb9147e295902081a703240d7824d01a625720d7c665010a032414a918f12ba07848948d4907ca46ba042c0c90a3e0212069d12901a50216042824d12ba06bc49484dd9296434c4a6424d8192093426e851f83c20af428f894489bb032426e824d8cca0a548c785d5049a1854309812107aa0f2c86d8aa91a3e00922eac665052a463c78392391a920fec20c8ea31009137626e80c90f4e199428f894524c238ac1e595d88a3f0aa43e1911289bb199412684dc835f26fc4f8910713d5032606480850cca2574494829b1f8e251415e81af09ba17343d3863d264e210a26ec61510ee184a0d7c08501920a6c4ae80d30a5648e456040c992ba03243dd81af04d70af4b7b41af92ba3f14064946881e326e42b089a881a7368c6b440c98cca25740d78f07019255846348da31ad9032633281af1e0e1e9c4ae8fd901a6046430a8b5d203a28f406480f10cca046430b8009128a1e9c99390ed2e86147a069c665010a3f64b938945002614ac26e81af0f4e4c9c0698f072ac235241fd83fd260609ac81d82790baa0484012806f00621cf4aff86a30d56256c3e891d9195940ee1378047203a18522eac01309ba3c1c2ea426b92ba09ac30b861521da4074053851f1a7b16043f745d584f20484bf380251a7a17540554fd9a69606ba26ec4dd07aa10fa0d7c24d0cca1854309812102323f641ea80250796521c0d7919100162c1a7ecc1e1227652ea5bfd135005e44ea078c7a71a92191c0788a9290ef23dc1ea83cb096502164ae866516fe021481a87bb10ee3f6281ad86b0db223dc309904f0d4d3f666d187ea90ef1994415887701a502165bf8085057a53225bfc6651e6a2dfc970804e96ff5e445bf86651e6a1fc4c3586d92fce184c89d83d5079600bc89a84b29e0f4c649c44eb78c9a3ada751c6db203a2aa468fc0472be52e5e06590aa8f8720e415444b38d461a9c257846081a7034c2819113096604fc5cb87c303c12e5e09f895d0966255c889967d04c51f0e76f967a83f742fc4a540d39a3e137429587cb096604fc88987c32eb21e84c2c967b049a1bdc0fd80d3039207545cb4d1f8a56004c8898d1e9b2b00bc01585ae8967138c41a866b0a56004c6ca843f074e48bc25983e12356347a259c8350cd614ac55a84b32eb12b9e41c8ae698d70a5c69741578f76055c09f895c9187230c1e241579d46000c0ab894f1e0e255cadf8156945300bc01585a92bf5055e37e81572f361e9c4ad8ea318d628a405b8b010b513ebe3d38c6b06d628a2145c28b001e030c26480651cb200ec5e54f838c823c9e1f284129d471eec4ae4e87896231aa6a2c2951a891eee4ab870112a9055e4aa975d2f36255c0ab895d0dfa28a43d28815233231ac32d864d027e16a43dd8e0792aa25444868c4f9cd624a23ddc02f102a313c3f041579d46023cbae81570c9a3a8c00186f113ce27ac4f6870f0e1a1eec4e39229232a) (ReplayFast.packedGroup 6 0x3b6a250c2e705020a243ea8cf320c611ec11d8ab3037a21ac451888f09ea1e7c2fd80df031614e47988eda85030a0417384f30f9a023c07887d520c611ec00189bd0ace27bc8458a41130e1cfc1978a0f091642a435f89d7049e0a8c9df886b114657f4355823b156629bc77e83d711e60adc4cd86fd0a7e14e425f84a08503023c0788281130d26864e0879e8e7f13cc3e6808f01e2000c83189ef0d7e275c12782a3277e261c355980903021a8c353873f22760a04537481f904e62ec40f47418f52209c5888bc50e864b0a39bc8270f521ce45e240f1811e2564474882709e60a243a090d101e2106c39b8956903f209c5e28d6514891cde001894d05ce422c3ea8cf30476418c23d8867156626d43cf80df10a217b44a940f191d20b9c11d84f30e6e0a2412d803b1566000c4f389b929de418c3ea908b08f633cc078886716aa26d44cb879f01be207c428474185ce08ec47484f30e6e0a2412d803b1566000c0ec874113ce26e4a7790630faa422c23d8cf301e221ac4338b55114626d44cb8efd0f3e0adc06f89c12792003c1d0839908211d0601782890e820b9c11d825b008213cc00182e70476418c35586a122763dbc537897b93561afc4d247378512000c27982e719ce26ec55986a585ce418c3ea856712f513ce474800305ce08ec3a990630faa1aac23d84f315de19fc35e8d8f16361cdc559825b19e6239400e88fb1406293411d86a5134213fc79d879e949b1af423d8a4d0d4a13fc4d04a0391d2418c35584f315de19fc6c78b1b14061cde411824f04fa0a1c8a5822d0cc6480c3c7873700620d0c87c4a03a0c613ec35e82e70faa11ec2d88ab319e63bdc4bdc8e50d4b11ec173823b0d4a26d43cf44f3963613cc64d82e70faa418c23d875304760a0c5d5879f19e6316c8a980df10ce3cec8aa44f399360b9c3ea906308f61aac4748823000608ec4bd879f199a1a944c186a30302280c27982b0940708ec17388e920c61aac64d808f199a1f5423d800312f61e7c35289830d421f34656859f2276280c7b746a58be61af43524ccd8e521cbc4c18e051301326e0018c9b09ea25ea64dc2e70faa418c23d88e90b62000c047823b193642a41418bab04b633cc0de84ff1dee26d44334c9b89f623a42d88003011e326c17387d520c611ec1418bab19e606f427a8ef6993713d44de4c878ed21cd495c9104984b170c8ee47b5904620443da92c2978b20349af880a9637023c4ac4aef91d2000c04782e704762bbc58d89e91b1e26e44e98bc503821f5c559891f0aca159c0838867136a36ac32b91f321dd2c6e474882300061f9c173823b049e1ca43508441184a2c4429091e3163616042cf95e504fa44ec2e1825b0a222f7c91f8f0d0f3e150c2f18c658ac22692612c32d1e42602258dc729104614848f192ab22a12bbe4748823011e0b9c1278b1b01ee31e45778bc5851227a258dc8e910462c6c1a18341006243443dad20309b61ed25d0c3a7096d2c6e474882316361da440887350062185441180cb1a312c6e6e388e91046167c86887372bca138c2e1861911d2000c1d7913b0d4226e44ee899709ea4292577c7290d4623dc55bc663233d29d6256913b0c311a9671b86890d4926d629e84f901b6597a474ca7519851a969e482b683670b9c11d82831756454c731408f91d2023c8318d8f156e04fc35586a503661afc4e18f05136927060de93a90bf51a963d2813f103a1a92031cab700c60b9c57789c1217e26c2577cab70f9a04fc76946a596a61ca4406832d016e60242d48181095a1a92047c08f156f000c474c06312b9023e047894c86d72c041b5408f85ce018c04788e9027e29d66128a5f8ab6253a474c7cd13822adc29387cb94be26c20d9cf5d1391023e0d9808f0f9209f48318ab30d5612d607b8614811f12d403182e70f9a08ec333895d011e1f5409f87cb04b64a444db897c8f971f543e68fbf14b112d6173823b00c62574632827d04b600ec09f80030f9a1f5428a8a58850b0a6469741b38366018e173823b050a018c2938ccd00c623a441c828514ea149c3f387cd04fa1f1c3d3967b0a4e20e413e87cb0cce12d2474ca7511d2093c4c290630d7e1aac4bf8433049e2acc07b86150cce326a53ac063050a29d4173823b0a4e093c2198ccc94eb018c142852705ce08ec88884b504b600ec61f44b5849e263c4864063929e018c14288e905ce1f3411d8cfb20c61f54355847b096a17dc53a80f7037a321c704886b111e095c0a48fd9021626dc06d8f4727c129d603184b505ce418c3558285047631e412f803b1dbe093c28c83d90866197c41b939d045a095a25ac95105ce2b344a690631b1e0b9c3558063050a08ec151816114ea097c01d85190a2a03cc29483dd1e462bbcb0b80210046347c2a98d7d096a47c40d08c9c94eb418c17387d51efe19fc23d8cfb159a08ec07f886b10ae228c441988289bb251c7ec890c80c7018cb48895680c70b9c3ea906308f61aac14284fb0476018c26e89c51386272484582570cce185407b825f0136376c77b44dd80c60b9c3f390630d560a1411d82a3159a254412b866716363a8428c83d907a256cc3e186150b5653b46f74063929e25444ab828505ce418c355864d0c2a03dc63c823b04be3b7c03181271c850a16173823b049e1374142894b17423b1c4e190630d56)) (q (ReplayFast.packedGroup 6 0x33cc64689570f123d643d2895d1292177c309861501e20f641e888f7277612cc351933b09425d9c7d845df929234bc6468957106a1e2457085df199a42cc0c78024999b3d644a883ef1999177e29387a50f42008400f85110a2a0f7479180a901420294004816114164c3c16885df016e176a697cc8d12ae1e247ac87a51a5e2572679cc8d12ae1e2429387a512ba3d641608cad15c234146798d2f8cd648a44a48d19929a37c48fa4cf3991a255c3c48527058232b45708d0512a220d47ac87a7204248d49168949004a0fbc0c78ccd8dfa2caa656c65f19371bcc57a4c8d8f121f347ac87a512ba1d4cb3c9305129e149c646892905824e6c0908ddb129a30fc5f38c731d1a3b5c73f902103aa0724a9894e90f4a1e8405994d9233532363c487a512ba3d643e687532cf24c144a785270e0e1e841278c8d129a30fc5f38c731dae0f643f687eb0b02153c6c1803313f60284b9381932ece4cfc5c14c8d8f4a25746ed8f588f131e944ae8f590f4e07844a687891917376c4ab47898f4a25743d381e1129a252c5d78f590f12321e64389508f131e9c0f0894b129a15843d2895d129a16447ac8ccb12aa1e24c624c879d921644665904d10f2236c70685e30b2215841f993fd0896150a08bc7cd0dfa1e944ae96330f42149c5f385151dae0f64551803313f6064c08b8d8530c9177e2ef85af0bb5012602487d098f341e4989487190e20b5c05a90e8972b25445c5894896df1aa42568e3482df19740b740d1803e03425aac82522a1234601795491a99070e0f681c287ef23441fb4b1b97c626ba588c009261d0c8e9c48322961f031c577d63700df01bc0554ac7823e0a4c116866302fe2b1c3d68014958f0a4c331811f045a05fc55486e5228a186a559c8350b9a63143c684db22761a8254fc65516ee07c4572434d869a24d2537c19f032e01ec03884550049293601580b2946b3c544a84a038ac226d64da895a93ef1aa43b786a293770e040be817f02764cb2135c26b04c526e630b83a7153d26d661089509343196c39c88c912b6000c4d0894c935b0cb466749a1827e458c093894711e74e844a748e98a86110466886ab1abd23263d386411d0e3eba42ec5731b65004642e801091431ea4254489d8fa62e543f6487789b634742eb48618a320f641e8901327bd200e33784e3191643446fb8735306512a6411921b191e1cd425447ad8cd2047ca6f82728e7f200c64346a580160092344c663165d17b60208b6e8a7f1b4463a453db0d61b6430997e708fe602a29cce0b0db261ac3d38145102a14f481a88f70a7228d443b80c91d6d14f63d386d90c2661ac79a92e1227114e636c986b11ee1a8c39e90750f4e1b643098647083240aa109cdbb04250b264fc951b059113fe3af88bd11911286b4a961287334e240b9433592ea01744a142e785262d12140c035191a2cc212fc25f0ace1594435425f8faa1f4417a86c910d507ce2928b0e83832c3c01241b380f229b2078c6150226047470c40e788be293a02ec0f100ba2572036c52522b101760738b1b04ae05240d982e70faa095c0a4906308f601740de823b051233d442b886700da220c4468bc72f8a042a036d06305ce1f5423d805d037a01b411d828919ea215c43591551106228cc3440e7811e25642d882e70faa039c1448cf30476017417387d520c611ec4e0879f037a16c412d84ff03663bda073c05d20c606f417387d508f601b411d81c10f5a0a1ca4d825b19e6455407384ff04bd06ce02e9063037a0b9c3ea847b036607ca12fc53d1ded039e831808f04761e7c56386893011017611d82e700b901b6173823b00da017602e8c7880db01b417380f10ea6339c84587d520c611ec2b3886b114614e429e888f04761e7c2fd80e512b901b603684fb05ce03c43ea906308f6422c12780e704be052414382a919e616c477b425f81ce0cd483186bf05ce1f548458ce70a7d039e151824f011e03c43a990630d561afc17387d500da13ec23d908b047626f44eb9423207a471430a8ea101ee3b8412f809b1dee16c4299406d811e128407889ad10c2227443e885913ee0a0417387d520c608ec036825f09fe0e643cf80e70565128614080f10ea6418c35f908b05ce339c3ea8335094226c4072853f80da0244b2f853901b642b4450406da0c60b9c3ea847b2116339c42b886b1106228c03644a1866a0b9c673885910c221f444e806d80da14e21ccc85900d90cd617391b081cf0cd40738e7085030b9c04780f10ea61f54831847b211614d485f8567215226c443380e5236206ce17387d50ace418c23d823b136a2682078c2e7000613cc83187d508f60a041448ab319e606f442b886b1106228c07881b319ce14e4250806c836726ec85f89aa81e323a427980f105020a2417387d519e6418c23d8ab3037a007447d88670b6213ec77b8399130a1a940d986cc87330b9c3ea8281051233cc831847b156606f443588a319ce0e6429cc2e704760accb2f81e31df90e6683188e905020a2455981bd05ce1f54679823b08f613ec2d88ef70a7a1e7c06f93c905ce23a407882810512418c55981bd0faa33cc11d847b10d6096c29c888f0bf61afc5208895007617b41cc8f370a7e08447a68365065e018470f453f92fe2d544bb4539a0c60a041448ab3037a0b9c3ea8cf308f621ac44785fb0742) (q (ReplayFast.packedGroup 6 0x270c4e284c5226261e45204637926a24bc75f8bb68c6714d49b48f0d0e0e1ec4619875d0c6618dc26287d89e1b4da44e28995176e2b74751c70f169d08861448221138a26544e8891d099204140078ea30ecd088629a8c330c6630441104f05a4ee257277ec1e7169d3b8646082609db749dc4ae9277223a2dd47c64083862e020a769c6d90c260f647964eb7815207547e880249d4f3afc8a04dcb8f3608f46e586049d430a1c7534e878662439a73cc09502dd39c61fe84d90879146e17882611fda00ec30283af0a3537666ec8d209cc70bcc90787d29cc32cd48f14e5586f63872721d06b0f83375c3e04b97a98a136c2708b9700613906578858d0ade15c44524e25999252d498b4e038e1a283a60cc113183110eec808613087e10ec5c286f68877184c21f843b0db63c3a544ce03002a2a2270cc8f721bd2a2608f8667052e411c5444e09822619346f9c41b06d6442a6f7c24320f53716017802b0b51173e2e785d100ed22ee45d83d902e536ce24f8ba29b63002cac84dab853241122a8c5810aa2368a6d2c90d17fa251a3b1d1cf0ec53656356897e9b0b044c09f8e61102a0514656927923311fe606087f89b072f3c4254d7d805e1cd48904d4d8c3239e430b4d2f806a4222671c02f0f4648ec6714cf3929e251c4ab812724f5336e416829a999b0c5c8324cb587a2293a656c1130b5200c4ad28dc4991b1ba4a3647a787b21e9a1b7c1130a4e2ad20e7c1cf06dd314609d8c50885f007c21781cb1541315e08f874d052e30e42878276886301342188024983f5f9c30c4b73945a186259dc6611dc52cde8a4836494d70a3c061914906c60b741b24a51830a061c50848d79c4a246a426c3d10c221f0e9c48aac83b7076c38391d50fd5076e0ed8a0f0e0e34849f887d30fa202740d8846d1481076e383875f03b62f5a3d8c7071b761d7a0e9c1d303aa00d43d883d1271253a413c47b197ce016cc80424782ae091a3d3c6e50c351e9608882e68f1346449ed469f813a3bda0b0d1c312a90256015807f012a00240b0869f048646ca34fd5d71afa058404a802d18fa1a7a385c7a107f635da34fc5190e56007c90b4161ae2e025603f854f02c2293c05b80951af90586527802d2bae02dc6be8463004201fc6d893e11a0e146492382d902c201fc57d8b3a8653491c28c4247865227a20b0c07f005a1a7c0b08a4f05ae35f404a84631b6212040758e8c812b01fc1688ffd08ae2fa404a802482c3091c5b98160848f0f44004870b0d3e01fc01596690486091c395854e848f64048e282468e57002401581a31afa1464828845314a602a49a9832a8e1701fc015811324c21c2c2a78d7d275e1464aec845308be00940d180a920a11c2e08993af0226498403f869f1ffa090cc808667048f5dc430c81d5048d1a7e03f8a6a8bbf1c2cc5745cd8d7a1aec5d144dd9b4a25621bfc1950049092e76f80848367336c4d341659f76602a08bc8d712f9044e3d2895d1eb2044c4ad814512ae1c1c08b894502ca01d465a41658f4a25744a685910226256c0a287a72e39045e089895b028a255c7ac87a512ba059408b83110f4206ca0b2c11312b605144ab8f590f4a25740b28117028a1e9c0278a21183d0596089895b028a255c7ac87a512ba045c027845725de009208bcddb1299044e125894f024e13744a68df10ab6045c125894f02261e24646895715c21e944ae81651afe1bf45d4416586fe1e24646895702262b840b289450b9a0674018819f032e092c4a784dd129a156c3d080710faa0b641688313128e0bc4494804d225917363d086a70d52341472a910926750596125894f09ba25342ad81130f1232344ab8ae1024e1e9c57889470b9a05948888299045a1cb4294884c8b9b1e944ae87a10552166c7008d7e89bb137437e824b129e1e94c6644dd8b9a044c3c48c8d12ae2b8435186a108ae117c26e80251d06065c39589452a62023c49444dd8f1232344ab811315c21734350845f0d461e944ae824b0bbe251434f80eb0e56013449482a90292315c26e472b8a3214542948f228d3f007c0d096c529da153a2efc7a1033e58dc8c145cd86fe044c3c48c8d12ae2b843d2895d0496049c3558d051a3e1a642e6894500f22cda2e6c7a5049632344ab87890f4e1e848ec894702ca166c154437f8f1232344ab811315c21cac1bf8df314a21a7c22e86d50aa615344fd80791f0e14646bd85290012450a1bfc789191a255c0898ae10e56092c4a7894d0ab60dfc9fd86a086ff092c4a7894d0ab637c409381178882150a089cc8d12ae1e243d2895d1eb21e9c76f894906fe25542e681131be63462089c7a706fe25542e68c8d12ae1e2476f89490cbe092c7ac87a512ba1e847138d190226476c6568875009a166cc7587b10a29044e3c48c8d12ae0dfc4aa98c507a20f643d385cd1c121e9412587a11a3e044c15488f7128a1a8c8c2933b26a64b6c08b41138f421f0c08e81130a960094250d6372b210dfe125894f1eb21e94a6d424b991a255c3c487a51eb21e9c3d08527106a33cc25085df0de617344aa824b0a2a17ac6f880a9014a4bcc2f0879f1b2a136c1bf962e8bbf12846798c8d12ae20d43c485270f4a1e845708d050dae144428a80a9014a4bcc2f0900509b61db48a18c090b5e32740048d951a0e0682250cc8d12ae20d43d392351a5e) (ReplayFast.packedGroup 6 0xc263ec824302261e8a171c7d905c601c4089881d26520e0433580131a8a123c1218319191e16f468380b723220c24406887109be63ac39481a3090e00248e0448f8fb201c41c0866b1a8a123a2dec113103a323c18c866b231243a426c93aa870301c427d980305c60e04a258d8f17290e06038881d129e15ac0898b530e52203405b918927f62d4c25687290d410de64a68db9129d0b8e1c082e306f201c457b867287030de41718071129e13ec2968c710b790de6171894f0ad61f3432989b512ad0b8e1c080710006044c3e6864d0fb2015c6a287b70e723824171880106f11ede038864d0fb2015c001894d09e2253c2b587b70f9a15ac79987d08fb301c4001894d129e13ec278856b26c50e0627d807100061f646d58381128e3394494438180ae0e023ecc071134219ce6c78003129e13ec80f437993360de432143838bde2eb2038c4fb0ce6253415e894503c225740898071182e0aa4c76969c80e3049c27d8071070619cc4a69469006b078415e80348ce7253c4ae858709e20e0c2b586730a0a0ebcb8598c52e4519ce4a7838312ba161c3f586fd1bd60f9433947b7875e1412339d21312b91756046806a870701c44a7856b070606bc4a64425981625221c1c4fb03c20e0c60b87b687070e0c27d8951129e15ac33a82bd2c5e1f64463438380e2253c4ae84fb0706253415e972716450e0e2b581af92a232244a44071929e257427d85d503c225342c380711ada251427d85d503c225344a7895d217e0b64339856b140e01c42c396c912521fbcb9f8243065a2e0c16881972b8244b2038c4fb0baa07842d3894f084a06bc335895d129a161c2b58113157a20dc15489450fd61fbc37e832d1c2e08ac11287d1217e1aac16c878d00e2137c26c838322d200c2038c7d10d561e3426f84d9004a00c403880b88ce7253c21285d5035e19ac4ae84fb03c22534339824b106e161c3f586fd109e1aac668484fa7fe1e32339c94f0baa5b2449484fb12ba07844a68587022632ea0d7c4fb0f9a06ba2eac9bb0cb210944ae87cd09f6044c093884f0baa147c33982bd16420ff41fd87eb2e7e1bf43218e35033a0502590ce010c81213e4dd8659129e25742b58113109e0f9490949bb93761964212895d09f6044c042824b182e049c3f586fd0c82190c20c8e28937719644a78f6b0cb210944a787cd09f615ac09389bb2956147c15e895116422c5e78a894c9377257427d856b022635bc15e894d177a0f94427ce4d140d109658b96c9190a253c4ae84fb18ae0af44a68587162e093c427867102260a6464385d502de1f143e4833d0fd65cfc37e864107f61094527807b13760b422eac94f0ad61752642c84f0f9a3214b3d8c87929e257427d8c57057a25342c386710ad608b441b8e011c2d3216b648b1698af25144a78ec7162f213c27d894f162e07842de8c1712512c5e089884f129e253458b98ed146a255a58bc1130ce21f344948bef108625744a6884f09f6305c4a984f1190d213e338884e8f5b1eb461c83d515512bde08989a1137900d601a8d2f2a963302415d197003e435a414d2172285035605280d48a07256c089882b15ee140c4148929027e20ac984814502ae25741aa826a8a072bdc281895b1056044c4148945162e04fc027894d1d0e257258bcc851295140e4ad8b170a052bde4ad8b1718ae140e28186ab3082572c089907f15ed315e4ad894718ae15e44a84da582262b9c3268ae301f1315e03a894d223a05140ab894512aa255c2f286ad18ad32867a5893a98af1a343478445088e2942603c79f0d1a1a3c11f84470886060c5184b1792b605144ab8b17223a2554295811329f219c458b890d0a56044ca7c866512a214ac0898fd5189d2c5e41581130a561f1ca7c86710cca051414d930902ae255c4aa89510d5a3692568c07b05a129b61e0855f17f129768268a0e944f42445d14a13962e289a4f7c1130a5240ca4e5c11318e62b8a125c11314ba0a1412549bd80061ce4321864107fa0fec71a849583ea12524cdcdc5102620440898846848b09148f047d9822663b2339c9450fce0aa231bd1d327110b8e089864d0e720b8c6f58c471a124c0c350936f028118ce50989c888770f5c294843a8c431abc69085370fa110b619682b08703047c32d811315a2411c30b8c57085a2a2218cc113101e202c1a38735195908869468bcf22d661ea02dd13d223a016c1108a21009a54ca110c05b062e1f92073d277223a44f45ba9447048636fc36c8a210dbe364c026817306e24304c08919c80b744f488e8b751e0a016c18380e70442272c4f789e1194226f2110cb75223a3c1402d830701ce49dc89e94471e5e1aac3108221180d039e70a80792016039c536405b9db63c1400a913d223a2dd41aa805b1e5e38543f280890d560c644e589ef13363d544f0431987020c6431b893c870325844b789671eaa25aa18cc23b063226644e489df13aa49041448d37251a4ccc42583bd17450c661448dd701ca0c647258991138627143ae875f30f2131451f43199bae2bf442588a706321d7c3b387070992265218cce990425016e6df9277227a447402d8ed306325322110cb75223a36fc782913d0c6e19cc00a927704420c641c080891c290e0678683550c66375c3ec431986320e041be91fe9e1b264465089948fb359f461d875d0fd6)))) (q (q (ReplayFast.packedGroup 6 0x49c32d8409099206bc4ae8c0b0ab62534b1981130dfa37ac142c077242a347a0d7c0f1129e023c0019163129a251c2ad8c5481e3023c32d81130a0600d44a58ae30a4e1d3449489472356255c0788a1912a103c6047865b0226140c01a894b15c6149c3a68929128e5e2c078408f822606bc047894f0a0604fc29382e30f9a59ec1428c6b010a24a2047c953022616c4333808f31da255c093829712b601d46f88906852f156c9828cd4811f06bc089829713de5b4c3388d410a523b7c13e892909ca256c41b808e89cb16c44a98145102a2574272866d99162532272c1450a52013c53d85150a22117401d8d3509c90a5e2d88127128e030c4a48297028a2cfc4ab429792a6252400a85b1024e251c333895b0ab615bc4a6800312ba4c144ab866d13360a5c54688f512a1266e4a9895b000625744a380c3125210cc850920f142d23d65918333167223d2333c5b1035e044c333829931da27bc4ab8949024e302a48bcb931291241e0d7829913de5b52333c5b1024e612a0d7c94b03c200d44a6850309e2089c97d894b03c2253401a8503044e241c0d7894f12b605140898bef1e6a20545c8895c835f199c33881ae920f252c01a850312b6044c14c8ad322564382463c94b006a256c0a289570a06253c2648bf7129a013c46393091251235624a86a2918f000c15e895d04ae2512145c5f70f9a1d4c145967b00062c5a145c9490d7e1d4c2d88947006a252c08987cd1e2a25340018843051624343739056906f04fc4a78003129a00d44a5883712a121c668b8dd8909f000c4a6813f129e00d44a58837a6f23c544ab482b995216e43e887d51e2611d499b480188be40c48e947d98f3235cc3e847c58e5e46645df8c5283df192c6e3872f0f5207ba3ddc7d10faa47ac0df91568f6f479c312886701b242b23c3c4db09c220eca938aa915b602bc0668b1f1429108e682933b0f1a3f3c211802508a212da3bcc2f52cc51cd63aa84930f0e1f4a339c2911cf50ea608f8ff72646185c355848727124fbc1e583d10752570400a8b6b0aa6020c4ad8c7f129519963d08bc48cbf487429844c7867e478c39a803101961de42ee44bb803612ec71e86c1098e15643b385c103be030c65c463d8a3200ec5254637941a278a2dec2890fa62ea487d82f70e321c5c18c88a48b5b294c79745a59076198c1168c27233d14ae48e8ccb123d147e48b8514891f421c4a7408f810a00d44a5848f024e02140478945006a251c4a5824f0226253c06185bb0ab61454288894d1e564ebca80448f810a25740478945049e1f3428a85110792293c48b832d2b510c662b78eec861341345a787ee859741345a74085928e0b2c0428527049e018a165c13f059652fa171c113221d0b2e04282cb05c6199c53080f085c702141b789572bfa2552166c113275e2f9a165c13f010a0dbc293895d1f8e25140898ed72bb10abe2c9884a84d743c47624085806a252a03bcd310b4901c6107916e80731eec8a0403589f600d4135829500e220e401c863d055d00e64a88039010a13ec03b894d175e158497486bf14c6266203bc26b010a00d403884fb059620e40f08ae9057a044c58a829505c60b3403b85c70c6e5582171caa9062a115cbad42cd84f609cc4159388859713ec01a8039052a0214a7782d912aa2524a5385e52c5909ae165826b0f9a0b34501894c859b13ec15e8945059609aca878950859702144ab426b810a255c01c80350596193427d8085151244fc6a489b901ee09aa165c4fb055f07844a6808500e204fc2d6895c84d725244868b51128d0936b9390e6810b00d427d8071027e257408982cd03c2253404292430cbe09ac37e8ab30b225c8a125c19d30cd03e62f18952810b13ec01a8071059a07844a6856100722524c3b895080a31a8c9578792806b01c40288839006a04fc3e6808501f22ba4b3d40f9810a01c401a84fb027e257407c8fc7128a0af412640f9927a24dc27d8071027e25746108561129a0af47218944810b00d4028803900e223545454051807213ec038811300a2021441a82e3129a07843298de10e4e393414d82af2c1a474c9c94085925200d427d8957010a0af44a886bf27790216171894c80a300d427d8071027e257408982e3129a078415e8051128a24a414d8fc7209620d43e24063822620d484c4035806a2534278803909f601c409f895d010a018c2c896d4810b01c40898ae705c500d601c84fb03c200d4031c64d022603e201ac07102262b9c27d81e1007204fc4ae8035106a378403186fd04d5018e3268113279637ac0ac89b8806b13ec15e807102262b9c6148945007200d427d87cd00c645da01cc7cd09f601c409f895d022614ac1658907156a02141258309063225340f0826b02261bf43dd93cb0072056474643198f9a01c4295813f0596092c0898ab509f60c24171c92920b6251a165c07102260b2c3e684fb00e204fc295830912521f3427d8071027e14ac18482e3063230a44a2848f00e204fc4ae8cb312fe1afc3e9448f80e204fc4ae8cb313090c663e684fb00e204fc295830905c620e46868319070340044a242e380e213ec15e82e304990c6609f9113256109364a6824d12ad0c260898b0d0a3d0b8e08982cb906a440a038c071129e0c2416540718fb201c4b218d45129e000c4a682e312ae13ec29686651469) (ReplayFast.packedGroup 6 0x1f4486811300ea013c06485290a220f4c0b28929053630443e486ab01e50326031895b028a255c281816280c7021401a805712a6044c3e696790192149c41a87c701a6018c61f82650f45034e08980c900ae254c04287cd2cf220d48818949006a149c5708e0f18123462064c085006a015c4a987cd2cf2254403e890d0226253c06489490a5219ac6cf87c9128e0a6c78b982f01a654544a240d39c8238fa064c94f00ae254c03e890d012b0fbc66c917e810b00d402b895300fa2434064895d1dbe25241f780f101a624a402b8035012a03244ae895b12a60dbc04289cb0cd9034e03e8057006a032476f894912a60fbc486895d01a6255c1b780f1824e45fa069c057006a03244ae89531bb64c144a6894f0a4e31cc16682c1231a074c9cd40c9806a0a5c09f894f0006253402b90ff12a5025601a805712a601f448687cd028a140c4ab894f1dbe023e6368948806b252c01a850300ae0784093808f01a6251a047c057129600d44ad850303c2253411384f12f224d8a02bc08f00fa044c02b8503027e00d44a591ab0a4e255c0af80cb162a20e489485db1252369405a80b70702254435f87d305b239f40e182d280af049c02b8753012a000c064894701e2256c40a80d31296456c67940d3929e089c5ff40c9812a000c6f88057129e03244a58035044e256c069912326c5034e4a78057012a0324410807d118e2522064c7531042023c1a18c192216456c4a480c912b6571c5db40c99042456c3e6922b02ad025602b809512b603243a9812700fa044c4a594a7035e01d411393631faa034c29641af9296589c79a82bd06f224a2064c09512b6257402b812701923cd40b191231add058e3a9894f19e620b46df93908193256c02b875300fa03240ab8cf281932df466d915a812b257402b894f011e03244a886bf006a252c5d48cd10e1a1c3c4a6884b012a3e544a240c9806a252c02b875301e225744a7808f005601f4089864d1dbe2f6c4aa80c9052a39fc8c7859b1a9205041218077188e34bc37e8262819301f402b894f12ba1d4c01a894b1dbe2f6c4aa864d01e2023c0158113055240ac4a28e2902820cf41ec93531991015e4a78127011e01f44ab814512b6303c01a894b019225741548945012a25346f881631c02015a0b1c957028a256c2ad8c0f0192257401a894b0c3a2b8433f84988193023c03e8113103a42bc39793850535023e047894b006a140c4ad80c90226058c49491230a5a3f520b1c08f129600d428180c912b601d41bc408f8192023c03e8013121a044c0b191290cb22df48ad829506fa0dc44168821125220244ad838112a23894c02895482c703240478957129206bc4948157040225440b1894f050a0ebc5f3428580fa243435f8e6482c7023c0648949035e055c03e890d131e24a44ab820112a234e44a2800f022616c42648e5908260ebc1f281271816058c2ad894d12125762100c08f12ae25240d780c91b4a253c264864d00fa24340078113205638a41d7841482af24a44ab807d121a2524089895b0a0620b46df894f12aa055c73589510c9a40ac71483d9176e2b547b141af8192023c4ab81131c1e253c0d7895b105a36fc4aa922b17b625720d7c08f12ae03240898e0f129e132414a807d121a003c0d7864d231e3c9c98b41af811e255c06481131c1e253c4a886bf02c633444a6951515263564400938882c7255c4a886bf12aa2f6c6688cd48193023c064815f82be25242818035129604fc4ae894712ae058c3268951143224a40d78be7187e4d2caab41af822640244a6416380fa044c281803512962434007894730362f9c1d78d1082bf140c01a894b00fa044c32c8b7d05363c1c3d140c98192023c078895b128e33cc04781130cb2057c51e802f0e7a586caff8a9d1ef6080498e86a90d460fec6e28ed10edd057e4ab807d121a055cabe8bfc8193023c078895b129e251c4ab807d0c9a14e4027815f1296089cc1089490192232440a87431959057e4ab8edf0c9a251c03e890d022638444a440f1929e01f44ab8013121a044c3e68035129603c4326843b1292003c2648f830dfa19da078c03512961f344a7895712a20a2c41b884322b5023e03e8113028a194c84e895b006a252c02b8ae11f82393424a8c0f01e20a6c5be807712ca023a078c1130ca63f0424a8e4d1b3e01dc54a4057828a256c01a894b0ca601f408980571dbe37ac9768e2919c65472047c1451252057c4ad407d8226023c078894f024e058c4ab814531da256c4a380350186252c2dd855b129a000c8118095213a06bc03e8edf1bd64ebc8079215279e10020d7c65b0226107c72695d9074e4f3a0b1c0f1129e023c32d81130ea606bc4ad83df050a252414c89ef2da614a440a895d20460b8c4a684e502de00b40b183e519dd058ec5e81630c8d13960d7895b050a252408982992da620544ae80f10ea65bf2171c1131cf2013a14cc0f1129e023c0d7895b07be251c089829912521b9c79a8815128a37744ae42999296023c0d7895b07be251c0788b9b044e0af4c138944850b03c44a7808f035e256c1ef89470186049c59f41af8ea603c44a7808f0cb6044c0d789510d7e0a64145916312ba33445d4894d0dfa0a143204299806a252c3e680f1022627bcb698299106e210a0d7c035129606bc14bcedf129106be04780f1129e)) (q (ReplayFast.packedGroup 6 0xa4480872307de01d431340bd800637c437e88230bca17ac4a889530c961ea432083e52146148a03ac79f01c63b2c8d3406981e2023c41180031be225240278955129a02f4089807501122d244a9872f11422514034895b1626449a034c0690ace0bac2a38545088e11142c08811065a0acc15a823f030a2842089c0031be22524001894d08862d244a988a1128a044c4ad85650d76150c349868d0b1e061c0c2978e8227449c3b986ab079e254205ec0031be225244a68b4912a61ea439788a1128a060c05e895b239a01f487282d9085902f60c186bd05d21a3c349879b0bca0adc4a88541144a09fa03ac85711ce023c00180f11be216c44a4894d009e255427d8b4912a61ea4450894500ea314c87287cd239a01f42c0832d0afe0b645c34075811e013c4aa894901e22d244a9872f0f52208c5e2895b10461ea43978ae5114201d440580b706921f4c2e19700811f03c44a4804f12aa255c04796e512b6339c3d48003129a2e342b38565017a01d441385c5128e2de44098f892bf60d1c52080310916452442f8a0e817b1ea435786fd0e861d143ae94ad006212fc6b29149128d023e4a4800301e237c40278955224e473435582d91032023c2bc8b331a46109c4a8408f903200d44ac894726fa34cc4a987a918360824047875d1e7e12e425f9149011202f481283610bba0cb405fd35b21a1023e40c86fd1d62202c4068dbd0b020cb44a28f7314a24b1c508407da7864d24b1740638ab633443438a08809f00d40478533011e044c4a9804f121a049c0018df1129e253401a8959169a2ae405f83f300c649dc4a3937d0186366403e8951028a1f945f082d9166e255a0a2c5e30d561b4c5578957177261ba03ec07d2079018e4a78b4d024e10244ad806319a22544355903c8227023c4a7804f121a000c4a687a90e72044c32e864107ca2d32089c08f01e300d4299408f809e1494047890d01e2254c3d487390226171466781450ca2190462880770f46417416286a8828b044c40c895b009e24340a88957128e2544aae81451289044e027890d010a442c20d865121a2044ca5141518cae208c04241458f5222840a289568227254439c87a9128e044c4508dbd12ae20644ad81459432545449441138d5625140898a1d103245c2089c9450e721ea4001892900ba256c40c90731906442c86881f716dd03c6001894d01e2256c893881914aa1b64984962f12a2178c6fa40f18a4a25241f7803512b2013c047937d128e000c6f8894d228e2ae4069895101e224a4178805d142e251435580f3022604fe30c812d81ee3db413041138a1e0f641e884b3032e067c6d8802481e732d453840f1806a25644a3937d0a4a2524027890d023e2d1c4ab80f123464e243e983d119d103c608f80f11fee18641d7850f081e1044b35805f05b21d6c3e940f18d5640743e9804d202d023e4a4873712a6000c6f8894d2daa2ae42c088270b6e49dc4ad881f0f421cdc4a983ef121a451c04788bb12a2034e2f18b2703d2469a047c03512b20fbc8a388270006253449488c100ba251419f84c71022255c37e908b144649ac3cd884910a228e412e8cf511022e8c2ea80578aca397a027c0350292015c4a8808f0e521b443518c3d092a2524064895307de14cc00788230826013c25c85810f6a4f62064c7a925d9023e02b89510292000c4a6803512b2255c047894901921aac36c901d12b602243e88cd10aca253c6c8800f01a61cdc4a3835117fa3e1439a40d3806a25644a4800f0292254c1f78ab91e6e104c1d78d4d01ee4e5c6c68dd10eb249aa064c003129a015c4a88957011e252401a81490192034c4a9867b07de184c1d78f3681a725244ab814900061ea439b87391abe251c3518b51092a03dc324861907b24c0a064c003129a015c4a88957011e253c0a48127000637c44a68b4d2daa0f943d4873911aa1922047c03512b205241eb85251b22253c0938b4d017e01f41cf861912a603dc55c83f31ba2053c0a88207041a017cc50407d8d561b64668895a80af0524001894d006a256402b895700fa49dc4a38a01011e1494150894f024e23fc0618c4b017e0b642df82dd1c2a25143f280210d56130c5fe892903d63cf46cb408f806a015c4ab814900fa17dc001894d129219f4047895301921aac89390ff129d032693b894704222f64608894f12522064984408f80061ea439c8d43092a27da03ec05712ae00d44ac85f70292000c4a6895b18421afc2ad894f0a4a36444a48df1001e2f4c03e89530f521cdc39c8947025a350a042c7a91be501f61f78ab9179e451c5084075978a36f45bc4057800625346f88057081214944a781271b9e018c5ba93c3102e29544a38929152e2512031c94f12b6156c66885430d920e8c504405792921d4c01a8003129a14cc2d88823009e16042c7841b12a6178c1f781e91d95013e41180031be25b5429187a90e6e442c450841b07ca02dc7f88d50806b013c4ae8003129a04fc4a7803512b6021402b895312a2213c87f8948806b013c4ae8815022600d403185290f8e05144ab808512a2015c03e890d00ea49dc7ea8c4f12a901d640a811305363cd49848ff11b09018e0a28957009e257409f894f00ae254c03e808f1219013e02b806312b605144ab8503129e1f9c0278cbf1299013e02b895300c6256c0428951006a) (q (ReplayFast.packedGroup 6 0x25342c085428c9b1ca436886a10006192432686610c96291a326c6d10c2a2dfc77740778f5209fc32580768c931b44ae745ff9b1e140a2e4d44b0d1e247c4e99053127516f65278ad08b771a8c14086a0834f00d488581a7199d16de4118e610951166e2828507007e3b0a2bec58d1265154677f89988a830b0473f453981d61a42296c9111122260a294c69b1739149e505851089874644261450399a21f4c49a82f112f91396680802489bb164c52e44d7979e21c2266d1870165131e1419060897f08a40eb44b38e0a62ba251c10520a63a8412c809914ed125e108986106ca03046cb8e548917146443083d90c22602a23ec0c317710f7e1788283171e1f4c2b8856f0d7a3b64520833307bd11b636886a3187a1a8495d93d881c304d4070800117691196684866309ad111626685b902ba15f2221cca91b322e8a1aed20d23d106b6198915f06ba21fc52081ad1e2110ee19891611c7d10b64618a0e85bb084462588ff05b20b745e48766884f45ac1e1441f9ee21f9220ac729102e1b4c5f28a5306222a046bf441193821eda1efc8650b1a283a1c3c38b070e20c40e142a5903645943d482a4879f1a8495d879082a341340a843a98602090c13c8275052604921d1c6bd1f010e7e7bf8105174641249f343818506005c1778e5b008609843ce823d0a12141c1df83b1012e28e41b288890422042a1bec3bf23923e921bcd421008617fc6ea436fa13e14221b1d19107b21864138851886a31c1c83583ef2e8d0d0623a8fa086531a7ca0082e388ee396216ac00f00890b3613c8275023e0a82162c23d234d055e7a48156857b3d24b1d42b58c4e374486591a68567473489385251d6e145214dd0fd15f50a663c785c90f210a5e27186610f290a5611686888517138c330878c850b4fac2f58ad7169e43ca140c19d032e29bc018845126021a92132c68f0d2617c4236849710c5098e242847c844f20ec26d84e100622aa43b48341044a5ae20c1c1830189088611682930711081e14987ac83c32bb4b1d41d38bc62b5c7af41a7a1a2211a0c3c8a70429060e429888682d715cc5fc84792249059e75888bc82cb478c8c08a4481db2bfc80188a481d326bc5c789788143193c59880e916ce028480e81870c9e2cc405086d107ae320434c8166814303a45b383d71872193c76e85290c2e03dc3fe8b310d5649a401d8f2b02ca0284b1b8a4f143e03b416882d90fa627d4770894081db193c1eb80e9187249a45b380a12c6e05945248f9f0fbe25747958551290102860b2864f07ae03a461c87fd014249a47958b670c2e0fec640921703c2059c076815b194a12bc1698e951fb905960b280e907ae30e45b3864f16621ff405092691d823cac7cf86ab0f461ea48ba81672c6e292450f855311e2256a0b3c0e90c9e0f5c30b83fb03c2056c322416581d20f5c61c8b6724d23b0432783d701d230e459887fd24d23cac5b38f9f0d561e8c3d481671492287c2a9816482cf03a43278b3107ae02849348b671dba14a47cf86172b8a03b4b1b80a50fc20784422816b02ce0e1a050c0e916ce0f5c61c864f1f3e1ff459886ab0dc61bcc07681830f42074c10380a105a205960b2895a814302849344165834e0592103c64f16621b8c0c187a91f3e03a437983d718722d9c3fe86ab26ca49a4a769637279e1cac54141d38c9e2cc40c187a90f421bcc6e080e916ce0f5c61c87fd0c2e49a4b1b83fb1902074c9028465016e4d920e9d5492602081a0c1c64f166203a43798b6703060fec0c3d63724d1060e074864f07ae185c598827f1d0a1db468a40ed815249a2074c64f1dba14a47cf83d70c2e03dc59886ab03061b8c6e086d103a6046407580e901da2d840c382078a323cac4df82d4840316049b28da2830f0aa40c341d38c9e2cc40c186f307ae3ad471541afabfe068a0c1c64f00260f5c30b8b3103c206bc57585192c6e03b452d864f1dba14a459881af15d60f5c28c804d09ba1b64376801303c23e7c30b80f703a624a4422934d2c5e060a0e9c04d053e58dc07688f7014a26fc79582d511a254e423185511ad106be32783d7035e074c75a8e7e83c33e7c1eb864f166228dc64084a33145074e32783d70c2e046459895c50a3229246409530835f193c00983d70ffa185c598914d1c5623dc00480ed035e571419441af8c9e3b742948f9f07ae2cc414081af0c8a0ff471a41af8e761e8cc5186390871061e4b88975125625cc4b685bd12cd060e01d825c82cb1f4c16c82cf11e1058e14983a882bf1c9c3c841578a2214541e9964a82a33a2c5a741459cee4df2089c22d0e4e433c0b9870b073102f6116838915b6467c057909c80d3013c034852500eb049c4a7895500ea01f64ab80031be225344aa807d1ca6256a03ec957006a2564001894d169a10244aa87e700fa206c4a3937d01862ffc2ae8559194616fc8a48a6b06c60d9416c87e50d560ce438281e327e236dc349407d92ae000c4a68b4d0812255427d807d0f3e02f44a8957d16ba2eec1ca916b0442233205ed34d15f258ba03ec9550bca17ac4a88953073e2bac6d0926880eb000c6f8807512b6205c03e879f0bca37fc4a84075929e000c4a681271be2018e2ad85430886018a034c003009e25543f3894901e216c46f8808f0ea6208c03486fd017a01d40ec871521a230b44a940759d62) (ReplayFast.packedGroup 6 0x632c39281eb23951c4e2f590c927d10fb62f5871307d906a60fc81a88e2b0bcc52047058c26186433488f68dcf15748a444ff87e213fa031c4f500c51b763af84750ec9086699a89788427084c10c45fd8f3a4b3205ec6570179144e2c585128b771e6c2fe41458ca205122d7d2330b75076e35781da8a6b14d42d740058a6a0012003c535000d021e29a808688c314d423044678a6a119a2d3c5350b4d154e2a9894c8a9b15344a6454f8a9e2532352d69512991a4ea84894c8d235b144a6445988b225322a5c54b129901ce039894c80f301e44a6407f80fe2532229c453129916762ce894c8b3316644a6445d88ba2532227c44f1299117e22f894c88af115c4a646898ac240b205ec29301791a1e0178c968cfb1f34c734125a7120492089c66f022519ee1749842894f129c612467999be12da141c2831e7919deb928198838314940e0448d8cc61232338c29116d919b63d489bc86ef0ddc526466b861a1d82333c6551ce1199641288028cbf209c8c0465b8c9e28da140c19f0501032639780c88bf706f42fd46598dba21d2329c00312b91056c4f84148c9b4dec28f4555874e43b2214c5551299014e02989f0824b00940238aab0852049201ac0350cbd0b3601a82cc8c9300d48e345c3806a5afa2dbc0352135168601a91be8b3f00d49a34547806a511a150c035054114ce01a883e8a6300d4491452f806a261a293c0351089148601a852e8a3f00d44f4429d806a0a7214fc035053d140e01a883c89e700d442044b7806a27d2247c035127d108e01a87aa883700d433d4415806a27820c8c03513ad03be01a867c80ef00d433c406b82225aba027d04d1095000e001894d009e2b0c03b819101de10543a987e700d6297c4ad406b80d627346308bfe80d719fc98889c30bc613d43ea8af10fa20bd417986c917462afc43e88d311fa01ac058844b0a8d02c61f980b124d510564e289e30ab64c420fbc48f125107d64e289e30ab661d2077c1f70e5203bc919910d1abe1ea40fa8c931f36195c0a0912e83eb03bc39487a9296a35da077c1f71abe1ca435187a9000610546ef81f501de008c9818e4d0cae050220ac1f71abe2d8415dcf9b225d07de0fb86ab1586013c0c88003129a256c10ed1d919a2259a0fbc04f1a0a1b543558ac3032201dc001894d03ee256c1aa87d10a06334452c8d4f009a27142f182bb0c0507de39480030f52013c51481f70c820f943558ac3129a0874163ca5f0fa108765a689cc83ef1ea439486570ef6202c600880d016e12b454d8a7c83232b0c03b8003129a087420a897f131226dc0c881f71302178c6fa87d504a20b1c55741f7809e105408b8003129a13d4001821d082a26dc4c488e91299064610e8415009e01dc4bf8191000626dc4c482a3129a045c3ea8cd1195207da20ac21d00ee050c001894d12a625442f1895b06873344163c6c914110876027894e8323013c4a78191128907de36493368323000c4a684f5009e256c0938729000625342ad8003129a256c2a287d9159a0ab43cf4143904a013c39487a9058e424c9c285a8816307a4390404f8286251c0fb895b0e5202c42db894500ee208c8f18143000613cc57891d9125208749e2804f05820644916802483ef208c8fe40b1816207dc450895283ef02c43948823028638844a980cf8006106c05b90d1163e07dc8978d13075638d2058c0771046050c19680cf14f247f41a18003129a2c74058852516d102c601a8003129a13d427188230bc2175c7f480b127464344052906727620a843558951082a31dc13d4343800625341a183f9806a4df44ac434389ea25444a38b79128a25241b083ef122e017c5938c690b1e034c5e98dd0819f00d40a18729104601dc016859f09b6406440587a10bae17741a180cf0a624bc4010851926263c8c5d04343805a033cb9b92f11366564422d83f9096d066e01a85308287208c3948bc502860d0c40392c30336136c2eb8d0f08451056b178daf12a1066e01a841502861d0496184db0e52208c5e2880700ee19e40cd878c882b050c96184db0e52208c5e28807045a480c0cdcd0f1a09050e01a807710461ca433287410a42478c955859f044a2d541c681430d521a846bf819b062a44cc0518415053e200c82a804f0a29105601a829f1046200c2028de68287208c39491e30a4208942cf85810e82000c3f3913b082a341436a869d226611847b385190012050c5ef88032da9105611285810fce5794a9184e30a2249520ccc03512b101de39480030da219243508415104601dc55b81990a42478c25685a12bca44ec1138d3a83331ca420a882300ee2f1436888070f6901de20a88230e521b44350864900064f6426d913b00ee62b40188347254101de20a88230e521b4432493d909b61a8400184e108c20a2c03b8441102247f42c085c30a4e1f9c5ef8003129a150c4a48b930331105632684150c921ca436892330d420a04001833f104a2adc56f85212ee229d220ac64d082a1ca436886a1088217dc001894d0fce19fc3a9851f17be29642a18c611b5a045c3dd85048a3f00d432987a10c921ca4368864d24661a841408415187a11b429987fb0a220b4428f847f2321194e01a87290da219343298c3d0a66149caec46538e52193432486532b06204a329c64d082a000c52c87e717be1ca436886a10882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6416e841906d219da20cc519138240421b4d013061a28b41bb876113ae1714229854f2a6253ec317802b26ed0b76431899f131628944ba41939302277c4e2896b05ba24720acc4610d51021e0c98159010e27dc03482bc8327056470a804d0fca1b4c984808713d2149a0acc159239a01d40434159810e064c41e83692ffe145428c83c908324e2413c82750542056432284230f4520f64f4883c948b154c72b854e93d3149428a478b8f1620f2306cf0921ce5c5408b4193832601343ad860c8f172c4c3f2475b93d222d20c9c193010e14941bb8de302d918be00493890c5d0dde3b0875b0a21064e45a878b268a021c29282bd009a07040049389004604540c9824906ee02cc002802f08c65e84288854d075e1604b334a3d868e001a2e1c279022a09e408d85c2943b13d4b6a49bbae4e122e873895c82db00e44ae4087891638540268087239a263a043c48b1e5e1f9498486d30a4e3854026801f004227dc28a85192626174c2e28f23074e02ac2a680872a2a05b42114087810e00ac0d08c9d0a531bf4813416d8486130cabc85c302b205b42948644891728743f293c30916473466186ab12a226ec1d785a0937726ec6ae8583315528de4b38eaf186d28d671f8e8e944b13d44f989ed13b653f43568c6902ce0ecc2598a1090c7218c4c191071309218e2c890e71c7e581c883896e88b311644314a1d943a1f946f1878b0fb625746b48581007215345438a252e4e287a512c2431706287e4ab8fb912a928763f287e10a4e2c4c50ac04d131d28364a7972715b92816809830d0dda0f645b985189407078401249f780124e2470a804d04f209d408882a093eb115c3b049ef8b8a3c8c2a6466b9abe1ce4649448b891619ac0268aeb30161f941ec8b7293d31f84589852693c326145f9897e93af1f84540830d0ec1272e229953088ff270479585530a9e11fc9dc49c18a2a14642e2847f0a9926fe61883d9292d26f653986189377271c4e18bbb139126e6012851501521f924dbc023004238545108307118d26d61e48c809367154c54382d28dbf1f9470a86df00f22114256845f2fe62a3a4d0ce151e5e622a4cdc7dd0fc207542a68cab0a9d263e07885148d2b11742a6468f89b6360454d89b3095a1772224c0091b022a6c0108460839f01340a5865118720f641e880252a6204ec0e74373819a0dccaba41778d2a1a3c38b844882eb05d40bb866f0029261e9c4936d2a6125c6bf3876104f522ee22b86a68eff047c3bf88ba816b154c2a680b518b925962d78a1a92b30c04440910d2fe600c403f8b06929b01e44998d810d2524fe8dc86a09267117c350492388ae52ea463c88108ae4c3c2a9854d016a231a48bc45d2fe5242646a980f0a99241eb5b80310b3a153247fd10d24661a8422e845f08ae5fcc01893530b7923d63878e0291031cec44048f18b021532473c8e70d4123a63508a7f11cf115c01248d58f92324441848d18fd62fec2dc48cd8c0218242f481bb29c123262b0880e918f00c49b08d1287c706dc51f821317aa0ef445485e907c61822461c4c9176e1d9c3878c210ae215bc51f88c1836e1f4a45ec0730a9d2246412822d233e346cbb1488188ba1a8243acf2f0a9a115c56a487180f2153a437c45d10c716642a6486186060c149cd485f8b1a1fa43b294cb1b76214e4378212909f1c043af431b8636287a423c05d1289135e26b928c908b01e42a9484389ea4504826918b1d622aea420c4fb08121c043f68bf5287e1794356860119a62a648ea8fe303c638ca41fd26b142120f629387e08cd30284334883d24d23cac4ae95f52cba16048a0854e8cd319a41eb8a04907b01a476e483992520a240cc483789362f7241ac66304461e3a418c6930a9d07c60f881ff053120b63e48aee9057413456248218336175a40ec0cb213912be41d84db095e343cad3429590760a5240ac64b21dd07e611281f90f25204e41d859d019616da407c4db0b321772406c29f071517ce2f885f29013192c28b48079d7600c2401c663107608b40658b2f21552006039842887570eac76645f38be628ca0fec3af185d05e641d8663045a2adc00a91ed03fa05e2252d0750c89105e3f28a2d0a3109fe0a587a90c96371c064872f0c2604649e3814104fe1294b0d8791082e389a340c79f0d021faa3fec22d2f2d1cce3288733027a088c32287910aaa184a1bac6630f2e47b43c781ff03f20b4c03c8b85091904ce0508dc10c961f249a98dc702660cf419d909d20ea145c9c98ca706ea1e32099c64b0f92293c6e38cf10f92293c70c82d100162bd2070c5eb17ae2b5c09980e08ff71fac3fcc5810a9d1f660c08dee8313078c0c447c987a2184a3e3c65127f11eee61590f28f6f1a4cac847b595fe013a3d6c7712a611eae2c3882a8ef711042a6427384e609d4ae0876f9f464f6c29c476d805614e41bb47618a9a583c2a9475b9cae31f4938854e89f313e44334759930a36544c144a58e86129413f47359046478a252c4b1094a4e9c39a474d903202fa3a2ccd713551cd60a5864b31ba35f2395ce0d135d1ca617087cf130a30844bf40bf8f5202fc4074725892a44ba067c7390f5220649db80cf22151b9e24a81410d461aa400486df095a11822acc5590dcd1c8e35986b101821fe45208f7482bb13240ae8cc31c621f9c5a683eb0f06) (ReplayFast.packedGroup 6 0x2eac66180df13862d344249015065e3d3224bcbad1472125cc5c43a1810e08cc03e804f1252330c30e85230cfe062c4bf89c312d208ec27a879f1756037c5a683a10be9062e0278cc309ea148c043807d009e58bc1198929129e251c001818b12ad12ee255846083171e7c2f38f61098e19fc66188551146251416d8e69031612ec9e44523810e013c03e8cc32c5e148c4a845498f52205c3e2452389ea135e962895488b7330c2c1854881df44bc39c813b01de19020abc58307d502a607f860480fb2544027807d010e16242ae8409015201a40ab40a9809e330c9a484fb12aa55f426b895280fb08cc0278cc309ea02a429183e50aba253c9a4845b00f916262c4804e88b728a43d48cc308b61ce48978ba50dcd116e52d8ccf08b6293a177c2ef14ed116e4da845b14f115760cc89470152021c11989fd009e15744a746e980763a822aed34912ae15264a483eb99860c845a68c4502b90c86060855d16ad05766618e31167e05741f587230f0502a61198126809f25740438233009e02a420485490dd2439c8a09619064207ac37a895f04762d3427a8eb10f3e21cc2f188cf1ea51bd60f587e91c7e2d3427a8eb11ec2111480a88428a93021c119804f0a9118be22f89b48a9335bc06ac581069a045cb89854f06625532027c95d009e08cc06a894e8a8b07ac3f484f519de2bfc43988cf088a462c30e9477088f3d8480a4445873a152206ac233010e439c8a081eb0fd20a8c05484091252254427a8cef1ec22bfc014890101aa19fc52a85270ea6405438f40d59ffe255427a8843088e1522027c2330152080406a824d015210243f589550e021c5c4a384fb0f9a013c46e88e324221112100ca550a4e1b4c10087e486d3021c494424d8466253a100c9c114a5035604385810a9e01e43c58a5307a60802054c95d0152035412643218c5e25f2159c4f51ee60aca054c36901aa1bd411980870da61f940548321038e15142d0436981aa08cc078836881ab1bd4119808713421b4c3f28a53062227042d3895d1382439c8a0832d0dfa03544c749e988aa1a8206ac0f101aa3cac90b851101723c8c2418c9d1ad60674a7b49c188ae154c4a6c94d00fe4cea4d0c19912ba08cc4c7803b0466021c4d080f10a220ebc4fe90e722821fa40f5892912a2251c4a78955220220ac4a48e310e2e35745d1855d23ad268611989a1131d26ce32b883c934308cc0438828907b04ec322482981e23cac52285108f6701e452285a08deb08cc0788527010e145428887dd08ff11fc6d08a208dd3164475546a786a20c7a34dc07915d502a605480a30a323c8c2a945d38d360674aef45c59d4e250a2bfc86312b90ace7b08a10846708cc1599345010e1dcc89391cd18f61ba44a886ab0a324c4c1d78c83251a1ea44a942b384660acc11991270d5647342bf80cf14421b64054895312a22f2c946457f8466449c8e688190afe2bac37680a700d21eca2bfc2331032449c6c586f5196220f22a2cf230d4d0dde7a2854c846708cc2928377105e138c7f485e1014e3f221bbc95d010e15141bb82330a4a09340abc5151e5615fc054830f248e055a2bfce151af2007c0ab454586ee08cc29280870a2214541e48f2b0aa6153c22e85810b3a00c4b1389b3149e4f6a1bbc2330a4a021c0b685110a2a3cac5224233846620bc9a2972712ba1fbc2c090e7133508ce2e282330a8a0ddc79745458b8a08cc2a2837792ba093452990e712ae0c7423482a30cfe45040f5837711e9151604385c504661f3470a87e112ba439cb9380890b6213ec41489570a2a174c055806709ea45042c8854511ea3ce4459857e90533cac6bc96370726439c196895705a208e427a91410f3e23d46e189508b8b05b4119447f996220a2119c087046611fc79786d9136625746b796f70b021bf42a786a30146071c190447f810e11fc4d9895d1ade16042a7854d1e56621223fc2330fc2385423f895d1ade16042a789a10a9911fe42280791e464ee42a74233810e270411943578152028c522851884670d5c0438015053a1f843f2847f15d61bbc4eb8f2b00f23e1c28c97270b8a0f4430586110a9a118c017823302fe25744ab8fb92e55275e2a78a4527710d5e0438357138326cc4ddd727143e25724d9ca5308fe2a048068bf10aa50d5e04387e10fca1aac1ab972712ba26ec16f435786ae251a0c4c18915310d5e4a4895508fe1bd40e48cb10d5620e41ab89bb065a24a45c189b304723cac7b789ef0a2926ee4dd895486af26ec4ab83570ebe57844ae49bb92a225746ae85e50fda2c241d986030e323af407f8a10907b12140348fe88c5f273c19889668ab35c4c784441986d227d428a4377916238ba18fc9f3066225ba18ed369133e0fac2c78cec85bb439c4f94087810e0b641fc82dd19864f0c18e8947129e255c0618365024e2ffc27a8ca30ab10c7616e93c3010e404c18f8819224e121418e808f1fd10b760439013061a0b7498484190a4e0ddc64689bb08ad0dde20c8087061a5c9c16c81990c5e28341bb89ce8c5f106416e808720260c3422b8761131d106616e8087061a5c9c2459013061a115c3b0841885bb021c186972705b2066416e894f16460dde626898a86d30ddc28a42dd810e0c746f182dc863b0c7c18e81c085bb021c186972705ba3d6caaf42dd810e404c502830d2e4e)) (q (ReplayFast.packedGroup 6 0x9b606a804f04da1fb436c80eb8dfa1a8c350954b1e4a071407587ef0b02439c1b4c6d912660adc348854e865f3edc3b24321861e358c15a430f8e7a1cec018807f0852115c34c934e85ff29dc176c4cb22921d9a136c04f12ae09b44a542bf98de0422136c95104da252215bca2111cd0ad62a6845708be294c012883100f235e2158c6d910de1f94483845714a5035606a895484db0efc5848ef509de508450782679096093653b8caf171503564ae80d52e8a255a119c9ab10c652947f394308327335c4d289310bca180c08380ff02b9055e4d589e713aa17940ab40d58332257401c80d4827f49ac2ae40d592aa0354027895717ea16040e887e514a611a416c8701027e252c277906b032624bc4bb89fd05fe3bd45078a412842010c1d789bc8327013c4ab80d517ea16040e887e514a611a409f894b20d624a44a38701032507464388aea827f257406a813f2bea0c347ad832d160e45040c4c69b116904fe06a8039009e090c18688b50dde2bac03c97bd0ede4f4c2cf40d5854616c402787cd01aa066465089fd0fea07440c4813f09e2055c3cd85e514da1644534898314ba131c72d8a4082af055c3cf8551156209547524189994227f40c485e51306265c4f389a907020df20e8c19919421fd44bf89d3132627544d28e891e7e29a40c9cef507020bfc452418982ae1d642a8874515620efc0de943109de11ec1bc97da82af180c08380ff02ae05744cb8b8b135105765fa8fb90e0247540c4415784da26aa09fc9a9220e26aa07ec2bf2b823fe206ac9511762013c4a8830d0fca1aac300860300aa03dc01c90c12ca61f6c0279197057e20c2043c7a914f21d0c6de404f8332251c04380d512521f9c11989fd009e03f409f83d701421dcc0ab86d91e4a40f438280f70d461bf45d5896b12ce25bc487821117fa38740a784c102620ce43b14157809e021c11989fd01aa330c49480fd027e1dcc0ae81570cd202842fb894504760b6c5d582671c6e064c37f8a3b0bd60bfc865849682bb02844f3896f13be08ec70941578142074209fc0fd010e035449489fd049a05740ab82b119860adc16d807d027e265427a8b4d2df61e7a158c929198608ec15b42018e721a8c6af87a90cd63e6c3288724830312ac9ea415d849a013c10086d901aa000c07e8087125227f44b7823b05b6096407b8f250ee20f640ae8cc30e72357c3518461030212b44d682b084af2ae42f78a1082bb05744cc4201810e035411980fd02ae080462c8cc28403330c0e8d2e5138a384c4e34157849a021c06a89fd08b6035407e82330a92255a09fc157198503f604389fd009e04fc06a80fd046601d20c5c0690a21057666183211986160c87f8b4d02ba277a07ec0d501fa4d2404389fd1292330c2c183eb12ad03f604389fd009e03f409fc9290db21f9416c8a5307b204fa07ec233009e035407e89c513224d244e48a852dcd03f63ef80f11dad035606a8233131603f44be83a101aa03f44af82331316021c49689fd04ae08ec027818b0dc6198c3f282d9096a09620c5c04f0466149c705899b0b0228d207ec23301aa013c9a685270dc603f461e897681fb0354119804f269a149c19789810dc625f44c5808701fa30ec56e8d290dfa0cb44c18d9b0fca294c1ec846481fb0354119804f269a149c197898112fa1b8c4c58087125a27f410087e513065484529924117ae2f740f383d910e60fa437a40d5809e062c37182ed01aa0f5c20b8b3a81ab0bb41b4804f03161d4c0e88087046627f406a82b5139e267c4ba953922f2279416d81490cc62e045d580f730d627b438983ed10e600a442888ad018603f410a8364856b021c119804f056a3c0415bd08512d50ad64fe92e512ce0b6c12b866304b2183407b986a81ab0bb41b4804f03161b8c0e88087046627f42fb87e505b2327c06a899f12ea54e48bc89e517560524331841f01ee61ac1ab8a4513da0094033871307da06ac15b887301b642b206ac087046607441b482ed009e062c37187e505b227f406a8e3f12d62584c1583ef17263e647b987990e360ad2176c369009e062c371808713fa0bb41eb86610c790bb623e83690316074404389fd009e148c371858305da1c7c2fa86e30fde45043f2973f065a1bf416c830f14a60c440798d871a12198c70c471f8b0627944ca91410fca13d47588f73209a294c43983d90deb157420f42ed8b060bb42c48d290beb43fc4cf4589988a265a176c58313ca27744ca91410e2e38c41908f73209a229443982ed0fca294c1ec8f6f0abb08f4428452388fa074411989cf138a47dc4c8447d86d2013c0c586e3010e08cc4fe82010fca0b6452983d90a3200ec13080f7167620a21b4c3690466013c0c580870dc61f9416c894312560cc4626893486d308cc027818b010e1b8c49a81d108fa0da487f893888fb08cc027818b010e1b8c0e88939040257c449d8b4906d330f449741d18466013c0c58f4301ee0da419781d1175625d44b383a18b0e35ba197c04f0dc637049a741d18c961b8c3e48f431b8202843f2976503a20d5c0518c750e4e153cade8ddf0c89062e119804f12ba149c705934d03160cc45f68a368317259c4b6896f0e0230ec3f58581133501f61978e9e809f066403e8087009e24a4661823313fa0e840c5897f138625a44e88523000627545d58dfd08fa) (q (ReplayFast.packedGroup 6 0x3540534189935217944d2415d8bba03aeb9b854e814f138c41787e10fba2c4c05397330bb903569a28018814701fc2ce854e8127013c0498955125225244a894a712963a941df85e50c0a095499a40939bc60062021d0711f6d00664ae809306965c9c00c80432dee35bc37e858121ce1b6435186a10fca115c22e81c7004a0da405380a30172596a049c95d008603ac00c82b1012606d44c240938086006415882a301aa1024027894b0126255a075c0190db2035440283d50b59024e2788591186638345348ef5048d010e4a389bb12ba0064027809301d600e402140ebabea252c4a989572e4613bc93585951dea255449488730aba3812021c243061a062445a82d127b6010c7fc40938072035400c809312ae25545fa858103a1024e3f287af1009010e3768b0b290e00242318428803325740cc80192dee25444a38019009e255c386870f1096010c12789fd129613bc0c9824c80870a3c4ab83a101aa10242d8870f0e1a212c46e88f511165c9c04991cb05da0f0483886090c0217a4084401b8dba0cba00cc1990546006c00c897f0086450407589810bc6482c56b81359dfa1fb2021c98505463a4c386870f01d62d3c87340198036255c0ae83a10086006449b914101d6274493584ef14d23bd450788730aba0e0c3cf401980860e840ae89570036035420485b1228203ac2778a691dea00a44258873113223741f580192842132c1dc875d1c3a17e43cf80e30aba2c9449c40e381c604d2021c15d0036409c021426d9096128c8d3890305de432a0c8c51d088d05764ab82a30036035420487070e1a1c3c0ae83a10322274427780eb0b223834123c879088a0fda0c8c70f0e1a1c1c0c88ebf082a13bc126884b03270de453b41918e1e1c34151867f01d623d4458837c82bb25444ab83a10036010c06a84090b6222d43558a2101121c3c386884b09e2099c1e0855f0c121ffc2854043861a090c45a8e150dc201e415a93db1a0e1664018401b808603542d8804f003625740ae852f048e4fb20aec15d12fe3a2461b896882bb10240ae819113061d640c94191832226a449d896d2c0e27f416d87ef0b2208ce5828c3683230574356826c82bb279ca52842b1279006e00d895c82131d9c637820f0211006e021801b02ba013c3a2875914d23bd442581910506274a0c8c6ad14ee581c326809282bb006c02787450eb2010c2d887cd13ce275418f86b90d6e279c4ea85e512de13bc3f7879f0b2a08fc61b815d0465006e02180d50b62013c0c8824f04da260c4d489d312da581c2778a6918d2375c507864d1116024c2d1801b078241c415f860884db09b4141d6191f7109b620481938e021fac5dd875d092211c426588dd19a6218c469846a8323010c027898513ce26ac4ea94a512de0c7c2f287ef0f3e165411f8601186e05761dc86ea81fb513c07e852f0a3e0644900853081fb369c0c980fd1306274c49d891f2c720a0c82981051f5a0ee43cd85e91466097207ec70105721d7c296820f1ff60b0c0ae404381aa16c402780fd02ce010c4f689f30d5a276a021c0fd0f9a013c2d880d502ce0664a2089fd0e8a1d64204826d0536274c74486b30d6229a477a88a5141e212c8378e5b0086222c46e8261047a132c70e810a853713bc36186c106f229a47ab426d89de279c4ea86b90d6e3d84817837917465f6c128c5911055059e1518167033108267b0874902b9059e4ae821902ce25e44c1897f125a13bc96289e1047a041c0ae4167843210244a88251032613bc3af875d041241c40b34193832626a2128d1951d7a27f4126c28309de1c3c38682c311ea21cc1b78043076d08664c289e713562754a27893d0bca05244fe933515e601041dc8dd5220215741288a2f1156388a07ec0fd116906d66ed898081fb0c340278cb104da1aac126944b0546035402780fd130626144bf89810432278482180dd036a057207ec40901fa57d465886ab0b620a6c1968333233a07240128469129613bc3ae816782ce28aa14dd5f50b62252c3ae875f20ee41c41048a2a81fb32c4355830d13aa277c07e8aae849b22d40278cb1061a0934136c9ed13e6276c5f980fd81ee03f4860424d809e03541268a1f065a4674c08829a84cf237417f424d99620c34121804f01fa43042e1876f02220094c2680390d26121c64040d581aa0662075c321061e16742cc8d63056e00c41888079033a4f6c354845f149d03564ae80d5049a25dc13380eb2e4e0354126897704ce0ac48a082a3130a1c3c20f40eb8db2013c07587ec84cf013c4bc89850b621f344bf826704da257c22d8dd7077e13bc8358bf92282283ca10884b116615ec53b8f4e88b7261402789790fd223d4146c4ef1ee631a45d6426d92fe099c14687eb0b0209b2146c2a3130a1c34751426da28230d4190898084cf013c4bc83bf130a13bc83594210fda1c3c13388f4849b0354126826d06660cc44ab804f08b65a144b0906b10e6225c146861d0d4e052420d428d92d61944487828d0422575222dc33306620ac48a0841f856219fc38688f511623cbc52984691c5d093613689570666013c12683a1009e107a187c73d0e760e04187441f92922544a5383bf20d6508420bc84b07d729dc2d943a1809e252a1c0c59d0061093638688f5109609344a5437d94da38ba126c9511292529c1df94210499) (ReplayFast.packedGroup 6 0x2e00580192282439c3f480832e39002e00580a50812013cb1789572282439c38387e9129e254427a88430bce1e7a005c04f0032002c07382e701ee020c2a3944b0d565b6a005c0a5009e006400582830a8e32c44498a4f038e255a141c04f054610248a090e70ed61514757400b80320c1c00582738dbe21c470a400b809e20e400c8307014a450487386fd03d60cb43f487e51c2a1aac044800b084617143d189531c9608e4b9085e3251a2b5c999916b1149002e00c83071b3638540f2907d05a20a044da800a83cb1e8452783fb174902960f28273009e03c4052895705064504873831d03d61fa44a8892905662522141c5110a2a3c8c3b040a5809e03c400c83070506450487385a70dfa0cb46b187e51f0e144428a8e151fa2450c1698f23014a13b41d380b90ba50a0e00c83070dbe0dda139c01903ca020c02d41e592ae0524027801906aa35a44a8894f1646161c42f81e51c35013e00c8579009d099e0f3867284ab16444d5914121ce38340f5849d171108262f38a1083cb2fd466985810ef5013e02781b5a23a0062027c957036a013c4ae895112aa529cabe89290bca372410441c792aa2fd47dc8581065a1534ad6984c836b333400c4183830619c2046c9d51aba279a027c04f003244740b6408797762542027c0191066348c88e87dd0af21f840ea984d15aa1d849924019811a0064494804f198636e41d0404f929e006440c8087269a02343f082d92c5e24a40278c67129505a60da81c681772e0486e879e810f013c043894b009e00643f38bdf198602ec4a74087810e023400c87e7009e05a40f2962f17be1e7c07c8950841f06cc3cf41e5903229520b4c0872896023400c892919861f9c0278bdf019e4d14a5940cf929606d44a8957d30aa254a043c0190742033c043808d12a2330c278962f09ad021e40c80870e99042612182a104e502ee2ab80ba820f1ea439c8d5f02961a8c24a912f25c63e6a046c9470032023488b8169020e04220b4c019011a445c4a741078032023488b810681771d2c283408d811a02ec4a3894f0213049c5ff41079986013c0b4894a81770e8400c808d02d2330a046c01910324c244a889470032330c1d08de3020e251489386ab0b6202ec08484f114c6141c4ab8c690a0a29b47e983b9011a4f2451c820f04ce1d9c249875e8213006466183a109e2378c0838945224e1aac2d8824f0ac6157c4ab89550bca301c3818f9d17760ee408440bb8032330c1d08de3020e251489386ab0b62093c2c080bb09e2298c2828a6d0772255c8ea8955021331a42f28bf33072222446e84cb021102ee00c8cc3074213c46f18819020e2514893824f0ac6157cc2c87e1090a0b642ee80bb07f231a41b2895712aa084410794e117e5041e40c92f6814f155c02c408195fe2e2202cc58709e2126415b85050a8641342c983971b5100664ae894700b2029c040867f0ea60064027894b09e2253c2c3855709323c0412a40a7809e020402c86d3014e041c0f28019128a0aa43318c912d0a184c1e5915d091a1a448bd854e83cb1b4c984853d1ab6115cc0540a7814e0662083c08100b21b4c4e080591f1e0202053c95d00b219fc15c80a7020e5c9c4a396f71612254c38e8a0f128a227c1418928820f251c02c8081014e013c00c82b913fa253c4a582bf12a60ccc494924110e6283c4a8829b0bc60b0c7548e970f3e041c0f2855c857f1b4c3f687ef0dfa160449992331061029e15c808100b219fc3a9861d057e5c9c05342bf80b2020436987270d42115c499894d221a48cc5278a5305a22c2c41842b98102016415c8d6f0032544a15cc6d311690ade2b48ed484ab155c2c384dd10fe091e278824682af25f4a35898080b3257400c8059024e5c8a02cc3a1010201643718c2f075e53340ab80810dc6162c45a8d6e838f071c3a485e5058639143cf8ec30a120954a1b42b58bca1ae415a405980b22572123c5070baa3f4a0f2c3b90c0901660f2897f1306179400c897d009e25e412380810ea61fbc3f58717209a13bc706879f1b6a283c5a7823f051a41a450980590b7d07964a8824702ae07941d042b58206180a0f2c0810ea6013c4aa914f0bca4134a538db503ca2e2c158c0c3142616fa0e3cbc1038d091e00c81268103066404080190a4e382c123429b99d66222126c6d90d461a8447b954b1e49091e4a3824702ae0e844ab895100322574126858d09820d6a126c1270fe6453c1998416848f255c1d0895112ba1c3c3868157048e1b0c360875511ea290c72485c0848f00644ae80810a4e4c244fe824d125108667a98a6482af00644a740818102066207ec0fd1775020604080190fe103f68418cd281030064293934d05360064293895d009e055c45a87e305b22a9c4fe808112ba1dac07e8feb09de3a0412341e58b161ae40b3c7b51745055e14d801912ba013c3558cb10562079207ec95d0ed60a8c07e814902ae102442d816683cb0a8c494894712a2055c0b393910431055e27781e52b3a055c6da8e810f063102158c019061a1d6a14dc01912ba013cc69428384760b6c7e18baa848f0104226826083a3290486341c78e922e8a0dac4f10ac661fa0c9d5f1228103562cc875081271bf4145874e8033024c5e68018814f5bdc584894710722e240ef835f12520b6c4a2409380323f6c4ae80930032)))) (q (q (ReplayFast.packedGroup 6 0xdf430e94650fd641343f7801914ce1e642f280808033002c37e897306aa1aac47f801913d500361be8929001a002c052837d0b6224a427d89f12e96248408289051efe423c4f380850d561f441308ef6810b23fc88683250b3a091a006c0a509f60c24006805d06821f447bf805d107616c40dc87d305b21a7c23483bd211e58e4487872714fe0094066880f1d760a7c0424341814a1aac6c787270d4223fc791890f0a3258bc37441b99efe01744828913132e2584082908f0e4e43ec47f8ef727f50036005830906aa2494b01899d21e20e1c33c8d8d001a240c7328fef10a20ef40db8866801b36340dc834100190e1e01e8c03001e01921bec95112ba03441be8928870724144c1437d9efe33e41be87d10aca0da4513914086fb1ad41b44379860e25221b7ccd10ab61aac46843698c3a0d9627a859122822bfc8268b8886b7195c3558d8f0e4e4b5a1acc5bd00610d2e27a85910d061262197c25117450c8656290911dd104de3e885670aca3dfc43388c510d622b444c8a17026d0c763658cf90d92053e43588ad10ce231444c8137820a60dc10b814f026e00042f48d8d07861812006c00b13e238ec43585e5115a18147d383af001a016c007899c80b71954271805a84c3026c04e82608637167445e431780da20746fb4311819a0162022c00f00890c3e61086bf0fa602749b48fb31e2a15941878f5705f50c3e0dd820d0c121d9c0aa840d1bf509461288306861b0274301889b18850c2632a85252cca004c84e86671fca32f2022ca4110ce221443d80c500890c1e27a90e72282429c0f58b8885ff138c32a878c814b02940cc42ef89e202ea052c0a512950bb6820905285a71fb40f39692804f009c6dd801a814b24a414480a512a1010e2778a69008637b407640a59252029406842c38e4e23fa15fcbdd17ae43cc0f3901485733d8400e8ba311c228e426783b307d2103a159cad71efe0a1c3ce8f5f051233d2152d01501a50a6e7bf8cf91ebd02a627b801d1746232c51c83c301510a1e90f8ad71efe3d8480a8f5f01a6041414390fa851b15845cc424d80f234144a64219851221641dd8b991f4a1e7c1d8823d0aba28e443382f71c721f4a107c4ef07760fbc42c82891f4a0ec451c8a111746316c0f440a59efe2164161820f0f321e6c42e80a520b1083e7bf885927fa2e8c722879f1d8648f430241b5907648741168df70d56341437e933b018e22720d2d00314d23c7c4a340ef8a9a117c41840a5814a2e8a02cc30500b1039e41d87270caa138c65e90b3031e089401280cd1a1e203c1c040a58082445472285090b760292068c00b12b5033e0628670814b1e7c814823d1d850216bf9803101960e2a041c58d0e2e1faa00cc717169d002e0058b750031002e005819880b35fcc1c6400b8032002c915800b00b2566400c405b8a4a10fa02cc05900b6512c005801919860694b178df480b3002c49480591986020cabe84f5010a1e6c1ac8950810b135c4a840838f52006415291651036330c39c91990dce5e74018405b801649dc00c405980b601640058083036a24a40678cc28107002c4a780191252330c3f38bdf034a58bc6dc820e80b3016c41c800b1252330c041895100b2252a041c7a900320a948b2881b0e7202140d291990cba00c425880ef1af5016e005801924ee016c0d2962f289637d4661405b801600643a0927700ea002c00c87411592206c078898f08fe1442027c3d10d21002e4ae8957009e5bf400c805b062e3cbc005405b80b64e44041405b8432013c154805b01ce251202dc00b0db2016c10c804f055202942c387eb0dfa09347b48cbe814b013c2a3896680b7002c34580a50432002c02780190db2034402d83d70e0a1a8c37e85ab228221d2068c00b00323b4c027864f01e2253c591832d01a2039c20c8f2c81a303c436c829f0032450437e86a30d4223dc792877107b22b5423089b9070e00b40684219814a013c005979304321b6400c86510f8e0a34073968506363cba146c01922821bf46848f2c84331b6400c903d137e016a0b4c3ab1089020e027894e80b305a44aa400b92a2255c02c800b009e35a44a78afd0b0e25544a28fb901fa22c478d400b92ae25440278059128a253c6eb8afd109621cc50788cf0016252c0938e0d294e15b4619828d231629dc10c400b809e253c0058059128a2bf46eb8a0f0032532418b87e51c2a1aac0268519075e3a6a02cc9570106016400c895112aa0a0e7dc8701065a1f6454c416f9232247c5fa870119a62eec3568afd0b0e2edc274408392ae002c703805980b21644073405981ce255c00c82a306aa4da4184400b8016013c093400b8016020cb8e400b809e5bf4005804f02de102402c894f12ae25146eb963315fa1c1c43988cf0b16252c49494a715e63ab48c540598cfe002c02782a31296016407342478d2a153c03f803080b3253c2ab858700b2091c3f5887f11e905be027816f12ae58cc383808328c25c72041c083003109ce4b48963171625820e3c425129d05be005895702de25444a5892914ae2e6a0b7c94b12a224a44a480412185039e00c830704e5002e00580a5809e5bf2005c00b014a013c093804f12ae00644a7971d0fd6413457e865d136e1bf456a8e150c5e039c3d0816f01ae20f41f28ef3142105be34884a081cf19746248b0f02dd) (ReplayFast.packedGroup 6 0x1e3c26d8fe4826f04dc105c5e3056504de1aa87531efe017427d891d12d604148479837026e01b44ca90fb148222a4bfe4137863a04da0b7c2af1746059e17a8faa80db20ec051916d00da1664955803082ab086c01240fd87de3b2a072c061001a16c405284fb01ca363ca259053120a247a072cd8f001a250c49c893b12164b7490587eb0b9204c409788ed0fa62a443f682a71cdd02062f18a2324d6372a030c00b001a278c2f189f92c0624944a080a514ce2b2c90f8ad701fa01844f880e519fa2cac5678b25072a3b141368b4e80c3002c33f89e3124a580c56584790bc62b5c90f89410ea602044c4887911f61b3c105920f220201840aa40818016250449289e32c062b2c23c867f0ea602041aa82fd0016278c2f18ad7124a2b2c0b3826b1339059e1d784fb081214946e5801307260e5421b8cef080e35c434a40818102391c71d40fd8016278c4fc921f2a364884164400d92a200344948cc3014a13ec07e80d114323c54482894f02ce1cdc4a341678e82260a095c23b15b103f607e80d1001a04ac4ab40fd81a2003405285b1125213ec02e890501fa255a095ccc30006363c2ff8cd119ee543207ec003114225b2042c72f104a3b3a040c2e51cd100364ae800d125202940b380d101020524117808501fa270c02e908b19f625a457e816f132613248fd95730fa2285c5ec856f147d03f60528929001a059c068808118421afc3e982f9211628640a484fb01fa605c4358a41115a084c47a875e81fb1afc09540858ea613ec2758c21010a15bc2b8908b15fa007446d80fd12a908be4a881670b6202040a480d1001a24a405284fb14321afc610908b0fa60be4095d4011f7a1d9c387870d10a502164828954810303440b3800d0ea624a40528fc72116021409580811236270c4b48cfb15fa05bc4c984c91bda07aeab990f70fa105be4e1862f149e50fc82687ef2e7e0cb434982d105b243dc3ea4081810a24a400680d12116059c05284fb14321afc61083410fa61a7c17c8867118a05bc040839f118505be05284fb081207aa095c00b010a24a400680d10ea6029427d94d30256281c2b7816f13a62104a31416f95fa33ec845816f020a60dc4524085801603440528167001a1d4c49484fb0b6208bc042845f08b215342a9859d064a00c435086a931ea06749224085801616c484587531f8e02144b480a3149e0c9400c86ab142e1f443e9897f0d3e11a41614085801616c484587531f8e1afc61083290fa61a7c2348473211e1d7448786fd010a293c161cd3f0df61174bf995ac845f002c8458753014a13eca6994ef140e0be434f940108ee1d74b1c8e88842b01749b48a190429059e00680d1044624a48458cf909ea16440b342238d8a474210ac59103cb0b2c873400d92ba25440068956829f028c00cc88128f5003600582c3001a0df449480a509f6195c068801909e6053c0f28727042a1aac18b894e842b1e3495d86a083cb029427d8d8f045d053e27d840900ba05f40a7872703ca08543558d050fa6211403c82d92fa10856317872711d216bc91984a0829f3dfc6c78a070fa6285c4c1814f1ab905f6b898d6e8033195c4948215014642740be822300323414422845d19263e6c01892051669088e2d880a509f6363c3e982f1070505f605280a3213a195c29284e301d61664018813d0446181c5bb829d02fa10749dc4215814a24a461482152e4e58bc69e854d1e463dba10ac52509c65c9c69e80eb81d617620efc00b131225ccb0a823b186e38fca3e81df093e229c85a82148587002c006837d12520b0c4ec89d512fe285c00589d9070e13cc0284387801627646c786ab003201744b442c3801600341be8929014a13ec16189f11242261408282f1142e1f5436586c904c23fb412c98371dee219c302855d30623ab2161c00b001a02941be892909f60b0c27980d100a208be50b87d112fa15bc0dc40518d56363c39386a30d42063c32a92bb2d9601420c7c6a3031e1e3c0f6822e858716c449480a509f6034416183298fa2285c7bf87d31222423c34f42c3814a16c427d86ab1b1e1b2c3648019185258bc77c87d482731c9c351865509c60bfc3c88139255d00663938881126644349198381106100364a8800d06fa24a40688957014a13ec02e82c300320c5ec0b81b8803300644a742c38586251200cc01912ad0bde22f86a880330344052835b062e195c2d883550c3a13ec3e8805d1efe1f4c482830d0d3e1e6423b860901ee1ff409e8019209a08dc4aa8581048d006657f8b4f2685003600580a506fa24a400689d913aa246c00c82a912d20b0c00589c313b250fc3e982f705f21f44826856f2f762e8c5e88f291cce2292161c6ab0586363a00cc00b1236276427d85b10612264c02e896900321f443e982f705f20ca200cc6ab010a363a006c00b06aa0df449480a509f6003400c89f12e9624844e48105300a3dfc1a08cfb306e279c5d1886b10ce22b44628fa7109616343f586fd11fe1aac0078cb681034a6c65b4019801a0aa41be8929014a13ec00c808103720d06c0b908f123106e63e987d11efe06e434f41eb8fa61f447bf814f1cca2464c0b81b996462ea40f588ae829f027423b869f10ce162c4628ead084d02067bf83550c3a029427d86ab1b1e1b2439388ff12ce5c4c4878ca9029d0066005800d0552)) (q (ReplayFast.packedGroup 6 0x252230c3d70cc21182235c93907be2772230d46b12762d6450b445b856611b437e872d0fd616042c38246888f111c20f43c192ba0d5407982a9083e118422d826d078210ea22dc0f30552116c4a7841f06aa11841e0979508d6518443289dc88d711941428095812a265a232d46b123d0f061e0808088b7107c1eb86611dde03cc154835508b6254a230d71312d61fbc8268b39169d116e4aa8285121905462c3855b02a22b721e0c5870da22b743f58239ae7e0cb437e8a7f0b5e048c3b88d87149e0c1416840f3883e08e415980f3128624d45d486fd08da4b72079c239083e198c22d826b139e262c02e82f1171e285c4ba855b0d56235464887c901e61a4c2a984ad0b5202dc1e0959088b7034411c82b3083e01742238423129e11340ab83df12a9113633186d10f461f245274447a91a156437e846c88770a1c1a18ccb0585055e0ab8982879f24b449a82a5125630a421d94b08473107c331822d0472250c49a8ba90dfa4b743688c3d079d08e6116841f0cc608e413582870686332c3f582c30dfa1b447778791187a0ebc25c8261082a103a21bc6d1079d08e620f884708464ebc11c841f045a198c777843712b9111603c8a44886f19247958953129e255403687110ff508e620f842307ae198c30b87a301ee08e412e803b24d110ae53f84e48833028c437832500625fcc59a819d0831109e8738ec9243e2d3a212c55b1679107e03081988833344c22f95d88017002c39540538016014a0fac00b03e9069e00581a681d3002c0744417801663d220ac00b2fe910360058b1a880f002c5b243f780161dda1f5c00b23410fa6005863e87ab002c5af43c180162a8a1dec00b2b610eee0058b78876f002c6a943ab80165d5a1d0c00b1acd0e7e005930c872b002cb3d4393801657121c3c00b28cd0e0e005970e86fb002ca04432780160c9a1b7c00b2f490d0e00594648683002cbc0432b8016546a194c00b2da10c7600596a2862f002cb0a42fd8016406a176c00b1a8d0b960058d3e8593002c37b42c5801614ca161c00b13d50ae600585028567002c27942af801612da153c00b13110a9600589408537002c4d742878016278a136c00b139909ae00589f884c3002c4ce424b80160caa117c00b0df1085600586fa8417002c37841b9801624920dac00b12e506462a6824708be115c0ce819080c301844a841378016276466889c2802f2e3c50b847b00ba3b249188a0f116222cc45b86cd002e38bc2bb40e590760392040c24d0102029648b8552810302a4126935305a2293c22f855280db161c1b7406180160034030806d198602044f189c50ab630844ef80031b1e18da040c00b12b60184040806d1252029427d81370416272209bccc30bc60d0a082ca0919a1020605284fb00c201b46618929000603446c78cd1120a271a036c0d100da020409b895c81ff1e7c55f80b10ab902a636a89c0810301844a1806d01a224d42f18869069a32a40e9406d81a2018400680a509f624e44f289c528c232a4c0b8f7f209a5eec3ce8ca91efe605c5d18bd101fe096427a8799209a02a40dc87cf09790186068806100da00344948953198613d44ab86bf236d01b6006806112a6000c0688d8f1252330c2f18aaf236a37d2030c00b0b62003405284fb00c201b404092b1020a082c0da89f28417178c7bf86bf184246dc58187d3113603fc04e84f90d3d06d609b81048323293c80341378bc604dc67a879d050d04de7bf81d2820b13ec2d88f7f0292277c4f28a190d7e30843e9809d020a0c34a00876704264124453410593be08544f2408180da01840528081020a25743a981490b6213ec09b8187125a0174482895f1306028c126854f0aa616042cc845f0fde00c4527824a830f178c43485e315ae487c0e9802905ea22b497387d4826f178c56b921f211a21a40b7829b12590416006895281032574040806d041624a2072d05f172d038604c82eb1f550266a7981d281030204030822d107601b4006893900ba02644b580a3049a4cec2a78553255a166422b8d2a813301b400689e50102018433f8753036a0c1c4ca408180da363c006944b0b62029427d80810fa22abc44d87d303761a7c04c8943120a27b204ccad70536064a040c06d001a029427d893913ba16c4482406d801600344f185e313f225040308149014a487c56b806d0102262404c89f1164a0b1413640998016262433f89410ea602642f18ad7243e0a9204cc5e3047a03fc88a84c704b22abc302809930a50206005814913c6178c4fc921f00da02044f88cfd165a06443f54081801619fc4f185e315ae487c0a4875300ee2ca443c887311f6225c8d380e301fe240c302847926661b3a03bc5251bee599499d406d8016278c4fc951b13d60b243f58e7311622b5c43988972282038480a406192520394030800d0b62029427d8f7f026e27944938105211e2c0c036898b05e22e3c28d825904c214943ce8ef7133e2ae415c406d93ca249c0828b0313e63044355805d12ea19fc27d808100da028c03b821a8103041458185e3223e423c7bf84f519f21e7c5d1808111fa2ae43904137801a01840728929026e082c7bf89df123a1afc6108105211e09841764137801a029409b89530bc62b5c90f87531efe061c08290fb03a5061e7bf8911171e3d7c42581870ef1086e41d933b0f1a) (q (ReplayFast.packedGroup 6 0x3bdc04d825b037b08f415f41b9837a45520d6c12f00da107c368886f2546028c0184041825e030c03685b1083e17dc1aa81a500b2010414389dd123a269c277900314d221647be8a411746007407688852122232c06287ed03c606b42f68994835b10245798aa5078a17c434b4041883e01b409781a500b2030c02081ad05460d5410d947f050a265c27783ef14d2451c1074041818604bc1518355083e01b40d28059043617dc204823303720cac020840d063a3ca493598c88467107c036812f034a016400980c30cc2138c20482a306aa086c41d85f7008208cc794900315e60ebc21c83e51b9a383493585810126343c3794233843614aca5e8b71123e16543f685090bd62d3c55281e30d2d086e48a828513510696368886f2fe609b4051933a825f2574061806d043603442d8841f0ea604bc498893912564a5c4978d3720060fbc7648a0f10f2451c47084cf081e0ec45d6412f8b621d4c0d2812f0cc60c6a10dc0c300da086c19c82a5054e0a6c0da831705b608cc71f433998520ce44988939125a24ac94b833123f21f4c69b91cf01d90ce602e8c2912be25ac4b190031d921f4c78f81bd837a2e9a10dc41f04360a9414383bd036a077c9ac82c283bf20ec33084e303bd086e41d841f0cc2138c4238931127224ac94b95031a6e03b41d1893b03bf0254065859d0bb905368e790f322a904be36894a91ddd030e0cc80c300da107c7cf84fb0b6204bc4f2826b1286262c4cf82f10faa017450b897508f6077c4f6871307da1af477b833923f104be061806d083e3e7c0a681df035a04bc49c892f25ba2d2449d41ad850e09841958b49058504be0ef8f9f035a13ec2d885f70ea604bc4ca89dd123a26047be8b8f142e11ec90c8ef6825f51fc1b08131025e5dd410d436197ae086e00b898283bf028c368933b084624ccaec41ad81e606b437980792fde153a0d6c6630146235407e87c90b02166434987eb0062275c37e8834829b030c036841f1f3e13ec2d885f70ea60534152892d125630a4a5887d306620d8423d91f9035a0d7a0a6c14d034a19fc10d414d850e0a9c13081b5062e077c20a8d3728fa3b245d5814d2495086e02e895f002e25aa07ec6631921030e0cc841f00da086c7cf85b10ea603f413582a5050e09840da841517ba0b0c06181b91c8e003c8bf8bb31e6e104c2ca84711f6a133a1bac05d12e9086e0408059071d03f6036841f1f3e16c43a9821b071e0dd44a18939125624bc4858d371d9203f21bacf9f00ba25d41ba81a4871f20ec05183b70062089418897f30de6108c930829f071e0e2443093530ba2171c1ec848908a620c21dbc4db0b32343c2a686f3089e12ba1bacf9f0b621d4c040831b80ba25ac4b0890f1d920fbc0078ecb0e3a3c0c3f6421b80da107c7cf80c300b20cd40d2892880b308b414a883b26a60dd437980cd101e01620d2c05d2e51030e3318295012a0c6c24640958da2086a036c199129e030c036809504d6250c843898a812b034404a80c30c3a1d4c2ad834b19a1063e393818e818703444ae841f012a030c1a1806d125225541ef8946818701b41db81a5018609aa0d2c3b700da03440d28931182624b20d2c94b0ad655440d243b780da107c04a8dc1091a0edc13589430ca6262c17887d30d5630c402e844512e90ede068841f012a370424680a100da0edc22d87b2876f0f3c02e817c86b33df4154c25104a717348e88ba2814f434c4d1406d929e034420f809500da0d0c15480a713620edc4a189ed17be141c3ea87d10d76094c0df85f30f3d029e05383590a2626a21acccd910c90aa6036841f012a0d0c154835919a21aac0994359814204cc3d986f28553107c04a806d06860aa4a9c976b12da5c4c43243438a7e23dc736406d80da0ade074895c814f144c498406d845a107c04a8dc1091a257420f80a10c9601b405387b30563211c49440a78c961c9c21b4095812a029c158826b139e030e1db8943171e262a053c0a7012a107c2fb875306aa0ac44f289b104d6273c1db8943124e54e442c87d10faa06fc16c8ee5018627b418c8e0527d617345208e45178622a47e542b1929e034404a80e98a26252a053c199012a107c2fb80a713ca26c413589cf076e250c7638b8f12ea262c42c83e90faa06fc16c8ee5018627b45ef8e0481871d4c33f915508ea11e42dc85050b0213c411c40a7929e1d4c20f8095014e17dc0618513050e0a9c9188343077a301415b82b0818724c414d897901d2505c67d83df0ade45540618e6282af0a6c02e8962814f253c04a8157129608b420f866306b21d4c33f86d1014e03442b587d511a20b642c0823886b3144c21d426d849a2fa435186a111d224cc0ce845d060a0d6211cc24d0852117c22e8a4f2a09055e04a8157047209b44988513054909b611d805d050e0d0c14d8e0d0fd6187c99a423992c6144c0da4157926a09b402e8966812b02540cc412d8da21fac11c87ee81e7108c2264095883e03cc1e0809513ca09ac4e789431316249c17887d50ae215bc50b86ab02ae27b49f585cd025a267c1f6884a825b0f5c330812d1dc5055e135898b142e1aac15985f70ea619fc2369155187a1bf462d97d8812b0f0415980f3055213ec20f85f70ea6111c04a89c5126a09b44be89192462005c388922117b9025622d8157087611ac232846128d6) (ReplayFast.packedGroup 6 0x25620f800b0142370430e80410ea61234044803592ba24a4068894906b20de2014c0172e4e122c02040178016107c6e0806d1076005c065802910060cf40974029883e01b4020800b002e00a414f80d10a52032c015802d107637043258035012a1aac3e982d907220e2c3c280b71a1d0256050864b0f92371c20084a4806b1bcc0aa402981a201b4005883b0082409c37e8ecf0d5608da00bc06d1076107c0058dc10c96005c014935302661bcc0668ebb025600c43c28d0f0b0212c458088090f421254a4482ce8053005c14f800b00da107c41d864b01a243bc35586f30fa6033416c838b16c60e4200bc41f001601b4020909d1076192c116879509b600c409e851707ca33bc4ae400b808201b42d8841f0bee1d4c01a800b037a06e401480c3171e158404a8017136100a62fb875301e627944c5899f05e213d41f787d50fa615942b38ab9024621cc50780291096290448085cd18b603fa091c2f10e2607a462d915481e71d4c09182f101e626545c787d30ace0d9412885cc81e7048c27d80f2824726048fb8976801700d4020806d083e17dc2048f9f0016250c1528939125a24c42b085912006439c5fc8e0d066605a2005cf9f001609ac4c5905b1361002e7cf8123050e0a9c14d859121ce3b2400587eb06660fcc30f88730aba4cd2091cf9f0186048c82d89a682473e7c061905b01e716c42fb8753002f450438880168187434c4bc405988f20bcc8aa4035806a010403685b1083e1d4c02c89e5128603cc40189270186267c1f78ab901c903ce13589e501862ae43e589e5133e0fbc2d8875301e6249c072cecb001e04c47c28628818713d41358f9f051a26c202cc035008201b420f80e5054a24e48fb892f01860162072c035008201b409181ad01ca04b404a91f721a62632096c1ad083e200c67c835505461d4c0b58803019620ec096814d173d03960208123035a23e40208123035a00d4036841f01e6107c1aa82a30ea633e4072816b82d626541ac89dc82d751fc14285910b110396368933b025a0394350858108a212ba079c83b052a03cc1168179019a14040b54179852a1bcc012811d02f105ae1168663052a20ec018848d09b63474687414d867a032c41d84e1025f4d4c40640e5a67620ec018822506221bcc072412b853e0e42091c0d100da107c7cf80350082016404a80c380da0cf420f88030196198441d82a3018642fc97482d90d560e34145822b0f7233242de81230796186a061cf9f10760d5410d85910da238041454095a1a6269a02cc661012a3e7c204883b12964ba43558093228100d601a8945055e01742474035825e00d4020894500b20a9414382a7062e08ec5c08bab025634dc2c980db142101664a280350082107c2fb8753108e24e4496833115e247e42b2814d184500d6097804100da00d415289391256016449885612006439c764867b0fa9016649c841f1f3e05aa01ac0c300da010420f81b500ba0a1c0c981e300ba20ec06584e30cc20a6c8ac85dd00b21b445798035075e004c21c861b28325f9a0f1cf9f00ba06b20dac1b503c6434c4b141e3883e3e7c09a41bd835a09aa0b4cec907e610b2061c041018605a40dcc943127205ae8fb892e82d305a40b581ad850e064e8fb826082d7017409ac96b23ee2582061c06d083e17dc3a98f9f026a05ac4a182a5125624b461480c282d704d4036841f1f3e01040b48339062e439a0b4c37504d504d6036841f1f3e1984020809500b2064c4a1405980b209ac05cc9751e1626c202cc05904760174143829b058617ac99a40599f9a4502020c41f008201b402c80a3026a005484e80b90c9605a4018816b053a06941a181b9035a01e4422835719261e849ed41b98a9e153403c8684834b04f4c7241698c96136c2cc81a50a9e370403c842f004904d6271909d0c9605a4009865b22ba0d0c217802500f2211409a854e82d3028484e81b900621ccc30386d10de61b940b441b9a662166422c813b106105ae84e864b006205ac05c81a5035a01e44228c931f361e843229205092a0b5a0d6c64b0de60a640f8961b043e07b43d0824b059d06962a7854d00f2552c524416b8c9605ac018813d0e66145c3798f9b108905ae2cc864b1212153c03c86f2826b166423140b9826a032c2ce833d00fe02e209ac83b0c96427409a80cd02d504d641d864b213a04d40b5c6f30f1a1e3c27091e4826b20ec182880f100d04be19a826a80b3016449440c386620a9449890030fa647e406191cf22a9030e15283a312624a5c8018a692a0603b46f28e4e80b3211c0684041833204bc061806d0b62107c02089e5136209ac4a1805913160bc45ef816b171e1f4c2ba813513da17ac47285cd1c0a23ac2ae83f31c1a2afc2cb41358d5617dc3a9867f10de241c951915508ae117c01881ab239e1674012832d16b620c202cc9b113ca16c42fb81a513da01642f5892717be381411e93eb157e04d44cf88ef180904d613589b10b6210246858af30ae637344778eac808324a409782a3018601b420f8041035a04d414389dd1302269c17890030fa61af45348c2b1c5904d609a829b058617ac0de9334826b17dc3a981e3026a216450b8b8f08f606e47be8ccb106e1eea09ac983200617ac3888ec9266a08f442c8f7d026a2e8c205862a83c716c44bc89a905e2285c5c78f7d08f6))))) (q (q (q (ReplayFast.packedGroup 6 0x21a456b89451ebe3e444a5409192a6002c09684230bc621a490f8ad7128a35640978f5f10e60bac44b87d50136024404b894907de19c431380d301c63b9a097c00b0a4a0af2096c0291289042e4d18beb021504ae005883b045a1e1cb6c80de823b00d485f928b217904161708af123f215cca798e3f186e36cc1af410189e21584634859a81bf1aac6c7933b0f2502e6005811b0222280a014c95129e6253c0148952816f60c4425844280e300d44ed89c300cb156c3d5406192ea05444b34035849e002e0058198801b47ac77a80ec801724a4068800b0172041405b807105e200344fe806100ca1f5450b95fd0d56040466187a90ac200d44d487391abe443406f407180e21df2082c10100ca00344fe8061014202e40058a170d560804ae3410192ba02de08e80b7017201940808a172bfa3bd43558955020a053c4a7411d801a1f9cb9380b913fa3b62080c0b905e21f542b3908b01e73bd407e40df834e48cc0c08a7880cb06640688953016e019449480b905e2003421980610bee330c11187d50ace422c50b8867018a04fc5c082590202104205cc00d128d01c682d89aa80cb25740068947016e034449480b90b62254c178800d08661c1c0388acf00ca1fac3ea83330ae615d44338a411df6285c44691310c4638742fd8fec80cb0bc4006843300e21f5403286c5142d03163ab837b012e2902032cef50e0e05bc0328ef704221de2032c16f1dee33d43cd823d0c4a2b5c8d3405d8606340a013c6db08ae21bc483400d8332003402e8741004d010e2b28a30801b034441c895d001a24a2008c0bf001e031403287d5012e026c338400d801a00440058fc706aa04ac01ec2dd09ea164457f82ca801b01742d88011001a02dc84580df007a010c06295031295037e845840901e5031683580a714820472021c043131900f6489891516e20864579900310b21e6c1cd8c0d01be28c2006c011004e0034005805d014200f405b908b018a252201ec00b1f8e5cb44878961211641ac053811d14820be401e87d5012e19c208ec8f5141e1fb46dd826681e724344a5804390b2010a008c92912ba002c008812b12ad00461aa8027029202dc02e80110562422c0058949018a252ca5380f310b203b408e81d901c903162d884fb0832571c4aa87d10fa61c0479f869e8023009c02e800d016e05242d8835508120284845894b01e61fdc42c888500220314c70412b8446422c67c9027148223d208ec8a90426571c42789548217540c07640bf8d8e08343e981bb1b19029e36284c505c61f42045ccdd0d11017606880270216330c4948839001a17dc02e811d0116253a02ec839001a330c00580a100ba255c05f80a6824733443e885611345022e8458cc319f201742ad808a823b002c67c89c9133218cc2c28cd11c62005c8aa40bf99f2156c05f410b9072002c4ae8027001a042c49a893d069a32a482685131262028449780ff0d8e1f4c0db8bd88217009c4a7800d12ba0adc05080b721162bf40938949209a3d02082d08b19f603fe57e81ea81fb4da411188a4804f03444948289004d030e36388c10ebd009e494802712a502ee22f8df8804f02dc8458027044633e443380c309ea02ea061c027016e33e4111908b14820dea05dd26b0aba02ea013ccc312ba03fc05b82b100c2030c567870703b60a8c2fb85b106aa03f40828707004e33d43cd8ec924d6374a013d08b004e29043628ec90f622d3a013c70711720cdc0f39693004d0416845891510b21fdc935810481fb1c1c3f58581065a03f40c88f9f28ba3b249358dd081ff330c05b82b100c2030c07f895c820b21ac433888f0aba4cd42f78a330216097207fcacf0e0e1fac0ed814921160a8c2d8835501fa252c07988a91172084c19b859505a6540c00d40fd8e0e1fac2c0832d03223e7c4cb945d03ce0d42079d08b0fee216452040e5814621bc01840c381a2253c05c89291986156c05b805d19f602fe845808b8116334205cc95d129e02dc9828952816f002c4ab408b8d8a2e8c43e8b3d01162d5a059c9691d66259a020c3d908ae098c244400b9072002a014cf9303a5002e005841f008200a432588230e5e02563d480bf06d6202a014c0d1001624a4661802911f100d685f8034805301040058cc3125200a420f8f9f0ea6000c2d88955128e285c35580950cc603f43e486130c2a0f6408e80252c6e01a428a40418052002c66180d103ee251a014c0d10052002c3a0800b1252330c47c80290b62002c0018cc3083e1d4c7cf804112aa02564a985eb09ea2afc4a4806d921a0fbc07240418052107c005800319862554036804112a501b614a8663067e12a4401935311221cfc2d24041ac5e384a014c0d1001624a40018cc3008233dc01440418ea6107c2fb800b1986000c494804100da005c4e2406d929e018e2f58319020901064e3855b0b0613d46688ca90b0a150c2379154805301744b3896d002f160c031400b92ba002c1518017008203444a5856131b213d42c88aff03c9002e00b800b0c3a01043a980292c5e13d42c88365006a1a0497480d0806b055c498402984d602e44a14017883e002c325861d008201b43a98dc10142005c0148095006a02243798aa1004a0dbc05b87c9038a00ac52780b2816f42740508dc10c961bcc55080250f925d9c0e5842f149e329c26d92051c31) (ReplayFast.packedGroup 6 0x204c2b0856513522e8c4d88103a122409a073c655213a43bc65e82fd044a08ac0128031090e1342062c03512c625b448789692006470c08182fa8167002c6fb881d2d31025e41d808f0e4e039c17f86ab01230aac3e8408f80160c24025921c80eb002c4b6920912d1006e00580170036330c001807502461aac13f8d8e80eb006c001807480db0874668897c8037005c32a801b00da0124355803f185e0ebcb4e9434807f0124355803f2e4e0acc00b8e750e4e1e3c32982031ade367408b406d80365c9c00b80a1007e01b46c791d91316045c3f7406d80365c9cad4865280bf00fc159801700da017c4c5406d802e35bc08b805f80a2476201fc17d12e9006e00d801f92ba03a44a7401b8016005c050894506aa1d4c30e895d129e254409394f32c66605c7c9904d114a290438b8b19112a22a44aa82170226017c70f890c802f03440058017003e330c3f3808f0166006c5ef803f011e007c3f38bdf002e01b400d8cc3012e088c4bc89a712c626348ec8f8915e20b841f78ab9018a01f48a3883e807f158428287d1075e1aac30c814d0c25006e00b806d0166023c00f8cc30fce025c5ef801b0ac2141c28290bf0fee0e14c3a87d1007e0ebc35581bf10ae219c60f888305de11049c182ad0bf9006e047801700da007c6618097081202442d88979134e258c1708f8923b22bc41118ab9018a159c8a4801a812f25bc4c292d5135501b6005808f0122005c00f8cc30fce025c0aa881f17be1e840368f8b1296158428387f7217e3e443e8803b05b2219c35582792fce254c22082ef055a4e0a036c35512c601b436392e882ab025c00f808f1986252c2b095be8167023c00b801f198602cc069d4ab0ac20f544b189a52aba26aa047c017003e330c04780d312ae088c4a989451f1625244a38af123b20b84062807d144649ac12b40d381a63e7c04840d3803e330c00b808f2956159c2b280d303023e2c5d181551986062c4bf82e1157201f4425418b8d7e1c246c1418192d625a44af928f0bc61c242ef88691149034e00b801f198627544ef896f01a6178c11f8df482ab2744aae898081a7330ca5585670aca1f9c4ea89df12de26142f1886905c22f1c12f8ba312022ae4069408f8166005c00f815512ae25144a9800b1986023c080813f083615020aac0911f3e02ca080c9552b8e1bfc6738b8d0bd63484175853b180d02ce4a9801f002e255c1aa80b31f16330c11189510d7e30843848bcf26cd02ce00b801f1986088c4b58969251e178c61087d30ace026a048c09101a1025e00b89568123253c00f8cc30ab6005c6688acd037e25144ab86c509ea160c5a68b3d1412150c4a9839d0bde4f22036c96f12c61fdc08e4063a95602cc2ad89c912fa55744e1401781a2005c00f80031986018c4a9894512aa25244a383ed15e20b8438983a31a4d018e00f8003002e018c0808cc31f3e25144a585612f45018e00f8cc303ea01b4031821d15e20b842ad8567138e1734389809080c7260c031897c80db257c4b68967043a0c642f58a08802f254c0058101158e007c0018753002e16c404b895512920fb403640978016007c00b8101158e000c6618f9f09ea25144aa85eb1c0a08fc55f894b121a15845f193eb007e212c1da85cd012d005e00f8003129e007c661801712a9051e8ec83d48203007c0018d8f006e254c00f80031b1e05540c08147198625444a2894b121a3c5c0804147803e002c332822d0526330c4a88aaf01ee05d40a387690b0228720a3c00b244e051a0c0c155003e000c6c78123198505560aa895280d301a47f0961c82ab007c0018d8f12a24a341d7818a813700d44b4886905f5007e00f80d081272e8c048cab91095007e4ae8953003e5c9c0488093128a17dc04d4093928e007e068895d128a007c0a7809281770f6401186db03820552049c945003e024c0488423017605be4a58a690f82255a05dcf9f017657d41e341698016117c4b8415580162bd430c814d823e106a049d793003f251404885f70ea6007c04984f5204e252c2b08f9125d242fc28282e908f2455438b81548127002c04884230126013406a85188127002c04980d587a24f5a049c00b0de6493c30c402180ca253a00fc00b012225142118169012603544a58f9114d205bc0c086d10042007c0a68235261e1e8c22f93888303002c3d1938908be02d20b7c4ef200625540b583a30e3203b206ac00b107602ec02786f30156002411a811927120f646c38aad155208ac0eb818d01aa136c018859d2565035641d8fcf01aa175a055c04f02de1bcc055817980160f641e8860f2d8502ae00586190a3210c4a9884e108a63942027c00b019a0c5402680ab0a320914027416f9936002a05dc00b10de4f5c20280ba812725140b4883b012210247cf81df09c6252c7c8900314d205ac37e8093052e1aac37982250fa2033468788c9070105ae3f68de5074625520b4c00b08460244b1986fd12a61c444aa86d112664f5a0abc489139614620aac2e91746455433d8f7882a31a44ac8414f9f66255a0a6d54b16220f6a032c03500c904fe0058293023e09dc026901d0efd04b638380c281c7002c2a6845f08ae31e498986d71d0654c2069c0b11471026e5678af10136476487991cf08f6455204dc33123f1024604880d0812f0ba43eb409192a225744a980910bc6)) (q (ReplayFast.packedGroup 6 0x261418f8104810f00fc661801b00a2005c0a4808d02364a3c043408d9102330c162807509ce02344ae8d6f0b020572046c95d291a168437e82ed07b90146661803f027202d4661803f0036014435587d30fa213ec05785b1128a0ba434f808d13e6267c0538926811b002c661803f0036014435587d10fa602bc2d884fb128a0ba434f8469013a50044ab875d0dfa0fdc172851908be54c406b808c816b002c01a8cc3007e006c02886ab0fa21f4c04e80170292012c043816f13e6276c4d880550fee2332043c0350fa21f4c04e896f12c2258c4b487f7077e2332028ccc3007e014409c405f80164e2422f8169062a02d2028c017198600fc27d8051010e1bf44a8895718421afc7de80c30fa611cc04e98cd1ded0146005801700ea2aa41498169073100fe075801b007e038c35587d30ea6017c00b80510b623414044812512c2258c4b48273121e397474885e72235049617082e912ee25fc4bc8911077e39740e840e3802e03ac01f872711021a8cc0880730a9e330c075965680e7002c49993890d42115c3518073004a0c9c0ca803304f101ce49980732cb61a42028ccc305660144024405f81d600fc00b87271986017cb2b80e2807f03ac00b8cc30036195c3298125007e35bc2c0813d1a0a153c04f819b25e504f639388810d4224cc7cd89b31bd204f401886a50a9d04960058727024a341436b804d0a32450c64e83a71bbe37a2092c00b0e4e1a8435189331f364e244d98de92a6204f4b288dde81d7330c33f801b002e03ac09281811a0a257400d819b0ea605f42c0801f10762dea0c0c00b0036005c07581250e4e1d4c661867f0d421a8c499845730224e245548279007657040c087f902f9060602a8c1482fb006c00b861d0fd641344a4890d1e322e22092c00b0036005c1498657045a433c0ac86d7002a4f949548ddf152a117c09241598e4e24fa075c00b0e4e018c04386d51a0a1b5c554804d131e21bc28c883b2626033464e800903420c4c92f4087801601d4351893330224e24555804d06fe54c2031c00b0e4e012c49f401b802e006c0c680630142021c66180eb070a15841ea89a912c65acc4d540eb80161ea4661864f0e72196468492e30c82377c1fe83fb02b1034e1dd867680c7018c00d818d077653ba031c17d1986063400d80d3001605f400b87391986006c0c680eb12a2018c0978009271251c43e982d90b3e604408a86a30d52120410a417d803606340be832929de5bdca96895682fb05f40c6803682fb006c947811b02fa002c00b801b031a18bc9c4818112a20a844ab895d0d7e35bc3e9858105b215342a7859f04ea115ca1780328303005c317801b015e060409741938d7e0d020c8c36513e50636005818d002e006c04380a10c9e081c3368cc309ea571c3e987d10ace15842b28963135626a448a82e904a6290427f418d802e006c0438cc30e82051e4ab850d058d03ae00587a90e720d3c5d2408782fa051c04386ab0036005c27d80a1015e16c409780d712ba02363e987d1128a255c83589511bae0824186405b9362016c4b14087828e03ac00b80a11b1e006c05785250a220ebc046808712a9062e4a28fb312b903ae075817d8036053e4ae814f128903ae0758147803604e64a2811b82de2572087d06b0f82252a07ac11b024903ae00580170036028431793890f4601d4057852518f20af40ca81150d4618ec07a40af92ba255c28687d10fa602744a28f8b1bae03fc4a740758046231a037c25513e501864ae80611f6601944e4405b9f6626aa00dc0170036138c037805b0e5e208c54f90d10e6a45b41a480af0b6d016e03787470016005c32a80eb1e0e016c037801b02720a840878075185e0ebc27a817d02bd01d66c78075028e57e2087c00b00de005c02d80eb0542004c00d813909c61954087895d22ba061432d918f1ade009434887f8830b6374005410f9b1e043a0afc5052b71045e017802b0a69043e3e98c990fa2045c63140eb81d61aac037803681d7002c02d806f002e052c0758d8f0fa63264afc810f02530f542b08128821f01bc02d811712b903ae037801b09c6005c32a87530c3a19fc3298d6f0b020d940af82290e4e220435080eb08ae22f4012405b801601bc00d84e3002e19540508525086a4e2408781850316004c150805b07a6498c117418b8016005c00d806f021e138c32a8525086a4e24009805b1d720f4c0c587910c721e8a0c5c00b09c6195429284352712062c00584e30caa149421a80a118f1062e0e681cb0b3d061600585250582341409c410f802e006c03780b9204e1bf400584e30caa149421a9389014204bc09d89b303e6144463c841d021d03ae84e938d006102e600584e30caa149421a938901d60b04097859d0172070409d909d01ea08a40e482988303002c9c480a1027604440f980f5032a31e20bec3d50ac226c4743896282ab1674400414da98625d208bc7d3013a045c8ec82e912f213bc076904d0e320614132411792be258c4b4981f012f29a47cb406f8036005c3a0800b002e006c04784e3012e081c009865b00de1aac3e882ab018b002c32a98dd22ba0094066883b011e204c407909d0062089414b406f80161954c6e915d004a2aa419180cd21de371c08c826f00dd025e00b801b011e025c1aa8d8f140e1f4c04e82d90166004c06282e901ce) (q (ReplayFast.packedGroup 6 0x1d7406194008123002c00b800d009e0184022801b0d56052c1c287cf2a86550451a82df0b2a024435780a78022247a048c0cd13ce261449086bd063e0812030c00b008a0034b93895d00c21aac80e804d0a320f443088073a7125e6413c40618016005c00680450036052c03a8881016a0f443f68d6f08021bf42c086a3092a191430780730a9d013e0058017001a192c0c28dc1004a013428c83d1009e04641228dc705b21aac3e9404f80164e240a8404580c2013c0228017014e330c39b95c70121033e005865102c5029e0228957009e2514087895c80c3013c0228017001a018466181230d56571c083800a80c3013c9688045009e25744ab987d0f9e251400d8dd7038e15f44a7404f802e01843a08045009e05b40308017008a013c30e867f0e6e062c0c8409b801608d430986190a321444a98843104de09c422a809a809f002c0228cc30036003400b88d9009e1aac3e887d300c216c427d808d05d2029a046c01b12ea25bc4b08011121d013e0058061001a005c00d804511b2013c2d884fb15ea0354067808d046a1f443e983d9004a06ac053c69f121a255c053894881ab002c28c85150c1e0f443e1408d802e0034030804f008a0234ae340cf801654c40bc87711dae10c4137827108a6026e2e78e50811b002c57a80750ec202d4012845f02f20654b6086350f7d0186005801b001a005c46c8355011a018435587d119a21f4c2b385651232259c4c882e910ae221c0678519109a1452030c00b011a006c006801711b20d5404d80610fa233443e985670aca24644b3899105b20ba442b8887019e09140bc8518819f00ec06740618016018400d8045001a005c46c80c98192571a066c6c50d76279a064cd5f0e721a8c24a82ba80c30234022835500c1026e0468045001a0d543e4806100164e2452d8016811b002c00d8045001a005c46c84fb06aa330c4ae80cd0fa21f4c04e809b0192182c28c804d203a253c6b4856f0b6a163404682e9036e25bc5ec8960811b00d404640c9801600d404d80450036003400b88d9019a1f443e9809d05b2330c4ae84fb06aa032408c82450c2e01342438e7f0592253c06b8d688193002c2d0848707a21844b61409b801600d4022801b001a005c46c80cd0fa21f4c04e82d91986257427d83550136032406a8235048a0f64026894f1ad2009406bc56f0b6a16340d5808d90ce2e8c17d887b109605ac38c808c81ab05e42d040cd8d56026c66198d48193002c30a87c915ea04649c4953102a1026e00580751552026c05a81791ab2091431a804d06fe1efa05ac00b0862146204dc00b0c2a1f2408c9531131d01a600580b50de6033441d83151026203c0188225071a0cb42db85810fde0322022c00b002e003400d864b00d244fc04d80448193002c325913f0136257205ac64b0c26552c05a409b801602ac32587a9104a026c0644045806a01a400b800d0156006c1aa80d501ae1f443e98cd10ace15842b2898d12c62454174804481af005c00680d50c9601a43a9861d0d56184c1d782ab09ea14141a589b081ab003400d801700d203543e887d305b20eac41d819b1026205437980cd0bb617842c0878529120e3206ac069002e006c006864b0d56184caa5801f016b192c3098185107620542ce80cb02aa355c01240ab8016192c0b1409b828200ac3438227168101a60058017003600346e08aa90c960614012804d00d2146469680d480d3002c6e08aa90c960614012804d048a01a440a80cd105901a6005864b030a370450a802480ab002c6e08aa90c960614012804d048a02ac4c7400d80aa02d4006801b0135015602a800d00d102d602a80170e820154661800d1b1e0b1a057d61d121a25244a883b3238603ec0c1408d806a265c16a891e810b002c025808480ab00346c7801b00aa53bc3e8809d011a0ca464c809b28760b7c3808bf509f60e7c0618bb70eba14dca00408d80aa0034046801b0fea0d540b78042810f363c4e989e7132e230c4e34055801a006c02a80870137363c3e98c9901360b844bb897f207225e204dc9690bca09ca043c08700aa1d4c0068d8f0036005c30e87d10ace1f4c64c809b23b20ba44bb82a91315026e4ba895f06420bcc129408780aa00346c7801b0fa632645039571010713ec2f28d5d061a0ebc2d885a080ab02341aa8753001a363c00d80170c3a281c02187d305d60ba402a80830ac21594197898c8107023400d800d00aa0d540218d8f0fa60ba4175895501063bc4534808680ab01546b0408d811a0d540068d8f0fa2159c2b280430fa60ba45d1895d02062552046c00d1b1e13ec1aa87d300862574041c00d1b1e1f444aa895105d202742f2830d1136020c043cba3212205aa021cd8f140e1f4c04e896d12d2179444d809a801b003404389452a762542006c0870006003400d808d12ea262c4ed899f15e2476427a86cb18d2010c2f383b307ce3dcc29b83a48087159c021408d801a1d4c33f8050810f005c043800d011a1cdc0a3408d810e053c0064087802e050c3a9800d0cfe2574028c369002d00fe4c88307139d00360288747007e330c00d8051002e021c04680af12ea257c4b7896312d25254c0f800c815f02bc4c589f32aba276a057d4ab015e50ec3e991d91f16375c04e897f12f213f407640af8e5202bc4ea961911ae25fa057c6bf1356) (ReplayFast.packedGroup 6 0x2a04bc1150015025608c800a8123047c005408d8222002a044c2930015021ea8a800a810b269c4ee84ef15fe3e5c35e980c8107002c36892a30cb2448203ec09712a901dea25897f13a2274c1798ad70f7501d64a8808312a901b6006805300290186289897c80bf26940c4830c80b7002c121824d0aa6039422b878880a7002c1268052802b002c006824d048600547d193db160e0cb458587ed08521bf422f869d00da23a2029c19f1af2464436a88ba802b002c00682d9232202a433e400d801a00541fc401b8f5a002a00ac01b00160054661805301a2252c278856100b6047c28283af19d21f4202dc01519860344029894b0ac2254433a801500b6254406880531296000c3a086651b1e325202dc951002a330c06880531296158461089570006363c0914053801600340298145027e2b1c0688957128a254c00a81011985014e00a8053010a255c4a8874100b5014e029895301a2255c4a885e30d7e00340688015198609f427a96310085016e068801519863c544a74053802a003413e8003104a512c06889511b1e002c11687d30c06010c16c80f70f4208840ba8d592e69010e00592070fa5005600a83f9001900c6c1e828f07d500a61488914804325741c183870b16144c0294015802a006e6c8800c802b0d5400a8149003616c4010802912ba03444a5894512ae033c4a880310d7e308420487d30aea15cc1748dd7147e29043af876711be1c342654031806a255c4a580d112a21afc61087d30aea15cc60e88cc8053002c01a8021003616c40a48355002a003413e84fb009605144ae80d112a225144ab86bf005230843e982eb05d2375c7d98ef701065004234876702e60f8c02f89968053002c006801b01a200544ab8021028a254435f827d00161f4c16c812f285600244c3402182920d5400a802101a225744a9894b2e3a25147c88d3712ae1c1c09687f7148228fc89887648043006c0a4801512ba254c1ca8f9f027e57d4a5b91a52bed006e01480cf001600a44ae814906aa00c4068801b0086012c09380210fd601d437e89330731010e00f80d08037253c00d895080632574068894f01d20344014801512ba0d5401096fd0016012c31780750731006e00a895d302e010c6b48f9329e6163400d808680535a5c00ac00d07f200346c8800b0052195c11680311076034402d80150f0e1e543cb909d00c2012c065819b1fad016e055835b2f3202ca018c0290156003413e804f045a195c01880d1129e0054078817f00b6252c2b58a070fa21aac0ac405b80160784005817304d21452023c4830b4100c601480ab001a09f4068894f00b6148402387270061011e4a780d128e6252a018c00b045a195c8678aa90062011c1fd8e4d0c8a056c3184047801608b432b90cf1552013c05580771aee3f04210815b0f2209ec0238d0480ef002c55480f50c6100c6005822d0cae433c55480ab27ca0694bd986671bbe00c401280c715b601dc1fd86a307c21e0421f4077887a1e0463a406db00e002a02dc00b009e02ac32b804b0226363c02d8aa902e60e6405e87a107f61c2c1e487750c8e10e40d4815b097e41e413d405b8016137c1e98cd102ad014639884d50f21013e005813b02f500a600683f901a200340148d90809316641c04029801600a4563804f12ba254c4a8805b243a0144355804880b7038409a4051845a20ec2718df70cde149403b88770bae045c3a8404f80162b1c11680291076003413e895d00a2016c271866f009d01860058aa92a4e5a64aa481ff2571016e0058029158e0144006895d045a20ec13e80150f0e1f4c16c96990442032caa48353163e07fc0ba837301ee512c301948280a3002c116883b0d56487400a87870256167406f404f8fa60b643ca91ef071101263e892e90ace258c4d28099134d00a60068d9100162b1c4a2802912b90116005829313fd00de005814b00960232006c00d01a1006e5d18de51ef100360068045006d005e5fe84f507e10036005804f002e0124006801b0d56052c064404f802e0034024804f0e5e192c0288823012901460248cc3008a01b2027c00b0d56052c13f882303dd0126022804f00a2012402d90bf18c6002c00b800d009e0144024805b0ac21f4402286ab02960d9c85f81bf00f9012600d804f00a201141628061009205346b785810a9a5b5c41040618016003400b86ab02960144022808880a3013c022805100c204a43e84061802e00340278051008a1aac61783af055613d40af4051808a014401b4049808a0122028c00d0036013c00b80450d5630bcaa5895d11e235ba027c045009e0144030857e811b002c0a58c390726121c1e88015004a4e240e781d505990186022867f00c2014400b800d00e650ec027808d1f66530a039c00b0ca230e408f8e7f07a201340394089ae4e034a030c00b00a2003400b86ab0296013c02280610f9e06fc1b38c6300fb01147d9895f121e3bd41088ff301f90186005801b00a2003400b86ab0296013c022861d0faa11ec2b38191011a1b1c7d98867124e267c4c58897001e084403e8e1e80a3002c022800d002e192c0c28dc1004a0134028800b0fa60b6428c87bd0599014600b800d1b82192c0c280250112013c3a9895d00a2409c35e909104a5013e0488061009e13ec022801b070a0ca4a1d87d3013a326438082df176e)))) (q (q (ReplayFast.packedGroup 6 0xa8c3e98a07013a008401f80150086004c00680ab016a017419697f30676018c07885a106ee0ebc2c0941280c71954998866709b20ff483a84390a1e032202ec00d002a010c06681413022125402e85a1075e587202ec07f0caa4cc428b97a107f61a4a010ccd10aca008403889c700a30ad40874043801a02ac05a8657023e08b40258051017a5fcc41d80cf05a100fe00680ab0ea6005430e80b50cfe1c9c0498a7f0086017435586d51a0a045402680c90296020483a8cc90892334499883710d1e00fa02eca7f02b248ccbf9814b009a10aa021c11300c5005600a800d016a010c02e8d8f289653bc16c80a901ea03dc30193f6815302dc02ec043005a330c33f80a900ba02c43e887d30aca159c2b083d5135626944d382f30e120772058c01d12f5017600680b5015604d419f95c100ba33240a540a9808600340168cc3002a13ec05480b10fa21f4c2b2856705b2046c07b8951001a0a8c06f82f310ce23145578cb70812355208dc0b501e9037e48889811e2e043a058c01501522804021802d198602c448d89d112fe27547fd8f8904462ae47f988a510ce618c098888d019622fa058c015005a02a4500867f0086003466187e705461afc1d086cb13be26142f1825f120213d455c879f016204f47bb80fb1d3a1c82054c015008600340168cc3016a0a8c1aa80ab026a0cfc0498cc900ba052c11889fb009a04ac23480070cbe255c28687d10fa604dc2b381bb021d010e01680031b1e0054006944b016a02a41aa82a1008502de1aa80a992a2512c6c7800d05461f443e988691136022e04e810e810b0d7405b4077816a02a412680eb024a604407a402d8846021c0064021924e019448c4015805a00540108cc328960524029cd8f140e05fc6324021802a330c33f8021003b13c42b0800d054600c43ea850505ea0bcc3e88479003a215c46d8883259a0e5c0454021805a00540018cc3135625ec4d281b3134e088c6108567179e21a438488a4802b00b40a48021002a363ca2580770ea605bc08d805329de1f4430182f505e615cc08880dd09fa1e7a03bc0152896363c010802d02921f4c5038181013a037c2b0857305e6007446d815500ee021430083b90c0619340bb80db022105565ef815513b5021601080151b1e00b43e981490302037c503857300ee061c04241558c0605b43cf4015802a0e52029c3eb13150056010802d0cfe052400687530302055402d8053002a25720aac00d0546055427a8561217e05f48f582f30a0a1f4423c8ac122aa007442b8001228e416446d88830d12126c0c1418192f226c44d28181134d060e22585fc804300b41aa894b0042037ea258d8f001a0a8c3e98a070aea15cc06f4021801a024c016894b06aa00c407c80e5004100c62b080310fa103e600680ab049a08e4a4580cc81bf043c43481b113a2276c4e9947727e1024e19d819d028100c62788561001a0a8c3ea8505037e11e408e402d81be330c0188149005a512c3e8817f12a100b606f8cc3005a00c40a480030fa215942b380f913aa27444bf8f890bbe024a07cc0f919861f440bfc5670aca180c434811101ba37d206fc0310292037ca2584fb0fa21f4c04e8951113621a4301811101ba1e7c0bf85b109ea0c320bfc7d12896253c2b7895102731f443e9809d09f621a40b486031fea219c08880f1118a000420483c281bf0e5433f802d02921d4c0bd815507f205fc0be402d8112003405a8031005a512c021c04312a100b600680b5023e02ac0448143020a055c1e6813901ee037c01887a308aa0eb42118cc3026a001c016840503e604de6688137155e271208dc9d513a2276c0ed89d2806314346c780310006255a082c11b029500c60a4800d054600c408289df13aa63dc01e8181851e061a082c031030204141478154830300c46c7867f029204140be815502ff25740c3895082fb0d944f24155801a0a8c4c5897f084e2602082cd8f001a04140a181390296108c0aa40cf998a033a018cd8f0d560524006817b13be2754c7b817d0062061c4c2417d816a02ac0448143023e046c0a581571246461c12383cd1ae905ee00680b500b60414054824d01d6047c01282d1009a4afa0bcc035122905d605a814f028d05ce3d4808682df269c4d881db135105b606e811082d7064ca1c40198d560064abe4035806a0c3a005c28300150426084800a82d300d446641638ede002a0afc235001505765a5800a82b72564005415992ca002a0abc987001501ae035800a82ab49340054151968e002a0a7c363001505360f0800a8227044c005414b8752002a05ec0bd0015051e166800a828b089c00541438f4a002a0a0cdef001504fe122800a827b00d4120413985ce002a09acadf001504b673f800a825754c400541298582002a092cfa30015012e025800a8243052c005411f82e6002a08dcce100150466692800a822f34b400541158986002a088c03529c1043e01a82fa821b3f7c0054107a412002a082d85b0015040ebde800a820353ac00540fdaaf2002a07ac59f001503b6990800a81d7464400540e9a326002a071cff90015038601a886c81bf364c00540d7998e002a06acb070015034e5a2800a819f2d0c005404d809a002a066ca1b0015032e01a810c819309e400540c784ea002a05ac243001502ce185800a81570c0400540998242) (ReplayFast.packedGroup 6 0x18740068023003a009c01f806f0a7e192c0a88727092a3bbc04185550c8900fe00682a3044600e401a89788073059c01c4027800200b4011801d128e059c013895700733e240794027801a192c368812d009a05d200ec00d0072010401f82a1002e010c01380eb004a01e400e404392ae010c77a8f8902162bf404280c101fd010e0308978807f02d409086db203a03ac03c808727b600fa020c00d016a021c02182a1002e0104059804d028d010680e812d004a18b4020404380e61aac09040398c960544368805b0566063a011c001005a003415183550072008c4ab8223008600d44a54043805a008c000800d06aa01944a7803925d602ac05a87a30086045c80e4043816a02ac16780cd05023324022809b0d420f4403d832480470034000815b0db640740118079014900e605a80450a7e192c3688727092a3bbc0ad86a10c8a342450584ba806b42fc97481bf023900a62b090bf25d201647b2402381d602d401140198a9e1534b6b8018804703541678079304900864258a0f0b9a1f443e985730e29005e011809901d10056048866302ba1e9c379804d01f9002e1998e4e80030344006800102e60052000c00b002e0084a7782d90002003401a8108803b02d49ed80490a9d0066162978c802f0004010800b0cfe005c00e8029136226940bc89aa802f000400a800b0042005c15080190fa61f4416c800d016a012c006854f048e1534ae0910d08ae03b410a40198042002c00a800d016a1aac00c910d00fe010c3ea82d91a0e35e40774017802a002c00b40018016052401c8a070002014c2b081888003002c010803929de281c01a8d8f029200042d8805f12ba01c44a34039806a0084005867f007202c44ab8947003a1f4c0b382f301e626c201cc00d002a00e400580b5008e1f4c3e882d901de012e6838325075603940ce93db0a961aa2023c00d002a00e4010800b016a1aac00c910d00861f5416c8d0701dd010e072816a807302d4046813b206d00d60108015001600341518355129600c400b94ef140e02742b9810f036e06ec0b089d31d1252b44ea4017801a024c0ad86ab0fa203941d5400b8042003415184fb0086363c0058039002e0d5401a87d129de276c4f685670aca1794434810e802f00e400580431b1e008400a861d001a0a8c3e894ef0ace159402882f314822e8c023892713da005c4f9404781e6018a01cc00b0086363c01081490fa200e44a889ed0bca05fa005c043001a02d4023806d00860084a778d8f0fa2082c025800b12b9012e00680750a4a04bc09481c1012e5464be480d300924202005caa7001a25540058956808f00540218021041600340a48047058a25746b48581009e15342a797370bba176c29296d6808f02d405580890286047c082814d02ae143c2298489075a26d42a684a7008d010e27d80430096257401ac02112ae25446c880351219012e021800d002a19fc010805d00961f442b387d312ae251c17980f312b9012e05a80ab0112050c08f804b020a1e8c0a681570a1e11544f486390759017601080150c3a14340c84043801a0054010804300ba1f4c16c807708320ae4035895c80ef003405a82a101ea60445ce84cd0d52115c08a406b801a02d4049815b048e105c2c08d0721d236243f78d4b18bd017600a800d016a017405180e5064a067403582f702561eda02ec015001a01740a48021008602d43e982d9128e254403b84090b4203c41fb83771a0e0c9203bc7d305e61f4404e8077302e253a03bc4fb10ce05a4775813880bb012c0ad4043810e1aac00c815b221a01fc01fc2470aa62c2c22b81188043008401f8d8f00ba1f4c503809d008615941ea856105e626c44d483211745010e01f8d8f00ba281c3e980770b62017c2b9809d001a0a8c010804300a20bcc5d1807113b627b45ef92c5238603740704077807e363c02e87d3140e02741be8407287200048e185e51aba0ad407d889b1746234c5e8909115fe420c3464043807e01745038d8f0fa6052400085b100be15cc04e804305e601c44ed89ed0bca0552038cd8f0fa60bcc03e4001813a363c1be84072872470c2f281bb11362e8c08888d30002036c0bb4051922225fc028898280bb003405a803f00420174036c2a112a2041c4aa405d807e363c0108753002a187402e87d3140e159c2b2894705e62e8c4ae806386420d9202ec015007e363c010805d01721f4c03a87d080bb052401f804f9b1e25544a887d11aba179423b8138808700844a3403f807e19fc0108043003a252a021c653001a016c036403f804200fc00a867f0ea618741b28652807f00340bd8076804300341518355004200fc6c78a070fa60274021804f006215944d289a900a22452027c021007e010c00980151b1e1f4c503809d06aa0034151804f0b62204c02f8573021e06dc0dd80e72ab6246c6c68992809f008401f9755140d010e00a8d8f0fa6281c04e800d01560d5415186570112252c02780310ae6043c0d581032b8201fc349810d213a19040d7864307fe2c7c0a0403f8cfe00844a5801d01f1008600680ab06aa005405a82a3007e363c02180210b62023c3e98a07013a01d42b2810f0356017401d80c9018e052cc08883b015602d40b1876d02824274002833b06da0bf45cb405d9b1e1f4c503809d015e2552010c015007e010c6c78355001a)) (q (ReplayFast.packedGroup 5 0x581401283d902be1aac2ef84b313b9006667f801a802f0b643e986ab029d00460058003001e0054661894712ae00442c189c50c42271a00ac00d0002005400980eb0dca053a009c00d0002002c1508017198602d40a380f5009a02540098163147a00ca009ccc3016a0b3c16881a3006600ac0034003801e002c000800d016a000c0098019028e013405d812d203a009404c8197002e075c0b8811a803303ac05980ba8027003c4a381270023002c4798cc2801f00340058cc3000202d40558135067e035c0a08013001e070c00c95c1027e0324080801d0a723294017802b0022209c18884f5071a204400380250b02172c2e384671ca246a4b6a401d8002006400680d700160cfc0a0800f038602ac049801d104e059200ec00b19860d5400780210446003415181230d8e04744a540198002003406b800b067e050400781c3026a02ac6618011104e197c1c6809f000a001c0958101226e0092008c00d001604d40338cc3084a253a007c00d00160cfc0a081350156000405a8003104a003cae0813f019204046528539102200bc1128ebb1b8a172c18886f32bc9003e00588250006003419f8141026a330c000800f013e02b466286f3000a001c0a281f9034604ac080400f815602d41c68ebb045614e4064804d1b0d002e068800b00020fe400680d71b21002e00e800b001e004400c89ed136246ec4f94019806a0062008c00f0022002c00e8001005a17dc3a9801f02ce008c4d885610fa23d9435581fc8047009c01489a8803f00c44bc400f8022002c00e8001005a17dc0508023006e007c0b38035124e27cc4cf821116a2088c7c4800f02a60364433888d019500d60b38039004e279a00fc00d0546260c4888977003e2612013c32104a61734c0640198042088c00682a30032339c5c68701013a009a010c0311355006600682a313ce26a41118034802300441aa800b0062252a008c02d001a02d4000804506aa002c00e82a3014200444f68927133e00644f9801f8446339c5c680bf01150046000802d0142003405a804506aa002c00e82a3003200f488380108033003405a80450156192c6e08185004a013406483f50265002e4ae801f005a000400e8019128e2554005894b23d629a401040198142008c6b4858100325bf2011c00d016a192c00a8dc1030a0a840758025009a031a00fc95d001a0d5400e82a30046007c4ab894b0fee540c4aa8ce70e02009e061810e803f008c0168001003e0314034401f803e008e016800d000202d4022801d09f6028402a80230b62255ca018011923e00444cb4023ab3a255c01180111231008e5ed80a6803b2574000802d0cfe) (q (ReplayFast.packedGroup 2 0x405a8017028e004c02680910cd200641a3834514f24bc48688007001200142018249024a00941ec84d302be177454395ea800f013400d812b000e038a00cc003001e0054006800b0002005c0098669198650a40b38091016a051c02682cf05a2629c03384f52daa255c02b858f1f12290450781d90032) (ReplayFast.packedGroup 1 0x664005800d016a296c0688003001e00340058cc3000202d40028147007642f44a540058016000c66182d903f5000e008800d0016000c00780151986))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h105 h110 h113 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,(R (R Z1794 u67 67) u107 107),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,(R u12 Z1387 12),(R u70 Z1941 70),Z2701⟩,⟨⟨Z856,Z3824,Z856,Z856⟩,Z1508,Z2126,Z2808⟩,⟨⟨Z1004,Z4096,Z1004,Z1004⟩,Z1628,Z2382,Z2899⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3297,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,Z1832,Z2613⟩,⟨⟨(R u70 Z664 70),Z3521,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1426 u76 76) u91 91),(R Z1979 u167 167),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z889,Z4044,Z889,Z889⟩,Z1528,(R u43 (R u11 Z2188 11) 43),Z2830⟩,⟨⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2418,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3313,(R u12 Z437 12),(R u12 Z437 12)⟩,(R (R Z1237 u9 9) u27 27),Z1852,(R Z2641 u113 113)⟩,⟨⟨Z755,Z3632,Z755,Z755⟩,Z1460,Z2019,Z2765⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4061,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1569,Z2291,Z2847⟩,⟨⟨(R Z1079 u150 150),Z4139,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1710,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3098⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3359,(R u12 Z538 12),(R u12 Z538 12)⟩,(R (R Z1295 u58 58) u154 154),(R Z1900 u69 69),Z2685⟩,⟨⟨(R u1 Z804 1),Z3696,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2051,Z2788⟩,⟨⟨Z984,Z4078,Z984,Z984⟩,(R (R Z1610 u64 64) u160 160),Z2335,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u7 Z1122 7),Z4155,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1744 u66 66),(R Z2487 u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1172,Z1799,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z633,Z3488,Z633,Z633⟩,(R u12 Z1391 12),(R Z1952 u110 110),Z2707⟩,⟨⟨(R Z866 u2 2),Z3868,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1512,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2812⟩,⟨⟨(R Z1025 u5 5),Z4100,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,(R u43 Z2387 43),Z2903⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3301,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,Z1202,Z1837,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3546,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R u71 Z1994 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z896 u66 66),(R (R Z4048 u27 27) u91 91),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1532,Z2263,Z2834⟩,⟨⟨(R Z1056 u69 69),Z4118,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),(R Z2430 u107 107),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z454,Z3317,Z454,Z454⟩,(R u121 Z1260 121),(R Z1874 u5 5),(R Z2646 u113 113)⟩,⟨⟨Z769,Z3639,Z769,Z769⟩,Z1468,Z2028,Z2770⟩,⟨⟨Z951,(R (R Z4065 u27 27) u91 91),Z951,Z951⟩,(R Z1581 u91 91),(R (R Z2302 u61 61) u173 173),Z2854⟩,⟨⟨(R u70 Z1093 70),Z4143,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2469,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z590,Z3376,Z590,Z590⟩,Z1303,Z1905,Z2689⟩,⟨⟨(R u65 Z821 65),Z3749,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R Z2061 u72 72),Z2793⟩,⟨⟨Z990,Z4083,Z990,Z990⟩,Z1616,Z2340,Z2886⟩,⟨⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,(R u57 Z2497 57),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3261 u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1181,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2586⟩,⟨⟨(R u6 Z642 6),Z3496,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u12 Z1395 12),(R u7 Z1967 7),(R Z2723 u181 181)⟩,⟨⟨Z873,Z4035,Z873,Z873⟩,Z1517,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2817⟩,⟨⟨Z1034,Z4105,Z1034,Z1034⟩,Z1639,(R u43 Z2394 43),Z2908⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3305,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1212 u72 72),Z1842,Z2627⟩,⟨⟨(R u71 Z721 71),Z3555,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2002 71),Z2756⟩,⟨⟨Z905,Z4052,Z905,Z905⟩,Z1538,(R (R Z2273 u76 76) u107 107),Z2838⟩,⟨⟨(R u6 Z1065 6),Z4122,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1695,Z2435,Z3084⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3321,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1274,Z1881,Z2677⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3651,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,(R Z1477 u125 125),Z2038,Z2780⟩,⟨⟨(R (R Z975 u52 52) u148 148),(R (R Z4070 u27 27) u91 91),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R Z1585 u91 91),(R (R Z2326 u110 110) u125 125),Z2858⟩,⟨⟨(R u70 Z1100 70),Z4147,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,Z2479,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z609,Z3384,Z609,Z609⟩,Z1312,(R u6 Z1918 6),Z2693⟩,⟨⟨(R u65 Z832 65),Z3773,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1494,(R u57 Z2070 57),Z2800⟩,⟨⟨Z995,Z4087,Z995,Z995⟩,Z1620,Z2345,Z2891⟩,⟨⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u43 Z1757 43),(R u57 Z2505 57),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3293,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1189 u8 8),Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3505,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R u7 Z1974 7),Z2729⟩,⟨⟨Z880,Z4040,Z880,Z880⟩,Z1522,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2821⟩,⟨⟨Z1041,Z4109,Z1041,Z1041⟩,(R u1 Z1649 1),Z2410,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R Z417 u75 75) u105 105),Z3309,(R (R Z417 u75 75) u105 105),(R (R Z417 u75 75) u105 105)⟩,Z1216,Z1848,Z2637⟩,⟨⟨(R Z735 u75 75),Z3608,(R Z735 u75 75),(R Z735 u75 75)⟩,(R (R Z1454 u61 61) u157 157),Z2011,Z2760⟩,⟨⟨Z925,Z4057,Z925,Z925⟩,(R (R Z1560 u15 15) u27 27),Z2280,Z2843⟩,⟨⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3088⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3328,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R (R Z1291 u58 58) u154 154),Z1889,Z2681⟩,⟨⟨(R u1 Z795 1),Z3668,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2043,Z2784⟩,⟨⟨Z979,(R (R Z4074 u27 27) u91 91),Z979,Z979⟩,Z1590,Z2331,Z2869⟩,⟨⟨Z1110,Z4151,Z1110,Z1110⟩,Z1736,(R Z2483 u110 110),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z616,Z3390,Z616,Z616⟩,(R Z1320 u122 122),(R u6 Z1924 6),Z2697⟩,⟨⟨Z847,Z3816,Z847,Z847⟩,Z1500,(R u57 Z2081 57),Z2804⟩,⟨⟨Z1000,Z4091,Z1000,Z1000⟩,Z1624,Z2352,Z2895⟩,⟨⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2547,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3254,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1163,(R (R Z1796 u67 67) u107 107),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,(R u70 Z1944 70),Z2703⟩,⟨⟨Z858,Z3825,Z858,Z858⟩,Z1509,Z2135,Z2809⟩,⟨⟨Z1013,Z4097,Z1013,Z1013⟩,Z1630,(R u43 Z2383 43),Z2900⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3298,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,Z1833,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3524,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u71 Z1988 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z892 u66 66),Z4045,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1529,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2831⟩,⟨⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2422,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z440,Z3314,Z440,Z440⟩,(R u121 Z1249 121),Z1860,(R Z2642 u113 113)⟩,⟨⟨(R u12 Z758 12),Z3633,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1462,Z2022,Z2766⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4062,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1570,(R (R Z2297 u61 61) u173 173),Z2849⟩,⟨⟨(R u70 Z1086 70),Z4140,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1715 u2 2),Z2466,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u12 Z539 12),Z3372,(R u12 Z539 12),(R u12 Z539 12)⟩,Z1297,(R Z1901 u69 69),Z2686⟩,⟨⟨(R u1 Z806 1),Z3742,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2054,Z2790⟩,⟨⟨Z985,Z4079,Z985,Z985⟩,(R (R Z1612 u64 64) u160 160),Z2336,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z1124 7),Z4156,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1745 u66 66),(R u57 Z2490 57),(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3258 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1174,Z1800,Z2579⟩,⟨⟨(R u6 Z635 6),Z3489,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u12 Z1392 12),Z1958,Z2713⟩,⟨⟨(R Z868 u2 2),Z4032,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1513,(R (R Z2142 u58 58) u170 170),Z2813⟩,⟨⟨(R Z1027 u5 5),Z4101,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R u43 Z2388 43),Z2904⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3302,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,Z1839,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z682 u110 110),Z3547,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1433,(R u71 Z1997 71),Z2753⟩,⟨⟨(R Z897 u66 66),Z4049,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1533,Z2266,Z2835⟩,⟨⟨Z1057,Z4119,Z1057,Z1057⟩,(R u65 Z1679 65),(R Z2431 u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨Z457,Z3318,Z457,Z457⟩,(R u121 Z1261 121),(R Z1875 u5 5),Z2674⟩,⟨⟨Z775,Z3641,Z775,Z775⟩,Z1471,(R Z2033 u8 8),Z2771⟩,⟨⟨Z952,(R (R Z4066 u27 27) u91 91),Z952,Z952⟩,(R Z1582 u91 91),Z2317,Z2855⟩,⟨⟨(R u70 Z1095 70),Z4144,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2470,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3378,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1306,(R u6 Z1912 6),Z2690⟩,⟨⟨(R u65 Z824 65),Z3750,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R Z2062 u72 72),Z2794⟩,⟨⟨Z991,Z4084,Z991,Z991⟩,Z1617,Z2341,Z2887⟩,⟨⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u43 Z1751 43),(R u57 Z2499 57),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z3263 u125 125),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1184 u8 8),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3498,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,(R u7 Z1968 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z875,Z4036,Z875,Z875⟩,Z1518,(R (R Z2165 u105 105) u110 110),Z2818⟩,⟨⟨Z1035,Z4106,Z1035,Z1035⟩,Z1640,Z2396,Z2909⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u72 72),Z1845,Z2628⟩,⟨⟨(R u71 Z726 71),Z3559,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2003 71),Z2757⟩,⟨⟨Z911,Z4054,Z911,Z911⟩,Z1543,(R (R Z2274 u76 76) u107 107),Z2839⟩,⟨⟨(R u6 Z1067 6),Z4132,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2437,Z3085⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3323,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1275,Z1883,Z2678⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3661,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,(R Z1478 u125 125),Z2039,Z2781⟩,⟨⟨(R (R Z976 u52 52) u148 148),(R (R Z4071 u27 27) u91 91),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R Z1586 u91 91),(R (R (R Z2327 u105 105) u110 110) u125 125),Z2859⟩,⟨⟨(R u70 Z1102 70),Z4148,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,Z2480,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z610,Z3385,Z610,Z610⟩,(R Z1317 u122 122),(R u6 Z1920 6),Z2694⟩,⟨⟨(R u65 Z835 65),Z3774,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1496,(R u57 Z2072 57),Z2801⟩,⟨⟨Z997,Z4088,Z997,Z997⟩,Z1621,Z2346,Z2892⟩,⟨⟨(R u71 Z1146 71),Z4164,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u43 Z1760 43),(R u57 Z2506 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3294,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1190,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3506,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1422 u76 76) u91 91),(R u7 Z1976 7),Z2730⟩,⟨⟨Z882,Z4041,Z882,Z882⟩,Z1523,(R (R Z2169 u110 110) u122 122),Z2823⟩,⟨⟨Z1043,Z4110,Z1043,Z1043⟩,(R u1 Z1650 1),Z2411,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z421,Z3310,Z421,Z421⟩,(R u57 Z1223 57),Z1849,Z2638⟩,⟨⟨Z739,Z3610,Z739,Z739⟩,Z1456,Z2013,Z2761⟩,⟨⟨Z928,Z4058,Z928,Z928⟩,Z1562,Z2281,Z2844⟩,⟨⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3095⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3352,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R (R Z1292 u58 58) u154 154),Z1890,Z2682⟩,⟨⟨(R u1 Z798 1),Z3670,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,Z2045,Z2785⟩,⟨⟨Z980,(R (R Z4075 u27 27) u91 91),Z980,Z980⟩,Z1595,Z2332,Z2875⟩,⟨⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1741 u66 66),(R Z2484 u110 110),Z3199⟩⟩,⟨⟨⟨Z618,Z3415,Z618,Z618⟩,(R Z1321 u122 122),(R u6 Z1925 6),Z2698⟩,⟨⟨Z849,Z3817,Z849,Z849⟩,Z1502,Z2117,Z2805⟩,⟨⟨Z1001,Z4093,Z1001,Z1001⟩,Z1625,Z2353,Z2896⟩,⟨(R u71 Z1153 71),Z1775,Z2548,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3255,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1168,(R (R Z1797 u67 67) u107 107),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3470,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u12 Z1389 12),(R u70 Z1947 70),Z2704⟩,⟨⟨Z860,Z3854,Z860,Z860⟩,Z1510,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2810⟩,⟨⟨Z1019,Z4098,Z1019,Z1019⟩,Z1632,Z2384,Z2901⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3299,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1198,Z1834,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3525,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R Z894 u66 66),Z4046,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1530,Z2260,Z2832⟩,⟨⟨(R Z1054 u69 69),Z4116,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1661 u161 161),Z2424,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3315,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R u121 Z1251 121),Z1866,(R Z2643 u113 113)⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3635,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1465,Z2023,Z2767⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4063 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1575,(R (R Z2299 u61 61) u173 173),Z2850⟩,⟨⟨(R u70 Z1089 70),Z4141,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1716 u2 2),Z2467,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R (R (R u12 Z553 12) u44 44) u140 140),Z3373,(R (R (R u12 Z553 12) u44 44) u140 140),(R (R (R u12 Z553 12) u44 44) u140 140)⟩,Z1298,(R Z1902 u69 69),Z2687⟩,⟨⟨(R u1 Z808 1),Z3743,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,(R Z2059 u72 72),Z2791⟩,⟨⟨Z986,Z4081,Z986,Z986⟩,(R (R Z1613 u64 64) u160 160),Z2337,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z1126 7),Z4157,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,(R u57 Z2493 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3259 u125 125),Z141,Z141⟩,Z1176,Z1812,Z2580⟩,⟨⟨(R u6 Z638 6),Z3491,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1393,(R u7 Z1962 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z870 u2 2),(R (R Z4033 u27 27) u91 91),(R Z870 u2 2),(R Z870 u2 2)⟩,Z1514,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2814⟩,⟨⟨Z1031,Z4102,Z1031,Z1031⟩,Z1637,Z2390,Z2906⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3303,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,Z1840,Z2625⟩,⟨⟨(R u71 Z714 71),Z3550,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,(R u71 Z1999 71),Z2754⟩,⟨⟨Z898,Z4050,Z898,Z898⟩,Z1534,(R (R Z2271 u76 76) u107 107),Z2836⟩,⟨⟨(R u6 Z1060 6),Z4120,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2433 u107 107),Z3052⟩⟩,⟨⟨⟨Z466,Z3319,Z466,Z466⟩,(R Z1263 u91 91),(R Z1876 u5 5),Z2675⟩,⟨⟨Z781,Z3642,Z781,Z781⟩,Z1475,(R Z2034 u8 8),Z2776⟩,⟨⟨Z963,(R (R Z4068 u27 27) u91 91),Z963,Z963⟩,(R Z1583 u91 91),(R (R (R Z2323 u105 105) u110 110) u125 125),Z2856⟩,⟨⟨(R u70 Z1097 70),Z4145,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2471,Z3158⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3380,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1307,(R u6 Z1914 6),Z2691⟩,⟨⟨(R u65 Z826 65),Z3756,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1492,(R Z2063 u72 72),Z2796⟩,⟨⟨Z992,Z4085,Z992,Z992⟩,Z1618,Z2342,Z2888⟩,⟨⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,(R u57 Z2502 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3291,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1186 u8 8),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3500,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R u7 Z1971 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z876,Z4037,Z876,Z876⟩,Z1519,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2819⟩,⟨⟨Z1037,Z4107,Z1037,Z1037⟩,(R u1 Z1644 1),(R u43 Z2399 43),Z2910⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3307,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1214 u72 72),Z1846,Z2629⟩,⟨⟨(R u71 Z727 71),Z3602,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2004 71),Z2758⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4055,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1549,Z2276,Z2840⟩,⟨⟨(R u6 Z1069 6),Z4133,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,Z2439,Z3086⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3325,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1277,Z1884,Z2679⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3663,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,(R Z1479 u125 125),Z2040,Z2782⟩,⟨⟨(R (R Z977 u52 52) u148 148),(R (R Z4072 u27 27) u91 91),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1587,(R (R Z2328 u105 105) u125 125),Z2862⟩,⟨⟨(R u70 Z1103 70),Z4149,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2481,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z612,Z3386,Z612,Z612⟩,(R Z1318 u122 122),(R u6 Z1921 6),Z2695⟩,⟨⟨(R Z840 u113 113),Z3810,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1497,(R u57 (R u43 Z2076 43) 57),Z2802⟩,⟨⟨Z998,Z4089,Z998,Z998⟩,Z1622,Z2348,Z2893⟩,⟨⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u43 Z1763 43),Z2511,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3295,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1191,Z1829,Z2594⟩,⟨⟨(R u6 Z653 6),Z3517,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1424 u76 76) u91 91),(R u7 Z1977 7),Z2736⟩,⟨⟨Z884,Z4042,Z884,Z884⟩,Z1525,(R u43 Z2181 43),Z2824⟩,⟨⟨Z1045,Z4111,Z1045,Z1045⟩,(R u1 Z1653 1),Z2412,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3311,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u57 Z1225 57),Z1850,Z2639⟩,⟨⟨(R u12 Z751 12),Z3611,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1457,Z2016,Z2762⟩,⟨⟨Z931,Z4059,Z931,Z931⟩,Z1563,Z2283,Z2845⟩,⟨⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,(R (R Z2459 u64 64) u176 176),Z3096⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3353,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R (R Z1293 u58 58) u154 154),Z1892,Z2683⟩,⟨⟨(R u1 Z800 1),Z3689,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1483,Z2048,Z2786⟩,⟨⟨Z981,(R (R Z4076 u27 27) u91 91),Z981,Z981⟩,Z1601,Z2333,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1742 u66 66),(R Z2485 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z619,Z3441,Z619,Z619⟩,Z1375,(R u70 Z1935 70),Z2699⟩,⟨⟨Z850,Z3818,Z850,Z850⟩,Z1505,Z2122,Z2806⟩,⟨⟨Z1002,Z4094,Z1002,Z1002⟩,Z1626,Z2354,Z2897⟩,⟨(R u71 Z1155 71),Z1778,Z2551,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3256,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1170,(R (R Z1798 u67 67) u107 107),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z632 u69 69),Z3472,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1390,(R u70 Z1950 70),Z2706⟩,⟨⟨Z863,Z3866,Z863,Z863⟩,Z1511,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2811⟩,⟨⟨Z1022,Z4099,Z1022,Z1022⟩,Z1634,Z2385,Z2902⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3300,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1200,Z1836,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3545,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u71 Z1993 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z895 u66 66),Z4047,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1531,Z2261,Z2833⟩,⟨⟨(R Z1055 u69 69),Z4117,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),(R Z2429 u107 107),(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z453,Z3316,Z453,Z453⟩,(R u121 Z1252 121),Z1869,(R Z2644 u113 113)⟩,⟨⟨Z768,Z3637,Z768,Z768⟩,Z1466,Z2025,Z2768⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4064 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1576,(R (R Z2301 u61 61) u173 173),Z2853⟩,⟨⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2468,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z580,Z3375,Z580,Z580⟩,Z1301,(R Z1904 u69 69),Z2688⟩,⟨⟨(R u1 Z811 1),Z3746,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R Z2060 u72 72),Z2792⟩,⟨⟨Z989,Z4082,Z989,Z989⟩,Z1614,Z2339,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u43 Z1748 43),(R u57 Z2496 57),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R Z3260 u125 125),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1178,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2583⟩,⟨⟨(R u6 Z641 6),Z3495,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u12 Z1394 12),(R u7 Z1965 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z872,Z4034,Z872,Z872⟩,Z1516,Z2158,Z2815⟩,⟨⟨Z1032,Z4104,Z1032,Z1032⟩,Z1638,(R u43 Z2393 43),Z2907⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3304,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1210 u72 72),Z1841,Z2626⟩,⟨⟨(R u71 Z720 71),Z3553,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R u71 Z2000 71),Z2755⟩,⟨⟨Z902,Z4051,Z902,Z902⟩,Z1536,(R (R Z2272 u76 76) u107 107),Z2837⟩,⟨⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,(R Z2434 u107 107),Z3083⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3320,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1269,Z1880,Z2676⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3645,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,(R Z1476 u125 125),(R Z2035 u8 8),Z2777⟩,⟨⟨(R (R Z973 u52 52) u148 148),(R (R Z4069 u27 27) u91 91),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1584,(R (R (R Z2325 u105 105) u110 110) u125 125),Z2857⟩,⟨⟨(R u70 Z1099 70),Z4146,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,Z2478,Z3178⟩⟩,⟨⟨⟨Z607,Z3382,Z607,Z607⟩,Z1309,(R u6 Z1915 6),Z2692⟩,⟨⟨(R u65 Z830 65),Z3757,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R u57 (R u43 Z2067 43) 57),Z2797⟩,⟨⟨Z994,Z4086,Z994,Z994⟩,Z1619,Z2343,Z2890⟩,⟨⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u43 Z1754 43),(R u57 Z2503 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3292,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1187 u8 8),Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,(R u7 Z1973 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z878,Z4039,Z878,Z878⟩,Z1520,(R (R Z2167 u105 105) u122 122),Z2820⟩,⟨⟨Z1039,Z4108,Z1039,Z1039⟩,(R u1 Z1647 1),(R Z2406 u15 15),Z2911⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3308,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1215 u72 72),Z1847,Z2630⟩,⟨⟨(R u71 Z732 71),Z3606,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1453 u61 61) u157 157),Z2005,Z2759⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4056,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R Z1555 u15 15) u27 27),Z2278,Z2841⟩,⟨⟨(R u6 Z1071 6),Z4134,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,Z2450,Z3087⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3327,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1286,Z1886,Z2680⟩,⟨⟨Z792,Z3665,Z792,Z792⟩,(R Z1480 u125 125),Z2042,Z2783⟩,⟨⟨Z978,(R (R Z4073 u27 27) u91 91),Z978,Z978⟩,Z1589,Z2330,Z2863⟩,⟨⟨Z1105,Z4150,Z1105,Z1105⟩,Z1733,(R Z2482 u110 110),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨Z613,Z3388,Z613,Z613⟩,(R Z1319 u122 122),(R u6 Z1923 6),Z2696⟩,⟨⟨Z845,Z3811,Z845,Z845⟩,Z1499,(R u57 (R u43 Z2078 43) 57),Z2803⟩,⟨⟨Z999,Z4090,Z999,Z999⟩,Z1623,Z2351,Z2894⟩,⟨⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1769 u3 3),Z2541,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,Z1830,Z2606⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1425 u76 76) u91 91),(R u7 Z1978 7),Z2742⟩,⟨⟨Z886,Z4043,Z886,Z886⟩,Z1526,(R u43 (R u11 Z2185 11) 43),Z2829⟩,⟨⟨Z1048,Z4112,Z1048,Z1048⟩,(R u1 Z1655 1),Z2416,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3312,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u57 Z1234 57),Z1851,Z2640⟩,⟨⟨(R u12 Z752 12),Z3613,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1459,Z2017,Z2764⟩,⟨⟨Z937,Z4060,Z937,Z937⟩,Z1564,Z2285,Z2846⟩,⟨⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3097⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3357,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R (R Z1294 u58 58) u154 154),Z1895,Z2684⟩,⟨⟨(R u1 Z802 1),Z3690,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,Z2049,Z2787⟩,⟨⟨Z982,Z4077,Z982,Z982⟩,(R (R Z1609 u64 64) u160 160),Z2334,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z1120 7),Z4154,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1743 u66 66),Z2486,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z622,Z3443,Z622,Z622⟩,Z1386,(R u70 Z1938 70),Z2700⟩,⟨⟨Z854,Z3823,Z854,Z854⟩,Z1506,Z2124,Z2807⟩,⟨⟨Z1003,Z4095,Z1003,Z1003⟩,Z1627,Z2355,Z2898⟩,⟨(R u71 Z1156 71),Z1784,Z2560,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
