import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (lf 11745419427) (lf 1646665) (lf 1126029664986939562)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 14027448523) (lf 140203773485263)) (node (node (lf 48930482233365) (lf 11274616839) (lf 48930482233365) (lf 48930482233365)) (lf 106115288703129) (lf 51133398278171) (lf 139105067180253)) (node (node (lf 12819095707) (lf 119858042454056) (lf 12819095707) (lf 12819095707)) (lf 105565935485086) (lf 7181459491) (lf 3408153))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 1044949476249747592) (lf 68727060930605)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 14027448525) (lf 132507192107185)) (node (node (lf 50029725442067) (lf 16107233392) (lf 50029725442067) (lf 50029725442067)) (lf 172627486801962) (lf 1810525) (lf 140204578824415)) (node (node (lf 10805813401) (lf 139650057355316) (lf 10805813401) (lf 10805813401)) (lf 106115557171361) (lf 129757741613220) (lf 3195173))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 95669055742114) (lf 1053955576194228418) (lf 132507057823949)) (node (node (lf 15944596496403) (lf 1187973) (lf 15944596496403) (lf 15944596496403)) (lf 8855234388183685070992) (lf 1728659) (lf 2056371)) (node (node (lf 4093911069) (lf 13422960712) (lf 4093911069) (lf 4093911069)) (lf 68723839311925) (lf 16980353181) (lf 3326211)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 13624729795) (lf 16175145129) (lf 3244331))) (node (node (node (lf 1286289) (lf 3342701) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 14027432133) (lf 69826572574799)) (node (node (lf 810733704834072708) (lf 15301910628) (lf 810733704834072708) (lf 810733704834072708)) (lf 99517816152213) (lf 12544200349672429617172) (lf 16712007864)) (node (node (lf 8117414157133615939732) (lf 92369177608216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592303) (lf 17114587343) (lf 3162383)) (node (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 125907840311491) (lf 61030211084331) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3375433) (lf 548883) (lf 548883)) (lf 22542605918217) (lf 48933703852041) (lf 68727060930667)) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 13893198023) (lf 9372026984762365821102)) (node (node (lf 10330573015638421438472) (lf 12885426183) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 136901614280857) (lf 50033349713947) (lf 139105000063164)) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (lf 1581121) (lf 59930162520101) (lf 3162395))) (node (node (node (lf 565253) (lf 3473749) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 58829979639883) (lf 110016824868412175078228012)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 91880723694654925561987088) (lf 14027432137) (lf 132506789224625)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 68725718605901) (lf 140204511707326)) (node (node (lf 1335331) (lf 125357211287616) (lf 1335331) (lf 1335331)) (lf 869299194305118368) (lf 15637995687) (lf 3162407))) (node (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 6241755211) (lf 139104127590605)) (node (node (lf 29139004497941) (lf 11275378728) (lf 29139004497941) (lf 29139004497941)) (lf 98968060313746) (lf 48933972369477) (lf 991351)) (node (node (lf 6241624093) (lf 14630920282) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 69825364451359) (lf 3482023)) (node (node (lf 29140078370853) (lf 15704342612) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 136905372803301) (lf 3522861))) (node (node (node (lf 1679493) (lf 3342703) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 15906480325) (lf 13503521126143666798638)) (node (node (lf 2080579607) (lf 16107217008) (lf 2080579607) (lf 2080579607)) (lf 828761849185206420) (lf 14966907031) (lf 16980599003)) (node (node (lf 4228128799) (lf 10201235480) (lf 4228128799) (lf 4228128799)) (lf 8523358271) (lf 14966988961) (lf 3293455)) (node (node (lf 125906229502117) (lf 131957099724906) (lf 125906229502117) (lf 125906229502117)) (lf 1026930679425286276) (lf 61030076801099) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 12101460473106039078920) (lf 59930565189709)) (node (node (lf 139273) (lf 3539321) (lf 139273) (lf 139273)) (lf 12819226791) (lf 16040845519) (lf 62129856716849)) (node (node (lf 6789122479188201341064) (lf 688135) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 12765561280206010400794) (lf 139104060407996)) (node (node (lf 35736342732825) (lf 109963242962996) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047604256) (lf 1603340847750594596) (lf 3490077))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 1728595) (lf 1085498367919390896)) (node (node (lf 86871888846994) (lf 10201735192) (lf 86871888846994) (lf 86871888846994)) (lf 8389140541) (lf 12839352759550854397980) (lf 3162371)) (node (node (lf 2886000675) (lf 138551351017536) (lf 2886000675) (lf 2886000675)) (lf 4765294659) (lf 130857454583974) (lf 3375401))) (node (node (node (lf 7379454313395251101828) (lf 3457381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 6241755205) (lf 8855504637150434525356)) (node (node (lf 83417800140907063963435012) (lf 12885991488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 169328817643556) (lf 46734814781461) (lf 25233924214)) (node (node (lf 12684861595) (lf 15704662122) (lf 12684861595) (lf 12684861595)) (lf 139101174472877) (lf 14967070927) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 17046683732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042021443) (lf 136904835899561) (lf 3260721))) (node (node (node (lf 918828892453732484) (lf 3457393) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 5436465227) (lf 17114734831)) (node (node (lf 10268893331) (lf 16912523388) (lf 10268893331) (lf 10268893331)) (lf 7986470935) (lf 14899789974) (lf 1144052860663447770)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (lf 516127) (lf 14899970208) (lf 3522835)) (node (node (lf 8412526040113757855876) (lf 136355548954736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1468216364241534982) (lf 13355938164705535475754) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 1044949476249747652) (lf 68727060930661)) (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 828750302635278472) (lf 15301927012) (lf 828750302635278472) (lf 828750302635278472)) (lf 1116998273120665752) (lf 9224371956933029675162) (lf 1720444884563640382)) (node (node (lf 106113677910169) (lf 128654940913716) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421857) (lf 130307497435301) (lf 3277089))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 129206509461699) (lf 130307900350637)) (node (node (lf 10403111059) (lf 1106053) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 6107586627) (lf 974931)) (node (node (lf 1946378261) (lf 12080783412) (lf 1946378261) (lf 1946378261)) (lf 8389107757) (lf 14832853149) (lf 3227907)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 5570650179) (lf 15638241481) (lf 3506473))) (node (node (node (lf 237573) (lf 3391851) (lf 237573) (lf 237573)) (lf 90673421238059478307651620) (lf 14027432139) (lf 1957999)) (node (node (lf 99516071190675) (lf 1089620) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 12544200349672429731908) (lf 2040040)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 864795044384964764) (lf 1826975) (lf 3244301)) (node (node (lf 99517145063587) (lf 136354072559706) (lf 99517145063587) (lf 99517145063587)) (lf 55531042086981) (lf 136904835670185) (lf 3424565))) (node (node (node (lf 647175) (lf 3391859) (lf 647175) (lf 647175)) (lf 3154468903) (lf 6375989323) (lf 140203907735727)) (node (node (lf 1253401) (lf 1105937) (lf 1253401) (lf 1253401)) (lf 170432221462550) (lf 66526426865689) (lf 208915598770236)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 7181475939) (lf 3211543)) (node (node (lf 10846892702916925472774) (lf 139654620758136) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13893181639) (lf 131407546245323) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (lf 783718705347707014) (lf 48933703852101) (lf 1126030764498567338)) (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 14027448519) (lf 140203773485231)) (node (node (lf 10330573015638421454868) (lf 11275395112) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 136902151184565) (lf 51133398212635) (lf 139105067180221)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (lf 139650863194286) (lf 13060772240729089523746) (lf 3473689))) (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (lf 128104447385737) (lf 1044949476249731208) (lf 68726792429645)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 14027448521) (lf 132507192074449)) (node (node (lf 6107144219) (lf 16643981319) (lf 6107144219) (lf 6107144219)) (lf 172627486801946) (lf 51133398294605) (lf 140204578824383)) (node (node (lf 12953329821) (lf 109964048269376) (lf 12953329821) (lf 12953329821)) (lf 106115557105825) (lf 1062977070777794724) (lf 3227941))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (lf 128654538793122) (lf 1053962173263995074) (lf 132507057823917)) (node (node (lf 46730922074131) (lf 10200743941) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 14698569923) (lf 1728691)) (node (node (lf 6241394717) (lf 688145) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 1135028616763637916) (lf 3350935)) (node (node (lf 29139809902627) (lf 139651399532616) (lf 29139809902627) (lf 29139809902627)) (lf 14161600707) (lf 16712016073) (lf 3260715))) (node (node (node (lf 1679505) (lf 3211631) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 14832771277) (lf 69826572574767)) (node (node (lf 1237015) (lf 15704342533) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 14967005383) (lf 16712007864)) (node (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (lf 4362592287) (lf 17114587295) (lf 3211535)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 125907840344261) (lf 59930565173323) (lf 3408183)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 12101460473106039095364) (lf 62129722712141)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 16040714443) (lf 1974385)) (node (node (lf 101715631349911) (lf 12886007872) (lf 101715631349911) (lf 101715631349911)) (lf 106115288604825) (lf 12765570287955625001034) (lf 139104999932092)) (node (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221944865) (lf 55531981545509) (lf 3195163))) (node (node (node (lf 1122437) (lf 3490133) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 58829979607107) (lf 110016824881924623227781164)) (node (node (lf 5570224147) (lf 3441023) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 16174948557) (lf 1085498367919587536)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 4362575925) (lf 68725718605853) (lf 140204511576254)) (node (node (lf 2617548835) (lf 128655746220096) (lf 2617548835) (lf 2617548835)) (lf 869299194305052832) (lf 15973810374) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 3375461) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 5436448837) (lf 139104127590573)) (node (node (lf 46731190542357) (lf 12080021509) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 48933972369429) (lf 1040503)) (node (node (lf 85837127663781805736280084) (lf 15301640209) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557138605) (lf 1576312102422429726) (lf 3514795)) (node (node (lf 55528357437477) (lf 16107044948) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692867) (lf 132506789388489) (lf 3178801))) (node (node (node (lf 1417373) (lf 3375473) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 15906611405) (lf 13503584176538449985582)) (node (node (lf 2080563219) (lf 16643981317) (lf 2080563219) (lf 2080563219)) (lf 846776247694688404) (lf 14899888326) (lf 17114816747)) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (lf 69823350956079) (lf 14832771233) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 136355146301546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1026932878448541828) (lf 61030076801067) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 114912455614661) (lf 59930565189677)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (lf 16040452263) (lf 8781650092566125297862) (lf 1657386792662171728)) (node (node (lf 720660063086346376) (lf 1106004) (lf 720660063086346376) (lf 720660063086346376)) (lf 864792845361676440) (lf 12765570287405265141786) (lf 2089087)) (node (node (lf 10625473221738958618640) (lf 12080283700) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1441187618913386528) (lf 1603336999258325028) (lf 3522847))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (lf 7181017131) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 10403094675) (lf 57349) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 6107603027) (lf 1085498367650955440)) (node (node (lf 119857237680274) (lf 11274616849) (lf 119857237680274) (lf 119857237680274)) (lf 4094074925) (lf 12839492372788972978204) (lf 3187075)) (node (node (lf 6644097059) (lf 139650862661696) (lf 6644097059) (lf 6644097059)) (lf 5033730115) (lf 15973531814) (lf 3408169))) (node (node (node (lf 237585) (lf 3506533) (lf 237585) (lf 237585)) (lf 4094009381) (lf 7315497029) (lf 9298240007368015970476)) (node (node (lf 83418980732527781374738436) (lf 13422362629) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328817643540) (lf 51133264076869) (lf 206716307161176)) (node (node (lf 14832345243) (lf 16107044881) (lf 14832345243) (lf 14832345243)) (lf 139101174472861) (lf 14967070879) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 125358956118106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412161093) (lf 128108474212521) (lf 3309873))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (lf 3288719399) (lf 5436465223) (lf 16175194319)) (node (node (lf 10671562903) (lf 17046683653) (lf 10671562903) (lf 10671562903)) (lf 7986274327) (lf 122059885166742) (lf 2072701)) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (lf 1040447) (lf 122060556337312) (lf 3227925)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 13490512067) (lf 13355938164705535279146) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 936859236700815496) (lf 62129722662989)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 62127843418185) (lf 1657386792661942320)) (node (node (lf 828750302635262088) (lf 15704342535) (lf 828750302635262088) (lf 828750302635262088)) (lf 4228358187) (lf 9224371956933029609626) (lf 1720444884563509310)) (node (node (lf 10805829785) (lf 131953475846196) (lf 10805829785) (lf 10805829785)) (lf 106115691389105) (lf 129757943210180) (lf 3293473))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (lf 96218878664867) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 12013756563) (lf 139269) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 6107586579) (lf 811091)) (node (node (lf 4093878299) (lf 12885426193) (lf 4093878299) (lf 4093878299)) (lf 8389107741) (lf 139103053766861) (lf 3252619)) (node (node (lf 12013838499) (lf 128656283091016) (lf 12013838499) (lf 12013838499)) (lf 13356277955) (lf 15638241449) (lf 3522857))) (node (node (node (lf 368645) (lf 3441003) (lf 368645) (lf 368645)) (lf 11879686315) (lf 13758980293) (lf 69826572574827)) (node (node (lf 99516339626131) (lf 14630469637) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447603) (lf 12544200349672429731860) (lf 16712007864)) (node (node (lf 12684861589) (lf 16912449553) (lf 12684861589) (lf 12684861589)) (lf 1135012671898615964) (lf 17114587343) (lf 3260685)) (node (node (lf 125905424130211) (lf 138553095848026) (lf 125905424130211) (lf 125905424130211)) (lf 97926681079912863791333380) (lf 9150666052578913616040) (lf 3473717))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 4228243499) (lf 6375989319) (lf 17114718443)) (node (node (lf 18143619768341) (lf 1187975) (lf 18143619768341) (lf 18143619768341)) (lf 1396180759831953430) (lf 66526426767385) (lf 208915598639164)) (node (node (lf 12819112095) (lf 105564391079976) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 6778806339) (lf 3227927)) (node (node (lf 96218610196643) (lf 139654889193596) (lf 96218610196643) (lf 96218610196643)) (lf 1646791) (lf 1126030764565946570) (lf 3473729))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (lf 1384489) (lf 44535120437257) (lf 1941613)) (node (node (lf 1433735) (lf 3375481) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 14966989007) (lf 17114718415)) (node (node (lf 10330573011789929414664) (lf 12080021511) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 101716973658265) (lf 52232909905995) (lf 139104127525053)) (node (node (lf 12819095703) (lf 128654135607336) (lf 12819095703) (lf 12819095703)) (lf 139650863194270) (lf 1876069) (lf 3490073))) (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 1663051) (lf 68726792429613)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 132505178595529) (lf 132507057856689)) (node (node (lf 6107160603) (lf 16644104312) (lf 6107160603) (lf 6107160603)) (lf 172627352436762) (lf 68725718605909) (lf 140204578693311)) (node (node (lf 12953329817) (lf 12885590080) (lf 12953329817) (lf 12953329817)) (lf 7121298999747529801888) (lf 16040927431) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 1679437) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 10201636888) (lf 46731190509587) (lf 46731190509587)) (lf 12148170915) (lf 14698569875) (lf 16778936498)) (node (node (lf 4093878293) (lf 1187924) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 1826911) (lf 3416479)) (node (node (lf 55528088969251) (lf 14630469716) (lf 55528088969251) (lf 55528088969251)) (lf 14161633475) (lf 16712016041) (lf 3309867))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 15906513101) (lf 69826438324303)) (node (node (lf 17044108140563) (lf 15704563818) (lf 17044108140563) (lf 17044108140563)) (lf 846777897163571364) (lf 14967005335) (lf 17114833147)) (node (node (lf 2214846491) (lf 105563317338136) (lf 2214846491) (lf 2214846491)) (lf 8523358271) (lf 14967087313) (lf 3244303)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 918844288368394372) (lf 59930565173291) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 12101460469257547055112) (lf 62129722712109)) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 14966972615) (lf 62129856946257)) (node (node (lf 101715094462601) (lf 13422362631) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184553) (lf 12765570287955625000986) (lf 1139548160517701820)) (node (node (lf 1318945) (lf 139649252048936) (lf 1318945) (lf 1318945)) (lf 1441187619047702576) (lf 59930162274341) (lf 3244315))) (node (node (node (lf 1220741) (lf 3539285) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 132507057873125)) (node (node (lf 5570256915) (lf 3473791) (lf 5570256915) (lf 5570256915)) (lf 91882494649641645491191824) (lf 16174948553) (lf 1085498367919587504)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 4362575917) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 2885984291) (lf 131954281152576) (lf 2885984291) (lf 2885984291)) (lf 869299194036617376) (lf 15973810342) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 6241787981) (lf 9298240007368016167116)) (node (node (lf 46732801155093) (lf 12080685108) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 51132995625029) (lf 2039929)) (node (node (lf 10805813403) (lf 15302008932) (lf 10805813403) (lf 10805813403)) (lf 106115557138589) (lf 1576329145188204574) (lf 3547567)) (node (node (lf 55528894308389) (lf 16643981396) (lf 55528894308389) (lf 55528894308389)) (lf 55530236715075) (lf 132506789388457) (lf 3211569))) (node (node (node (lf 1679517) (lf 3408241) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 16175194347)) (node (node (lf 10256524826167014998022) (lf 16644087928) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 846777897163456660) (lf 14899888278) (lf 17114816731)) (node (node (lf 2080595991) (lf 125354526933016) (lf 2080595991) (lf 2080595991)) (lf 69823350956063) (lf 14899970256) (lf 3391763)) (node (node (lf 8412490009117514285188) (lf 138554169589866) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1026932878649892996) (lf 58830516477995) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 128106595147973) (lf 68726792478797)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (lf 16040583343) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 828750302635278484) (lf 14630838362) (lf 828750302635278484) (lf 828750302635278484)) (lf 1116998273120764072) (lf 9224371956933029675210) (lf 69826438225983)) (node (node (lf 10625612834976808796176) (lf 119858847760436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691421881) (lf 13134568224772871192612) (lf 3178785))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (lf 7181033515) (lf 129206375243971) (lf 139104127639781)) (node (node (lf 12013707411) (lf 1105925) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 5704933443) (lf 1085497268139327664)) (node (node (lf 119857371898002) (lf 11275477032) (lf 119857371898002) (lf 119857371898002)) (lf 4094074909) (lf 14832853197) (lf 3195139)) (node (node (lf 6644129827) (lf 13422461000) (lf 6644129827) (lf 6644129827)) (lf 5570601027) (lf 16175145189) (lf 3424553))) (node (node (node (lf 368657) (lf 3539301) (lf 368657) (lf 368657)) (lf 7315234853) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 83418980840616371454885892) (lf 13422862408) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 169328347742228) (lf 51133264076821) (lf 206716307161176)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 1827023) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 128657491050586) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505183301) (lf 136905372803241) (lf 3375413))) (node (node (node (lf 385041) (lf 3539313) (lf 385041) (lf 385041)) (lf 4228259887) (lf 6376005711) (lf 16175194287)) (node (node (lf 10671546515) (lf 17046741118) (lf 10671546515) (lf 10671546515)) (lf 170432221659174) (lf 66526426865737) (lf 68726792364093)) (node (node (lf 6375858207) (lf 138548666662936) (lf 6375858207) (lf 6375858207)) (lf 8523341871) (lf 14899871904) (lf 3277077)) (node (node (lf 2751782947) (lf 139654083887216) (lf 2751782947) (lf 2751782947)) (lf 13490512067) (lf 13355929156955920744490) (lf 3375425)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 128104447402121) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (lf 62125695688745) (lf 12396576851988690042896) (lf 1657386792527724592)) (node (node (lf 1269787) (lf 15704580202) (lf 1269787) (lf 1269787)) (lf 4228358171) (lf 9224362949183415074970) (lf 1720444884026638398)) (node (node (lf 12953329823) (lf 136351522422836) (lf 12953329823) (lf 12953329823)) (lf 106115691389089) (lf 129757943210148) (lf 3326241))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 1187845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 1794259) (lf 203417570787410)) (node (node (lf 6241361947) (lf 12886089792) (lf 6241361947) (lf 6241361947)) (lf 35738221977645) (lf 139103053766813) (lf 3285391)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 16712081641) (lf 3162411))) (node (node (node (lf 368669) (lf 3457387) (lf 368669) (lf 368669)) (lf 11611234469) (lf 14832738507) (lf 62129856929871)) (node (node (lf 99516339658901) (lf 14630821978) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740181) (lf 12544182333624451366932) (lf 2039992)) (node (node (lf 14832345237) (lf 17046683665) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 17114587295) (lf 3293453)) (node (node (lf 99517413499043) (lf 139652607492186) (lf 99517413499043) (lf 99517413499043)) (lf 112713432342723) (lf 1925227) (lf 3506485))) (node (node (node (lf 647199) (lf 3473779) (lf 647199) (lf 647199)) (lf 7449468971) (lf 7449731143) (lf 16040943823)) (node (node (lf 48929945346069) (lf 10200743943) (lf 48929945346069) (lf 48929945346069)) (lf 1396180759831953430) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 6778806307) (lf 3277079)) (node (lf 11342766243) (lf 1630403) (lf 1126030764565946538) (lf 3522881))))) (node (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 48933166948361) (lf 62129722712165)) (node (node (lf 1695879) (lf 3408249) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 16040730831) (lf 17114718383)) (node (node (lf 10330573015638421454856) (lf 12080701492) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 136901614280873) (lf 52232909905947) (lf 139105000063196)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (lf 139650795946142) (lf 59930162520133) (lf 3522841))) (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 58829979623499) (lf 110016382146554406048989228)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 16174948559) (lf 132507057660081)) (node (node (lf 6107127827) (lf 16912449543) (lf 6107127827) (lf 6107127827)) (lf 172627486654490) (lf 51133398294557) (lf 140204511707358)) (node (node (lf 7084274890716363292816) (lf 119859653066816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 869299194305118384) (lf 16040927399) (lf 3326245))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 5167996997) (lf 139104396091565)) (node (node (lf 46732801122323) (lf 11274616837) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 51133264076883) (lf 8523817079)) (node (node (lf 6241361941) (lf 14630469649) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 69825364451407) (lf 3449251)) (node (node (lf 55528894275619) (lf 15301640276) (lf 55528894275619) (lf 55528894275619)) (lf 945866985711370435) (lf 15638012073) (lf 3440941))) (node (node (node (lf 1417349) (lf 3309935) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 14832738501) (lf 69826438324271)) (node (node (lf 1677910035) (lf 16107044869) (lf 1677910035) (lf 1677910035)) (lf 846777897163571348) (lf 14161600663) (lf 16980599019)) (node (node (lf 2214846487) (lf 109961363914776) (lf 2214846487) (lf 2214846487)) (lf 4362592287) (lf 14967087265) (lf 3260687)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 8412634141899923931268) (lf 59930564976683) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 12101460473106039095304) (lf 68726792478821)) (node (node (lf 927837191354318982) (lf 3506553) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 16040714439) (lf 62129856946225)) (node (node (lf 88520954912905) (lf 13422878792) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184537) (lf 12765570287955624935450) (lf 1139548160517701820)) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047702560) (lf 1603340847750594628) (lf 3277083))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 139104396091627)) (node (node (lf 10109185061857406386195) (lf 3506559) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 106114751783085) (lf 8855378520966094717072) (lf 8892402629997261095088)) (node (node (lf 120407194820755) (lf 10200743953) (lf 120407194820755) (lf 120407194820755)) (lf 4362575901) (lf 68725718556701) (lf 1148555359906676926)) (node (node (lf 6644080675) (lf 136352327729216) (lf 6644080675) (lf 6644080675)) (lf 869298094524989600) (lf 15570878630) (lf 3309863))) (node (node (node (lf 7379382255801213173892) (lf 3424613) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 7315529805) (lf 9298240007368016167084)) (node (node (lf 46732801187861) (lf 12885426181) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 51132995624981) (lf 206716307161176)) (node (node (lf 10537361557) (lf 15704342545) (lf 10537361557) (lf 10537361557)) (lf 139101174472885) (lf 1827035) (lf 3383707)) (node (node (lf 55528894341157) (lf 16912449620) (lf 55528894341157) (lf 55528894341157)) (lf 55530505150531) (lf 136904835899593) (lf 3244337))) (node (node (node (lf 1679533) (lf 3441009) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 1695823) (lf 132507192090799)) (node (node (lf 87421443301523) (lf 16912449541) (lf 87421443301523) (lf 87421443301523)) (lf 4228177943) (lf 14094483606) (lf 16846250203)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 516143) (lf 122060556337312) (lf 3490067)) (node (node (lf 8412526037914533249156) (lf 139653681234026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1630279) (lf 13355938164705535475786) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 128107132035271) (lf 68726792478765)) (node (node (lf 663569) (lf 3375485) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 62127843434573) (lf 13577312605488510795824)) (node (node (lf 828746454143238280) (lf 15301640199) (lf 828746454143238280) (lf 828746454143238280)) (lf 1116994424494424216) (lf 8191345281055680184474) (lf 1720444884563640414)) (node (node (lf 10805829789) (lf 125356405981236) (lf 10805829789) (lf 10805829789)) (lf 106115691421873) (lf 1603340847750348836) (lf 3211553))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (lf 7181000739) (lf 129207314784459) (lf 130307900350669)) (node (node (lf 14161191059) (lf 1089543) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 5704933395) (lf 974947)) (node (node (lf 1286173) (lf 12080021521) (lf 1286173) (lf 1286173)) (lf 8389107765) (lf 16980353243) (lf 3219847)) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (lf 6644342851) (lf 16712016101) (lf 3457321))) (node (node (node (lf 630801) (lf 3359083) (lf 630801) (lf 630801)) (lf 7315365933) (lf 100344827939109294114947140) (lf 9298240007367613317292)) (node (node (lf 86321931657363) (lf 688133) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 48933972254741) (lf 25233924184)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 2089183) (lf 3195149)) (node (node (lf 88255274414894044227608580) (lf 131956025983066) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 55531042054213) (lf 132506789159081) (lf 3391797))) (node (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (lf 7449485359) (lf 7449747535) (lf 140203907735759)) (node (node (lf 711652314142883974) (lf 139271) (lf 711652314142883974) (lf 711652314142883974)) (lf 170432221659158) (lf 48933972287513) (lf 208915598770268)) (node (node (lf 86441664369572614550798358) (lf 139648178307096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 14765654176) (lf 3162391)) (node (node (lf 3154452519) (lf 138555109113976) (lf 3154452519) (lf 3154452519)) (lf 13893181639) (lf 138004750246123) (lf 3408193)))) (node (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 1044945627757707400) (lf 68727060930637)) (node (node (lf 1712273) (lf 3473789) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 12396716465226540220432) (lf 132507192107217)) (node (node (lf 1946378259) (lf 16107044871) (lf 1946378259) (lf 1946378259)) (lf 4093992987) (lf 9224371956382669815962) (lf 14093884494345342271550)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 106115691323553) (lf 127558718357668) (lf 3178789))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 981897982156300482) (lf 139104396091621)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 1728707) (lf 2056403)) (node (node (lf 2214830101) (lf 13422362641) (lf 2214830101) (lf 2214830101)) (lf 35738221977629) (lf 16980353229) (lf 3293443)) (node (node (lf 801734203301724323) (lf 136352864600136) (lf 801734203301724323) (lf 801734203301724323)) (lf 14161584323) (lf 16175145161) (lf 3195179))) (node (node (node (lf 9887797121271134814212) (lf 3309933) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 15906480331) (lf 62129856929839)) (node (node (lf 702645114753925252) (lf 15301640197) (lf 702645114753925252) (lf 702645114753925252)) (lf 103915996995749) (lf 12544200348022960848916) (lf 16712007864)) (node (node (lf 14832607389) (lf 17046839422) (lf 14832607389) (lf 14832607389)) (lf 532543) (lf 17114587355) (lf 3326221)) (node (node (lf 125905692565667) (lf 128658162139236) (lf 125905692565667) (lf 125905692565667)) (lf 125907571876035) (lf 61030211084387) (lf 3522869))) (node (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (lf 4228243495) (lf 7449862223) (lf 16040943791)) (node (node (lf 48930482233367) (lf 10201653272) (lf 48930482233367) (lf 48930482233367)) (lf 106115288703145) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 10671579287) (lf 11274977320) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 7181459523) (lf 3375385)) (node (lf 11745435815) (lf 1695943) (lf 1071986469458493610) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b244758ad502121e043a287d705aa2a9446547b1800a1ec45464ae591362132546c02500460424546877e8f631ec455f88ea95c7191c03847b1804e008c36e830d118e083c17a8a150f612b863698adf82122b764478adb908a1e1256cc3fb09dd299e56a8a6695af155c5674ad5957e23ac46b84f70db2170c4694ad38b861b62568c8ab0e8e1f9417a4acf87f613c2566c7e11597229c3fa4ac9957e23ac56388d309ee235a563c1f314a52b163a388888f13224c3c44ac39112222c3fc4ac18e8e22243684abf89f2235a533c005004a008c5338108957b1b243694abb86ba0bd255cc71b08fe1c6255bc6cb06d20bd255ac6bf09d92ace198838e94cf1e143a5888f0dae299c4754763810204a43b1878b912a1e2a533c7830e921edc3c087450fae009c01286dd0db22ac4463830714cd2ac6013802304260a9c2de88e6955f1b4c534871a955b1d3c452871a95570af41d64aa9841e231a553c7b7071a1d243fd4a9186621bea543c7490f6d29b62a7851880b3192c0384005950e016453688cf000a009c01280231532231c5488aa586061b7254cc5c515170c3436d4a6d831a038c45e836515310166543800501fe0d7c475816d01c61b2402c8a8b118d016647586c9004e009402c8a6c954719c43944059919e0bfc02c4aa18df622ee44388b39136226202cc8cf06ba063408e88bd116a016445d88b3032a1e54399876106e60dbc47980810aae11bc0c583ad0562023a54fc5b70b552a2653187d4950f2a1c475800501c62a2251aca3511491cf601480250e792a260c688bd15121b2c54cca9911e52a464658a9105a92a662ab857509e215c424183fb08c61b642de84ae95132a6454488c6953b16dc36f4a9b86061b6a54cca99119629ae2e28a6a9533009c01282d505ea2a5e50a87d4952b1ba428c4a87800a03fc5434a938a8a13b2548c7d70e8a1ecc1074a8f8aae13b2544ca89151b1d3c3f082f49517009c011820f0daa1fa63f487b69513009c01187b1041d2a1e3648a8585ea1f843a788850dad2a0e15e83ae950319642d64a7f910e1b4a536c2f311951f7e3a687de863f0d4403842f38daa221c44d87d705a9001600288c703e603fc179831f11d617145364a7d8e9620aa53dc3ef09dd29e626e8a7790a221cc4144a75905629ce42287dc94e3202c537c89b104929b652988d314d6232c0148027004a008c16a87d70e8a202c20683ef0b5d29ae18386de94a328b43ed431f918e29440f9831f11a600a401185af07de29842064a69910a298e45388a494a300a401285bb11be294436a86bb110e1d1441284dd11ad294601480270b2628c436a48099112222c4374805901e1fa6439888c8f5b220c3d647b986421cee3a787e880b7009c01282d4800b016c0f980ff02da0bcc17781f70f72298c4758a5311a6016445d8029004600144598a5101021d843b287330e761e5440283f1081a20243a787e906420e2c0ca4a5194a22024405874f0e8a1fa43eb832105320634013802506520e2c46783af0606299e16a88ca94cb16dc36c4a6382da03fc0f981f705e60c7c4698a63117600a40118005116602043b2873b100a1b5c1f8888f081a20463a5881094c703fc5288a61901e1d2444686d694bf18d439bc6e70e110c7e0148027004a1cdc1fd88870e8a235c412884d09ba1aec2c9831e80b7016c0b6827903e603fc17987b894b715642ba4a5587f616ba3dcc8bb0052009c01180051166084c3db87b90e921d2c44688110e6e234c528840d01020fc43b28a2f9106201239bca530daa23aa02dc05902da000413c8737025207cc07f8029004a016c47586d7110e1d1441288d70e7b12cc26e431f91be16e42d742cf945e1f5a02dc31f00b222ec4598a5311a6016c04087610e661e5452d819480b7016c02c88bb004e00940018a5110161d143eb82cf11961cf452d82390f7a1ccc3ca819494a300a40118a548e7b063402c88bb14b629443e8873d0f32065252ec4b311ad294602d88bb0052008c1568499082220243a788a508de0a6445e88b500b622ec46782ad0606197450788f3075a0dfc1be808e8e6f09e445d88b30f121e2c39987370ec629440404a578dae23aa528c79503e603fc0718029004629444698a5711d61b5c4468749101e295252bca5714b70a9c4738a598b7a1b62528c79507f6294c47586d7110a1d3c4528a57054e294447386590b7e16c252bc0591176065252ac40d08e61042529c3fb0b8616ba528ca0f11e6293e2ab84f0949b1e3c3e1c8650f85292e19b82d09493119c0384a4787ae164a522c4b30d7928ce22e8a329487167c2ce84690c8601c2520c59f0b3a11a41f24a39891e28e251fc687091e023a51ec5790c0e17c251dc6c70e31215e453885694730a540474a3783e606fa51ac8a70f6128ce22f870694632134517c89b110d281e503800a945b1d244284a2b8e8a209426d4a198016073c50c4a298a7601c2513c5fd0c0609ac22f8070944b1d8c511c05f0eaf1cdc3ab4a218e66031c398c7310015287e21e8600943b031c0678a1b8016286602f873111261d5250bc885142b229c3f04a13810212743b088931039284631e863b00e1283e36583730e31283630c8a0b86821be2504c3fb09d5281e0408735112a1d8a502c7630101280e37b8a018e8e22724ffc4bf0982007a4fec1fd0b5d) (ReplayFast.packedGroup 6 0x213442889390d961d22428c1cd05a22944523484d8c0a1adc2bc89510dce162438483290e9224e416887d50e9e2e9a3a4caa5127a0da4153838d15962e9a3a2c3d7164224f41538745039a24e457f8931160a13dc4578a7d09b11d161eb8597109a21443a287490f6621b4414821317371a7420484d896430f5c181830f127224c40e680cd09ee2e6c2cb470592be153c4a489450966151429086c7175a24f45d888850e9e20bc43b88a50a161af438289510bd21c5a382c6c70a9e252403089450a8a148404e809b0dce2c8438283ab06ba1c6a5d8c95f175f1b1c3684b6d89f22db2590c6c7096615145908ba7905e21dc452850b0d7a1c5c21285e90cb22e9a5d6c6c70a8a2eae58f8ba98e9e22945814ba78bf625425d2c0bf09bd018e27c86d280c3018c030854f0a852e8e153821097430a9c34a4b9f87ae136254bca9705ed2e7632d871695c32b842c84b9b94ee13825ccc6e90a6e1c2a5cbc84b0b212e563698b93910e1d144268590972315e42c84b8f8dca1c225c6c6e50e0d2e2e2c88ad595aa21323fecb7107ae29e23a6c74d0ff928062c786ff1402213a5c4c3d50b1d2e1e1af82f6970b183c37c4b8387fa0f1a5c0c4b5096e286a50bca1705ed1f862bc861107b2163a3bfc7e1114e1dfa5bfc2f50fca1d1c455871896fb15e4303858e8e6b225439a4a25944a0202064c0c905a52dee195838e96f30cac1684b778c0e2dc25bac35f05e91d563aa805e9407280c4444b73866e1bea5b8c3d70b1d2dbe19b86f88e6729e42c747318e661cc25b6c6cf019a223c53e84da96d70d0437d4b69819a0b4a5b3c58f16cb280c4274b63810219a43b4884110cd2d8611982370a1a142c09181270856109c50d4b5f8d6e07345ae8a510b211c761b2871c96bb03340e682d4902b224c40a4b5b8af219b44f54b598df6225c5abc74f114a283a554c4ab15510c7e1a9831e96ab1194230859a96a708042d74b51897a150a5a7c675040216b25a4cb49169b14fc3248706969301645a44b4b834615042b84b498e0e1c242a0831e968f1c9c395837f14712ca61ff8b28968b11ac03885410ca92d0e23383e49683119c1f54b3f8cea1aca59ec09b013e15d259ccb350c92192c59c4b3b966a191c3228b39945201c459bc3530e152cd6383870906a228a2587c04502112c360bc8185075528a629e8a2895af0df433c872c917b0c2c0d28118901f0d3c17347b787f216aa2afcab10abe234c3db880f0dad209636386ce901f1edc0718029004a008c443888d0e8a1d24412880f081a0fbc46b84dd0e7a12c446d854f09e51ede558855f161e234a2afc55f119e2c344638ab1000a230c0718029004e009401188d715d62b5c0d288db0da212cc4428887111a1d3c3a28749114a20943db84df041e14842b885450aae23cc177871a8abf2cd455888bd11a6038c014802500461b5c4428887111a1d3c3a28749114a2094407840d07de235c26e873d0962236c27985450abe2c144794b35917a234c5588b0f89ea235a4ffcb1909b922f65588b0d118e038c45e88b500420fec27784f113fe2b5c2aa8559161e023c473867504022cce2df85ac961b038c57588db161a234c55888d709ea1cf44128745110e1b5c5584ae382b211ac5714b3187be167a586cab11662232c01380250d922c32598c0051186038c0258305022e036408c819b0b8e2cc4210856909e12cc645e88b500420fdc1f9808f003e07640fd822a965f21cc4074b2d8aaa2cae1fb84f0961b0b543ebcb0d0fad2ca633985aa964f18142cd4ad79562038c3638ad711e52c9638b8b23914a2c863a78b1f910a1b4258ec1f30b652c6e1f785b296332c5436b4b1783e60bd258aca6f110d2c4e1338070962307cc2d64b0f804e008c15386d10fd2084a586c7451617221c3684b0994de1382583c6f71603298c44b4ab191d61b7400288c31602232c0138025061e0c4446788c705aa1f5c3a287b315621b62582c6cb16070da438d4b01800a230c57fc3090db92bf624a857295f7009c01282d515db1f5c56ac745110e1b5a18ec47506392a0e17f8a82800b00144758ad501c62bb241dc89310752bb655e88870e8a2094576476b86e61c6a3a1c0810e861daa576caed11ad2be619b832295c32b8438b4aeb897a2baa563c2c50d890016071800515aa235c56988d315da00a40128023104620943a78745105e1e044058109081a10440c683ef092a13c427785770a8a153c2588521158d2bde37786c495eb0a9c1094af3884a1442576c029004a2bb2578c64100e12bbe1a7870a95d3224410787bb8e9a1eea3dac88b0f692b86531884a9593299c37d4ac78a1a236a55fca79148d2aa632086b4951b19145714a6794021f6252bca01104d293e57287b28f6315843c2c6850e4d1d2e1fd85aa85e30a4404742d98a8e199438f4005800a00940118a67119e1d2c17782f105b21e1218ec4770e2d0b664678027004a2a9446587b10f661d143eb831d05b11ec601380230dba0c34554478591d62afc570478391361f5a3a5c00501c600940118a8d0f622b24084877f0f061e143a787490e962294407888f15d223cc52b802900462b1c469840d07de293a574cae914ad2bb626e873d0962236c575c54f09d92ba656388d30052008c38d854509e20fbc2064ae794c61c62556caad0fa92a3601380250046)) (q (ReplayFast.packedGroup 6 0xbb416281ec80a3026402848fb8c1218644ef48f996e61bdc30c899691e30cdc30c88a714ce1be245cc043008216ca45ac5fb04c2195a445c1b91115229e0e68a4a91370ba4173826703d922560e682d091270d7c1c642618bf60984301488b84ba07aa441c6e91675007e474801e91032364440487f91a221fa43ec8f110f921ee476887a90f323d443c487791ca21da432c8d510c921264668848908f2314423484591c22112420c8c9108120d646e8834811f23040474831918220c2417c8bf105d00f6015803c806722dc01947f380421fca028c02b00a10136015804c809f00ac027404981220122023c091008d012601a8048808f00d4023408f9172023a00bc017011d005600a808e8027004c047401f9242007a440c913003d21fe485801e90fb24a400f487b924a007a43cc92d003d21de48e801e90cb243c00f4849920e007a423c8ff003d211648c801e9083240c00f4835922a007a418c8fb003d20be47c801e810b021400f40838106007a021c043003d0106020801e807b00f400f40338066007a3f9c8b5003d021e043801e807f00fc00f405f8fe6017a005c7f300151e763f9879c8f4f1fcc3d340819082020239fc8410e7d1e6e420879a8eb721943ad474190ca1d023e8c8650fa1160e44185828e73220c39c47a391061e8a3bdc8830ef51dce4418772902f225440b47bf912a1efa3d0c8950f411ef644987bc8f53224c3d4477791261dda3c8c88b0f21206e44d8878815f226c05747ff913620c23f5c89b0fd51dc645387708fe3229c41742598ffe09620bbc7ff02ed1d9e3ff87668f931ffc3f847878ffe1e1a0a5c84502951d7e422875e8f8f211441a46bd91021af23c9c87f0d791e4643d86bc8ee321dc35e476f90fa1af22c1c8470b051db6424858288af206c22b42598f9209623b4c7c704b105de3c9817682971e440a540af8eda02ba3b3c771015d1d7e3b780ae81031da4040475b8ece020202fc75f00bd1d663ac805e8e831d6c02f400b8e82002a39fc73f00151ce639c800a979f15e4522484d8d962132571c09b15c52d1e0218b4696871bac5e74a3f808628fa076c03701d90ab604a82ac855702541554195812606520c9c0930325034e01280d281ab009406a42a9812a0aa20eac02703a9074601381d083af009c0eb41d3804e074a0fcc03903f10fc601d83f087b700a41ed449d812e1272024c0230091011e0118046893f025c24f40d1804a03425a0c031168512be0188b4087d300c41f44051807a0142160c09f095d037e01680de81c300b4070409d813a0b0215fc09d057d069e04d81a6809b00f4026404f807a013a51cc043147103de01f80f68407010410143e580620f92161c09d058507c601781f0943f1bbc50f43eb80620faa1f3c03107cd0fb601883ec83db00bc0f641ef805e07ba0f5c02f03d52f9e22d8be69877174436f4c398096046261bc3ff0b6530d643587189867067c1d74c31892212143594c2f8d5a121c35a48738096108242ec87310b930b61fd8418913322643694c2b8096046a614c2d10fb3222c3ec485991362162613c6370bf6116c2cd48999132221a612c4ab0ae52b8e3848ae30e1518c6318863300e1308e1ff84928ec31d840404c218aae1caa60fc28305020bd260ec14705a51d7602f88410eb9306e0ae856e9833182437c4c178d5a11943594c1583460eaa39ac73500151d5e02f87570f99304e13a827305e9304630389c8981f0fbc2d54c0d90d61a5244cc89b11321be2605c6bf09d53026232841a980f0fcc2754c05892a106a601c6190df117662ec86e0980312b43594bff8d2a1be45fec8b310d92bc61f1859a8c9f181434e46438c862bc2326c64d00de193a401c89310052fee37785fc97f30dcc191438580da01ac3284383870a02241c148a5914a283a5fbc53f0a8201c25fac06d00de0d625f9c2e905ca056c06f4bf1866226aa520ca4117df00c42cf487990f21af25f6ca7108190bc602082f097d70acc33c86b2948b0f5c522858f145a21f25e4c01b003a2f223b0c8930ec12fa652882d097cf0ef42204be589b229dc2c94be38c1e1bda5f0c2a70d392f7e30c83d717bb1bdc52b84d8904f222c413484f9116213a5edc37305ed2f661c78acd05ed2f5e5eb8b6a901b222c4064bd7913a2f563a482f68fcf1ffc3f34bd3978a29ea05dc0bb02612f4618583a4979f19ec3934bcd8ce22eea5e5cb230e352f2616486c4978f07f42d64bc591761b5a560cac111392f0e0f982fa978313ec36b4bbf87fa13aa5dec06116792eee3728726977322b434d887190e621c25dbc6930e8e21ba5dac4f517671b3c58a84d89763079c58cc5bb0b3d29ce58c84da905720ac53982d2975b0d9438c4ba98c0e2e425d3c5bb0b351d963b28080964329ec45d86ce95a316d42cd4acb8ce21c9a3f2c7e505ed29ee30486f6940718142ce495f8da218645014951839a228c3ef82d0914b1a4c435c8a5114e21aa3a7c74f0da1250658086fa91132ea444b47478e8e222436b493d81c629ea457c35d0d2a196439440618aae01823a7c8850e9e22943b5474587f6170c2104705819a0b52030c95f00c225142a285210a9e2524382874512b121361b48ad116091f96455874991161f923a2c4b30dba1b642e189410b7a25542e289350b6e25343a286050c0e254437387090652) (ReplayFast.packedGroup 6 0x317c5bc82d306460c8455c8719038605c4052813904fa02043ad8a050e6a1f143c7823918ca04a26c3cd871b121d3c4d74d8986ca350c62c871a9b0f27c46c2cbab135935fe62f88ef12b6249c02284fb019236146bf87190cc6273c0668b0f02d61d6c3cc81949b0b0c7423d840e9aff1c54629849b0d26114c6454d7d9a662214531876a9af30dcc6be87df0f0622443fb8d789afb35fc1b98d7d0e3222ac4588ac50e9a35e26bec6590cb635f43688d849afb221450a8d7c9b0b26bc4f58c411a76278a630cc61065635863fc87f70fea1f643f58a6318be0b441918d610641360e4d28c41138d36064d38c4113a535fe4f8891f12a626b41b2832b1afe1b44443888511221e0c3f58a630e9a0b4c191832115721c641c7813f02e209f46954d7f93e226b419586d1110e1e0c5b489ca9afb0fec58b85b29af7349c4e78b5d13c935e63688c61935e0cac6304bb98cc60a745dc4d77867235d631086f88f431e84022892d01ce10340ea83cd0e6935ce13b8281042135c619c86f897732ee438c4d3b8dce18d42dc8d3b0bf935be1de845b07cd35b625984d89ad715fc39c4d69814603b2692c6e71a4934ae69581929acf17242ce4d6597f616dc69d4a1f8f1e1f143778a1f0c0210dc6ad81c105ae031c26781290f2201ec6b1c1b519f134263ae87c5066e34226b0cab90e32070c0b8827d1abf281432d8d1a9abb22cc3f14d5b8b3a16842e783e49a9f2dcc533ca6705a534265258d091a9d35663ec82d29aaf0a8c31086949aab009401382d69aa7025434d4d518462196433182390f8a1d745fd894e9a9f0c940e182389a9301146a44d4d8b861d2a6a5cccb10353526645840f07960fc26a3c0c918be288a6a2c3651a870cac62b4d4189121102696cd2d0a2934fe316859a9a7b168444586009a77222c2ce4d398f7a08e269bc5b50c7e167269ac9eb0af2278a699c6d113ed34c624d860b0d252c6e0f98b1a9a5f01142064d2d83061472695c75b0f3134a63f587f68763103c1d884109a4f16e43a5476385a60c8c19080c702e21d8a690cd111a4211345114d258c6a1c3a691c3351839348638a8d110d26347e22a8a229a3b281468dc7bf047134661f7840e9a2f0fbc207893e9a2b18d42d040c9866a0322681cd031155344e19c86f9049a0c82688c37706ea2812687cbaf1339343607184ec927324e40098017002a212247bc887110a1fac531832309fe1c6a005c42f1032017c47b800a9a1705b405481289a1305bc6774d07866e2dcc37c84550f72341409e814706460b4c3ec87ec9a0b14c43a088369a072b145d74d01802a210267fc01510f52a5e5588a9700b533f602289b499f70aec35a4cf98bca08e267bc025004600140824cf5882224fa679c2d118be33c60e18a1a99df317c1698741014a1e3c0944ce9866e33b455c88ab11521f6445987eb192e317c5b983230a5a33a43c4875499db0cdc3ad87610f1e33b45b986f90a5a14bc3aa87b998be09343dc87d499db227444b87d90e7633a41914ceb8bd608e2674cc9705a6031c0944ce7896e031c26d4ce584720c92671c579133133864cc865b1335337e065810899bb148465b4cdb8dd21c2c384864b145133661eb840c99af16fc3a54cd58ee2334e2be857b0e6933463a188430a95333e3bd8ccd82e60bda665c4b5096e1cd2664c3fd1481331e0de8240966f1f8c45482f70e36038c5494b35966e284459a4cc586be26ca5cbc771172d330e0488095042533061eb84d9197f1aec5234cbd876e206a65dcac50fd91dee17b8c1f0ef603b265cc4d90792168265bc3290e1532d664d8238966b1ba459a4cb3989e25ba658c3d70b2d29360948a4d047132be47086350c7e239432d88e8995b278432d89de995726ac32d89ac99530f5c2704ca78b9e1b62652c5b711c12cde374853d166d328e0668ca1989e231264fcc4f12d932760e68590993712d42bf8790993321c44144c97866a325606782d282fb05f41d54c93802e004c0204c91808a0842647c62d1911323631c85a0991701142084c898b6a1672643c3fd0b6531562bc866718a932160e687d705a1320e0e685968ec709f43b14c8194221c2263fcc77064531f62a4854718ca160439a8a0506ea199c51d4c7b8cda16aa63cc65b141d31de3e488b098eb0b54268c6bb09a2164a639ca5105a931c625a84b70e6131be2db89a88eaf1f643da82d1066a0ccc3ab4c6d819a2582635cc65103631a625d873887630ec41f84c678b86270a632c57f0972206a631c59f0b3609a40f54c619312315c4f84c5f866607241684c5d89ba0b541e481c10b3d316e1b289a698b31d344584c57854e0e32371c30f0dc531562c88a050c22288a629c37706ea28923abc20f042609cc3ab82ac98a3049c50d49499292005c00980151069313e18786dc989b1fc442b8b610be1312e37387070e160d4c508477b8ef61d92624c1f30421311e3b58c45903622a2621c3d909b12ab61b28aad18830cac44a4c3f8ac2158c00b4c3d890a12342104bef86be2cee198838c925b01141094929851e0a4c0df4925840216ca490c76b13f1247631885fa9233180c1308240922b010c01f84ee922725c45f089609217242c487c9ef0c1e279a485c9ef1206279a483c877108a240e2bc858e91f723ec4f4860f13c123fe0178bee8ed71b2c3b5409985ce))) (q (q (ReplayFast.packedGroup 6 0x221c4428ae514de298c666874f13060f5c5be8985166a26042a385490966281440d84dd018e334a3a7c6cf110a298c4468871110e1e0c53789011192231c49a89331b162ce44c289810cb6151c2598719103631f40638ce70a4e348419982d289931d3c4c4409f8092262c4c389891202232449a89330802027c2a28b4b152a26042a385490992260c4bf84b31b3a261432d85790c0e206c3b8886d1152212c3498ccd0fc2284a264cb4b119224d46cf409f930e25fc04f8983116a26145ce8579115622a440d884f158a2df426486ce916b232449a870d989615046ce468f8ab21554649409f919224d46c58d2707f616e42d782930d1215545a58c0a8093012404f8c60841735846a1409f80920e2445a809f13ee34cc4e08d7d110e2234442888f0a8a1e0c4388b2f142a298c56d8d7f12ea06942b8857508c60dcc17b82c101c6120c278409f813e1c344df89cd167a278c2ed81cd041627ac32d8579148e2144425885714c628f418d8718841726fc1eb89571246256447688eb0a8a2cd44ec85490966082c2a3868f0fb61f54516873b14c61dc46c88c83199a1c642be861d140a314c3df8335024633e4192468f839a255c49188eb05aa34ec0668a051a2225cc5dc81a5092a15d2105c1cd12ae248c475865908fe198c2d681f3140a34ec3ed8a2d150e320c347820a9a77073462f8c9705aa288c0638d9119a63266516876e967b255c491895911da23ac6c58b3913d6276432d85470a9212cc63c88ab115222b445887d919361e443f5887104b2325c2c08d3118a6288c3ac8739140a049c11a832691ff13dc5028c5f192e351c6c78c991a611c36368888514c631e4368888d150e2cf44a6888514c6221c47f8a0f0da2221c3c1888d150e083c4a6888514c6333462f805b14de2b9423f870d0a9234ec6bc420f806a00e448b81cd041d35e6368888d150e2534443878318be016c57289c71222321450283351446186c1ea8c828e1b15146bc84f51af6274c4ea81cd190a0f5c66086e70e1935ee2a28a949af32a544e248ff8f06016c572890d137226d40e68d9105aa134447f881a967b151459e86d1110a298c66688870f06317c5378c791af1354e04b8d529af3016c04d89211376246c4a789c90a8e152469dc4f5192e363a666c3751617198c38c40598c9201624a6ccc3039a252a386c32919061484302870c9243026c4ea88e51671027e3a789bf013e278c0e68957124623ac4e689211156213c3ec89459b2223fc523409f92b223b46c589eb173a22c412c895911da362c4f5865b173a22b44388d31167227644548c650ffe1fac4558957124623ac4a289cd09661e442c0809f1b2e1d5462985ed0e62049c193494592b223b459c89d91b1627ac4ab892311d610a44e684b31b2e16043c8409f866a048c19285ed0a25026e6c58635005e00c42d04061967a026c04f80610aed22d64f889f3137a1b444438ae514de1e0c6668545116a27840e6895311ce247c54a89d7139613d46608a470a4623fe2bd857d1b2522d63688887110a298c447895511d22ce44eb8d8b13d215144a988e7123e2d2c5a48ab501c6272c259875f18fa206a024c049116a27cc4d88d3306ca2b0c6a148b59af222d44f88d89135d22d66c28d890da2233c49d8909110e2214572878314c6317c38d8717173a196433089ab1a7626a4642833518a636444d240499b0e1514585804911da25644fb8b4b116a278c0e68a9513b227342598d9d13d615e43038b96916b2d2c4ac88ed1b3d1d4e2bc8770809315143688887110a1e0c531804906e61c6432c865b13da35ec4ba81a50aea349c1fd84a3095213ac35f84bd097e10fc45a40498da2221c3c18c5f00b622345438ae50802251464b88ff129a07346c88cc305aa288c06684d10ea6206c024857b0afa083c01c8d92929b1b444428a630a8a23844a68b4b1b3a31e44ef4d9d989632041a88bf6952b2d2c29b84bd1b3a2a540ce813101722baa47fc545167a36842dc88fe9b4315146d0475f8966031c093875e9b4b2d2c00688dd0a6e12f46ce8a95033a04c24a2c6d1110e2b942a28da5039a3214194894511b22d2c6408ba9139132063738c809b4b271c2a2894511b236865a58d9e96731ba459c4b0b8a8a27c44f98da11615302e6058b489b43239c48f838908022b943c18c5f139636844f081cd05aa1b4406684d1018e22344428cd5150e1d4c3e680491b47084c1078273055936865a588e912aa367e5a48d958d7e28226c3cccd1afa361c3a788ed12b225cc0d289211156213c3ec89cd1b3a276425987911b2a362c69383fb0b7216bc14986890aaa128c2ba4d9d8a6e153c2b84d9b893a366602f88209b2f144c28581270246148c50d42598666072415182330c1a09626cac957124623ac4f181cd0af615f46c88d9398be325c16a8a2194421d526c8c3d90c36320a6c5c6e714be0d4c5a44d8781f21d3c4ac804d06e61c6c45587d9139a03345b482d5065207344f18a5f1a4e0fec2dc85af08420a4c2518688999b1d3c4f84c619b0e362c666892312ae26bc1b28c60999b1b444438885112229bc3c18a1514c61d3462f805b06e6350c55c8719127624244d18663134a13d464b8ccd1b1f1d6c502883f0a9612cc51183d31b1b148c26c4d8b93e2247c4738953135a0d9419586d1110e22143c187eb14c6) (ReplayFast.packedGroup 6 0xc841918719157205c413e8a04928b24d43ec8c9b05a6031c67949358fda22ac4a24777866e24d41b9871b115622a445688b30fd621c45b986f91aee0c84191861f0c3218243bb8b3d94ca252a3bbc7d9066e0b4c52581c3027a35543da87410eba288c3ba87c5103e08e403d807f0cc60a7413c8cef0a4a1ddc34d8a958422011424e49558c321a7249ac337123e239c4a983730e3622ac45488b30fd62dcc37c8d1306420c8c09e84550eba217c3ac87d9066e229c52582d30c4e070c05285e50e7231ac64d8d048417027c1058373126a25544ab892311d60cdc54a85470a922c8c44e88970fb21cec5318a4b18be0c8466687190386357a591c5490a8e0cdc5b98d7709fe14a4295832314461f2450288b119992a5649a895512ae248c4758b23112e2a544e64b23926a25544ab892311d60cdc5b986f91a0e187c2978a950faa2c8c59cc17102e60c8c5ea87ec96470cdc6748cef18fe333254ac3370e76298c1918ccd157205c467649598c321a4a4aac3370da2221c446888511661e0c3f5887114c62dcc37c8d771aaa0b446668d230c0a187c30481c312aa0c84191871911ee05c46778d51128d255669183371aaa1c546a987551a121ef427f8ce4928b0c842f08718926b254c473891f066e0dcc49a87d50fbe1cec53188a306420c8c38c8b7304fa05c427f8ce91a0d24d64f8837312a6247c4e58d03066e0b4c0638b690e322ae449a8b73113a1d246674935992e0cdc16984d50a4a1b4c65d87628417027c19b820b06e61c6c45588a90f6a1f6456288b30fd62dcc37c8d7706420c8c30f8609027a0cdc6aa8a4b05a61b440e1895714461d543a0881f0f7a1dd411c807b00fe0a745dc827919de12741088525008a1dda493c5290a56314a285c8970fe2142a47fc7c911451dde093812301a5082e4f881b59a061daa04fc049013e262c4c381b504151d3e53e8792836b151448089330e9e25ec47f8365065626042a3854912fe12cc3bb87d50f061cec53187710fee0c846668719036a0e34502865b054a346a3bbc32b06ca240449982d3192e033406387770e921dec17b871901da22c43be874d0eb61e5614f838c8eef0d943fc88ab071e3334695474f919224d438689850cb60dcc38c88ab0e920bdc46489350e1a26142a28b4b01c62ad42768b490962260c2bc879084b306942b8420b930e082c4bd832b06ca1c6c45487eb064622c43a688ab0e921f64169838f027202940b2897f019a064c3ca877701da0bda105c8c9126a1c344c28b9d11561d241b986d905ee038c575898112fe12cc3c885790b6e260a04fc049013e1d3c12c892712b627cc4d883650656082a12cc2590a8a23fc4a287db0faa1f743c18a2d0fe2298c3fb8ccd1a8a233c49d8909134e29942a38549135228143ab881713561b9c4d284b31b223354004875f024e10bc071851109e22b4c1ff85210ada1c1c31d82c0928b25142a3854914ca360c259895506ca0cac6208d4305a62da448b894b0ff21fd4063874914c61dec38c495580b624ec48489a9039a34ec16a8779140a344406680c701da1f94666494594ca360212cc9ad06560d944a9891f0a8a23fc4eb85470a9209643ea87830e76298c3fb832106461c641c6850704fa0a843b88a050bd606d468d42599882096247fc5370dd215c4383870b02ae22d613583588e9f22d44f98a6513ca07343a748dd89ee33623a7c9e511de256c4938c4f12ea0dcc3a782d50faa1e0c50a8a63166e0bdc6668ab9096205cc0738cd5140922d64a28a6506e61b3454b88dd1156213c3ec8749116a0bdc17a803702e607dc3ab88b50cb615144a58c9f15a62a544dc89d3138e151c47f48dd8d9a29941b98a9700c215146668a0f1572196c4aa81cd11ba152445a87db0faa2a1c50a8cc3041e0bdc50280e312b21c3465984ed01ce12c466a495991b2328425980e719a922d60308955039a22d416a870d1946236246ec955039a23743ed87d5150e2854661820f05ee05cc66848dd92aa23740e6832905a1237646e8b9913a92376373870d0e1614dc46e495591c21c344ef494591d2255438689e914ca27840e6857906e61b741878971128a1f543c1877109622cda4a2c2d5019a272a04fc049013e25144f98d89136125164a28d8911a201844ac89a9039a1dac455884f0fb21d5c16889ab06521b9c6408aad8a821c2a509c5710aee121416049598b0a1b646c48c6e928b26b4556825994ca278204fc049013e096453289e5039a1dac45587d905aa1b7418789750e9f03344e7425994ca1dac45588a9115a22c442787d90e9221c43a78ad3116a196c12c87571aa6237c4dc8917193e34c4064837305ee0bd43aa80e301ce07d43988aeb18ca274a45ac9df1966073416a80cd13911d5e0e68ba88e9f2b4c3b588ab0e9e0184386474f91aa23840e688bf116e00843ec884f128a2362264ca7509b9026e373809b0c6a2ef4383409f871227cc473895312aa23a456989bd0e1a27a436c8c4f12e201143b588ab109e16dc4f081cd0af21d5c1ea8592809301244c58933120226244c3809f12f60d941958b230e36333438c8ab90cb2196c4c286e70992260c31a85fd04620c8465d86d089930cac36888870f061fac5bc83210646071c0e781711a39027e02489871312240446488c7126a24cc4c5809f12fa13244bf84f50d9e)) (q (ReplayFast.packedGroup 6 0xbdc60f83231a262dcc37c81730ec2115409e875489ab0cdc1b986cb117e22dc26a8b7316b2227444b874914c61cec17b8ab90646028c07e816d0ef51356008800f001a13544404763866e0dcc36588bf116e008444c86d3110e221445987830fd6298c5b98d1314761dac55c88f71a4611543b18d049aa30b2c47a86cb0022003c0068d51061a36d64208a5900f1354637085bd0596354447a4db3805a00ac59c43958aae36d4008800f001a0e545dd887c872b1bcc396800f001a00441ca884900ca01a439386ed106a36e443d8dbd118a06946d94dbd91b236ee27c8c0b8966302a6dcc6f300ca01a436e8543073a15c26dbc6bf0e4d0e56033802d005e0ba417583950e5936d66d78db51b61302e0668c0a9b43019c016802f1b4136d66d7819d0dda1b94390806500d236ce2a185709b63158c1bf872a9b5f1a1c6d54dad8da21dc44424dab8d0a023a6d4c067005a00bc1a782ea9b4f13d446c4da186060ba26cfc2890139366e008800f001a148429b88351b1712cc26d4141872205041c64cdd96ae2212033cd8b0022003c006806710f61b2466e8885142a366c17b80e30d8613b26cec32d0719366e1b988f51b161b041ae872a995f238465785a09b170044007800d00ce21ec2a286c919ba2214531855711ea1c6c2ab8d8a9b270a7c60f86949b1f2f1437b4d8b86e623d26c4c35f11a1361e0e7833d05a136161bc8c1f1475360e5e28b6a9b030ffc0474d7f8aae1c9a07fc18d01c600b401580ff022623126bec88514c62eb2635cc6b085935ee20e88649abf22cc6af86f69af313a42ba4d5f94de206c2c384d89aab07342bc85911096215451687710fbe223416a84cb0da934760d283ae99bb0044007800d00ce3296368887a980707345c9cb930da12f66016802b033604460c28110927b00b4015811b022e06340718bd880cf019c36e42db8b5616bc33a820280cf1b6403388cd060623441af8011001e003418388410612211c16d88d90d821b0c2de801f14ca170c47088d509ee01141eb8c0310fa1c2c2908537106a12cc68e84d90d6e208c4148a15165e0bdc49e840c98070cc41538bef0fee29944598c0311c132862bd857d0e610b0e115822f050a0b0a033c0670db12e6e0e684c880cf32942e188d511b2019c65084f7019a0f5c006800f0022357c43e8b9b1aaa13261eb8a4705aa1aec264406780ce16f447440678b8a019a5cdc6c110a6215453e87df05a63374270435986221b72033c8d10b86235446c83d7001a003c0088d5f10fa1b0442081cd054e019c429885515ca29f43dd87df10da084c16883290e161c2429086050a6e20d42598b9a80cf0f5c16586c100ce0194641860506b21c226afc011001e003436c8d5f0b8621926afc8d914ca23841eb86d90022003c00686dd1af20d0443f8ca1061a033427b88411abe073437a8c730b2d35e646c8a6511c20f5c36c8011001e00342de801f0c3217144208d65839a35865f48c82968f1b043618557168d357e1eb84e1105a1f7c16a8d55839a17144644d518b8a027a69dc2a7112534ce0e682a71a4330a43fc838c9a3b13644148a2d0d82163c5f28605039a1c2416d88cc9a370044007800d0b6e16f42e288e1003e32d44204d0987b20f4450d4d078ee2225a48cc67d123133e61aa870b0e221b0413482e499eb073c5c84cf38c7218dc0384cef86aa0d5c0384a498e121c1c1aa835714912c4e38487070b3a057c5894ced86be0bdc674c7e70d7920ae41584dc99cb12b42104cd98d2620243684cd583ce1672667c2a70d3532ee2bc865b0b1e2e84572886c996b15e4659cc990ead328e1a281910725327e37c86f7068a0d0c2268d9a98ff32642c74c7d8afa1e4250cc1c7143131861a386250df1314e2be881a968f2d1c2754c0b866e14945eac2d314ea136a5e5c17f01ed2ef623d8bb982ea28125d4c2f704fe0be248cc6c112312e6600a8017007d2ce60d2811a918f231c5254b238cda16b2560c5bf0d552a5e04b809119e9287e2a38716928b12ac2bb48c7838232223ebc4b30a191dde3eb82d284fb0aec358409f813e01e44c38373120224cc19b897f0eee26244a2871b199a1c6455c86590cb6261413e8901118e24cc19b86f91646181430c89811aca260a4a2c8c712660cdc45588a90fb222cc3f58b730df235dc19083230a4a14b429786050c32182411889810e821d744c18a1f13091dde4bf8bcb158224044638933066e2dcc6bb852d0a5e288c3bb87d9158a0b4c26a86d28eef1fb44558323199a2ae40b88a04859f13e406686d5059e0b4a13ec89d112e1f6439d8321064605c404087c51496082e0d68249047106be0d781d280f3027c105877704fa0dcc5cc8945152e0cdc03c8ba9128a2dcc2978d77152e14b43a0883f066e149403c8b390a9501e603e807900fe151c6744945952e2e644a24a978d9a2a5a5ccc8f11679280e52586f90382280a4a2c337128a2e645d4c89d112e1f643a4873b14c6292c62f83210646333438c81c302e2196c11c87c5010200dc17b4b999a0e244459149458a8e2ae45808d068f731134349427d8eee0dcc4a988e7123e272c19b87b9113a225c3ec873b14c6292c1698c5f06420c8c38c8ab90386031c0b8827d0eca020439c87c519691ee619b8b730df214b429787b90eba288c42f89450c4e229c3ea873b14c6) (q (ReplayFast.packedGroup 6 0x1b2c47a8031119a019c016802f05d20c1c4208309108e2364008800f001a155c52c8ad314ca2d0c00f88d511c2239402284f707ae181c483885314fa204426c802b0821008602488d106be0082015c4950a4215b2010c031119a01244688067005a0044007800d005e00843a487e70ff2224436888c111d90086008800f001a00ac3fc8ac5194a00ac17a81f305ee038c01888cd00ce00b4008800f001a00bc1748307108207d452988d511b22bac010883481ff149437d402189660044007800d00622334033802d005e0ba418388410612211c02284f705d60ca43fb87ff0fd61fe43da88270092234445f88b700422964532801f11c20a9c191832107ae084c124881b09b215ec27f85031b2d00ae01588c511d900ae36682f705ea038c01888cd0092234403388bf116e00b40158011001e0084006802f05d20bac194838f071a063407f8c1302261b5c4238319110e03ec1028a6f0fd61ffc46c893d10fa2c7c25884bd09b6137441a881b06460c840d983b709fe140c1238d96963f23640338011001e003457588350966369447a86e50d8924f60068011001e23a4575883491d312cc29284da918b00c4466804911a2019c0168011001e003401788c185d20bac183832910820e341538a5911d1023e19e82d100d3093c1c640658f46074a018c0650062023c47a8557163e23145eb8d5100d2230449e86c911da36bc39386ed0dba150c085857091832c7c462800d0022003c024803110fa23441af88c097af00b4015819b01e6044a49ec04911a200340078011006221f41a08b1f118a24f404788f50aae2304071810b17ae14842b848c1868200b40158011001e00340898aeb031a236441a838f0a4a1fdc4598b6a811f0124468800d001e0044018887d06822c7c46288bf116e00b401586cb06d2023c17b80e3022606341c787f90fea1f6453182d30e322ae442480a30ef5023e1a088bf116e00843f1874911661e0c3fc88ab14162dac1688cf1071e1c6c38c8ab904aa11540a1827702d62892018c8c1011e23d40188545009223441b486cb163e2314016802b160a22ac45887490e9a0bdc0718113031a159c65b838e9183023c47a800d0022003c018854f106a23642598545009223441b486cb117e22dc01086bf0dce23941958b370f061fac3ff8c6510360b441908581049217b46cb40318092234404788f506d21b2c46c800d0022003c46086e70dd22ad4472883501c612cc17b8ced0e9215e445580310e31230646080670d891b4e27a86d29183023c47a86cb009223441b48bd901c60bdc3f388910e9222ac3f188c1163e23140068011001e01a425884e710361c64018857910ee16ac2d98caf0da223b436e83111a9a042c1018575011a0b02657c62f0b82080c14585fc806300c40178cae97b32c7c462802d0056044c08b84ed09e2066c2588d81011e23d40068011001e012446883690d962c7c46282cb04de2f6443d8315040a1b446d2c6cb117e22dc44388851036298c50a8ab905ea21243b281b31b431eb40fc4bd991ea0b2c008800f001a0c446da48c18092234404788f506d21b2c58f88c5005a00ac32c88c10226063438c88b116f71d345bd48c18092023c47a86cb11a20da407182f70e9222ac32c8718811f2c7c46285570dca2eec395829517b2230408580f3011e15d2460c8c1005a00ac08984f1033628e25ecc295163e23145ec8daa9b37081c678c341071907260e48cf0992b0cfc64a4b7b86be2dea6c4c65b0e3135e638d8ab919a12c7e006800f002201244688b1f10f61b2446c832b059d35d61a082ce811f121c0474d51809236226a5c5d50625346e3658369166d32a636c85d106252d6627b8ca8963f03e402482cb16331b7436c8a7f8b8a0c4a533ca670df12946332876090931b2c1bd82f702e61c6a3b1c6231906114437b46d5868e35d226ac6cb06f60e5607482f685e7206c53f4049872a13543b182f3118a23d4008800f001a21ec43e8da910920694365802d005629443f388910236044c1858049006200ac008800f001a1b546d38865095a35e420d4a51834a0dcc365802d00560bdc464c0e302250bce46c88f5001a003c008887d10f636a442483730d9600bc27c80cd11920bd452882f31a6e2382528c011001e003443d884911ea1b2c018802f14a2012458c88e091931f9c44886d285e70bcc0f9802b005e073446482bd0b8208a2528c0cd09f20dcc36588bf116e008436a8887110a1e0c5318a1505aa1dac38c8ab905ee0bd40d58173183e039c5028cd31a951d8e006800f0022135443e839511ea0dcc3b1800f001a00446d4884911b21b2c58f8b59108e0334528879310361dc453e87e30faa0bd416981f306521c2c6cd84f714a62192528c8d9001e00340088da910922c7c42380cd1a3621dc04d88e115322b4c42088d50993073427b82d514a2132268dc57914ca23825acc00f001a00446d488490d961b9c4728d1b0db12c7e1878db28ec72364008800f001a12cc41a854f1b4913561ca84d5119a1d8c6d088ec8ec70e5426a88cd11ea1bcc3b148f78a5a1bda3b1c6cb163e0dcc3658a63142a1dac17b854501c613b40338065005a01a40178b5105d20bac1d0857089ab23d41b986cb117e22dc008800f0042003419b8d5110f61d8c26a82d30faa1f645318a150e76227451d876b1572) (ReplayFast.packedGroup 6 0x5428142f180c20bc25a2c0151689388e57682d09c431e1c4164e1f83820f242d14e1d86e60bd270dc01903c22c5270cc5cd19a9385e0db85ae9c2b2f145b74a67866e299a709c3311a75384619b8b689c1f174436f4e0d83ce0bfc17246df86221b7a540c1f31501382e1988ddd009234ea476c1cd11d9382600c80e09c0f1b945774e05910a285417c4e0381d2041a6d5cdab0cd52e562bc8607172938063388b329bff0fec2df8c7a9bfb19645074dfb803604c26fcc6b710a125064a087189bef35f43684df59a0628ea6f9c1b703d937c630e8754986b196c61a8ba09bdf18bc3834ded82860e3a6f5c52b0a52288a493c7611aee249c6d44de9868a379e29786fa9bcb14b41e984d894931494548429f853e2922464c0bf1191378e331837914752bd60228af4964f22ac45488271166136437b83c9164d295e52b88e89bc318646e24ddf978a1be26eec3310df1376e36184c101be0baa6ecc3430719375e23a847f0d25375632d8bac9ba710f428a4dd18e8e22aa457c8af0719086e2d985ab0436176a6e7cd030d8e1c6a6e6cad516e1372e17480b116293726128838c9b8f183c2c84d8f8c32363a5b3c61916cd2f763048bdc9b8b149437b4dc3857a1ab26e0c3531171239637588e49b7f181c2f74dbd82ba2d046dcc01b01bd36d61af8d29912634a41904daf85d20b940ad8dae9b670b1417482e50b3a167c0ad84691b5f09ac0384dab8e8621a2585c275161536a637b86fb0c3e0cec3aa4da7852a0e1c04586889b4b11ac0af807098d312e46344d818ce615542494d7b850a1aba6a8c4b319f313d41794cf38dce22e41ab870a99df12b42b64cdb8b8232de0ff85ac9713188c5c44caf8dca32963438c9386fa1ca2640c719157209cc13b8a0498d72dd44d8401189ea0042625c4ad0aed301601480270b2d2fde02f88610c4d28c63688a3116f924c61b98a0f05ea196458e48479262005400b8013108d02de17480b7162929261528a24801b00345244bf3801a33ba347c00d0d1d2e660068b9880b3003402c4be5801a33ca5e1c00d19012c4e0068b129693003466d4b35801a2cd25a2c00d192502160068084923b003448e4083801a020a01fc00d007d021e0068086808300340204915801a2452021c00d00852b8e0068ae28c8700343214b1f801a2fda318c00d0c612c560068bf2951b00345a24a8b801a2a32521c00d16910c7e006831e945300345144a27801a290a038c00d00e128460068a2691730034508488388b610fa420c00d163d20c632c85b28a07003445c424384ba090201ec00d007a0d3c04280871062090c28182ff013a01ac1328c810e121b946354503801a090c01e834f010a20c428188410d821c245e1826508d60274038865102ba079c1764841801a20c4172826317ed140e0068243007a0d3c04288310e22312c3858cf90d821b9404e82e510f2088454581e710f6140c4224243801a0d3c041808504862104441870a908300341a7884110622c546408243007a020c04288830e120164235865104d22c7c1724841801a0d3c4188b15190221dc121835d007a007c0418085006620bc3f9830305fe0c0443d8841108e220c384860500b221142bc86c90da2221c446888515ca206c4388a150b22163c1da82f505ee081c0e281f701d202ac34a87390cba1d9258ac00d0486020c042883100d6220c5fb8aee91071b941c34835869e0e740ac81550e16159e36082e684870d3c1d383ab060621ec0d1800d007a0d3c4188c8104860164422850310f21b9457785670e55090e006803f00861c4438485670d7e13ca01ec00d069e02144188883180a00f441a8303060221ec4238ca500d6191c640871110ee1484121826d038207a44408845096613e458a857917c932960068c0505fe00f41a78083010a20c465287110e162a3431f86c10dca07b41c382eb02aa0eaa652c00d10622fda01ec00d180a0c0c43d883111060d3c15d800d0d9220d4021803d194a18145e1863f0c8a1a943538877108a22041f58bcf1af532960068831195d30160068831069e020c0428c05057a0aec6528caf97ee1c42652c00d151a18fc0f6809905ca0574360870a980b00341a783a7075e30145718a8d0d8205541734c05971e0e1a5dcc4751771140e00f88770cb61b1c3028033105e1fcc2bc8503173a28ec0ba8baf19b2221c18e8ae510b216442c785ef147a06b422583b304f63012281c00d008600f445588ad109e2b14438858f0d9e1a4c1e484030a0531ae34488b8980b1d0c3b2881918d52f6633d85b297af003432c88b89787003431e883114221b9c006835717ee1c2a58fc6c312291c36006870c94330f641e88a18962b00344228043007a0f241eb8865095a106a50dc1cb038a286a53cc1c705a924f658a84dc920f033446a48f58baa1b82476c78316f1239633d8728805701140158c8a91c31a7c2b948d98fbe310246ac3d714f22e6a0bbc12506c605da468c3d71a5d23364438ae5148d231633988be91830f342bd8592917f129c35548b78aae2d0a35cc6e50e55140e6028864876f145424885fa84e705a40b5871a80cf0a9c1c686f9009322cc3fb402f84fe00ba018c1ab05a100be139838c805b1044015c40d08e6127a010c3cb143500461eb8b710d761372007c0e31785003601086b90d9223b40068011001e))))) (q (q (q (ReplayFast.packedGroup 6 0x27e404f899c9e53347c1754f2799ee230a792c9ef0c1227d2791c32b064535d64e889b3134225dc6ba89f89e4302341c048998d92183c44c4f1f868234ca78ec30505cd3c6e009801e9e33279c4f78b7d13e904c605981309e2f02e45e5813102353c5647d86f89e2726ec27a89c89e230a9c4d44f0f91f627944f6860713e528c636489e713de28c44fa4f0d852a0a342fe4f0b9bba26ca28dc6d113f1145e28b86bf0a353c26045808d070d04c60a78130927b0cdc6b246cf927a1b3a20ac41509d53c1e23083e49cab1b2c72a4dd38dde130c6e94f0586de0dc45024aad83ce0bfc1764a43955a290a781c5590aaa21e600a88789e03118423385769dff0d5432387089d573aac1754ea780e2347c7534e4383b2390a77ec4ad0ae93ba633d8ee89df71b1416282c700853be60fe8ece9def16ac2d985bb04053bd62928bdc9de706dc2ce4ef18b763bbe0ed8a409ddb0b1c1628ed69dd7078c1764ee98dd61cba773cc5106453b962dd85ac98a3048c6284ead87f63ab2771c3ff09d53b8614882029d73158c75c4bcd8aae2f3264ec6b719393b7e292899291ff23fc1914edd8dca19e43944edb8ab62eea76cc2b104493b5e1fe8042990f321c01f4ed589f213d44b34ed3978225da768cb450b5d3b3e2dd85ae9c2313e436b88870f0638425afc60716bd3b3614386b090f3004c00b887880d301a4150821299bf064466f4ecb8186286a764c67f0cfa2e62763c6730cea2e62762c6b30d56099415f4ec38f461d62760c6710e592ffe1538bfe9d7f0ff41ff801300853af60ab81a69d7736dc27983ff1c49393e44686091c9d3ae62b087a09d6f057406f4eb5809a1082759c6eb0d021cba758c35b00da055c0af82c10add2c5658a80df00d607b256ec0450dae2b740824ae9808a2ba436b4eaf84c60272756c5c70b6139ce3428687173130fe61f84bf09e51e7e25f84ee8567154c739427985661aba124c1ab04f209243cf4eab858e0b1443c4ea9850a0272528c66714a13a9e06e82e69d4b14942884d1f869a0d2c0384cf1868200bc1c682d1011e081c3cfc1f90f3e074a128c3410ff222744558cf1071e282c5b582511902050c68f4ea38d7e180c1308cc69d431b946104e9f864208c42fe4e9d83b20b926f5c70b0e0e19145f9492783c21682363c6c7110e22144598a63199a37ac49386610a8e389a493c377124d37ae4428a63199a221c4598d770e362ae42a48761140a37ac6d44e998d7e3a6433c86771b620052745c35f1d153a6e11f80149d331afc6db87290312156c1be80149d2f109c5124b638d8e28ec55c8b629b93095c6e4406984a601a26e0c1f5156d01860308dc09b4b01846d24daf80c236ba679c06119e536ce0308db28e1b0184386400d80c200325f9c06117e51a3e030868e80b3018402c492180c224825f2c06117c92f0e0308bc2968f01845a34b1380c22c4a5a4c06116912cd60308b34923b018448e401580c20052009c0610025005e0308016987f018461f464380c2190a58fc061163d18c60308630951b01845464a8b80c22a2a521c06114850c7e030831e945301845144a2780c2289a026c0610099013e030804e9473018451c407180c201c2508c061142122e603088b89d2b1b9437489dc9b8f15e46e34e9384d20baa67fc061002e33fa748c0611d22158c2b080129d2301842b18561002a30fc43d4e8f80c2079c66a859f08d236ba746c9f506d226b2231c5710aea118c1604e8b8d9234e43684e89898203da743c26b04d20bb2742c0491bb9026606e830101313a0e1af8d389a03018400b8d0097fb2ff43494e81816203da73fc5af0b5639f61498202848318042fd828f048139ee14682409cf3018429d853d17e62f0a73bc06119e61c1a47ac30d11e939d624483c1087d39ce030843700e214e409585188ecf17142d6411f94461cd4062811f0ecd29562e38a549c6f05fc71b4d8187fe129c6c04e718c122662737c5b50b5939b627a83d7081539ae2dc85ac8f53171c61e479f8f521e7a734c343054a0e32733c49b07aa102a732c1a50ae934e6448874d110a285444387eb11660cc45488ddd1aee0bd4191832108aa04f43048755005e06c469c4e638bae1ad2730c57905e5397e1bf837d1271397615d83ae9cb706242b94e5980c21ab435582bb09562c7c18f871081eb03d40414e579152283a72ac37305f9394e07780829ca30b042b64e4f90e21a52726c6f716022c12725c25b057d2fb60228bec9c931adc5b34e47975a2c046ee4e45913a213c2c74e4383fa08aa720c3731c7f206c71ec8a90e3d38ee4448ddc9a0f341c37b4e39830a0e0271bc0b9026138b6030872b1c5a1c9a5ccc06100262e6271ac0f101c2046a719c0f309d91a0e34187289c63018400a8017002621f2717c41f084211841f54e2d830a28e2715c04b045d2d1614987a180c22d12002c0050f4101e610280789977181c65d409f8e26027a714c6c70da533d63098cf48f4300dc3d04d978966365a498c6cb1261352627b8d4880f31c4c03c4a1b804e286a50cc0271431027e165809e9c4f1b1c38b4dbf8af236fa5bbc57916ed336e33a8cda9773025c5dc4bbd80762ef26b1c24d1ac5331e1458cc6848706e41214bcb81722f2a43fc061002a004c00b887e8f6f1edc7124a3f80c21a1451f82f10b5d38960308013002e) (ReplayFast.packedGroup 6 0x35dc6d44c358c0e30d25dfc4bf177d2b7627d8adc81330d3404c4e7789663a921dbc43d076d37ae3738e76851b1c9c2b1828c969b3bfc58f8dea9487290c5a6831e851b0bc42d98e25051a180c786845f1ce9001627d800498ab199462a411f9996047a64fc097193d2cde3658b36a0471b241794b218d922c826a8c6c91aa1320604a8c809b5b1b246d64d558d923552156c09505593c5e0bf8f168eef1b243bb46cf8d921b3a66cc6c919b12ba627d8ae897271b245c9409980d6026203cc2cb00f12ed63648bb497671b245d9490789ee241a778c01d1de10ace37782b2a043007473f46d38d921b4a5cac6c9172932163648c8498071b2460142cf8d920b3a4afc6c912bd2db63648b6c81a71b0c069501f8d920bda112c2b704494076323827c9bdf1b9c6f74bdb8d962f6a031c6c900c51b4636486d08ddb153c3764f038aae3c0a441c3bd110536961358da49c570c2c715501b812602541c950198c6a16727b5c6350b363dac2ce4fbb8dd218d47dd859c98ef0d945d68c771e45405e22f8650a02b1e240944db383c236ca809c1c105a1404613186b4a01f1eec43a500d83c229027b5cf2d1c5b3dac12186008ddb12f427684eb0dda38b26acc3311ab1402e4e38993139623c44bf4d59819a053e6ac8250816702cc0a780dea013265c3038998a00f25e45d0898e9ff309a43844b498dd22d247fc8bf28e9f1d3c26c500584d23a1c17280b501bd400e50789e69e37005478d4481890211641604e1b858a386a800cf6f11353ffe1eb89c297fb2ff437b4fe580263f9255fc3d705ce0b9405f81c1157d3ff60db80409ff7006c07b4ff98c9214ec3834ff784ce168276cc0cf1db13c861be837f19fd23fe1988ddd06be23fa6f6c08b1e4105460a88070949b0e341c7827102ca2932228c4511bd928464d6832b13350d6e508825f06b53fd646f894b13c23a2c4d44ff382f6061408c4ff19e721bdc37d8619066226b27f7c2ff03b20bb27f6c37d06fe38c27f5c2b707493fa66ee89ac9fcf05ec1c04fe5802a005c4224fe38116023433b83810e593f860d185729fbf3cec37c4fdd860a046c11182ec9fb703c401f4fd986520b4a76cc0c7143139e60b38192946f08c451b48398dd239e473b41fb83f63b62299c05f107214ca7a6c15502ae0b9a069cc071e99029e05380d29faf1c441d7819f15153f56638877082fb06240be4c7595ca1e0c63a881a9fa7006406f4b099612221a112c2ff03c608927e8cb03131d11f623e84771cd93f3e5c486bb1bc93f3615e82ff1a3e0e9a5c0c4e109b2033c5c04d718c4a35c27e5c30b1a393f260498095072134060098d009f8f2fcc3874fc5838a084a6f6c4550b1d11b629a846c9bb322443a6888711660d146f686fa85430a846ec4de78692379a7e1c3d90c46163a7e0c1a51df93efe0e68dc69f7b0fcc0214ed59daa25a427d89b49f773eec0f48a291a493eee133863503c22fcc21b82409f732eb44d24fb790ba22b27dac52f0a5a1d525ffc33117fd3ece06e82ec893f1d0c410849e82d705cc0b54fb1866e0c820b5c16b020d127e206840f0896127a7d7c44500e13e6e7cd89f89f5b19dc3964f4f90921dea583cb070e313a9e1808ea699ff004c67f47cb8a6a3d3a156c7610f960ab27d5c17908c533161b98cc49f5315ac1d54b21803e2c8443b4fa78c1e26a279ac0431e693e96147828b0b650c0e18182e49f4712443444fa19f42240c4cc4fa19206320c4c243b78dde0eda7a5c9b9138e13dc4b643e787ce153c7a54f9f8af239145c24f9d932607344bf4f9b86d226ba1dbc4c31a5a0edc7b580169eb319e47ac4f99840200527adcf5b13153e5e6b587649f2b27cc32d89fa9f0b0d0460c43e99352183c4d543e79f0a0f9c2e183e89f0b16dc1f34f3d8c3224f21f3cf851e7a0f9a444c88915213e4e7a68f2896032a445808bac9f233cec37d487b858e21ea7c7c6fb0dee2fc43048a9113593e3625e854f0a293e2e5d6898e9f130d944d1414382860e4a7c2cf8507cd3e1e4028c8a9f0b16e41f2806d1e5a12f42a785170a2a38dc55a4f838c121a527c0c09f13353dfe04f8998817302e401f4e719ce2266a7bec9fb13663c946ee4f7b8ad20eaa7bccd2316e50ede377843b076d3dde63b8a0e9eeb0c840b781289edb016c4654d399286235c4e589a51eda34e27b9cec303a13dc61af89ac8d9f1b3c0a38bb29e233c444c145039c4a24942814f6f816200fa7b6c35f13493dae2fd828f0c013da6169899a825f04bc0414f678c322dba1f3c4bd07cd105634381ff0b650f9e1f385c707d10f9e1f38414964b1b2459244158a9e10542ed4f65866e0c927b1c18302610f9e2a783e69adf19d47ac43e78b7e12bc6b783e70a2e01b471b8aea9ec30d944d44f5f86ca26c27aec36513553d6e0e6899e9eb30ad43584f579e721bec5f18bf0892715442494f55935618244d64f53830a2e627a8c6c5158e0b1c0414f4f8a7201c27a6c2c5058e24527a5c4c3077613aa7a4c9d1013e264a7a3cb731e8b266c53d89989e870bc42d94f4182ba057c1754f3f9a3e2ab279ec5b916813cee19b8331131d3ce654889a89d9b0a547664f3785220a542d94f35807e13c2678c03119e1146e798851a9e6727ec4d08f2516dd3cc636486cb13f13cbe4fd809f133d338667089a09e5b116c1de83e49e57)) (q (ReplayFast.packedGroup 6 0x3c623084670ae500fe07980f120d600fa274c4e9030e2d1219fc48d168a061c277433d854e07343658369160a21344558d2103ea213c3ec8791067a0cfc6c882d50af62882876c32901fd3a1675783a48e8b0fec3a28d4d090e416273ece8517dd2a7e54f8e7d0b5d3b1e56c8cd701e63b1a875c34f0c7e1c22874c56d0aea439e0ac81a695432a8436850e59b4a057c2d0859d08ce0ef41f380710a86097c3738600a1a7251c376895ca1a322cc53784b301fe1bdc26c8257028a114c3aa874100be1dd4400886121ca439c06890d121a6206a873c0091abe0f6a872ca6f0966136422987ff07ae0f2c31390d101a2029440d85e31ced434653784d908a6339c86887308faf00240528e770fae11e421750878dd617ea58ac23506410cbe19790869137226c0588b14a1c71d245ed50e1866226ca16dc3bb05b5437e054877a921f243c4fd50dd93a6276c30789d4a1b723a426e90d993820f5c4f250d78956411286ac9b10a4a2692817ccc505e92cfe1448b3e8dfb0cc437e4e219c4204226f8c5570ad932fe3aa8ca10b1d22562e286d88e8f274444a874713f1287630d8df08e8f13d43a34895912a10044e889e70596213c86a89b311ea16f44c686e3039a32fc82d4895a1ae10047ff89d113ce209c427895d125623cc4fa889513f63f3c30c858f0b2e1aec2be857b039e287426e4895909e27444f38b7713de1f6438689b30656225481750d793a213dc4bb89e70fb22254627832b136522561ac8894a1ab0cac4e889e70fb240bc2ea8895912a2632817c7d9205d434e650857f0c4d434662986271f7b160440d414f8682053a578cba110d721ac50747a9995a400a220d051088110761fa83df08391e7e038805915e107ee36183c681df03bc185804b022e30e406c81990f3e1ea40fd84f107e63cd23d4c79f01de2caa3cfc04b0f5203bc61c819900960c2c08b80d903f63ef4025830b01de30e40cc81fb0f3e43420fdc1d903f60052868c04b061603bc08b80d900822952867c56109d53fae1128070883f12a420d84af0add03be185804b0b8e08b40778b9907f21084243874a81df171c185804b1c8603bc0c28199010630ac1fa80dd0842107c2308d1f1fd601c2116c1ff056208b2866c08d01120ac411682f107493bae68f8eeb00e1432e2dc859aa193121c2488574a18f12cc4ee50c58e121c1c29f8bf2a187270c4e884f509ee27e4860caff12ed321e0788c86a0bf13b4079905e9b370d041b48b6b04a2228c3ec87490e9a0b446cd8ab6a17f1d2412850bd94ce267285dcbe50b4207a40f0824108ba01c285cc16902ce0bda85bc8ab0f4f2b1436841d1893a07443d388209fff27447ff89e6a16b42344e650b384ca09ac1d550b183d2167278dc0171e3542be44386d0a15b16ec66a50ab9a160c9a854c89f10e222744278ba1131216ec2e389e316ee26fa853c5390f96079451350a58c2a185c3ac4877802e004c00a8876a147179419048f78c3e23da850cc9f17c1427e15381f71a560e42588cb1105e942763438726a137235c4a189a51d16272a84cc5b50b55417e009905e9f6b35dc7da8da8a12f06f41014e618d923982590c017164142560948324854b0a943068694a12718341518694a123422c4d5508f87ae27fa846c9bf07ae278a845c9a316ee26a2844ca2703ca01c26cecfc9053e36745115087865a288a590c013002a1a2c59050718b8e41c2842c9bd16e2278245ac70b116a1c1a841c1850e5d420649b894d126541fe44686d09d27369474940b5816a210261cc30b187141f64f6857913c941ee4cc899b1832267a646c1e9191941e66bb80491cd141de15c81e3045d412e1828e8e900b201420848b5870a22d25f3d05117ce166c329904a976f181c5db4bd183322f4283ac9eb13c6183c4fb507383fe3b92838c1ff0b6141be1a08d4e996f19fc65b506da0a20f045a24b15962a226a82ecb7720ba25f40e68990a0d72d3c00a448d891a12442d5428985120a142d6506993a227d44f789e716ee270a147c28b051e16b2833c9e112e2261c48389bca0a7414c4e5505d9b8e4172827d04f13f532b665689e6a09f26c41b4904e94732d141788a390b59419614a8688a0c7196c30385791f6f17bc7db8718a0c3010402185aea0bf005c00a9046a0bb32c44dd505b93a2270c4d0898d12ee241c4f350598b5e16ac1498688a0af3b44281502187ea408282ac9cb13a2414e32d89c8968b16bc5a285aaa0a3122c24485aa891f16b424785ae8907120c2ba504f93f627944f989b1131630d44f64fa79eba0da47d3504d8faa0b42825d04b0b36117c038504b8b3e09a42cd4a2591c6246c4a78a24a093237c48b894b1449411e021803f09e51b7e4cf870512e917562ea86dea08b1ad43558289057d410e3078998a013181c5d04a29a012266a29ec53d14520164820c1e50b3940fe13381f0a07b11a41f6503b986a25fa81cc64115e1194e036806b0ca540de03581e9144d40d62d083e70b3921ee0f385d30b3e36cc74783df10f540ce6858bf8a06306c472a466f856a18b433786aca05f2da44bb502d96d225b2341c37d0d0521960098017002a2192815c78316d10b2600d801d059140a62438db69c570adc0f28e2aa04f21743b74873895a21ca812c7550e62031c1694f0d8f1e342a77fc3631e453a9606784da9b53) (ReplayFast.packedGroup 6 0x3a72020c3fd043e036407780df021e2f9481e82ff043219f410b85b303fa010421c81fb05c9086617f82e10b5616cc0ff821d04323fcc00942e1843e03bc06f810f17ca40f42fb85f90cfe004c17f82e105ca1b0c0fd8f5085c303640ec82e1098a020a112c67d044319fc009421f85fe037c0878eeb08be2f94077903d05fe087c16382e6842f16ac10b85b2843f0bfc7f7884105cd043e036806b069a0374556865681bf0bfc1a780df044a043c31d88b90c7a067c06e8ea705da3fbc1638083075e0ea41588221043e044448c4225869e0bfc15e8a8b150605647eb421983fe08645e88012821f037c087834f1c0e11ac0cc815d155a0e120ccc071056e3f2a087c0df069e0bfc55f85bb070a203c3608aef08d63bac03882b7075e0e9c08781991e120bc4112480f957e16ec17f80df069e203c17280d904d207640418651202e11a42358aef0d7e2fba55fc0df157e0d3c17f82ed05ca03743608aef08d601c415b822f021e0eba55fc34f05fe2afc5c583a705620854679c5ad091e1a225c5c17b1e1228e255fc3af075208546d385ac81bf0d3c17f8abf171617042dd87a11a0e0e1423580df0ace2bba5c5c34f05fe2e2c2358eb705da3fbc7758ed702b216bc10a83ae97170d3c17f8cf315de1b042b38e8f01be0e147a68a82957f0d3c17f860500320b1c260880f05ca036c058826911722a2c038846508d6381c5778abf1716023404482b114720e9a5c5cb8b091a3e8c00985ad042a05f25c5c4f319fe3afa55fc6e91a023cc40f381c1069e0bfc10285c704420e9c1ae8abf1daa34f4443888515ca298c3d48b8b0b2e15e46aec9bb07ae272255fc2cb12ae23ac4f1897313d627644e689bf09ee15e455f4d3d9daa2af2262c4bf0d89130e26284c301052466009906d1231341e1c290050ca134062e28a9a99ff067472d83a8810f196c4f840858b820af411340838106021c042801290831b0c4208bef9dae0f1a0c0c18107492b3622c85fa950b40bc6ae8ddc832f19b42e085ad13f2065c15e82b9053219b436481f3159a2a143178cc70bf92a164fc86c9053226cc0f98a84959b26cc3738a8593f62fbc566902e832f170433689f90d5a1acc302862f0c62129c25689fb1386336c009819719fe07cc5f186f91bba0ca44d982bd0d923f2c1d5897706ba13ec5424cff8b822c8a264c0cd099132fe4e8852513b932e64e6852513b1304e33a8673002511362268be0848300740378469048130466e8876a98031afc71943958d261a5424c8c131e0a0e545024be38f4e22725ebc67119ad2f0e2ab872c8fcf1f9c44886d0908b012c4224b9f895a155c5cf8df10aea02248734b9f895a1afc2ab8fe309da15d40bc8012973318fc70c4b21836e080a55fc6c109662f3c55f83d70ede1e44308861306521d3c51687ed0642149c52381ad1ee52aae2598d069513331c3014a7f860a174c0f3904b1b66167c16383df20c1294e37586ed14a617f42fd8e7b00de39d2529c6eb0dda18dc31c8e751cf6180a4a4c71705061c6a49cc5bd0b8a027a440c30b15550e762ab82cb0d7e3b8c27586d90dba118c2d285c506260e74396487f9fce118a43eca8905a121962338b12908f1c3416586d901f229fc36e47a18dce1c2c2a08bc280870f5c4b3403d9d3617f200fc5572139005e1aa8708802b30444e340138026005400b8043105e3404423887914a6007c01e8fe50a06415c32c85b9006621f437287a110fe219444688711742181443bcb8d163e14fc38483e51fed1e8601e8fe5002a005c009803310fa211c43c83118dca290a019c017108e21e400980150086294c00f86ed12921e845ec803319fe0c444408b20807b211c43c80150026005c376894900861e845ec8877006633fc1888abd110e22cc01e8e3117c622062928880807b20bc6808015002e004c02187a1108e21e45ec887714a6007c303803319fe0c4455e888715ca1d5c49c888d10e200f443f88311741294e42388790ce23892423c373006633fc1888abd110a298c36488470e31127e022849e944318d469e491594de32e2432c03319fe0c4436b48478cb23892417c03319fe1b241888017002a004c417882517ae221453188470a8a1c5a423c017002a004c79a482f806633fc3648311002e005400988791e0620bc82384b105e5211625685d7084120be00a80170026010c3d08bd90b5e21dc2dd857910891fce15e85d7180100ce00a80170026010c5cc84f10aae296443c803310fe2a9436e8939061a135e365809e80670054009801710f224545eb8043173213c42a284b111020c4438e88ab104e43c44328a21006614842db8b9f108900ce878886510f2004c00a801717ae010c5cc84f10a8a1c74458874d11561f64413884f06d200cc2db8fe48067005c0098015122a12f44a486bf0962220452c801f062220bc3f9803307ae2ddc26c84dd10ee1494293852310fa37ac38389390c0a023c0638cbe829f0da40a74311802a005c009831111010cf626b82d4862336441888a591e350c468778d910f420c4443f830f108e13dc52988648623005c00980151b22245479a8f0321de12c42a2882f0fe600cc879886509ee211c18483111272340419e8a651fc943ce6c890f18f42294a877c6dd1b23005c00a801319fe3cd42a28f0317ae2c92510c015002e004c02187a10b5d))) (q (q (ReplayFast.packedGroup 6 0x1afc74d84e49dab0ffc07b84f09d7b2c6435f8ca49c33266c70c899694ab07f452a4eb78ba21b62163c2c71dae39fa74bc4291d2d3a7629f831e9d27274c25989c69cf70dcc4e84e5d93a626dc4c0899512d613244e24e5b932a39462598992817b02f404146b99dba107c35c4ce399c6265a719c4b30e9d38c61bf83aa9c5f431c4e8486590ca1c1a149c293050a1ab2712c5c307f6282424880b69c371b2c61a4e1993222ddc4c94a8f951e155c6db85a509e1381e4c3897d130625844bf8981131626141eb84f71de90566231806d02b23942652cca50f6230841bf801295ef12f457b4de18b9640e26e5cdcb1bab107c7604dcb8aae2b5a6d7c2b506fa0eb26d3c6e5169902668758099151536464c2860f1305356e58f83511cb934f60d28301069e2a0c1d7809905762a2c58f8c3a9a5b06942bb4043808625a2683c9871baa261267fc9bd13763e246c4464f90e2193a674c3051f651f1e19387c70a2130ee1a78710986f048c19147ef8dce37ac3d08da5218918ee31d87ee98132f2c5f387cb0a2d0b0e18381e7215a08bc13281e705852fbe1fe8efa97a3007480643e18b360f8403848839c5a41444414a35946a2bd25c6c6e71ed52e2e16282c701052c06580835506ae01640af4b018dca2b8252fcb1f208a1c442558bf282bf2c7c5c6400d8dce18d46f58a5f001a057c85d4ae18e121c2c3258b1e81b7036c0414abf8c9642c2209c4131e0d107e2ad841e90ff1b945698ea10aae007c3d8887e955b0eec54f4aa7860e30ea544c30915392886153833106ca2a9c57a409d87520ebc143809c8fdf1b9c31a8a5f0e0e057c038826721ca356a31dc6e70c761c1c519846714411f1e3e387ee9253304c756448b9106122c2fe40d5820e042405180d49233007400c8ffd0b4e1672159c2b31a59226e23586c48a17142c37b48418afa07e21e7c735079e288a3b3cce905e913a633e8c3689cb12fc25e85fd0c06117c21f44af988a2c12235c4c1097e020a20fc5630025106e32c81f30ecd0fae2cf859d08d236ba010c4b309ee23a426c8de50196030c010438597f639d42ff42e393ee27e458089ae83db004c1008e9b0cfe0a5a0dec3fd067d02de27784e909d502c61c282e1016212fc260808305c602dc2dc81e11df2349c2ce804d0cb2181421084950d3e336443540b7870a0b8405882e3098212fc25780b709e22cb42a285590a0619640f640b7870a0b8405882e3097e130404185650b7e21ac25785c7009a12f436186bf09ca21040de81b70b4e03dc05b808b02f20c6420f846b07d610fc20d8603092a3c3c66c889b09f2415244dc9770cb625ba420c0b109ca0e1417082e3097e130404185650b7e12bc2e384bd0d861afc2d9884101ed21ae4b884f91395210632c804d05c2022c04481790d12107c1f5843f08361254420846b0da222145319003043e336430c897509f2273a420c3190da2372c44688851c5a21c453186050d26087a257c2e1070a02c425f84c1010615942e3804d0b7e0b8c35f8557159e226c5ec85b30cb239cc6d88179030a107c75083eb1e1e106c24a884119b225c2171c4c1097e020c25e86bf139a27641718acf095e2f5c4f8886b13c6159444d8bd90b6627ac32c8e730c0e36c40c289af1d4227dc8548dc49137169c84180f690d7386c77c8d27063236c473944af897a27644e684c1097e020c36186bf13f212bc2dc81e11c363be4693859d06321964798860508d627dc407c52506e62c1a257c4c1097e020c25785659c5e16bc0fe804c895f278c4fc82e3159e038c25e89d9139a130425f80830d861afc2df85c713e212bc2d981b7016e0c645ed846b0fc627dc4598de0895f1afc36184c10b7e171c4c4804d13e227e41718acf097e19642b289f708d626bc15384af08361254435869a895f0fac2578469083e1c3c0bc8ebc8acb278c25e89d9139a12fc30c852517fa125420d84af0ad911ae1a78aef0e123adc7498b1e85c7130425f80830d8615142aa85590aae004c5a2868f0a0627e42df89e30cb219fc49489f113d6070430385791e622b82058c38509de13ac0c3854f0aae02c407b41ed8da2221453181ed09f2389c4e841ed964a25da058c2e11136171c026838509d613bc0c3801b101e11ac16380190d1e038c05889e3139a27640f682e30e2240041a7831885c727e44f889f70c323714871889c83db12bc2b2841a81630b8444d85c7070a13bc2758187003602c4407846b058e00643688887110a22cc53182e309de01342758187003602c416380190d1e4004175831903da01bc13183eb083612142b480131e6e0eaa171c04d09d613bc0c3868f0a8a0ca4800831905c63e4c1a7834b12323b242d98203198e02342ff84591106106a48cc76b1e2a27ea44dc385067f0cfc275484189f2426c4e7480f8b7e1312235c38509de0b84275818708d61a3e2dc84c488d711ac1c284ef09d6061c170868f0b8e1312347c2c700320c6444d446b80320e1427784eb030e0b84235804d098a16e4347880f08d23022407c0b1058e3ca2347c26903d913162468b4488d70b1c00c82ff01be11ac32685bb1d1d11ae1c284ef09d6061c76485b303fe1a3a05bc6c3016d10e633d8a8917b10e161fd82e19daa25cc4e684f7137d087e50789f4843b1bbc7c64219980a237a020c2ff043e03640208083058a) (ReplayFast.packedGroup 6 0x37f274cc37f1d81139e0ce816311f6277c30a86171296237c48b868b0de611ac25e84e71d321b647eb85750ae24374487907509ea12ac29086c90a8604dc0a98755031629441ae8a3b11523f9477a45658c0a23ec46284f111f63fbc594846b20d612fc3798a5920ea03cc0c385651f653fbe30288fb09d623162aa85591fed061e47d8605118a061c2aa8ff6918b23ec30288c511f618147f78ff7982600cc15a86ac9fdf038c7eb84f511f61bcc0c28ec1121e2af47f3c885142a2f6a7f2cfd714de1b244ef86171296237c48b86f321ba3a4c2928fbd004127f62a884ef09d603cc262455193fa11aa01fc3fd07fe00fa249c43113be189451244318c2e183c824427d894e124c2a8827d08623f92236c46d04fa3f9603887cb1fc13f5e4e4860f138d3ece4dd860f13713e8e82189969f2f25bc307896c9f27347c1d483a703460aec0384f91883e1cb2149c6710b6a32247378293164138c60ce8e309eb339947ac841e9f131d5450e81cf0b2d3e0613981949ed72af445d8de6983b0d2460e8aa09b0b1b246c24f5f8a920db438d4881834a22027a7c34101fd3d365c586c49637084458d840c9e6f0fec25e854f09d517262e486d898eb38b481a41c7838e31d46294f3588fe09dc3b04f2f8c3a072c658482f8966408a0bec2bd095a175c3f986b50c5e18fc3238a8b151a3f840d1849102fa0eac14a882e9e372aa431f831f19121c440f28b1e9e0f15640798ace9e07198c1b587189df31b4445d8a0c9deb29bc86888e89ddf031c16a4c758d7631d2775c7af03f10f3e66985910b1e071c1e745f58be617d432f865d1f2d3b766cf83aa962b1ce439a87651e0a2c5275ec6bf07f60cfa712c1871d91388671084da8f03032c3c044af8d9612ba6acc9511ab1053e365814e96ff1b2c5bf42db803a0b6a623c6cb188d301e27a8e24887319ec21c4b35803a3bba0dec4bf180d04ce25f81bc81c319ec84340d7966a1b6a041c0d70105036606c808281430284041401b8036038200cc019026504d600c813481ef006407b4eaf93162ba44e04e8d8dba0b8272ed0d5134d3896259852307a62eca36fc6df139d381e16389709427068c5094db59ebe27ea6acc8e7123e254c4f989f5058e266c4b88e8d135a35644e54d9b934e12cc4d24cbb875e32ec1d44a6793a225dc53389a0981b27ec3658f2e94cf033453347b7996e1eda159c7cb0dde0aca14ecccd053a303231bc88d110a21c45318693199a1c5c5dc8718825b04b404140db9b66036c173414d8c5a18e43e586ef17ca18dc6cd843b097a153c5048519058205342b74d9b8c721f2c10e47b7802619f43db4d658d761bdc266858e8873098421c4d2b9df23bda690c34f01be1c2265dc2871d5d32a62dd80df19a92e5e85f82f4969307345a44a7794ee320a508c1cd0ee24132184c1cd172d0b1e36c85c5130e16dc4f08309058e32a44de8aff116e313c4cd89e9142215e442889ca858f170c1634ca995fe32a2564cac905a132a64fa895106b23e025a4c251068230a251bc9f5145725447c043098dba0c24569820092a31b2c4fa4941831228e245acc130b6121fe4c7836913410b1e712874a858b0b1416346db8a6e296437486db14ca1b7457f830f11691b6e43f89410b6e2d2465486da9283296437487070e1609ac80b8f8c90ff1ba4385831f14663e32281c3fd0b55130600980f309e108060d3835908d61b0c10084c114b21b6443f894113ea3a344c386cb0b6e2784281899b039a26b45088c4118521f543f68a15064228dc17a494190fe29644a0895109ae26324a8c94110fe1b6423581a9097a12c44a888cf121224ec4d289a3134e26cc63786cb07ae073465a89ab0f420ca46b28c2910a2187430d87ed0af631445fc487f94b221fa4a8c9410db229642db82a709ae279c0e6832b198a34824a0c6d914b211ac361898f132626444bc85b710fe0a9c4cb850313420f5c3658cbb13321e841948d3b1b6a1fe41188749037e16960f9902e8983069c10080f9097a1afc260898f132a25e44cf8a5913360a9c2d289930a4a263c482893713423e441b486cb112e228c531874d160a2ae438c8391028215243318d2a8983069c07c84bd098224044bd897f126626044c5852514b225441a08987131a03fc6a786cb06d2227444b80c712821d2453186611e9d13060d38a590982135c25e84bf12a227444ee89b313f614941a0823b16d6279c44e85b714821f6480944c1897a275c4d688e7123e254c4e589f312a2149426089f492a3296435f85a58db2155c36e8a8f0f62042e085846289831b2c6cd43a18d9624e211dca0d06822542100cc4f034f1b642de8b190dba0c3426086bf034e290c28182010aaa28aa100ceeb08d61b0c35f8013040206fc7d2823b09c62c7c23183a10e15140e35f81f1207e3fe20d3cb191dd61b7418686d91d7a12f426084bf096216dc2d284e30aaa004c281867f034d169625884c101ee12f42788a2b0b4a3b5c0d3cf0f034e397470341a792ea273c0d389c09cbb39748058dc51dba227444b884f14c61ea482e88f191e22662775c08b033a15642314edd93ae26f44b8899b09ee302a76ac2a70c3239f266fc3130db928ae0458ed482b30564483c17b08c51e0666f852714561e020d3c99f1316241c4f2415988c605640d34d4b8db2352c36e4ed788d6)) (q (ReplayFast.packedGroup 6 0x32ec17249079ebe1d845288a1e91f319842a38b24851f0a3c72586ae91b31e0c52547e78cb21a4462485b28627155c2b8428195b203cc34784ea80d3038c5c3400f99be267447c800f133e1b4444388b31e7603fc4c9400f8fce23e466f899d062625e4140899b001e1b944c784fd0d92258c49b88cb120a3a842ab88b70f622eec4cc865902b22b3c4c98e8d1cb626445c38b7520461b44603804501ce07d42bf888d0f021cc443882a50ea9003e4c78cdf133a0a044cd89790fce23e43648963126e24144d0887f11b2370432c86630cc2241c36b888d110a22445438a630e9a1c6c7af854501021e940078991008a2bd40348ba303aa07cc2c285db0b59003e1fd8acf001e16ca483c99d09f2264a140c7e711f2337c4ce804d12c625e45e689a111b20a0427d899111f70fec2df8ce485031b2432c88fb132e263c4d08dc110fe1a2c49b88cb120a1b5c4428a6315723d7c81782810eca2d8c6348e6091f7169473747e799be1f9c4ce48f9932a337c4ce86ed10fe258c4ca86c91e6e2bac4c880e3142e2f0246cc71310fe37d2462c9fb13ce268479e89f48d471a8c4fa48bf95fe0802351c9fb1366279c76a898c8403313c16380f90216080453286d90d460d6445f8cc50742265c4c78979120a24dc15386cb166e30d43f58f7f0f420ca444983230ff21fd43a48a6317b621245d68ab921bd22fe1ac8c4f021626cc4f389c3134226340e689d10e8e1fb445f8cb111b2215245fc10b12ba23cc49589b30c0a1874303861b13de3314373832b0e0e214429b857d0af63b9c4ee46a38db2313c2e28a65058e042c6628c0d0ce626cc4f389a11e3e2632339c4d708dd18ee29587588217299408546378aae120e275848308c51226045890682b30a547a9410b95a6042c36c81590aae1a1c3428a8f1f56004a0acc5570cf219dc35180130aea05ec0bc8ab51841042e0858aa515fe2b4c2ab8a5902b10e7630c8ddc82b31cb46f6815882170e7436c85c5021625e21cecbc30912042e5698a590dba1b64547855704021c9c771810b0739122645b86d914b22b4c5478557040228a40c28bbb1dc6267c24480128ac72d54160455d91662b946ee909113490036006863a8a1f0eec63140218a4a0082249c96b019a2712244c99b06fa382c4c7446f932e266c30c8937120a232c2448fdf09260dcc6278ad312c626440d38b3715ca29bc4c98fb509ee0f5c6b2846e892712244ce86c91336265c30c86f9067623e46b88937120a232c4c9852d1b8a288c4ca8f3713221b4c442863714c62854331866110922812244c89d158a343c459837315a6080459b446f8b1e13740618ca088db1c4c51544438a4a3bd20c3c273030d0fa615e807d895a398a005c6f3001622fc83a400b80161bcc03e890f0de61bb486e86d1110e22cc7ab85251fad09f620f872680fb002c1f48fa700fa3764368407da16e01f20c3c2ab072101f60c3800b1f4e28ec32c88fb19ae01f47d94187957a221450a8d8500162af44428a150d923e9c55c88c51092124a03ec4f51fad002e03e816300161bcc47d868b030e183c48d894f0da222145318a15036a243c6c2837316c506d62ae8e9880fb181447d84e7001723ec3028e2100160f9c0da854500fa09f44a786f311f61b444428a63142a002c376890f1b0a1a2c0b183731f2509f637986d1110a298c50a800b0dda243c6c28ac5118a183c13e81630886124c332900288871bcc376890f0d920dcc19d893484fb06d42a288fb1c42002c30283e700fb304c03e8032836b1bcc368888514c6002c376876b121d002e00588fb0de6388413e8013036a243c2b18ec0836b06d4710827d0026058c37990dd001623ec3688885142a298c46285451d82243c2a3819d1b0a124c2958aa106520eac354857484fb23ec339846f0de643740058e210da2221453188870ffe1b244628f91121e09f44a4871b06f6124c2958aa10276143c2128d8084fb23ec2538545177e3604221845d0ad901f6253827d091211b2005c35d11f617046c886f31c421b444428a1514c6221c3f586c90d163e5c48d894f00160bd40fb807d16c6243a03ec9df0c4a0d7446286f30dda0dfc86e803308de289419d8c368017277c31288e306ba1b2437988c502c60e1c37690dd0da2049403e8887110a1fac3ff8a1506460c9c17a82f70dea0cec0d880eb02e6143c28683b900153e5e379835d0d9223147cb890f0dda0dfc86e803308de1b4444388851f461fac3ff8a15024a0bdc191832702e61bd42f3850e9f47183c4a588df122e185c3648887110a1fac6328a1505ea07dc0fa843118a20cec1914f9786ba1b243898baf070e2214562816314c6285449a8ab91b0a0cec2184e218de623ec36488c50d1609bc710835d06fa243c5d78885158a298c50a8ab91092124c029833b126a3e4a710c6f31f2e38844874f9791f619d45e14e21975e22145318a15109238827c9c91b16c5388647d85c1175e223c56d88870f060ad413785bf1f66364446286051ade12ac7108493026e30740388fa306963e4c1d58301031a3e5c27d80450212032c7eb4e21975e221453186c906e62ae2462c6230c2a277a45fca5911f515960228e2082230c0468f80dd02220ea2273cc13117e3fda0c3c6f3030e1b6483a418791f618142b283ff1fee23141fd8fb309ce061c2764fe594c6) (q (ReplayFast.packedGroup 6 0x2a236c8b316d61fac1b28af9027a282c22a8fb11a2608043c1833705a60094052875d0eaa1e943e28789118e283416881ad08da074a463c9cb0e3b2da4703446d96d604f41b282cb040a11b47c28d4304161fd403d866314c604a427f871c8f4f1e9c3fc47c38c322522100c201128517562e08dc28b9f1e0c463420191662dcc3c182cb0a4a251c37687c312ae2a3c066892f0baa252c2e485cf040117563c188b305960b1c4538932858f17142ea86e3058e18647ef4a8f866e0b4a0d7c589035d1f0e459852521a62dbc364807500e6014c3f58783066e0dcc1698fb115f2031c267812910361e3c3e18d62876b0ed465e43ad856a069468e83ad1b4a3b32533c06f00d6150a3e5c6ed0e672254399453d97c61bda28dc3311541079637689d10a3626cc29b81e513f214f44d085210dda27ec6c185c3897a153c50484f51385079637687330ba21f2c85381e5151e170a28dc51b0a7b148437687cb0a6e14e40f489fb13a240d4302814d0c86170c4fc86f7113a2b143698f371385146e376851b12ee2684376853713f614f44fc8a990e6514f63768e1113a1146e376853d0e66146c44388b30dda2684290853716e627ea29ec5bb0a7a38ac3e5453d8dda16ec29e89fb1c1e27e44e88521138613d453389f517a61f2c4f781e5151f053481a4a678b76429a51acbf305d602fc5848abc945707044ae892b017e0bb417f8301131a3b2c4bb4949957a246e404869c91e315f43b848ed946a2eb246ec98100f22652223c62316ca3f0a217c6190dee225c531889d104e1c5c38d89490cc205bc502881711ba111c1e8842e91bb2d9c26f80a519a517664ea85251391173e2ec85cf1a9a0fec462cf070cfa3b42450d0190c6a222c2cd848b89161802405c8ed0f651f9e8108b8a857f0afc03783848e8f22744278c9c850b0a141d2474596e62682399c73314b227d2399c7470d16170c56989c3131a1ccc4fd870d0fde26cc4d081cd18821f6c5438af510151cce30c85850d162b4c45f8ad31ffe27444e1898d12ee299c02284f7154a26cc1538ddd17fe227432c87b5101a2c6a2ecc5cf153a0fec3a29059021a123459545c393ea27bc2e1889d109e17644d08733138622544c68757194e279a399c5d91342170c44e884f13de27d4399898d0eae1d1e53289e68e673adc2ec89a10b861d1c44e45d98b86227c43889ef13ea03042ec898d14ca279c3038aa513ea2e844d945d9954e0c1c2e1889d109e27bc4fa89e70bb2270c5bb89d08b87170c4e846fd89b20f2450b45c38fce1bf44ee8e2f0db216dc4f789f50182279c30385790e6626842e189c30aba202e45f89768abb13dc2ae473393de319c2bc860712ba23cc495840116ee0f5c861884b10a61ccc42b8a7d147a36fc26c8233046e112421585270eaa1cc406190c08fcf1bcc7be8aa51e651bf637686db13f51a8e2cf81b718c5157606687fc8093384c02486fc829711ac2d585ad07fe3e62090c3651cd1030636c814b0242030436d83cd0966414a1e6c9d70cb627520a5c14b0d9604820a5c12120a61c4c2db8cad0b86171406086db0296338457f83cd13d2246c471894f13aa26144dd896f07ae13dc2ae8ae514de206c79784dd0af615f4061873909b2032c29187588abb04842e289850b8626ec57f896f008a13dc38985b7195a0f5c4f487b31016104420683ef0fcd0f3609090530e2616dc65685c30b8a030436d865b0af2239c4a98e0713ae261c4de881b148a13dc02283d71016184c308874f005a149c6cc414b8242414c2db85c30b8a0b2c0a581210cb617147bf414b858e419a090c10b13de27d42db8cad0af2181c2e189c30b8a263406086db13a238bc7ff8b7710a6215440887bb0e9a22fc4bb905b154a011427b89b3081a1ccc57a8d3b07de02fc0e08329097e3aaa060c5b7018223142db80c10dda32b40908f0f0b86196c4de814b12060f5c4e5414b90a6204406081210cb612f42e289870b8626f470380450b6e1bb4656854f09d6414c1f788dc824316dc06086ed195a3c3c2e185c513d227b44f79053024222fc4b7412193760f5c4c2804509ee12f42a784eb07de10344058ae50aba2a947d040c18b6e1714060812113da26144f489df154a23c2090c12102163e52090c10b018216dc78785c5195a048432d898713ae052c516889f151d052e7df8aa5133504862db80c10b861714028898d13ba270c656812110a629f44e88e2f1ffe149426c84df09ee02fc4bb830f167104864fa8757154a3382060c5b70b8a170c0858a2b1f2a030465589b2818316dc0858cad0b86171451585791e1e1a8c48f88e712a6381c4de898713ae27d44a886670cca2a3c44e88971142213c5318dc712062e247af8907038a072c1e687650eaa1ce41a2852b03220484060814a951f37144e546a38b6e042c2e185c51456196c3514a2b821632b478789e913da26144ea89ab13de1984331839d13d2042c4f789bb113a227c44b884f10e2298c3f88be1093635742c78597039628ac35b852b1ebe2892515c57b0d76253c471891b1c923d7c5128743140a2064669842f02421442462c5c30dda22544c686db1ffe231455286a2897f12fc27584ef0ab23fea50fc3d71205285e2db859a87cf2e2c57b41fb95ee2e2c162843d07fa0f9c0fd44d38cb636fa263c4d3098e31fa49ac34f121f) (ReplayFast.packedGroup 6 0xfd45ec893112b90c9604880970cda16fc68b85b285d3025404b82dd12760d3c3e1895a85671b3415982eb05d20ca416e893b060202c216ec6d11586406a110c095012208440f9821d040a420411082b38d862e2c1fe85b309d638942774221817e330c04a8091042207cc10e82052102015402b807300ea01dc029904904422af44438ae514de250c159858d09ba12c425986c50dde251a159c095012e004449f85bf1292254a110c6cd09d2250c05884f5127e0fec78382210b65087610e85b90b6a254c2db8957012a02441598abd111a21c4543821103e620c46a942b3927e065c4ab421d8b7224fc2db83ef12ae065c0f2c091012e2984207419789ea250a0c0cb0b055104c60988181076e1ccc4fc81af07ce26820c0c1e513ce1ccc4fc81810a4227440cb8abd110e2b9453788b30dee1bec3a2862306520cec10e8dff1ffd087639989f91766138425a8a2b09a1070e1808d1c832f274439989f90a9e13d427c89c31f8225da0c0c1e513ce1484399819713f104c639989f9029a279c09885210302065e4fa8d8f0b8627420c0c5390c6104c60a689e70e6627e4098818113420cdc64281971319060625e81310c6205344f386330c0a177427e821d08760604159887883031ccc4fc86d1056a09bc4e8834d026e1ccc4fc86c911e62574443888515ca22cc3f58a151aca1bdc37c88f10a5a0ce43ae874103461f143c783ab04720d7485582f682631bbc09884bd14d904c625e814d0de61bbc0988657086e3e32098c1c300d609a41a5813103020b746fd8eaa85bb060c6e98eaa83031bbc16e86c4826309941a58e87026206740c041c38e6627e44d081af80b642ba09ec13d0a5614a43ae413d8df61bdc1a286230eb9016e3c1805b015a23640e0813d13ea06bc4c688a713ce070c09b864319110b5e27d8f870dad070e313805b027a27e436481af0f060cdc16988d9131a070c62f88a71256009c056820111662dbc37d84550e822fdc41b83250a62031c18741af80b6189c09e89f9040a0b5c3c188b31ef104f646c802711662dbc19b86fb08aa09541008501027a18ec3a087750c0a189c05689f101f2016c3c185cf035e3cc4169881b099e029a31dc7831a45173e0e081cd1912278a280c3370c4e04f43c1897305a603344e6413d8f0622cc19b86fb027a348c16bc6c90402236401388b3066e1bec5b78455035e206c12a878305a6133c68289110a0104f646c88b316de095419b86fb08aa1b2401380ad04021fac3c188a706e62be41698d2317ee04f426782d68a0323644598b6f04aa0cdc37d8455004e08042e7863a86eb304c359430f804a14b426787cb0eb105be0d2816f1a390b5e2808d0482df129c61786b318623694470413d91662dbc3f5881b06e617947d840ad8c4e016c09e89f90d9622cc1008627027a23ac02d868b139a3ed43de87891bce27e433983370df62dbc3f5878300f202b416b84cf018e05bc40d8375064504f633988b300b61a2c5b786190daa0cdc60c86fb0fd61b2446c868313a201e4056813d1eca25040d680650f8102b601388b316de186419b86fb08aa1b5460c82010fd61d043ae81af0f1e1e943e2881b03a62504056830e8d07236401386c911660cdc60c82010fd61e0c7da87890f7a25040b782d2861f06b47ba416f9166379c19b86fb16de1fac26780c7103604a40b7830e86eb0dd41bb8d6321290c3e7d88af9061e358a339c8b3066e189c02d868b0df62dbc22a86d504021e0c27e80ff0a5632e44e888d712221d64364807905a2173e45983370df614ac5b7845504021fac339868280b708043f5878311660cdc37986ed0b9e231c5b786fb08aa23d4364805b14960b4c69182550e821d743c787c51cba280c60c8941014a281c09480ff1a721b42503c07b06c6082c7d84a0393ae03fc4e54941866e0c8c7b2827b041523d645983370c4e1bec3768cb88d0706bc40d40338d0600ca463c6270b9e1a04459833713e21bb413e89eb0c1232e437f427d8dd619ec13e468191ea107c5a188c680671bac13e8db10d0200ca463c3371166231c376894091eb0cdc45988c70dda23d44a0c5d90df523d61be88e4918f1bb42e78337116630644eb891f11ce1b243c18a4b064b0804459833716de1bec295832521491f2e6b5881a864b115410087eb066e0c94339881a8b9f22cc5b788b7001618142e743258b02185c192471d894e28e2371c92311d6281a13ec27d0e511b860da84e684fb0df413e43258fd631942f283248ce7140463481ad1ec90c966288324835f095476181ae8c4f189c16388b3066e042c4ee80ff13a1189e16387ca88db12344a0430f80f604a2163c30f058e29944e342c7861e0b1c3c188b31ece272c2de86e311ea189a187c2c70f0622cc19b830f08da3d9c37085bd0e3911b61638783061e2a74165846d0b7a1714339446d953a0cdc371902c861f0cdc186830f14960b4c31381c1019a25b42db859f15a6231a163c46d0f0622cc19b82cb134a280c16988a7019a25ec163896494071e0c4598337135231bc50148c7948200745564627866e0b4c52582cb114e31b47ce446d8fd622cc50583650c0a3ec4118846d0c4e161400585bd0cda31ec2ff838508b21aaa313c46d0d1622cc5b587eb06ca2be409e8a0b08aa181468982010f06016c525875d0382217c31385dd1ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29644a98a6504d10266100809915fe255a04cc0950126026410e893a8133080418081f1040a088404c895a84431b24100800d00aa01dc02b807500a601cc512830306961b444a981c1110e2b941108c89209210c409885790b1e206c266894284431b4444388b315ca1b2403b807500e6015c02980550c0a14f437c832905da03744a18643209215e46b284c7204502663608095012e0d3c3848605013208344a940998d82026210ec35f0f4e0e42100c1f117160ff425f41f183e208744ab41f1801a015402b807300ea01dc0298201209207c40e0805500ee015c03a805300e6289404a809719861ed44378a5912a603043038696840307c40e0800d043a255c1108953018208046614221843a17244ab421d864a07c2100d00f1aa507c602a807700ae01d40298073001a28940f889370442256c1088201129508460e68fbf149e330a100c05500ee015c03a805300e60034512821d12ae08844ad830312a616d42cf821d12ae41fc1e4805500ee015c03a805300e60034512821d12ae07c449b822112b60c0c4a9809501222a1c597821103e6104449f8e0112ba2ebc10088868823024404b819708210c0e04a80970c120832110c1f1126e08744ab805500ee015c03a805300e6003451280950122025c11082b312a609a42dc893f060622344388a87165e08440f9848b081e2a5c1f783c90b4218144188696891708744ab81f1126e0884159895300aa01dc02b807500a601cc0068a2504d216e42454303832e2af2110c22112a60ace02a807700ae01d402980731a6e41240e6834a8443015403b805700ea014c039800d144a0884134c07700ea01cc02b805300aa41244a68a4f0ead087652c8953001a07c449b805500ee015c03a805300e62894134886f109e1d5c59e41f1843a255c1598aa5001a256c52c895304d221d43a681f112750ace10e8957001a29641598953127609a443a874d06be3f22159c34f060509a634580c11aa5087602a805700e601d403b80530a02412400684d112b608741348a25157a22644438891065229bc3a682e5017e135c49d8fc9128623a4159450189a2256c10e80bf04d2015403b805700ea014c039800d144a02440498501157a0884447895315b6289c08480dd125d140604a80970b6a254c304894889af02440498301157a2b7c49744d1843a02fc134805500ee015c03a805300e600345128091012613448248579157a223c4488adb0e9a0424497894309ae0b94180893b1f920da441790d289af0ca41a7901b1275134605f809101261b5c446888f165e2b6c084892f01ba01642d0859d079216e454b42b386d2434a134c6cd00aa01dc02b807500a601cc0068a25043a065c49f826912b60acc82485790da2221c0cb893f0d92250c79b894705bb12cc40d42b3816216e406e8abf0f3d09a60cb893f001a09a44a18f371e0e251c29281311a4e16e4609822112a509a636680b0843b003410e895b05d60ca41a782dd1275087602a807700ae01d40298073144a1b4444388b305d60ca45c286f91832252c3028c8912a504c6005853c801b0874098800d1536255c048809704d22af44468871165e0acc1f7840f07f624fa159cc7b0b560acc4a9426992ae09a4245c197127d09a605883fb118a1d2a006c21d04d2255c006894b0442254c31683e799120c960e0834a8443025404b834b0da20704446864f0b3900361348957001a256c04a80970da22234438822112aa254a110c09504d2255c048821d044109a6006895b14b2254c49d832503e30cc480d4131801a256c04a807700ea01cc02b8053012e01540f889530262412430c869d001a256c49b820110d9083648d86d0826307c44a98131126e00344ad821d012a025c2ce860500b621b434e41f1826207c4647894a83e324dc006895b03e207cc10682010f6508360e68095012208320f8c21d164504c649b821d040a01dc03a807300ae014c02a81c1111604c482481ef03e206dc037826907ce254c33683850b610f9e006895b043a025404b861906960f9c4ab4131838200344ad8937012a024c098893b06820d2c1c989570c4e1fda1dbc62d076e34fa098c205111624dc10e8131091634fc4a9448b926e08144458131038200344ad821d012a025c1a58957142e1a8c30283e78b5a196434c862710d904c60e08599001a256c10e83b70696255c10283e70dda135c09843e789161bac26b8732876f19b45fd85ff08b639d463d434b8da21fa4661400d8696252c10e83b7040a08741a5894b001a255c364863520321b9c49b88a1111613f42fe90d30cda01e21dbc6350b3640643738fbb11050d2e3f7834a864b087404a80910ff21fec3da887106490d2e386893b0b0a081449b880b21010c966a98a8104210886368888d150e08440f98b22843b015402b807300ea01dc029821d2092025404980970442255c2de8953064a1fbc4ad8619154a042c49d87330d3a21d43a6836907210c96102822112ae16f44a9805500ae01cc03a807700a60874824893721021ecc3da878310de229c4ad87a10dce025404b8d530d3a196430285fd0e0e0ba612f8b1e856719646a942218da22234543805500ae01cc03a807700a6087482486cd040a025404890810422330c0f981c104420acc55e888d110a2cbc5318a15064a254c2ed834b05d60ca4174434b9716) (ReplayFast.packedGroup 6 0x3dca3bdc0351b391d960068035213d1d860068fb48ebb00d40069024853f00d4006829e8eb700d47ea4759801a00d476c4533801a14ca156c03505591d56006803519a11d2e006803517011d16006803516c51d0e00680351e091d0601a800d18a10946006803504a11cfe01a8ca08e7300d40068a508e6b003474546c7801a00d43634731801a3a0a08fc035001a047a397c035001a3132352c03518d11a8e0068da88d3300d46404689806a003450d4683806a003450c4677806a2ee2339c00d1779195e01a800d1b2d193e01a8cca8c9300d4638463b801a351a319c00d006a31522ebc03519a5173e01a800d1a2117260068d048b8700d4006877a8b7b00d439f45b1806a1cd22ccc0350e71158601a87308a6300d40068a048a1700d400687648a03003401a876089af00d4006874289a300d4006875a810300d40068080898f00343a044bf801a1d7202fc00d00bd122e006875888cf0034511445d801a1d52218c035001a2d8214bcdc7052d106600586f6852f27944e7907d21b2164a142c5bf1d79083640e802c836f1a9414b40d38aae034a0bcc5c70f6d034e0dd83fb01223cdc5048acf01a61afc23580f71b6205e410685b3036e15c42ba8f410952347c6ed420d837603dc0bc8089011615c42ba84a9095a347c3448b0d0e1a299c6cf41bb9e0e0fec046855709d62b3c7398db6811b3cdc7838301041a06ec0468d1f09520a14567856d01c6119c0398419064b3f9c36842859e6e0fec34784190da202764428a63142a24c2046cf3703760fec7838301041a02342a285550d1e004c20c83fb060203bc0d2809c83bb1964592409d964a19642d989251dc20a12046c3fb1e0e0c0410681a501de034c2758acf064a11ac17281dd1be616cc0468d9f1d920272192c0d3064910be06c8fdb022902ae00680350fd61b24507876b06e62f6c6c2884908fe1dec04080ab01521f1440d8bf9064e092c675408d811a3c24742409da0ca0e9200bc34f126a027410786c1002d10664ee89fb07e727444fa89e707bb14944af422186420c9c09d8d0a83770d3c0778301034a06ec3608220864b069418082e505ce07a40f080d91d4e11ac1ee83f309520f1c22e856e85f7003401a85250966186428586f7112e298c3f88b9d085e1432110cb4d0e12083e1d78265013908360d28c4b095a39941d681ff8aaa156400941bb834a03bc18081bb126907c60d28c4a83cb2ebc0cbc05b110d036e5c580da816f19245098058812f15646094095857a170478d409385762c7a01bc7e71bc240dc7534035806a248c01b86d0807314b454840378072221450a8093125600dc72a4093922200d449186c9007200dc049890d1c0a1b4a049c0351246155c50486bf0da200d449186c9007200dc4428a1505f60d74610409187f6171c2a88a088077171c1fd89fc806b00e401a803b14ca245c569890d012223f40498909112a240448884f707ae103440987bb1746296448f409395322404552890514ca2b4c4868917012223f4264891081230d640488c4f1211024657f890514ca245c480880b041d01de2b08fac80eb17340f3834d144d01ce2dc83fb0e9616bc20c859f036e121c23580b680af16fc59f405593ae29644ec40538a5a310a006c00d1266014c44a895680a71b444438885142a024c02a805700e601d403b805301224124512857903e207cc3648e1d1036434c259894281271b444428a1503e207cc36480930dd6065a049c09312a61b444428a1503e207cc3648e1d05ea25741ae8aa28127015402b807300ea01dc029809120921b444428a15111a21c404a8097064a1a7432c86070c32253c4ad86e701261b240f881f3032f38744ae409383e2003449981ff03e61b2455d81f11d721cba048c091127e065c1108953012224fc00689330da222344388d530cb216ec60781e481230034499820d215a24dc0488093128610c449784f9157a033456f4431801a24cc0f881fd082311ac140c3fb05010836302822112a6025404b820c844308844a143e986e62dfa110c00d126617341108abd09ea13e449f892f07f621ca110c1f103e61b244428a151c3a003449985cd07d224ec15e8aa9110e22cc537895d21a60884188893f12b613d447480ff017e0ca479f8fcb126e033449743e9910a28540f881f307cf1b245ba42699de611aa0f8c269127e00344998091012e250c27a81f1157a252c4468ecf165e3462159c4a7002509a6159895304d21964192434b8dca219486543258da220246a943038c0e3362159c00d126624a4700895d095a09a432c82b31276067452d42b38d920da47e48c590e3109a60068ead126508862eb84ad17d6107c3f983e9057a19dc009819d1c6236942b9421d8a422a42108c5d303ce0b945988b8a82fb0fa40be8645063d0806071901e83e3024404b83d7100a2af20f7c649187506ee6ad8c4a8133033427b8b0e801b00341008956801b003449d8099126e1b44448874d0656406a006c099126e07c402a807700ae01d40298073001a2894102820112ae08744a98221209208444ad82b3037607ba110c21d12a6026449b820112ae088431f81af12b5088610e895304020f9c4ab421d813224dc100895703e21b0402a807700ae01d40298073001a289413483031486256a100c099126e015403b805700ea014c039800d144a)) (q (ReplayFast.packedGroup 6 0x142448084b30a4a331459b8a6f116629246e285050c0a1bf2284c5b7029a2bac2a78c088a0b259427b89a2883701bc86b43db8026129c2aa8e648037006c7ed43a185aa1f543ee877114fa161c26f430f861e2a6452c8a6502161ccc365809f021611bc399430f87420c3c6a543a18742042c3998cc50c4e1f8c45486cb05ea283c20d809e87432994379810b132e263c52c8d590c320c3c66f810b0e661b2c723841b15090c3e5698916861b00a401284de860f20041ed422d845a004a108c78b0a61069e1088bb107c6347a0a6c14d107a3cb450b40558d762142021cccd101500564768ad3002a010c0d3805513221fbc08589bb0e660d94535897d1c3629944dc405580aa1b642e289170712337a02ac6dd060e042c3f786db00aa2964060873306ca245c36686cb141e2dfc45588a9115a22c4427874910e21d345c38ab114ca0c34073830f13be27244c283d702ed0c3e63282a51a620c3c81d89c6861f213c1c484b316ee1e4478881b3028220c2186c96f12d22ddc4b641a78086042c399801506ca2b4c4768a5911ce381c4a8899b137a1fbc06086db13d201544e584b309ee1b6436e8307130e01143c081a70b6e0c3a0d3c4b30af22f3c72087670c2618442a381f708ce173a06bcbad18ee22ac454879110b212cc28484d31391010e085873307421b6200ac8ed15a6245c085873314b2157438680d70182015400a8aa5034e1b741868a65132e25b44dc88df0d96260c1b989c71e963a4c0228043019a14141f780e301ce210c27683cb07a6151438f88ab0a1a1f640e487048a0b0bdc3bf81048087042c39984eb09de151407187e50e3d005655285850216035c02a8a590e1a030439980431396272400a85790e8e1b741b9830d1f3a16444258a630a0a1c7a3a3c10b0e8d010e08580d700aa1c34399891714b212cc3fe896f12e2010c2bc86070d9631fa3fec10b01ae01542598a590e1a1ff44de899113762a644be8b5f19691ff608580d700aa296438687330db21b2c49c8585133228a45e7455d922e25942ae86db1072211c4c7455d8aba1ff448f45cf8b9e14c42a48e3e88af148c1e9849b084e115a3fec7ef13562964060810b00aa245c4b288cf135a268c39985850c0e15e46cd89a5211613dc3fe884b0186032c42b84d3147a10ac2138237046620c22aec10b00aa245c4b28a59135a268c4c7891b1356247c30385790aba2692491c8230faa317248fcc6f0db11576259855c9237263c42389648a0b215c3b8850509a523b656988ec8a1b22a43ff88ab104e149c26d81390a192436486819291db23b448bca59117d23b64ba89171362042c6da89c1139e27ec53290d913ca23bc48d899f14b229ac4f9898b123e01540bbc4f7096601143c086cb125223b449185491ebe063c0748177116123b636585470cc2126462388ed0b122292494c66303ee2dfa491c4b30a62140428587c1145e29142bd85d707e2030c421491f821627ec3658a6514b207ec827491b92ea0b2c58c89179532270453289e5139e262c2648aa5133d244639f8592921b13443cc482180be2082421c4f717da1372145c28b212d20f60a686ef18e91e7606380cf106112962de8eea889f39b43468b7086d70d3c06f870e85430fe4252842085370a6c4ee890113b22af4448874d06da1b244428a6304e62aca14dc90113b22af444388b31bd22774448874d110a298c4468b2f11b624342a58755108620f414d836b0f3a28bc1508a3b0722017c32c81930a5a335c37b89b7089e3522486c90113b22af44ee888514c61b2458149098b7e19c402b8ec4920f236c38487a10c0a27545d08be116ee1f8432e849d103e0cbc69d49018216015648080550e8f1b2c39940558e8e015453289d30c32181c4ed88958f4227523a3c8950e661a2c46e8981154a269c1538af11cfa03043f789da80ab241c5528054853b198c14e405580aa276c4ca89010e6622544c08a6513a61a2c30c8f670e8e027a02ac907065222544c08a6513a61b3402a834f0e1a26544ea81cd17d21d5a483c329120e1ccc62d89a7112a260453289d30d9a015452c82a7071a1fe43fd87d910e231044ca87ef13aa03048044907934e1ccc4ed8c5b112a260453289d314b2275c033c61900cd1f2e36587ca920b198429842c385862a24027490194b2275a3e1c1f30cb239ba2e8c6cb0f850b0e2e882c28f631b9465787b11d223c8439548fd8336394c08943b78b6a0eda2d3ccc70b4e17fa47ac31f0e21236632287108fe708d411987f29003017c400485f902a1172314c4bf10be18a2463c1f316e90bf607182fc918b19c473748a78ee6122a450c741064d22660718bda91073f444d04879864e092c19140878182021a43ac2530b9305242e44087810e27aa439c6170c2a1172437cfdb09d920de455876a9063158422e430f94b2278209ec50108b90036006813c806b00d4006830e8dc70034371482f801a2fda221c035001a110a409c00d1f11202e01a800d1af1202601a800d120d201601a800d162917d600680350be91fce00680351d2d0f3e0068035079d1fa600680351e691f2e006803516911f0e01a800d172d0cbe006832e8f83003450e41c9801a00d40e44395801a00d41ca4021806a003401047b7801a00d46d547a7806a0034684414f806a00340a7449f806a003424f4789801a) (ReplayFast.packedGroup 6 0x8344ec86c911b606340d180d3017e0bac0f48071088a1724061803483af083413e89d50c121a2c09489d31202276446d81d70da214f46d68887111e12c44598adb0df235dc1948b470d8a042417f8301130202c4173818d0346034c05f84cf05d617240f48fae81a725ac48080d313b10b9e345812913a624044ec820d0da2223c56d827d13aa182444388b30df20ca4084830105fe2d1c4468a870a7a148417382eb076619643908afd19b10ece4b583b3073611b41578f90876738c41d58e8106fa1c9475d42e792d607a40f082e708da38c41d983aa88db260414c8ea9125a39ac4db43b386fa004c1ff8ef685cf1c8c76e4109968e0b9408481e7034a32ea084c901016225ac4ec82e505ce079c05f898119760634069c109008a034c4db41d792022764368888712022764106827d13aa1b4430486c91166206c37c86f71aee075a0d3c2ff034d075e4428a15041a075c29689c483af14840a481291202276416586c911b6172422e8467097e133432487a5077a034c0d581d712d626dc17a82d709321d0a094c20d025209f44ea412992022764368888711662b9460c8dc704a604a2106c90113b2276c38689d50a1a274c10683b313ba27142368587136e2b545bb45879202034c4ec43b393b61c344ea850d13a60834303857912022764364865b0b8a2af45db8887110a2b9442c8a6316fa134c2f88d89173a0c7422583b3085a09ec40b8676841b276c2db870d13aa14344e9857912020d3c4eb8b4d1a7a1b0417282ff1302161c05881c513ae2d3474a890113b21b2446d8e61157a221c446888515ca2cbc50a8e1d04120a144e289b70c921f841eb820c8b0f24044ec8587169916de4ed850d0382274c38689d5120227642db89d7172a171623689c48b6f070438689d50a1a274c2bc890113b22d3469e8587850a271405889b7119a2af2286c90113b2290c3608e950b0e07a40f7806d1d4e14322c3c34f1202276417283010a1b27144b5822f110a018a0f7c071163e07ba117ca1514c624044ec86c91b0a08ba282c4c70f31008e1eb86190046165a24bcccd0a0911465e286fa85570af468e41d381d214020b2cda10a1504a64598ae50c3224044ec86c911b629ec2bc8451103635942e4402f871213dc443805b13b600bc1ae8c5b1d422772017c32b1202276427b88910e9a0e3c443878305a604fc0178d43071a023c5bc87eb11b60c8479181ad02ca02941388a4d02521e343c787a3098e13440e984970cba0c0a103c2770ea900be195890113b21b24286835f09ee221c442889103261e0c50a874d16f20b4c5ba8b87011e0e340178207014603ec155455d835e276a286c90113b21b445bd8890855703b415587d10ef913de48086d113b111d67838c12807324044ec8bc5007111b648089d909ea13e44db81bb12d50b362c587708047186448089d915ca22cc6b28a6f0382236c27a8de50df20f5c0088b710652094c26c86cf017e0b342be857b132a1e2434482ed0046030c4d3830112d51136198890113b2008c55041858b7211b46938a3f030a0e4e52a83fb08d613ca059c2ff01650d9e33686ae860f19646098e3f0a8a3002004c63f1a6e16d40f48a5e800300240008306868b29743524283850614a429288d708cd0a0e46d89c504ff14b4233419391221d344428a1506ce42e41c7406580ca122a0b4c4a709563f3468f8a8302f6068c1788fea828713d4302862f0c7e27544e985791b99008e36882a711221d3459d82a70da222443a68143111a21c41f48a8700460a0c6ab8ccf1742119c37a8797072605a40c98345103e19dc23a827f15290d1615386d111221d34446887102860a0c7c185d9164a32fc1ae88e482870d140a142838da2223443883e9054e2a1c011836705050fa630f844c8047008c013821285070a0c1ae86d1110e22cc1f489c509ee1416280876089ef198432e8cbf11ca17621f4c6d1111a21c444388b307d22f84310860908ba176428088f911ca32fa1f4c68d08ee1be4280834308b90ef60d2831286d7221c05686c7132908be4b583730457135440540b383ce3354747859f0c0a11a436186c117163cfc1ef8db9077a0eec059804f1b7a08ac117851d06d616ac0f982bd0ca6196433d8d0109ee0fa44fd44f787d232fc29e89f886db02043e9430f861630ca161c4ad189607ee80e8b1e8243221450a8a63110e38740fa80aa82032664066896e81830c3c5528a59061e042c399810112022bac53581fb018204844558a0e8243038c08590e30e6504061878ad314b222fc161810b0e66157444e889f1146209c3da88710e9a04044b68a6b13c226a44dc852509660c344c1804515ea2e8c0d581210041040629284b314b22b4c08089a3135a14145ef410195a62964187810b0e6612cc2928a6b061a13dc4b389bd12fa18641538ba117c2328c331866102020f6424e881d103e1404233836d1cd10406153852509660c3426c84df16ce030c08086b70bae0e4433b82fa89ef14942598a5907ae143426c84f712e115762928a5905863fc2286c3d70a4a12cc52c830f02161ccc5ef86191c9213dc6e28b671186227444f889714d6213c413887114c6258426f89131e063d7c7978ba1093611dc280853108ba03142eb450981460bda161c30f15a616dc3798a5905862f4454f8cc903d22a24085873308d6))) (q (q (ReplayFast.packedGroup 6 0xd4415b896b0756018c1ae8ae7110904e609c860504f6276c06989d7120227640568659006a26541c486c9110e2234442829515ca21c453181a3117201644ea89d30eae2e746c48cf50d2a375c0ba827506da060214ac60504f6276c06989d7015a1964446888510e2298c14a8573092a1a4a14ac0d313ae24044ec86c90a822c7c45c90b313aa0d746c4427b81a6275c0568659006a265448089d90a7a1b44443888d110a22cc4388a630daa1be41a4827a81a702b4069869f041a276c14a8521064a15cc0ce8c12864b02b42a2832513ba19e420f4325815a19644808b2513b1083634f86a10c8a2a2c18f854103460eac1068572852b034c30289010a7a2762069c29513b600d44ca81971202276406989b7095a2ebc55e89dd1eb2271427c896a852b24044ec8035132a034c4db84ad052a1c44696832912d60bbe16789c4852b034c4db84ad163e0aec094c5bf0d69034e056866d13aa304c0ce812901a6276c4e98035132a0a54173c94511e90a5648089d90d92236c2908b1f138a091427a83d7157a221c5728a6f038e1f843a541fb984a23d2069c9d3015a19b406989d4825304a40fd89da841b0a540ff41fb806a2654200890113b216d404a8d370b3607044e286d3110e1e0c16883290e220b6c5a04129815a24044ec8035132a19c40f289dc815b04a44ed80ad006a265402d8887120227645d78bc313b9050e2da8e58825302b409489d702860b9c0fd820d0ad21a9c1d541fb85ce04a44eb81fb0e222a2c0d1857685cf04a44eb831f0a7e12ac32286b1074615da0a1c143063e14fc25586450ae60e8c35841438286083454586a7182908362558e5911ea1aa47d4414383f61c447f08a8a8253050c106812913b602b44ee8e950e5108364ea8901041a27620a1c1290e1a276a094c90113b200d446d812902862772094c12900671bac019427b9202276436488db1c4e28ec3dc82e716161a52094c90113b21a2c01a89950d92236c4ea8609025204e41e68887111a2214459885910e2298c36a8c1914f636245ce8349050e09ec3dc82e788ce19dc66c42878be217cc2bf844908f2217c21641299202276401a899502522772117c465159908365d78a6918f106662a08b1f0a7e0d440cc40ad86ba00d44ca890113b21b2410689dd015a276c02d87e3115208464248d851015075e46d814386d604e64808baf13b102b610689dd015a0d7409c814313ae1ac40fd8a8b1fc215140eb4143827208344ee835d028624044ec8211110a2eba108c90113b208443648a63142a362438d89d50a8a1b9c1178b1f04c239d4498422f8e2215cc0d188b8842324044ec86c900da14fc38888b913aa42dc6c44143863e0e6429f8576827308344ee835d1202276401a89950d9208bc0a18329063e12ac4eb8777175e221c44287eb14c628545fc8849199a2ae480f81390422342a0a1c2e7050e050c4eb42e78a7e11943884143938a00d44ca890113b212b44db814309ea39643888521157a221c5728a6f1202276427a85b50b82274c4c081cd19810a1e34582c11202276436486d1110a285417a81f30b5a105c2d9422f9202276436484a70942275c18f822e841b083412dc6e51afd083648089d9006a26544ed81298d02221c27b40ad9202276401a8995050e04a4106837f083e004c25389d71776276c05690ae841b04a41ae890113b200d436489dd04b60b9c4eb82ef1242362446e820d11550bbe4ee890113b204a417389d7092a0a641ae8035132a236c4ed86c9175e221c446888511661e0c4388a63142a1b5460e869d1bc62ae4424861f02790b9e01a899512020b9c4ec425b825212541cb890113b200d44ca825b05cf1aa43538e590ab9096e4e98299120227644eb8baf111a21c434e869b0c0a18641e689db0dce1c442fe825b163d08be5d7888514c6362444a420d9dca1d2458b41d79202373c4ec412982520a1c0ff4129873e15d2084c197157900d6094803513ae04244ee820d1202276413e8671036a2d1c09f81d7056a107c7c8839b072e0e7c172857316421484737813083af00d44eb810913ba06d409f827d13aa19c410686b30b7e16d44db89d301a715e4069413f894e12ac0098d1f15ae0df415a8f7a825304244ee803513ae0af433881b50b82305c359871d1f99034e48089d90da2221c57289d3171222cc46d89d5001610645c280d31b8d042648089d91a0637f40844111857a0bfc1d34109806a275c106890113b22ebc44388851166042408881c3045d04461948d1f0df212ac30286b08213042401a89d7057a04a402882b5057624044ec8baf110a129c255801300e20674088822e821300d44eb82b503fe04a44db82bd13020a6448089d9041a2ebc4478adb111a2a1c08483890d92236c732896b09f624b40228c9103e607dc40582ef020e2b74737818d027e274c2b98195039614843cb853d0c46119a094c03519ae275a084c90113b21b241bd871b02e60c92069cb7110e900d648089d9041a00d44ee8baf110a2854531888711661b2446d83731572212424b89c4806b083413e89d50c121a2c09489d31202276416583890d92075c2c08b470da214f44438885111e22cc50a8adb0df235dc194814902120bfc1808981016200d465282e70382075417587a5017e1e6c06983b3a172065201ac901016225ac0a48329168e) (ReplayFast.packedGroup 6 0x19e62c2868b1452186433c4621916616141fb868b0c4100361fb898f119606ac38985dd051a19ac4cf800d10cd1a061fb898f111a21c45f082a7150e221c4598ae50b0a232c2c885970426338c202828d2142267a33cc99f051b19ec76d828d11c90be607180f305f239cc58e46458b720fec70b889a8c4f1b9402143f787ee18e44438885142a189c1ae8dca8c4f06ac45b83430d920bd40f988c519c6394440d43f793360d0c1fb86270da10fde2ab837f1cbe19144c88b2d09460fdc7328e89219d19164cd83430c8a19de27a89928c8b09f44cc8343035600d44cf8edf17a518e636883428c4f3a8444388b30d1606ac4cf827d1dbe3d12310cf3b1e29045618583af02b604522f7c5d11699176e3648aae852f177414b45d98966436a01bc5b9006d150e8398d2a89fb13f4378451d89fa150a00cc4fd003104d627e8134887f13f421f40238a3a008a28ac5150045146628c8022825f04bc011412d825a008a095c12b004514ee29d80228aa7154c011454f8a9e008a29cc539004514de29b80228a6b14d4011443b8876008a21ec43d004510de21b80228987130c01144bd897a008a2e8c6e90045173e37780228b9b00741fe8e7e852f161414b45c986f224a21e7cc05079d171629287d6806f29fc01b406d80da284a2dbceaf06d9162e7fa83248b0f107c75d42c789ea0b1a244c5cd2111115e3058456804b00943ce41c983121222013c027039100a601487a68aeb009c3c442a18b7e0a822b4c6cb1c3910e6375843889cb1afc272424188b6090220ec5b90839157657d83988a9718e4858451f8ab2300228bc86b06f5104e789838a87770eec209450d8a2e008a27bc51f004513be7ed84ee802b00543d844cf802a1b8a253c0151a690b8e00a82e285c3005417040b1802a02c2249c015217911e600a90b488db0054846444d802a41d2215c01510f5109e00a8f20882f00547cd43e9802a3cc21e6c0151ae90eae00a8f2a8437005410d439f802a2d6a18cc01506310e6e00a8988873300544754397802a26ba1c5c01513d50c5600a8314862f005418b437b802a27c21b6c01513ed0dae00a89be86b300544e64343802a26721a0c01512e50c9600a89e285df00542ed422984520c2c02740b5816a1b12163c3d717650a6e3758042851b1bac376828c833312cc5d9410b883e3ba2060c4d710d101de5e180770cf2004a033c4f909b2136c06587a6802b019c5528747002a03040858a5900ce2a647a44035833200d20d5c6ed004505362f887f30bdd03ee3fc88ab02820e4455c8f5f1219019e00a80c100ce03ec535899281f7019c00a80c111ae269407d835912d103ee00a810b0e660b1c3fb87e306620d941c78bdb01f6053a033c015018226944bf80671326042c39982c70fee351452c89ca80cf0054060897f134a0cc4085873306ca235c1658ad3136a2bfc4b4804514b2272c03382a720f228844e3838d0ff21fdc3fd87b5116621c45d18a9118320fa40d589c903aa05343d280230a5612fa14ac05b0fc50a0e3bc8d6884f71244243856e84eb1ccc4fc42478856109c418421d86ca1a641c58467048e0c82003c6c9157202ac00385c283bb1aec2c589fe83af0fdc0094199995e107a01ac6e5195e00d20c9c4d1107d06061fd89308273185c19c8dde81a71ce450740439596107c33c8c92806b1cac1bf8785002500be6e88c78804700d44d380d3120227644e28035134e008c4c0802f0da222443a6888d10e2221c5728043089a34ec38989db06523a54580890713a5010e48089d9006a269c01786d111221d344428a63054e1b244ee8c5b008609cc1c840ad83822e4a011c0ad012226dc09c89db0046274c5d885bb215a11a409983e4804700bc48089d9138a1b4c4438ae5004504e648089d9138a02b404889b709ea04e44e983d70302148458f853f176a078c2588a35031b3bb42754181938a00bc48089d90da6221c5728b771bd6275209cc02f120227644e280ad012226dc369888514c61a2c0f385bb160240644ee83cd141d00e625690e8805f275c48089d9006a269c364802f132a04e455e888514c628540c083690072276c5a686e7141e275433381879092202a01cc035134e24044ec86c9138a275c017899502722af444388b3110a298c448874d03020da46f4818d06862ae4582871311b60a6c01c845d08ce20ec3e6854b00f6061a0c6c38f0df20e3437d8dc905061a620c0c90113b200d44d389c502722af44428a15110e1fac45986c911b627746d389db1bd200e4198835f170e344c191819308ba02a480a4139920227644e28035134e13d44db84ad09ee221c459813913b606044ee821d1be106064e2890113b213d44db8035134e13dc4428a6306d228ec32c8cd6827313dc4428a15015a369c5a689dd11322ad2081c4ad121100be01a802f134d034e0178994815b155c2a289dd006a269c48089d90d922eaa031c34119e2174201ac90113b2018c4ee80ad006a15140ee40638aae00d603189dd1202276401a8995194a3a542ae406381a600d403189db13ae24040eb89d880c704e448089d9006a26540c081a512d6018c388832905dd018e48089d9006a26540c081a512d6063429089c50926018c27c888f14e62b6c2588d0d02050606069890113b200d436488dd1202276405686590d9215c458f8199138a)) (q (ReplayFast.packedGroup 6 0x50e1ae83730d7209d2091c79111561af43e486130c220e643028123064e0c8409d8125065211745c780d304e9048e12a862704e903f6379803102be1a2c1ac838b073218142c2831108b609d41f484b306e6050c07e8341034a0934091845508a6099c2f282558f2222ac12a426786e612cc1cc8f77064e049c0928a0f115622a4413874919363ef426f82f70b620a0a126c605048a095c1268b1f064207ec3f585451c7903f6018831104ea0dcc1f4860502be1bcc22d85850d160d641c5839901fa048c1228257049a2c7c1908c3b0fda0d0c3ec8b6881fb1814018815f02860c4413a837306b2116c25983e908aa114c50788ab104e1d2426f84d901fa0bda0a1c659028509562f08a0e824712cc2878527024608543f68833064e179c288415f80620d641c583990c0a0c4c148837b06da18343058a4306221afc36085d104ea0fa4043837302be30ec1a78521163e14fc2a0821503d23ca445582e50e3e0c042a28fd31b723dbc276415f80620c4c148836d062209d41b983591486174425983e907160dec305860d07320d0c12a87d502bd098e2c0802484ab1cec3b8857f0b021794450415f86e6182c3068605192e14ec0af83290e22148410a88ab18f108562598c9b0f2216042f285e30e821f1a0afc4b305a6031c03e8c9b0b6e1e4203ec7ed11561882018c35907160e64302839706be01f41a1832b042a0c4c148837b06da1834305825502be09d40438d8916fe22ac3ec8c9b192e00c43ae425587d2057e372815f06962b8403782670b420b6c1f2421580fa0d0c1cb835f0c0a0954226836d0b0a016c3fb82630ce216d44628bd721321ab466482150525098e1b68397073209d41f482510fb2018a12ac60504aa174429b870684ab098c102835909660e5c03e834306560d7c1c58399179a09d41f4830710361dc43c8876711521f543f682d10642095412486110c410c1e1cb807d06860cac1af838b094e179469b8321038230a43f6426386b212cc1cb807d06860cac1af838b0c0a04a469b829303820fa416887d50e76428c3b8412987360d64259839706560c942538a11179a0fa203ec39706be0d641c583990c0a106c2268325094e0c4c6d385ef169a1844309827507d212cc360879110361dc43f688ab0fc6212c411862106521c442908b1f00fa40bc0f983070382098c523836b095a04a2183c6c109660bac17280bf0632137c1838b3308d901f61ac82b903c601f41758479174918861918321024a048c2f0823508ba1c7c2a385008837181420d8c89072e0d7c1ac838b0c0a0a441bd836d0c1a182c580827507d2362445588b10e92326c3a690ad072e0d7c1cc839b054e3704310441b872e0d7c1ac838b073218140f381e90736106c148837b06da183430582a702be09d41f480871b122dfc45588b103ea1d2464d874d0c432f6c449814107220cbc22e87970ac2039c73c441b83ce07843108b8b08d6106c1b58639850a1b12315c54f09d918862da85cc8837100430281e70b6a173420d45b78b02158220dcad10b6a106c1f243bf8b6a1b8216dc3bf179108a62da82db0b35021615e8229010916362dd90408ab712f4362453b8c1a182c22e450f80be21843154477819a32543828a7908ba163432484dc88b7174438487070a760c7a20ac5151ec6008a204c2d30685100e1908327065e049429843c38a4a146a1cec9cb18322722189c38b06f6181c19242c98b6e25d2148c38b0c120dea0abc00d05220fdc12d899b068625e436888910e9a267c709898e801b0c4c148800d003a1b946108ee10592055a189c29107ee096c4cd800d0cb21a1c33d8685083e26641fe83130dca1cac0ac8c3e8627263c4bc82a70686267c72786d0852300341fe82910b5e0d0c0f986d107ee263c1a186c9110a28545ba429184b60a4433d85bb132e266c1a1868d0da10a4612d899b07ee263c1a186c911960a4420a841f17761b44398899e85230ff4006425b801a19c412d85c10a05096e338800d003a096c2da850f2131055e36283c30b650036006899b0ce20fdc0ab825b118a2f0c6bf82910702147c007425b916e0fdc4c783430da2221c459825b179a267a12dc00b1bb9055e006899b116e0fdc4c78343179a267c0ab800b17c637720abc67120e6107c7c88db71c7213b2006c00d132e096c2dd81570cf6042e08585431dca07f452941578c72221c459868b07ee055c4cf8f3b20f5042e65b810a82af0fdc006899704b61b942dd8ae117ea2c4c6d2805902ae0c4a12dc25b0c0a0fdc1a1800d132e263c0d586d1110e22cc1ce8993069629244cf434b8b720d2a1cec25b0c0a00344cb839d0dca21da1cec34307ee263c4bc86d111221d3412d8605001a265c34581ab133e39c4375867b01c217f4445839d087e116c2d0439d8ab63acc1ae8f3b18ad096e1a186d1117600344cb83f7131e25e415383430da2096c7ef899e84b722443a6888d10e21b945708329115d00361a183f7131e19e41ce86d1110e223457288b310e22a1c3108979200e2f8432c84770d02072c006825b1196327c4cf400d88ee25e420184091f4235cc006462186860e742ab80910cee26421cec34307ee2af44468871110e19e41ce85570d1a401c32c8bbb0c42267a346c5571332221c57285850d16024470c439d86860fdc4c78abd110e22cc146839d133d) (q (ReplayFast.packedGroup 6 0x233c0c385e10966152416386cf0a0213fc43c845c830f1b240c3418f86ca1b242cb818f1bee18d437381b98cb217ec2fe8f2d1a2a09740dc8191963e349444d8ba705be07aa0c7c18f0d9237da0c7c1910d92176c2ef89b90da622145318a15031e182c581418f8322176c2ef89b909121b4c448874d110a2854531888711be198c33086c90bce001c603818e8bbf1b444428a630bbe22145318a151091182e0b98bda8c0733dc05545e78eaa2c0a2f0c4b307b236322efc6610cc6142c3d686590d921b444438885142a202c25985b68bb7271c4da88d70cc21b44443888d110a22445978a63142a1d34498884907de122400384fb1cce063a2dbc2f510362c44420820505dd06462cb85dd03221b244de89cb09ea2af44428a6315722eb450a85db17b616dc0b980c08b6f1b2460f40c1818219a22cbc59713de26ec4f4841313923d741c586c9104a22145318ab913563c0c38c88910e9a285444388e3109214c42db800707a6063e197818e8b6f1b2455c8f03101614c42598c070d9e1dea2cbc5970b6e177c2f389c304ea2744369888d10e234c44d988910e9a221450a88870f0623cc66285f50bc226322fac6c916ea0a9c6678d3b03ee0e4424c832f217214c22f0c2750d9217840e081e716f226822f3c5df138609d42cb85b713a21b4c448874d110a28544468b2f150e196432e865f04ea1b244d98cc516ea2e1c0f985b31dca0fbc4c682a71a76350c0fa839102820cb485c8765000a14c22f2c5d10a6e1c3a2efc6cb0b2e16dc32d85df072e2eb41b288ab115a1f643a4887100622e841cd85e10382079c5bc83428bc71744212816c8bc316ec17e8cc920b1177e2ef90b719fd177e32d85df134a337436945df8cb6177c6be86d28bbf42dc7dc45b786f625444fa89ad137a272c0c884f50b6e374438c45b7937a199c332837b139613d455e8887111a22145978a63142a19644d6837b05ea212449881f3000e0fbc772849f1a0d165e2cb85b7006209d41ac846d064a021c4818b571095172e2e8816c8b6f1b24368888715ca41a44428a63110e2b9467f865b1b123d845bb8fb88b2f0dec4a889f5135a239c4de89cb0322278436984f50bb60f5c2bc8887110a2b943f58a630b2e1f845d686130bc2199c2db84b310121b3c22e45b7901605c4193416d8a9e14dc25e8514815302a40b685f48b2f42144e5458d8fd63a7a2bac1251dfd0d861b087948acb16f43b6454d8ea627a20c9c1930a99150621a85fa8a3b264427d896283230d944fa418f871a0e3c0c781908a1f10fc30144ef8d4a142a0c8c191053d10c61ac84b30bba00c41cc876f0f2238fc42e883306ee17c40a6852708610c2638983e91c8109568328f4283bf0fec33a85bf095a140c838892502961084277804c82532c7c32381291a6e16d42c68ad103be09541dd8e7e82531c4c1f4853706b212cc58f86470bba00c419284a70ee2212c094834306aa1c2415cca1f050a0daa094c3590966177425387710faa1e4442d832500620e641848c97025219646098163029904a632386ad1cb20ae409443098b820c241cd443b83d209ae2d08dbd05d505462e887070e1609ac28a85191466054220ac43b0a29060e2dc83fb1cfd02ee17286c30d822e2c2d0841507be3cb2011c6c1004614540c180ba89db08dc193416f8a4a2aaa08ac5c1057a069415588811b8605bc60981590ab20452261c05b1cad12a60258e3518710c7e15b8e9d1a5a12a418f4227996e16b40fe848e83b7076c0fe8226891f07fc24744a38a8a123e235813310dd12263318904856f3f2c38882b7163d11960b885311016049c28385d70f210f1e0ff905e80370f1c00d441b8b1e165c2be82530ae90d4e15e835315150c3e2aa83ff09d213ac0fe846a80c322e4030830f16960ac40ff4307834a193420d865108ca0c1a0adc5d30037012c61c84890236004c00d815b2199123602d8342891303cc61c445b8d0e41ca229c4650581106e15b826b1f950bf61ff848f091a15440f982fd09e50f1e02585d3094630ac61e8c1a877f2cd4261435386a60c3a1a5c4370a29045615e8e65095613b42b88115063e2d42189c3530f3d006e704801a860f2c7c2bb42938a42362c29b42838ab215ba131c7f7071909562da901119110856037806b0a39057e00e83fd08d60f1a0a1c5350a7201c2049c4ad0b96378435a809311e904ee2da84e681fb153c2b840d38afe098a03ec34106b20dac170856480631814018815f01fa11341b683bf071603f41b686150c2e0d641cc827507d20dcc0698525042a22ac03e833b141e1dac55c88730cce152428040d387d209d407e836d089a057c018838b0c0a050c2da84e701a615fc2c085df0bca16d41b98a0f06b20e6430288ab1152209c3f58327064204ec37a859b10e60f242b080a509bd034e0b183990d7a1e443e488ab04aa0dcc19383210276034c439414381fa0db4226803102be1814258854f02861b04141829285b7347c2558e64852716d4568863909ce067407884890b9a0f92141c54f01fa0db4226803102be181429c8fe1095a16d456884e71e5a099e095850c828700c42a784b1028613dc28c8535049b048c27541438a9e12c40a181a30a7215c20a1ce3709d9048e1e08d4081fb00c40af83590716181407e8325094e093422d81430966048a126c62707d1) (ReplayFast.packedGroup 6 0x15e440d8ced0ece221c07181f30da6270c2df83fb159e156445a417782ee18fc2da8ad11652219435f8285030e2af40bfc17f1109061e170833f078e0eec59f417f94c6285450787c305e905de0b081770da1025e0488097025505de345888514c6285450788491b0a19643a28cd702ee26944d484b30ea505de44388850fd6298c50a8a0f0ed62ae47af817717b636142af87450af217ac4e389b9180e100a0bbc2dd0fd62724333850b10360d1428384ec82c317442f78537097a153c0b6824d17ea236205cc82b0faa1f7439d877114fa0c842c0857f09b208cc051c523004900265cc800880e727242bc89c680d312cc730401980d2006405186350dce349c2dc83fb00e619f480c813303020f8c21f8e2c814701a400c808b9a4e16e41fd85af067e4164235826901162cb407b864b00b22c7c0d0827a80d305841cb80190172105c13a83e901461c645bf88ab03e61d24034817681470fec13a83e906f619643318165025607cc14583ab073621345ba80a3054e15143a484f109d603ec23584e501f2022c07b415582aa0b920b0c17f02c226ca0c0c4bd0a9e13aa0bfc01901721b444428a150d922e1c5ba80e303e605de56781650cfe07fa0b2c3fb0b65058608e801882ab078c58f40d7836607e205cc01902aa0e5c1c5827506f6021c19284a701720d0c365836520c6035c2f140b98032055413a8397094e0c94043835906f60e2c0188401059602e4365827482bf12f450440b986ca2eb48318c35115622a4456884f10b221c43f080b90b21055608e89d102aa26cc4f389f513de28c436883030792223424a8871185a40242e3898c82ab27d44f789b30802196432e812b131a279c4fa89ef0af2181c47986c914621b445c983d9111a221443881c502aa2f82095c3fb0255055624e875b103904ae83881ff01210476368888514c628540c040b9947a1a4c1528471035a0742047c57b004900662cb8019030e0dec13a8397171a16ec1cd82a7011e0fa41d5408f8c6a023c79687370dce18041188365065234a2047c6350dce34544938c8d032100660c38275072e0d940c3832506b211b41bd827506d60e5c2cb86e700320d0c19580b9023a04ac102808f05c20c3c1f4815f0d8611ac0d481fd02ca1f5416881c1037e08f458f81550e1d057e19583c71a3619fc2c6415586562fd416081550462097c19080710fda1fac0d087491152346c2b784e31261055630085fd087e19fc1e283c682570d0c19583ab1bf20e6a08ec6e70a6e12f42a78519023a3c8c3f58d1a8173061c1cb801906860cac13a832506b211b41bd836b0732165c302863d117234cc58f839b0172023c170830f0342114c1f4856f148a15140ff857d0af621341378165094a1f5406384088173165c0c38343072e18f458f88b906561b9c25e816d0a9e146420a843d07060474095812d1e4607b43f5829904c500662cb86e70146055417080b90e6e2fcc1ab853f02be0e0c00c415f8aaa19f421984a1184504d6361818c8173028c31e88b9163e0d5c06e81a102c2057c02882ef0b9a044c0bf81350171057e78e8fdd02662e2a0aac187064a0d64236837b06d6165c0aa80a304ea0d641cb83990dce0fa40af870f06520d540c5839b054e224c0bb8fe50fe9062e2598205033100660ec867f03fe004c1e3819b01e611ac00c818a83b315041178b8b0d8a3b5c0cd8282833305dc32c8b7f141e22ac45888270e921e443a684dd0afa15ec1b08509094905de2fe8231198e0c842d987ed0fd60fbc40687f71152102c1c686910e31057e25986e70a422c7c26c874f104615f42bd8a630fe21c6455c8f031ebe19642678261024e2bca0aac5970146061c1ac86e70c7a22e481e8b1f06ae18142598275064a11b41bd836b072e0e641f4815505de0e6c1538af10b9205dc07d86590e92231c2d6415582aa2e2c1fe815f0bf2085c2d9821b03e60bb405f84dd14de1f8c55b41558d8a11ac0fe81d909d206fc17584531d36055414140a38dce14dc25e816d0a9e07ac5638519087a04b445c408f868612cc13a839907d2023c63f84af0d7a1e4c3c8874f0c3a186c2a485470fbe29f4455852708ee0a7c78180fa811f12cc2be857b011e298c50a816515723c0c7af82f711aa028c267408f8af615f425988230fea1f5426e85e1011e00920b2ca63142a2ae47818f5f02ca2ada0c3ccc5030d063e5c589271135061e2cb818f030e27d44d9825d13a2270c36988910e9a13d40cc832918ae26342dd8b8c833318d469285e50a42066212ec597031e061c4fa89c3079234540e089d107a618d42c286d311221d344468a8710e226cc47985dd0de62e9c4c682a718ae084c0a0832d080a18a434e418f998a063a0f5c6e70a6e05b421b8fc6831f061c7ff89e713a227d44e189b3031e1b4c448874d110a28544468871110e29bc27a88f30d922dd40f585e1096617d484786cf11e2408c284857b0e7e12943e08d9283d71b243698885142a2e1c07181b9897a18aa0c7c597030e279c4e889f513861b4c4428a15111a2cbc4438ae5136623cc2ee847d0cb21b245ba8b87183e07cc33587b70b66218c07583ef0bae113a0c3c597031e268c0c38cc50c6a26944d186d3110a298c37381b91475061e4d48cc5134a26b43698885142a298c44387eb14de28ec33186c90e362ae44d283d709ea))))) (q (q (q (ReplayFast.packedGroup 6 0x22c0bc83410b760e2c13a8399040a0d6459a82e10966033406b892282f3002452181fd03dd05b6004870d002e0d6400b810104ea0e2c253808700620c941bd817906d62ddc522884b0ba205b442b842509a505e60a88091096615141844017802e040601a800881bb0c040cf80dd0235018603085c707f6154c262407f8da2221450a8a6310921b2466688870f0629bc57285470bc20584259821a80f3148428c4061897a29541c98179179603d421e84f68023277c4dd8101002100be25e843d1705005e004802f002e018452186bf13a213e427a89770502270a030c0090e1a005c01789d109f225dc27a89c300c2263400481bb1342279c4fa89ef0c0e3552030c009063e01841834017805e01fc004809b00f2061c0d2801701161b2404f8f4909ea264200bc0170011056e4e584f5137901e603f800914861b0403c8187034a0c2c0fe85770ae207bc242815a83fb002474e8701056d07be004830b034a290c36080790aee15c4036848500b20b042b18f010b42088c71a88bc830f01fc004802f0136022c17040178602005a03fc0090e1a01fc01786c90156061c5d7888514c631e47bf41878d9227844f489871396266c2bc81cd09ea26f41fd81810966048e3b8884b0faa0cf42c940ab801202c4054c301034a005a03fc0090e1a00bc364807b00fe02a42e8407f805e01ec364807f015302a427c84f50966048c3688887110a298c50a88f10155048e4b6803b137102a636490b703f901fe29b816d0a9e06042b68459024501ee4e5851709ea00ec4de407980120d3c706402f8012061c01780791342290c2e889d10966026c4f789f511e61afc36483890116270c6a88abd0afe1604443888d110a29bc3c187eb0ffe21644388b2f142a058403d898d18be02a403f812506e2074480f852301d620c2054c9c313ea23cc21484990cae151423d840f008a25dc0d2848280ff02a41178127046a0dbc193407b90b21fac4e188f3040a16ec77881ef0b7a15842d887af0fa614ec03f874301520bd403d81f880ff01fc214865d093217cc34b8233055107be09980a080f300240c3802f13a2026c0458abd110e01e458f806d03dd02be259812701ce030c057422f8a1614c42cc84670a46339a054c5610a7616c42cc88050a161d0c1998ba9046a0c9c12380a880f3002452185d10966192c0f48c3b0a422452017c009030e290c2e886bf01361b24045802f045e2af4443888514c628540fe876b0966151c2a4881b199a142c3d6807881af0dcc50a87710ad20bf42bf858103e6035c82c422f939612cc4de89e911ce1b2455e8d51110e2234442857f0b021ffc5978a63142a08bc2b4898703e616ec7678ef101af33cc1fe80a104de1292017c1870012026c0458a430ba21b24126802f01ae12cc55e8a6903f900be017899881af061c004809b0116290c2e885850d92035c55e888514c61dac2a38549199a142c12e8abd110a2854531888d165e221c3648c790ad2048449889bb204606cc02283ef0b060ed4206425d98f22612126c0091486174435f809b0d92272c4f4899b137a12cc06b89870da6221c44688850ffe206c5978a63142a08be1b982d917b6038c2b481f703e62a4c38f86590bd216cc28983ef024a049c24f85c281af32a4004407980f2035c2b44187845e061a11ec96312f223444c8422f8e1a002210bc101211e26ea0f6c1490a65061e0c389e713ea27bc30389d103da268455e888715ca29bc3c18f190eae2e447ff8759131a171c7ec82931d7a1c2a0f6c1ed13a1061e55e888514c61ea40c38abd110a298c364821703fa12cc0f14217830e2af44428a1514c6221c42481e311f2085a10dd0230a6214042eb8813059a3bba10bc76b0a8a1b24666850b06e62f6c50787ad01c6196456785b683fb272473d8d88830f1b2447389cb13c227a40fe899b042e12c425984b50a9e28244de8abd07ae221c5728a6f0f06071c3f08cf50c921d2c012818702923da210bce6113c107f64e581ed80d207ae00485d10a6e2bba0f1c6c9157a07664428a63199a285442483731015072681385f081db16c43bc853101da2ea20acd023157a221c3c18a6f0d9217846c38c530af6007e01281dd05a9002600486e5184237b42ab8d7f003e2f340ac8381159e07220c7cded1dc2007421f40e18cf6038485685fd05162f6473583c11e5a063a0e8c5110bda0c9a0dfc66d1cdd034657480d0835b2b940c385790d92071c324881a835315e430981cb0b21061e3f0818683431574465419981d614020c8c3e9082e1c620c6d0531f71062e3f08cf5192e192422e418799ea11720b0c4b30a4e3a92065c0cb1041054629b80b9897a00662a78150801300640c380b9082e09d41f48019071605841ac863f02521c1c2e884b30e220ca41cb83991a6e00240e0834305a21f5439d87f10ee215d45fc83210b0215fc09382330bda20142a3865682c302e42538275071600c420b8359072e0e641f4801902c212cc40d87710d7a1e443f187d50f92216c0c58b4d06860cac64b8f230aea2da40a681270cca170a0c5c38b06b20c940188285179e0daa05cc0190172061e373862f0cda17f46f782e90f4105de6c28744817333141f4801902c205dc4d989d113de12cc0c589e70c7e34dc2da8ad10012070459483c910ca268435f828516f20cac0c380b88317) (ReplayFast.packedGroup 6 0x694140836b09061514218871f0afe16044548a630fd61ffc22b874103a101b600b8009001a026c1bd831101160d641a080cd00320e6c58f82450012003452187010a421744259839907120dac170807d008a0a4c5ea808f105220b419a81c1165e1e1c2d081050792059c64581950936141202cc009001a290c00a801706861afc04c809500b20a0403640958012069400b800d0136290c188827506e6021c35f871111ea0ca404a84831e0215142d0871f038221f204cc015002e0d0c1bd800d0032002418b809900b2068c004800d14860064381820e81330d641a080cd00320e6c004800d14861744259809b071600c41cc83890e2223d4194844516d21f743ec8a7d15b602541b582e1008a2c3c4158161020a059c0ca83c90f2e168423381c1054608cc3b4409580120d4400685b906250056004800d0c7e024c00c8015010b08a45a08ad0802b002400a81a5001a18fc173401580320c5c00a800d0c7e00241888e9d163e356c15d819d0ad60e9c7668386802b0024006863f11ea12ac38885b51ade1ad40ff83a303f500360428095001a1fbc00a8275010e00640f5838b094e00c4192839906b212cc18487710f2231fc0e485490a8e208c42d83d1046e08d40a680ab099e149c06284da812b00340f587ef010a0e2c2538031064a2d341ac84b30ee2212c15c4085801a07ac00487ef0032005c6d38d3d010a277c4e389e712da13e44c184b311be0dcc55e8887110a3ef40578c6514c628542cc82d90ad213540fb850a810b002400687ef002e34f40f58019010a26144bf89610af212cc27c82f2810b003400b8b4d00121fbc69e8da70d1607ac1c480850a422c7c12280b1157a025425988d7139227444b480df050a33f204acabd110e22144478a6f11e22b6c7938e61139225bc0578066810b003400b80091a7a369c34581eb0fde0e2461d86051516068c04a8abd010a221c44286bb09662b9450a859111ae27244e8896901be08242b4409598960b82042c00d002e002454581370c0a2d343f78d3d03d62af44438ae514de398440d8285139225bc2bd89bb0bc202bc3448cb0801b003400b8085051a0252047c0cd0e0a29d41494085801a005c19283590686129c042801706f600641cd838b0eae212c42b84d3084a023c25985ca811f0064659839a801b0024386800d064a129c0a883590686040413a838b096600641cd8009025207343b8884b0faa291c382836b03e20d02013c579157a221c5728783038e062c40d400d82a20064013808f001a2f344c6408f804e2f344f3400d804e00340478bcd13dd023e06b8bcd13a1003600689a0804f00640138983130a25fc2bc84b31aa225f401680b912c100b627c9022804f009c4cb89df138e237c01680b9137213d46a885810afe0dcc55e8887110a29bc3c180a314c628540b08c5f07a60b642b48bdb091611740fb81990b3100b646f8009071200044b64027804e00b44e48999011e02e4209408f839a12cc55e888714de1e0c0e3881b0bc2317c04782d4805b002401381a501f21a2c00c83890af200b40e680d711ae026405c8051136a032405387b30fc615a45ed81f501c60d1408987cf017e0b543ed8a2d0352164c2038da2814f07342bc8ae50f0606a42c982d105aa0f5419a88a7014d032640d87710fc61f545ed88c905a902e600481a503e212b42df82c3163e083467d4099839a2af47308887110a12c43c18a151d8e0b545ed8051119100b62bc899309660dcc730876709ea07cc4c884751665009e01389c9133225bc5ae84f915d9009e00c804d0d16009c06b896911f600b2013c99312c612cc27c8e608003033427c84b316da2af42938523110e223c537878318ca2b6c26e8c5f05aa18ec01387970ebe00040728195013100b61708abd110e22345728a6f0f062cbc0d48f6d0172264c4c884b30fc20f5c022802d0196137205ccabd110e2b940d4888d150e1e0c2bc8009071207340348593136a03241ea80b881bf0dcc443888d110a2b945438a63142a06a416c84b90976037c17a82f703ee07d407484ee81bf0dc41b78743055a3f142d840a3896629bc3c18fbd18ca137426c8c5f0145035e25981cd0af2048c03440b9897e01143e98da2812b00641d54015802e00540044019803200d6004803507d1006606b80b90032025400440b980120d3c17f8111150620d45718a8b0d8205543884085820209d200cc0d7022a00242e0817d01be00d400c82e10172274446b8993138e27244b48e7b0af22af4443888515ca1e0c40d8a63142a33d406484b109aa2f6c2b480e303e602140e0863315261c7a05cc0d7001205f408a82e10032037c01a817911be279c4ef896d132e03340c3829301720dcc06b800902fa05b6259819f0b821af43b387df02d9067e102819e82f3006406b8115001205f406f817902a104560048353061604520bcc2e102f1067e2c08064830f1704411882d142a1f7c2b4816d8e0a07cc0b6406589662af45b688870a4e148c3c1870516d2094c03241798966408c2bc82168033002406b817d01be0c941ac8479094e002401a827501ae037c1c58129006205f41b98179096212cc00c41798b821dbc3b38a2d03e616540b6c1c10109037e004866d0c5e175206bc0d700120bfc1a780df1a4230ec360815481af05b400b80091486174404d81010686)) (q (ReplayFast.packedGroup 6 0x213c1a180270d6e2d9c2c887590925009e004801f06da0c941a1800d06f618641ac80250356149437b889d00a6225c44f88710e92209c42784b3073231f401387ab005209f41cb823b1b2607e45ba4029894e1dc2013c64f00d209fc23383cf07b201ea012c009004a22a443687e3003e09d4192836d001a0dec30c835906860e64013889d109e209c02983e910923334034802908ce0f3c29683d9096e01ee06384de80a70d1c0e78c28805314c4244831d12b1009e0048f6706d90096004801f091a0db200fc01f0012273c0d78992803f007c4cb8009035e279200fc025001a014c0ab801f001206ac25986c913621b444428a1502b213e427a89751382155c1fd82f9159d007e004801f0da213d444388b3004e3be44af89a321aa005a013c9ad02b63d3c00b4025801a0094013800913ca06ac292827d1e1e002429e89e4804f009413e81ab09661b2400680270a4a257c7a3854d112d009e004907d004d009600480250052014c4f289b913ce13d40cb882480a7003401480250da2221c02d8009138227cc4fd84f500a6078a014c009004a003401489e513c2279c0348baf0012279446f86c9110e22144598a63142a1b5447b8de31092119c82484890e2e151c00b4029804a003403f84f9002e022c292895f11ce01ec01489868117002436489fb12ea00ec04f407f804a003400b801f00a7002455e888714de1cf44f989fb00fe3042012c009001a267c23789a0803f2af44438a6f0f0622cc630801f1eda2af444386c9038e009200fc6bb0afa15ec029801e80ef14b42234069869214bc0678d4e80ab01dc7668012804f06ac2598dac804b2af444388b318c22b947b58fc308ba192481140118d9201a455e400d801200341b6832506860d6400881ab116e00b42928031094e11e419b8a0080230024006835906860db4008801908f20fa402a80250b8227f4047803f0062129c0134025864a00641f4836b0736073404580250d76132c6398a46804b0094192408b801209d41b6839901150096004801906d60e6c0e6809706da069401285210a4a03f2012c0090af615f41b68093039a24f4311802507410156004836d00aa0e6c2e089fd011e00fc25381b90a4a38ca02ac00900320dac1a1832506da015404981cd11aa025c2be857b0129025e64c8a46812b00943118a7700a5024e0e68625068e3582045c4170f960e5a006c009001a055c338808b0126273a045c00d005a055c33888b7035612cc04580938aae2f0c6bf805b156a0d743f1820081170024364907d19f22702016c671116e16fc25680570d661aac20f8265151a15b2006c009001a264c4e881e5139d00360048011001a00b404584f50032023c4e089b911a625f4014c6c9039a1b444438ae511661e0c0e38c611bce1d8c777845d00522442045c02d001a1b240088019011e2af4443805b00121e0c5378ae513ca270486c81c70115023e33685c1044d022e004898b1eb62e6c6418cc111820b4422a8257004900b6008802d0012267c4d088cb0d92004407c868b157a221c442844300fb285400ac8990371003600486c90022003400a84f5003227044dc8413001615e4601897d0b8227f401f802782de06e200ac00d002a009a03cc6c9157a0684034c443110d009e00489ed0012279447786c9004d0036008800d005b13d44c880199e0e16fc7638c130295003655e888715ca22cc0064011801200440d58157116e016400c836d06b20d040188525019a0cdc52b86fe8033004402c88b702ae006401640598ce20b841428d7e803306ac25988b702ae0064605896d00d225ba00cc00920fa408a008c00900220e641b6832506860d641a08275019a00643368dff06d6053c264839707361754302849280ab0cdc02a4019801200441a0835900620d0c1b680cd0925004600480190022273c02c8dff00db0b8408440598012273c4e380730016300c4bf802d012e0b82016c009002a273a008c009003200444f28e1112d900460088dff05c2006402c802d12ce065c369402d819a068455e888714de22cc3c18c611bce29e438281dd005a12dc324868308ba14b42704059801237fc336897521b2270406684c90da6262c44385c1196e2f1c5378c7b0a0607fc23585d909c23afc09785cf00f100460048019002227944b6800b09f23852008c0190d920164005801105c213e41fd896f030215e40b7401180b2002c0d08abd1bbe221c1a48ae514de22cc6e2854f097a28240d6801080b3002447789ed20fa25d4066802d096212cc2a78a0913821b4c4438ae514de1e0c3f08cf516b207b45b4401980121a2c4cf89971342264c4b184f9157a221c446888515ca29bc4598b2f142a00343368dff13223f3c00c85c1164600d60f98568803326441eb896309f2232c4bc823d05ae00ac1f78473103a207c2d9880303e60fc457484b503961b3c233400d8012267c005800d1b8a264400bc54f02bd00560058e14801b00244cb899f0016338c5b84009806a00640048015002e02a40068009002a005c04d834f14860c44360808b00b22c7c380843a80b3005c004800d0622026c00a808b016e30ea00bc009002a0d3c0068a430d8218fc0498c3b163e0aec0f481c304d50056004800d1486174435f809b0622005400b837b07320d0c1c5827506b2021c25980590a422c7c122837300da) (q (ReplayFast.packedGroup 6 0xe5c1a180b700b60d7c3fb8d430736116c1ac852520de0334031c1450681011e389800f00360dec000839706860e6405b86cb082e00340a782510b0a1f643a480630fee1fd44598a6314162dac36a8f031572212430f81470279006e00d86d1110a2244531874d008e25e400d81571342003c4cd8001131e02a436488831f163cec38a8c56808f006c007800102ae00342dd86c9133626844c786d1110a298c78188910e9a02a4465887f147637647348ab90e3619648398543178e3afc0b1807b0ea9006e0d78001001e026c00686d111221d344428a15110e1fac3c180ab0b0a1b241af80c9065634ec5bc824906410006000800f0036329435f800d06b20d0c13e80b7066e0a440d585250dfe22743ec82d3019a0d040d280850c6d006e1f4801a8053187c24d8bfc80370034007800104ea0d0c1d580b7098602dc32c8ee503e60a542b440018052329402383f704fa02e4063800d0b0a1afc0d586c90712155c504809701461b446a884b3180e13d444387830036023c62f800101a6029c53985210779006e014827d01720fdc65286bf0aae28240518097035635442c084f5018e00342c28205003601940534047821200a60148099001e02a4364809f005202a4007809b0132003406386c90122025c3688887111a22145378783165e298c50a8849199a028c27a807911f205846a88c070a6214042338751008e029c0948253059d011e0518091012e16ec10280c701f2051409989fd008e045c65b83ef081a028405c83cb0b0203b203cc029001e026c04c86c903b21b42036c37702a900a603c802900d9024604883fb0ab21a3a090c2731c0501b6090801705c22af44428a150d92298c03689a102fa258a036c06d024301e40908029835e232c01489a0828b16ec01d8ef1091d048607c800d0d9212f40c081b907fa0ffc7ed83c7022e1b440d789a1024225e208bc30b0b760ac40ed4079801e266c4fa811700f225c46dd89ca80f3003c4fa8a3701f2003c08b803b02b601e44e54117801e266c3648158821306bc1fb40858b72104469383fb16a61a1420f84c080f723e403d813c8037155c00781a5003618dc23190c91b6d006e18581a50ba6006c2544083897a0d2a02cc2370b31003e00780590d92020a02cc00f00b2020e0d58bd702da00342da8b29001e19c45e180831471015e3388103095a061402b8f9080b3003c042825b001a155c02c80ab065619c42da88c516522f0c39381f305e2147c06480a70fc640ac0514059801e155c12d800d0ce216d44628b2917861c9c178851f00b2042201cc4ad173e00e452d817b18410216007800d036a065203ec0430aae2b5c00a86bf05c213ac0c581d6802b147c1ed400f87d2003400a8085001e020c2da8559022605b4170807d157a22145318a151bfa16942d64113895a0fec0488eb48107156404485b50032066c079848f1de201440898e0902ba15c2007c00d0b6a2ca46098013168a41ac69385ad19b60a240f98051062a020c00782e1022e18140c38e1502ed045e00782e1001a16d435783bb0b4607040c3814d1e76388a041c5b50a0600fc08b80830c861ab2042c00d002a06540c58085028a05b61ac834105c202dc6058342828b003400a8195010a062c0a28099134227444e184f5181625da042c19901090516006819503161614345816d119602a44c889930a4a12cc27a8abd14e611444438885028a29bc45984431bca1bdc12b877100421604417416d801a06540c5819d071216d42c2815f032e031c04b80a3017205e40cc80a706e605b4000808e82db13d40b641998c8215640c580890b6a04cc732848f07ca1a7c2cf85ad178e2c820bcc00d032a062c2da819d032e025c05184f5096602140538179019a29bc3c184dd1c3e1c120cbc559026615c419b8a410a42070456440858ab2062c0ce80890b6a123c2b88ef1010906562da8b2900262d148358b3f19b60eec631418b833a12b452d418786b202dc1a082e1181501f61e68098802b01f413a80b70686016c3f1801480fb01f404c89a100b6221c00685b5002e059c76989c280fb01f400685b5002e059c4b1851d157a22145318a1502fb0dcc6c2822a82ef029c055832b059e028a036c01700d9059e25e816680fb05dc03e4179910e1b4a03ec017012e028c369807d110905de00685b5021205be25e801705c2059e19f803f0371057e2da83b70c5a19bc1218c8882b3016c45487e306e6130c4248c1f101505562a4871a82a31ce428083790e3100260048214829b0024164414b801213f209bc009052d04a600486de82470024171410f8012043a08ac00921a90416004907c820300245f340fd80121132072c0090ca5037e0048fec81af00241ad40cf80123df2065c0091d6103260048c6a818f002447740b9801227b205bc00906d902ae00489b0815300244cf40a7801225d2051c009139d026e00489f2813300244fd40978012270204ac0090ca9024e00489e4811f00244c5408b8c4a1be4129859080ff170433881b5057a1acc66d82b280f7187c294853c80c70da403140698b821814005866d1b85014e1b9884902ed009636484fb008a0092014c6c70da1009e25685bf051d00964478adb110a298c233848b0f2e1dcc7c080d4803f12b4560400d8012007c192836d001a0dec30c8359004a06ac29286f7113a) (ReplayFast.packedGroup 6 0x30c19c809d012223cc63c88e2812300043648055004e001c85686d1110a298c50a8887116601d437b86f90292030c1c4888d10e20ce404e85210652223c56d8a8700c226344e189ef13a214b427a8761098e119c3cc83b3015a02444bb40ad808a0e540838d730cba074a048c0010a9e0c0405680910ace2efc0f080d8813b27d447389e91396087c04e876b0a5a19940b9815108b901d602a86d1110a030c03a40d183660342061c5cf015b000425e8bef0301027e00085cf097a153c2ad809f0a2902a60a4888514c6221c42c81168117056c304841280f326f44f480791395022600086eb01c101fe1d980d480eb019479240738c3e18544f440558002001c01385b517a2015400ac001004a16d400a88c480ab00040138007001601540a585b517a2000401285b508d62fbc73f40558002001c01385b517a2002c02a853d0a42011e01285b50a9e173407680470a1a04b43214055804e001c2da86050b363cb4023c5b50b36025409d8553033a03e40788070804b00042da90ad0166079c03a8ce90c8500561018089027e2cfa005c5b5012a0edc66381be800f001c02380270049001e0238007002a015400081ab168e0bfc000800b018614f4194852505ca01cc05689c6802b001c03f8013836a19c42ab8bc3002a2b5c2c3801301ee0ffc77085b280ab009c00381ab008e002c36486d10a7a221c29585250a522b9445980731392235c4e3897f026e022c0e2812f0915001e023800b000e14f436880db01e9001e0238027000e0096857800b15ca22cc37c8bf10662268c4d48a1f1349001e0008047071202a4368888715ca002c10c81310d16001c05880f5004a015207ac027008e1b444438ae500c23ffc48540ed8b9a1104255845f0ae606742734007826203b4292800713a103b6290854f04b102a600085c105fe011c00580270da2221c45986f906520aac5418111009e0674784822c80c31b440328884808f03b4375867b008e0184368888711663fc407a87eb0b16046405440ed80c2011c07a86d1110e22cc06d8ff0808f018445b80f5008e26cc1e189d0808f03d403080270da2221c45980a911221d344428a6314de1a2c2ee86c901da3ce45488d71119e268c4d2804709ea110a076c06d0a4a045437a8fb906ca2c0c1c6847f04ee0302030c27d00c21b444428a1514c603d42ee813301da04244f340ed910a2854076413380a627d2030c0f50d160a6c01385dd0da222145318a15026612cc292806113ce0b1c4e1413380a62742012c00d110e22cc01385250a5614a44da89d1138e00944bf412f8d4a206a012cd71004904360008301034a3c5c05040f5804e02d605a80bd800212f42e78f4c816b173c017824107d901863688885142a298c34580528097000425e866d0b9e170466d8bc718f6140c75f8b8b01ea04bc05a80bc804f0004030810d025206ac2dc802700960fec04285af016207cc55e8887110a22cc50a8f8f07ce0452094c001035616e433d86eb0a96309c73585ab198e0fe41fa850e821b000409480610b72012c01383fb1a4e41642438491037a2e2c00b814b0d8a226c2a88db306322cac08684208253000403085b900960fec69385af0cfe089409487e716420fac783831882530004693822507f616e48568bb10aa217dc1ef8f50813b2f6c4fa4061813a002c03081ab004e012c29e8525022a235c094409d80c2012c04e41298e6a272a08cc6050dea18642fe8f7104620c8204ec6eb0cf606ac1fd812b02ca10e414585570bfa3ba422f818e80c3009c1fd8017013a1b4201dc5cf00760182025c04b011b32942ab8d948097000400b808d0c0a009c0dd80b1157a221c44788b315b61bdc79385250095045e32d8b9d1b120c6c143408d8002023400b80b1157a040c000802707f602742dc859d03c2060a04ec09d07e504261ee89d08207171c1fd8a5508d60cfa076c6c70abe2f6a046c08d0001036e292804d91ae012e4e886c71395009e07680270ce204ac0814027800203b4256804b004e181400c80b1009a0c6455e8ddf110e0ca46ff80db0212005a06dc0010b7e190c20e80da804f00042df804b0fce03b4013801901620c6455e8887002e052c0848db311350426459800b00863d5a04ad0370001009e25685bf0cda0d9c63d802705120afa025c00101da16fc08486051bfe012c0588abd110e22cc08b86f6809700042568a7f060a012c83b842308d20252084c00101da42b46ff800b021202c455e888711663d5c08bc043002d042600084ad0b7e0c1402588451c860a841fa810901b223f2084cc1304f2004a07cc1430aa6099a076c0010376034e2df818b0226077c0ff40cd834a155c31b8e652052118a061c6d111763c5205dc51b135900464738011139501e64598a6f0a4a12cc7de80210c2e01e202ac01112d100e62ab80388013155c7f18557116e06ac2568cef1dfa0024546819b00a902a629e80439bba045200ac001060206946d780150085028600081a50602046204fc43d1715001e3648baf110a298c03680f9110a2854531888706e6001c5074091800202ec176407b801a07546d1407986721bfa033c52f06761bea032c3730d92298c50a821080b714e4318404789f21b24259852511d223c40618066803711fc103400f8b9e020a006c2cb0003003400d804704ea06ac007837b0002)))) (q (q (ReplayFast.packedGroup 6 0x1e683b800080eb10ac00040739a3e0002038cbb100010196541800080c30bb4000405d83ce000202ac2ff0001014e182800080870c0400040378002347c03881e905ca1b0c360813517de15540ff8fa5055e0e941368be504a900be00081a50a9636cc06e842f17ca0f82007c54f000203bc0178535001d00be1f6802f0179009e00081a511020aac0138189070e347c25583ad1289009e00082db055500562e784f70a2a054c48e4007800216ec05940058032034a001c0070b0a00140d58003018e1b2401b8097002a026c01386d7111a22144488871142a1d34021808f0146301c02980ab01920d7c1538d3b03ee17d41c88141065a0cbc85c85310cba12643148be080a706ac05184b3012e026c01386d7110a28544468b2f10e2221c3ff80c70d9209f405c8c651f7a03342ab8ca5014e1afc02280af0b62014c17a82f703ee038c07484f30a620fbc24c840e80a70dbc3a1865d093210a4849840f0ce6195a021c001000600dc04b8005000e009c36b8885142a06ac36485bb215a2ec40f384690792028c66484b313fe16bc05f81f31e7e032200ac003000a001c01b80970d9223142da81f31652009c36b8885142a032400a80df169e375201bc001000e00140d58003018e1b2409480850b720fec6938bd70172029c05880a30b5e196404d8abd096607cc443888d110a3ef43ff8c65015e21c450a85b101920bd40d38e7f0e86023c48c8429212618146eb8656804f13d4051400b81620002003c003000a06ac36488b7020a1b44443881b0966028a002c0030132001c04d800b004e0dcc01b80991a062ebc00686c91572333403684d7100e13443cc8775147619642988097111a22144478891158a2a1c5978a1515b61d342b48bdb126207cc1f78ee5011e01440fa804301560a9c07d8c57065a0012021c001001a038c06386c90712028405380b1008a039c69783b10b621a441e5800500ba01fa01bc099097a00dc455874917b6038c315403781321b246c480c30171009e00180070136002c04c80c70d92024c5d78887110a1fac5318a15199a0dcc63c876b141e15a45ed88491572196426880810a161e3c3d787c5004e16dc28386a503620c9a013c221036208e4125805d2065002e001811d0131001e00180070016025c04c86c906e6028c0bf8e288017001c2da800301321b2400580ab07f6349c2d7865903e62eb445587490191002e0038001006e034a003c68b00060264049800b012e1b444428a63142a028c27a80070006018404c4011808a05ac6b9880a8017000c04c85bf002e028c2598dff003204140898545188d001e2598e6100a5000e0018007004e002c0d580550da2221c45980430c0a022400840558002002c00380270b6a19c4462909917a233240f3804d9dc22f0a005c00300161b4444388b300aa013407f90e100161b444438055009a149400180bb14de12cc18686c680ab002c368888514c6223443888871166000c36480551fd21bdc37c8f0b0a42027c5f8865b1b122e747c181751bae2c2c3aa40558002001c00586d111221d344428a63110e1fac45980030d92181485680c31f1e033c03986f5031a019c7aa83651a0e0e341c78c5711ce0872021c0430ded002e01380070b6a002c02a814b00022f442358bef067d015600380270b6a01540b7806502ce377c55e888711661bdc0a4888f15b622345978a87004e001c005800317e2221434585850d923c9c6ee8139134625ec4b289a5008a14b4233848b0f9a207c3d1802b00f613342c0877080cb00042da8095215a2ec40f386431e5a290407c8c130a0501560008007004e16d45e8800b00061b24302816f157a221c44287eb14c62854662805511e627bc4e889b302720cc430a82f706460194459806680cb131c786405580022b4485685b51476196473f8e6f077635ec1014003800201541c48007004e1b243688887111a221444788b310e22a1c50a8adb000606ac13e8b4700221be437b8329029214942948e0d1392272c4da88d712fe35dc263845d08ce1e641d98065015a25a418081a5121d019606682e08023000400681ab0ffe22cc53786c90c0a01cc04590ad00ca1bec12b833b002218244dd88e3130a2724351848b096623a448a88150ee6206c5d985c503820f2c04840118d92239c00840658a4a1bd41ce400380aa1b4444388b300ea181437b80db004e015403a86050dee148400380c301ca1be4194802300a203443688887110a223c5318a1515b60194001860311e50196368888f15b6221450a888d150e21c4013805500ea181437b8521000e030c07286f90652008c02880d100f20ce40a483890d920194054898d138627443b088f7098e119c3cc83b3015a02744bb406580ca27ba068c2e1013b06942a7810d0ade12042864023800216ec1df8e0d0202008a03cc0c300ea181437c83390dee052402a80270d92056c55e888514c6285404e404180022f941a685bb008202ca03ac055004e1b24368888714de01d40268525096614f418680d10bba1824045801180f20042068c001001a009c00390ad0da2221c45980670a4a14f407f825714de12cc1868885142a298c3ff86c90266187c35186c7102a122c4c689c30ee613d45da88e9122a0f2c3b885c503820246068859880eb01543688885142a298c44388b30d9201d437c86f70292) (ReplayFast.packedGroup 6 0x64009800d00a2003c0d28043014200040798225006e006c00e809d16823cb4230856d0bfe08fc0ff401b80de03cc1128099190e10d42d34013813e000c006839b06d601441ac8525001e023c2cd8e7f07920fbc0098341001634bc5388d6c8033000c04f83590a4a027c006800f0b72025c6938ebd0c8a19642ce8605160d003e004809f0006003c192800d073609f476a8396801f000c051809f001209d41928619001a0e6c2ee8359001e0dac23c8019096614946e280151c92227444b857b0afa0bec14e884f104e1cec2a385491e5e32c426f85010102133c05280c508ba1f14014820b0e2a0c9a00cc0b5001f002400180a3013e09d41ac83250c32005c6e288970fe2298c44e800d07360fa41b9876b141e0a7455c854508ca19645048e7702ca1094751400d801a19ec00785bb0215003e04f800900060014192800d0cf61bac0d5801906b212cc29286f7113a213c413800f06d611e45ef8cb109be002c0e080bf04fa0c3c029855700c2035c03580ca801f003433d812a801b001404f8003001a022c020839707d201742dd82750032391c32c85ab02063322006c0030012028c04f800d064a09d400c85dd06b212cc6e2889d112e298c39d83e906e63334507876b11e201b455c848908ca1efc5fc8327067208e2006c0090006027c01d827500320fa41ac8479001a198c330800f072e38ec47f81710ea90036001809f06e60c9400c8205160e283c296852f115622a442788b3001a1be2007c0030012027c02a836b064a0d6423c85cf0032198c330854f001e0d04170801b109e209c658858f03821aec5ef84dd0a4202fc041807300c1006e0018009013e028c1b98325003208142ee87ed113a22ac47b80a700ce35c437c84970ed61ef400680e902e2212c1938a15206208e200cc009013e000c302861901160c9200ac003013e0024192835908f214945b34013808600ba008c00300aa01d2004c00500060dea002c0090b6a00140088671118a015c84c808f1992017402640118006027c0028275001216d41ac8011011e11ac1f48417002612cc292801500162c9c38c86591cde42642818cc900f6017414583b702950056001800507d2004c00485b50022023c13a83970946007a009c003000a0e5c061801a802300242da84ad00320fec0818eb4800b002401285b500260014049808f113600440a5815f0011004604f80090b6a001404780950286030c0234009813e000c1ac80110a4a00541cb8027005622dc01883310df222744138d6d08da002401c402b813e000c00a841707d209d401383590022149401586f7160e227432c8cd7104e11e46b6402b813e000c00a8027072e0d64008852501fa37fc23c8d6d104e22745484027813e000c00a8397064a009c45b802d071600c423c83311f3d009e04f8003002a105c1f4827500160e5c1ac80110a4a0c9400c8479004e393437b8b070a8e152444e884f0e9200ac481838a80571a2c2ee8c1f0181009e001809f07d2005413a839700220c94307801f0a8e1524001809f07d200541cb83590022149434581231522030444e8749183d007e001809f06b2149444440158006027c00a83590022149400f800508f235b4413889d0dfe0ca40138013013e000c192801f06b20044292800508f235b44148a2d002a0dac413889d0dfe0ca4013839b0b1e0e7c5978823142a09d401583411a5e0fbc01a85b2805700140138051008634740d280a1056a0ea40798386804f170402a82bd05560194027819d01360dd200fc003013e00541ac80110a4a12cc0058043000a01f40d28479003e02fc26f8827113a1bfc1948d1d07520aac15a80511fe60f6a00fc1a5000a010c08d802700a10056001809f064a03f43368605003e0dac034839b08f222dc1f482750c460d640088525096600541a0800b008a35b43a78d5f104e16243d987e31152227441b821309aa283c3f480a6802b027c00180fd00d219b4302801f00a222dc13a801106b2028405680f303e60f6c27485b3190e35bc74d84ab07090046001803d00160d040d58015072e09d41928359002e0dac1f48417007e0e6c015838b0062287c425885310aa298c56d87bb03220044582402b897a173c01583fd012100fe001801503560fa41cb804b003700c4001809f035609d447f8e7d1c76391c0b8801a807b000c00a8397064a006425e8479030206e41ff83fd01e600fc7ed83c70b5200f401884a7015100f660981ab0b9e00f474d8383036d00ae2e7866d097a153c27985b317960a2c28c805b0bf90056001809f000a0dac058834100f20e6c0228325001611e40d583e904ea0d643458015071600c42538a1f00ee212c4298a6315b620440908c8b00560c740a8881c802b12f42a7866d0b9e005421e809181221b1203cc0050162013c2a785c100aa0af404d80790d6a1acc0a18c13033a2382058c54f0086069473285710956050c03982bb1a3902be04f833106c6049419140ad813e010c0d280a101c603cc72a83db0fc60ad445990ed075d02ae04f80a30a5a14bc23340a9813e39146ee40a78006027c051832500ce35c422e40a380060e6204fc003016d000606e8000801b003420d409d924e000204dc169000102662178000812f1f9c0004093858a0002048cb8b0001023e5e88000811742b4000407f821e000203dcefb0001)) (q (ReplayFast.packedGroup 4 0x129c5b383d10fc2225c39d865f0cba00641cb80af11fe0d7c285812700b2100a00cc017013e00040078009000600441ac83250a4a106444e884f16ee02341b5401783560042009c713002300040028003001a027c13a808707d20044407835880230014000800d013e000c1f48275010e00447238396802300140008003013e0024006800f0146004c1f48275010e31e41b988ab11522c1c3a488b30a4235dc60c832906760d640558c9b0a5a1d84245881500220e6c00b836b114a0a7424c842d0a623edc2c0859901d62f6a008c001000a0044003808b00fe008a009c001013e028c00680090006003c00284a7064a0fa413a808718f20dcc4548c45160e418c45983b908923c546b8833b00be206421684711149003e000800307150036000809f000a000c14840018012000c04f800d0736004c1cb82a71cfa003c00086050111004e04f80330003002404f80a3000600341cd827507d20dcc00083971c261fe43fb87f50e9222cc5318ab91092125c1ac4001800609d41f480c306b20dcc00c836b0966006c3c8801d001a0144007800117ca004a00ec003013e028c1b9801b0e92209c29284b3001e1614006839b0bba002c47484d90ad214241e581f50ac9006e004809f014622744558ab900da125a009c003000a030c13a83e906e6) (q (ReplayFast.packedGroup 3 0x342c082370be1001604f800d0012000c009800b00021964002839700920e6c2dd805d0a062902002c0050006004400580010aae0334396842706fe0df41ff858701ee3bda009c09f002e000c29283588017000c00b8011001e002404f800106b2149425985b9010a349c1fd800b0d0e16bc5ee83c900e22c842cf40018006005c00084a7002a000404f80170012003400780130146000c19283590a4a106444e884f1b8e006444f88711f06093c42e8a3d04e2129c5b383d117fa112c4518897096610043978dd7046e12740c9881f02e6047a00cc0010012000c006809f002e028c0078359064a149420c889d109e) (ReplayFast.packedGroup 2 0x68009001e027c00b80a30022000c009800b06d6000453d889d113e209c438885d000a2ff47c1849506b20054003839717420a941cd802108b6018a003c011013e005c05180030012155c005836b000239941a0800700420a8c1cd4015801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h29 h52 h58 h61 h64 h91 h106 h107 h108 h112 h113 h115 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1229 27) 29) 57)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u115 Z937 115),Z1799,(R Z2751 u113 113)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3841,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z2846⟩,⟨⟨Z540,Z3945,Z540,Z540⟩,Z1413,Z2283,Z3192⟩,⟨⟨(R u71 Z726 71),Z4039,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1581 u91 91) u93 93),(R u57 Z2506 57),Z3433⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,Z990,(R Z1850 u108 108),Z2768⟩,⟨⟨Z368,Z3878,Z368,Z368⟩,Z1174,(R u112 Z2039 112),Z2889⟩,⟨⟨Z587,Z3972,Z587,Z587⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2329,Z3251⟩,⟨⟨(R u112 Z778 112),Z4062,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1625,(R (R Z2592 u113 113) u122 122),Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1051 u69 69) u93 93),(R Z1901 u69 69),Z2791⟩,⟨⟨Z422,Z3902,Z422,Z422⟩,Z1212,(R u121 (R u107 Z2106 107) 121),(R u121 Z2941 121)⟩,⟨⟨(R u6 Z647 6),Z3992,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1494,(R u112 Z2371 112),Z3327⟩,⟨⟨Z845,Z4111,Z845,Z845⟩,(R u65 Z1679 65),(R u115 Z2680 115),Z3521⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3817,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R u70 Z1944 70),Z2814⟩,⟨⟨(R Z472 u106 106),Z3926,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1303,(R Z2143 u58 58),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z682,Z4015,Z682,Z682⟩,(R u29 Z1536 29),(R u107 Z2425 107),Z3382⟩,⟨⟨Z880,Z4149,Z880,Z880⟩,Z1725,Z2704,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3652,(R u1 Z16 1),(R u1 Z16 1)⟩,Z954,Z1817,Z2755⟩,⟨⟨(R u71 Z311 71),Z3860,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u71 Z1997 71),Z2856⟩,⟨⟨(R Z553 u28 28),Z3953,(R Z553 u28 28),(R Z553 u28 28)⟩,Z1417,Z2294,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z732 71),Z4045,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1587,Z2548,Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3712,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,Z1866,Z2778⟩,⟨⟨(R u1 Z379 1),Z3882,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1184,(R u112 Z2048 112),Z2904⟩,⟨⟨(R Z602 u5 5),Z3976,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2337,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z792,Z4095,Z792,Z792⟩,(R Z1636 u128 128),(R u115 Z2630 115),Z3498⟩⟩,⟨⟨⟨Z163,Z3773,Z163,Z163⟩,(R u6 Z1063 6),(R u6 Z1914 6),Z2796⟩,⟨⟨Z433,Z3906,Z433,Z433⟩,(R (R Z1263 u91 91) u93 93),Z2119,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u6 Z653 6),Z3998,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,Z2398,Z3335⟩,⟨⟨Z856,(R Z4118 u106 106),Z856,Z856⟩,Z1693,Z2684,Z3534⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3825,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),(R u70 Z1950 70),(R Z2829 u51 51)⟩,⟨⟨(R u27 Z480 27),Z3932,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1319 u122 122),(R u107 Z2214 107),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z694 7),(R Z4021 u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1541 27),(R u112 Z2470 112),Z3388⟩,⟨⟨Z889,Z4158,Z889,Z889⟩,(R Z1743 u106 106),Z2712,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u28 28) u52 52),(R Z1825 u52 52),Z2759⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3864,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2869⟩,⟨⟨Z574,(R Z3957 u106 106),Z574,Z574⟩,Z1421,(R Z2301 u61 61),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z751,Z4051,Z751,Z751⟩,(R (R Z1612 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3456⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,Z1880,Z2782⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,Z2064,(R Z2909 u128 128)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3980,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u29 Z1485 29),(R Z2351 u48 48),Z3317⟩,⟨⟨(R u1 Z804 1),Z4100,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1644 1),(R (R u115 Z2645 115) u123 123),Z3508⟩⟩,⟨⟨⟨Z190,Z3780,Z190,Z190⟩,(R u6 Z1073 6),(R u6 Z1923 6),Z2802⟩,⟨⟨Z442,Z3914,Z442,Z442⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2126,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4006,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1522,(R u112 Z2410 112),Z3351⟩,⟨⟨Z866,(R Z4122 u106 106),Z866,Z866⟩,Z1701,Z2688,Z3548⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3829,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u7 Z1962 7),(R u115 Z2837 115)⟩,⟨⟨(R u107 Z504 107),Z3936,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u27 Z1341 27),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z3155 u93 93)⟩,⟨⟨(R u7 Z701 7),Z4028,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u29 (R u27 Z1546 27) 29),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3410⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,(R (R Z1772 u43 43) u51 51),(R Z2722 u61 61),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,(R Z1846 u108 108),Z2764⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3874,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z2017,(R Z2883 u64 64)⟩,⟨⟨(R Z578 u108 108),Z3966,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1426 u91 91),Z2325,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z771,Z4058,Z771,Z771⟩,Z1616,Z2586,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),Z1890,Z2786⟩,⟨⟨(R u65 Z405 65),Z3898,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u57 Z2081 57),(R u57 Z2921 57)⟩,⟨⟨(R u6 Z638 6),Z3984,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1490 29),(R u112 Z2359 112),Z3321⟩,⟨⟨(R u65 Z824 65),Z4106,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1658 1),(R u115 Z2676 115),Z3514⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3803,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1079,(R u70 Z1935 70),Z2806⟩,⟨⟨Z450,(R Z3918 u106 106),Z450,Z450⟩,(R (R Z1295 u28 28) u58 58),(R Z2138 u58 58),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1528 u93 93),(R u112 (R u107 Z2415 107) 112),Z3375⟩,⟨⟨Z873,Z4137,Z873,Z873⟩,Z1710,Z2693,Z3566⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3835,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1122 7),(R u7 Z1973 7),Z2841⟩,⟨⟨Z527,Z3941,Z527,Z527⟩,(R (R u27 (R Z1346 u25 25) 27) u28 28),Z2239,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4032,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1552 27),(R u57 Z2493 57),Z3424⟩,⟨⟨(R Z921 u51 51),Z4166,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u115 Z1778 115),Z2729,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z945 u91 91),Z1810,(R Z2752 u113 113)⟩,⟨⟨(R u71 Z308 71),Z3854,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u71 Z1991 71),Z2847⟩,⟨⟨(R Z550 u28 28),Z3946,(R Z550 u28 28),(R Z550 u28 28)⟩,Z1414,Z2285,Z3193⟩,⟨⟨(R u71 Z727 71),Z4041,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1582 u91 91) u93 93),(R Z2511 u51 51),Z3436⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3707,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z993,(R Z1851 u108 108),Z2770⟩,⟨⟨(R u1 Z370 1),Z3879,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1176,(R u112 Z2042 112),Z2891⟩,⟨⟨(R u29 Z590 29),Z3973,(R u29 Z590 29),(R u29 Z590 29)⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2334,Z3252⟩,⟨⟨(R u112 Z781 112),Z4090,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1627,(R Z2593 u122 122),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1056 u69 69) u93 93),(R Z1903 u69 69),Z2792⟩,⟨⟨Z425,Z3903,Z425,Z425⟩,Z1213,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z648 6),(R Z3993 u106 106),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1496,(R Z2380 u106 106),Z3328⟩,⟨⟨Z847,Z4112,Z847,Z847⟩,(R u65 Z1681 65),(R u115 Z2681 115),Z3522⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3820,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u70 Z1946 70),Z2815⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,Z1306,(R u107 Z2207 107),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z686,Z4016,Z686,Z686⟩,(R u29 Z1537 29),(R u107 Z2427 107),Z3384⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,Z1731,Z2706,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u28 28) u52 52),(R Z1820 u52 52),Z2756⟩,⟨⟨(R u71 Z312 71),Z3861,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2859⟩,⟨⟨Z559,Z3954,Z559,Z559⟩,Z1418,(R Z2297 u61 61),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z735,Z4046,Z735,Z735⟩,Z1601,Z2551,Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3713,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,Z1869,Z2779⟩,⟨⟨(R u1 Z383 1),Z3883,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1186,(R u112 Z2051 112),(R Z2906 u128 128)⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R u29 Z1482 29),Z2339,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u1 Z795 1),Z4097,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1637 u128 128),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3500⟩⟩,⟨⟨⟨Z187,Z3775,Z187,Z187⟩,(R u6 Z1065 6),(R u6 Z1918 6),Z2797⟩,⟨⟨Z434,Z3907,Z434,Z434⟩,Z1269,Z2121,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z656,Z4001,Z656,Z656⟩,Z1518,(R (R Z2404 u43 43) u48 48),Z3337⟩,⟨⟨Z858,(R Z4119 u106 106),Z858,Z858⟩,Z1695,Z2685,Z3545⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3826,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u70 Z1951 70),(R Z2832 u51 51)⟩,⟨⟨(R u27 Z486 27),Z3933,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1320 u122 122),(R (R (R u107 Z2217 107) u108 108) u123 123),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z695 7),Z4023,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1543,(R u112 Z2476 112),Z3390⟩,⟨⟨Z892,Z4159,Z892,Z892⟩,(R Z1744 u106 106),Z2713,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u28 28) u52 52),Z1826,Z2760⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3866,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),Z2005,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z575 u108 108),(R Z3958 u106 106),(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1422 u91 91),(R Z2302 u61 61),Z3211⟩,⟨⟨(R Z761 u48 48),(R Z4052 u106 106),(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1613 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3467⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,(R u29 Z1013 29),Z1881,Z2783⟩,⟨⟨(R u65 Z399 65),Z3895,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u57 Z2070 57),(R Z2910 u128 128)⟩,⟨⟨(R (R Z631 u69 69) u93 93),Z3981,(R (R Z631 u69 69) u93 93),(R (R Z631 u69 69) u93 93)⟩,(R u29 Z1486 29),(R Z2353 u48 48),Z3318⟩,⟨⟨(R u1 Z808 1),Z4101,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1647 1),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3509⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3782,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),(R u6 Z1924 6),Z2803⟩,⟨⟨Z443,Z3915,Z443,Z443⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2128,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4007,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1523,(R u112 Z2412 112),Z3352⟩,⟨⟨Z868,Z4133,Z868,Z868⟩,Z1704,Z2689,Z3550⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3830,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u7 Z1965 7),(R u115 Z2838 115)⟩,⟨⟨(R u107 Z507 107),Z3937,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u27 Z1342 27),(R (R u107 Z2222 107) u123 123),Z3158⟩,⟨⟨(R u7 Z704 7),Z4029,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u29 (R u27 Z1547 27) 29),(R (R u112 Z2485 112) u128 128),Z3415⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,(R u107 Z1774 107),(R Z2724 u61 61),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,Z986,(R Z1847 u108 108),Z2765⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,Z2023,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z579 u108 108),Z3969,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u29 Z1430 29),Z2326,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u112 Z772 112),Z4059,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1618,(R (R Z2588 u113 113) u122 122),Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1031,Z1892,Z2787⟩,⟨⟨(R u65 Z411 65),Z3899,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1204,(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z641 6),Z3989,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u29 Z1491 29),Z2363,Z3322⟩,⟨⟨(R u65 Z826 65),Z4108,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1670 65),(R u115 Z2677 115),Z3515⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3805,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1086 70),(R u70 Z1938 70),Z2808⟩,⟨⟨Z453,Z3921,Z453,Z453⟩,Z1296,(R Z2140 u58 58),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4011,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1531 u93 93),(R u112 Z2416 112),Z3376⟩,⟨⟨Z875,Z4138,Z875,Z875⟩,Z1716,Z2699,Z3568⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),(R u7 Z1976 7),(R u115 Z2843 115)⟩,⟨⟨Z528,Z3942,Z528,Z528⟩,(R (R u27 Z1347 27) u28 28),Z2243,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4035,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1553 27),(R u57 Z2496 57),Z3425⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,(R u115 (R u107 Z1780 107) 115),(R Z2747 u113 113),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,Z951,Z1812,Z2753⟩,⟨⟨(R u71 Z309 71),Z3858,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u71 Z1993 71),(R u115 Z2849 115)⟩,⟨⟨(R Z551 u28 28),Z3947,(R Z551 u28 28),(R Z551 u28 28)⟩,Z1415,Z2287,Z3204⟩,⟨⟨(R u71 Z729 71),Z4043,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1583 u91 91) u93 93),Z2541,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3708,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,Z1852,Z2771⟩,⟨⟨(R u1 Z373 1),Z3880,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1178,Z2043,Z2898⟩,⟨⟨(R u29 Z596 29),Z3974,(R u29 Z596 29),(R u29 Z596 29)⟩,(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2335,Z3253⟩,⟨⟨(R u112 Z784 112),(R Z4091 u106 106),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1634,(R u115 Z2626 115),Z3495⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,Z1057,Z1905,Z2793⟩,⟨⟨Z428,Z3904,Z428,Z428⟩,(R u121 Z1251 121),(R u121 Z2109 121),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),(R Z3994 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1497,Z2382,Z3331⟩,⟨⟨Z849,(R Z4114 u106 106),Z849,Z849⟩,(R u65 Z1684 65),(R u115 Z2682 115),Z3524⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2820⟩,⟨⟨Z475,Z3930,Z475,Z475⟩,(R Z1317 u122 122),(R u107 Z2209 107),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z688 7),Z4019,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u29 Z1538 29),(R u112 Z2463 112),Z3385⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,(R Z1741 u106 106),Z2707,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z974 u52 52),(R Z1823 u52 52),Z2757⟩,⟨⟨(R u71 Z313 71),Z3862,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2862⟩,⟨⟨Z561,Z3955,Z561,Z561⟩,Z1419,(R Z2299 u61 61),(R Z3208 u128 128)⟩,⟨⟨Z739,Z4047,Z739,Z739⟩,(R (R Z1609 u28 28) u64 64),Z2560,Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3715,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,(R Z1874 u5 5),Z2780⟩,⟨⟨(R u1 Z386 1),Z3884,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1187,(R u112 Z2054 112),(R Z2907 u128 128)⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,(R u29 Z1483 29),Z2346,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u1 Z798 1),Z4098,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1638 u128 128),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3501⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,(R u6 Z1067 6),(R u6 Z1920 6),Z2800⟩,⟨⟨Z437,Z3908,Z437,Z437⟩,Z1286,Z2122,Z3052⟩,⟨⟨(R u70 Z661 70),Z4002,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1519,(R (R Z2407 u43 43) u48 48),Z3339⟩,⟨⟨Z860,(R Z4120 u106 106),Z860,Z860⟩,Z1696,Z2686,Z3546⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3827,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1952,(R u115 Z2833 115)⟩,⟨⟨(R Z496 u43 43),Z3934,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1321 u122 122),(R (R (R u107 Z2219 107) u108 108) u123 123),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z697 7),Z4025,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1544,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3403⟩,⟨⟨Z894,Z4160,Z894,Z894⟩,(R Z1745 u106 106),Z2719,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,Z978,Z1828,Z2761⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3868,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z576 u108 108),Z3962,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1423 u91 91),Z2323,Z3231⟩,⟨⟨(R Z763 u48 48),Z4054,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1614,(R Z2566 u58 58),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u29 Z1019 29),Z1884,Z2784⟩,⟨⟨(R u65 Z402 65),Z3896,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1198,(R u57 Z2072 57),(R Z2911 u128 128)⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z3982,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,(R u29 Z1487 29),(R u112 Z2357 112),Z3319⟩,⟨⟨(R u1 Z811 1),(R Z4102 u106 106),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1649 1),(R u115 Z2674 115),Z3510⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3783,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),(R u6 Z1925 6),Z2804⟩,⟨⟨Z446,Z3916,Z446,Z446⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2130,(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,(R u112 (R u107 Z2413 107) 112),Z3372⟩,⟨⟨Z870,Z4135,Z870,Z870⟩,Z1705,Z2691,Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3832,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R u115 Z2839 115)⟩,⟨⟨(R u107 Z513 107),Z3938,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u27 (R Z1344 u25 25) 27) u28 28),Z2237,Z3178⟩,⟨⟨(R u7 Z706 7),Z4030,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u29 Z1549 29),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3417⟩,⟨⟨(R u27 Z900 27),Z4164,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u115 Z1775 115),(R Z2725 u61 61),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,Z987,Z1848,Z2766⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3876,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1170,(R Z2033 u48 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z580,Z3970,Z580,Z580⟩,(R u29 Z1431 29),Z2327,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u112 Z775 112),Z4060,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1619,(R (R Z2589 u113 113) u122 122),Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1037,Z1895,Z2788⟩,⟨⟨Z417,Z3900,Z417,Z417⟩,Z1207,(R u121 (R u107 Z2102 107) 121),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61)⟩,⟨⟨(R u6 Z642 6),Z3990,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1492,Z2365,Z3324⟩,⟨⟨(R u65 Z830 65),Z4109,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),(R u115 Z2678 115),Z3517⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3806,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),(R u70 Z1940 70),Z2809⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,Z1298,(R Z2141 u58 58),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4013,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R u112 Z2418 112),Z3378⟩,⟨⟨Z876,Z4139,Z876,Z876⟩,Z1720,Z2700,Z3569⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3839,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),(R u7 Z1977 7),(R u115 Z2844 115)⟩,⟨⟨Z531,Z3943,Z531,Z531⟩,(R u27 (R Z1348 u25 25) 27),Z2276,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4036,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1569,(R u57 Z2497 57),Z3427⟩,⟨(R u115 Z928 115),(R u115 (R u107 Z1786 107) 115),(R Z2748 u113 113),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1814,Z2754⟩,⟨⟨(R u71 Z310 71),Z3859,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u71 Z1994 71),(R u115 Z2850 115)⟩,⟨⟨(R Z552 u28 28),Z3948,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1416,Z2289,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z730 71),Z4044,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1586 u91 91) u93 93),Z2547,Z3439⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,Z1860,Z2776⟩,⟨⟨(R u1 Z377 1),Z3881,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1181,(R u112 Z2045 112),Z2901⟩,⟨⟨(R u29 Z599 29),Z3975,(R u29 Z599 29),(R u29 Z599 29)⟩,(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2336,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z786,Z4093,Z786,Z786⟩,(R Z1635 u128 128),(R u115 Z2627 115),Z3496⟩⟩,⟨⟨⟨Z162,Z3769,Z162,Z162⟩,(R u6 Z1060 6),(R u6 Z1912 6),Z2794⟩,⟨⟨Z431,Z3905,Z431,Z431⟩,(R u121 Z1252 121),Z2118,(R u57 Z3000 57)⟩,⟨⟨(R u6 Z651 6),Z3997,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2396,Z3333⟩,⟨⟨Z854,(R Z4116 u106 106),Z854,Z854⟩,(R Z1687 u113 113),(R u115 Z2683 115),Z3530⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3824,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u70 Z1949 70),Z2821⟩,⟨⟨(R u27 Z477 27),Z3931,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1318 u122 122),(R u107 Z2211 107),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z691 7),Z4020,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1540 27),(R u112 Z2465 112),Z3386⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,Z1742,Z2710,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u28 28) u52 52),(R Z1824 u52 52),Z2758⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3863,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2863⟩,⟨⟨Z564,Z3956,Z564,Z564⟩,Z1420,(R Z2300 u61 61),(R Z3209 u122 122)⟩,⟨⟨Z745,Z4050,Z745,Z745⟩,(R (R Z1610 u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,(R Z1875 u5 5),Z2781⟩,⟨⟨(R Z391 u25 25),Z3885,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1191,Z2060,Z2908⟩,⟨⟨Z619,Z3979,Z619,Z619⟩,(R u29 Z1484 29),Z2348,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z802 1),Z4099,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1639 u128 128),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3505⟩⟩,⟨⟨⟨Z189,Z3778,Z189,Z189⟩,(R u6 Z1069 6),(R u6 Z1921 6),Z2801⟩,⟨⟨Z440,Z3913,Z440,Z440⟩,(R (R Z1290 u25 25) u28 28),Z2124,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4005,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1520,(R u112 (R u107 Z2409 107) 112),Z3341⟩,⟨⟨Z863,(R Z4121 u106 106),Z863,Z863⟩,Z1699,Z2687,Z3547⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3828,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1958,Z2836⟩,⟨⟨Z501,Z3935,Z501,Z501⟩,(R u27 Z1339 27),(R (R (R u107 Z2220 107) u108 108) u123 123),(R u121 Z3148 121)⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u29 (R u27 Z1545 27) 29),(R u112 (R Z2483 u108 108) 112),Z3408⟩,⟨⟨Z895,Z4161,Z895,Z895⟩,Z1746,(R Z2721 u61 61),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1831,Z2762⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3873,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,Z2014,(R Z2882 u52 52)⟩,⟨⟨(R Z577 u108 108),Z3965,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1425 u91 91),Z2324,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4056,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1615,(R (R Z2567 u52 52) u58 58),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u29 Z1022 29),Z1886,Z2785⟩,⟨⟨(R u65 Z403 65),Z3897,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1200,(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨Z633,Z3983,Z633,Z633⟩,(R u29 Z1488 29),(R u112 Z2358 112),Z3320⟩,⟨⟨(R u65 Z821 65),Z4104,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1650 1),(R u115 Z2675 115),Z3512⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3801,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),Z1926,Z2805⟩,⟨⟨Z448,(R Z3917 u106 106),Z448,Z448⟩,(R (R Z1294 u25 25) u58 58),Z2132,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,(R u112 (R u107 Z2414 107) 112),Z3373⟩,⟨⟨Z871,Z4136,Z871,Z871⟩,Z1707,Z2692,Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3833,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u7 Z1968 7),Z2840⟩,⟨⟨(R Z521 u91 91),Z3939,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u27 (R Z1345 u25 25) 27) u28 28),Z2238,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z709,Z4031,Z709,Z709⟩,(R u29 Z1550 29),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3422⟩,⟨⟨(R u27 Z903 27),Z4165,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u107 Z1777 107),Z2728,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R Z1849 u108 108),Z2767⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3877,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,(R Z2035 u48 48),Z2888⟩,⟨⟨(R u29 Z586 29),Z3971,(R u29 Z586 29),(R u29 Z586 29)⟩,(R u29 Z1436 29),Z2328,(R Z3237 u61 61)⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1621,(R (R Z2591 u113 113) u122 122),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,(R Z1900 u69 69),Z2790⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,Z1210,(R u121 (R u107 Z2104 107) 121),(R u121 Z2940 121)⟩,⟨⟨(R u6 Z644 6),Z3991,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1493,(R u112 Z2369 112),Z3325⟩,⟨⟨(R Z840 u113 113),Z4110,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u65 Z1675 65),(R u115 Z2679 115),Z3519⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3816,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R u70 Z1941 70),Z2810⟩,⟨⟨(R Z469 u106 106),Z3925,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1300,(R Z2142 u58 58),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4014,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u29 (R u27 Z1535 27) 29),(R u107 Z2420 107),Z3380⟩,⟨⟨Z878,Z4148,Z878,Z878⟩,Z1722,Z2701,Z3570⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3840,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),(R u7 Z1978 7),(R u115 Z2845 115)⟩,⟨⟨Z534,Z3944,Z534,Z534⟩,Z1412,Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z723 71),(R Z4037 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1570,(R u57 Z2505 57),Z3432⟩,⟨(R u115 Z931 115),(R u115 (R u107 Z1789 107) 115),(R Z2749 u113 113),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
