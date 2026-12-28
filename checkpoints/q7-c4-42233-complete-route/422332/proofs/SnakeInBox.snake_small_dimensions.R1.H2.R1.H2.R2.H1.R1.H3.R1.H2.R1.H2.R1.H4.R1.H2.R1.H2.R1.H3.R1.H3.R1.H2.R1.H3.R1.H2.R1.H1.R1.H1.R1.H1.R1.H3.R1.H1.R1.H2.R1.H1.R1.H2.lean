import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (lf 1333091880732508168) (lf 13758980293) (lf 9445818464107210014896)) (node (node (lf 385031) (lf 14630838362) (lf 385031) (lf 385031)) (lf 11879702701) (lf 14497136790) (lf 1139548160517701820)) (node (node (lf 1253527) (lf 136351522422836) (lf 1253527) (lf 1253527)) (lf 16711622825) (lf 6241787937) (lf 3293455)) (node (lf 14966579351) (lf 111063963566275) (lf 138004616011947) (lf 3227975))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 7181000739) (lf 100949364644900102929465414) (lf 2048178)) (node (node (lf 1187857) (lf 11275477032) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 138003542139083) (lf 141304358756543)) (node (node (lf 7969822190145161560200) (lf 138552693194836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094074909) (lf 59930162274341) (lf 3244315)) (node (lf 6644097059) (lf 125907840311491) (lf 139104396091627) (lf 3375445))) (node (node (node (lf 581639) (lf 589829) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 132505178595533) (lf 2056315)) (node (node (lf 10134659219) (lf 16644186232) (lf 10134659219) (lf 10134659219)) (lf 846777897163571348) (lf 8389369941) (lf 17249050873)) (node (node (lf 4093878293) (lf 139653681234026) (lf 4093878293) (lf 4093878293)) (lf 8523341855) (lf 16040927399) (lf 3408169)) (node (lf 88253503491431971867082756) (lf 12101424440460528091144) (lf 9298240007368016167084) (lf 3440993))) (node (node (node (lf 630829) (lf 17046683653) (lf 630829) (lf 630829)) (lf 7449468971) (lf 12544200348022960848916) (lf 16846250203)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 1515701) (lf 1135028616360984732) (lf 3482023)) (node (lf 2214846491) (lf 1153025970829459632) (lf 136904835899561) (lf 3473717)) (node (lf 25841275035683) (lf 129206509461699) (lf 140203907735727) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (lf 128105521160359) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 647215) (lf 15704580202) (lf 647215) (lf 647215)) (lf 16174686377) (lf 16711884953) (lf 69826438225983)) (node (node (lf 1253401) (lf 14630469704) (lf 1253401) (lf 1253401)) (lf 4228358171) (lf 193520355377184) (lf 3277077)) (node (lf 2214846489) (lf 55530236715075) (lf 1126029664986939562) (lf 3424585))) (node (node (node (lf 1089541) (lf 1089543) (lf 1089541) (lf 1089541)) (lf 95669055742114) (lf 16040730831) (lf 25233924214)) (node (node (lf 663569) (lf 1187912) (lf 663569) (lf 663569)) (lf 33538661720085) (lf 1126020867820175514) (lf 1153061709118554334)) (node (node (lf 6107127827) (lf 16107913306) (lf 6107127827) (lf 6107127827)) (lf 68723570810925) (lf 13134568224772871192612) (lf 3211553)) (node (lf 11476967587) (lf 1026932878448541828) (lf 130307900350669) (lf 3490133))) (node (node (node (lf 1630343) (lf 14630469637) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 5704933395) (lf 1024123)) (node (node (lf 12013756563) (lf 17046839422) (lf 12013756563) (lf 12013756563)) (lf 12416606359) (lf 68725718556749) (lf 3162371)) (node (node (lf 10805813403) (lf 138555109113976) (lf 10805813403) (lf 10805813403)) (lf 17114325167) (lf 15973810342) (lf 3522857)) (node (lf 99517413499043) (lf 1663051) (lf 1957999) (lf 3309923))) (node (node (node (lf 1679505) (lf 1187975) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 119311307415701) (lf 1711436586065690716)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 1515689) (lf 6376087583) (lf 3178761)) (node (lf 4228112411) (lf 1153024871049330848) (lf 61030211084363) (lf 3391803)) (node (lf 11342766243) (lf 1053955576194228418) (lf 140203773485263) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 8707854109071898132676) (lf 974899)) (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 51133398278171) (lf 14093884496544365527102)) (node (node (lf 1261025489527685128) (lf 16643981384) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228210715) (lf 6778806307) (lf 3277079)) (node (lf 10805829785) (lf 46734412161093) (lf 59930565189709) (lf 3260747))) (node (node (node (lf 565253) (lf 1089553) (lf 565253) (lf 565253)) (lf 3020251173) (lf 14966972615) (lf 141303956185305)) (node (node (lf 1712273) (lf 14630920282) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 6241869901) (lf 1148555359906676926)) (node (node (lf 120407194820755) (lf 128658162139236) (lf 120407194820755) (lf 120407194820755)) (lf 16980091061) (lf 128108474179749) (lf 3424547)) (node (lf 1351717) (lf 1630279) (lf 139104396091621) (lf 3440987))) (node (node (node (lf 684626317392527492) (lf 15704342533) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992677) (lf 1744981) (lf 8255266907)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 12819259543) (lf 139103053766869) (lf 3227907)) (node (lf 10805813397) (lf 17248542909) (lf 16175145189) (lf 3309867)) (node (lf 125906229469349) (lf 58829979607107) (lf 1648386740299874350) (lf 3457381))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 118761551593620) (lf 141304224768237)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622825) (lf 17114587355) (lf 3244301)) (node (lf 10805829787) (lf 6644342851) (lf 59930564976683) (lf 3522875)) (node (lf 11745419427) (lf 7315497035) (lf 9372026984762365821102) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 7449747535) (lf 811059)) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 1482931) (lf 104576584816600607743361050) (lf 141304358985951)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (lf 11585104750432842235930) (lf 1876069) (lf 3490073)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 68726792429645) (lf 3162451))) (node (node (node (lf 1613957) (lf 11274616837) (lf 1613957) (lf 1613957)) (lf 7315267629) (lf 1712209) (lf 140754200363192)) (node (node (lf 5570207763) (lf 15704662122) (lf 5570207763) (lf 5570207763)) (lf 101716973625493) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 2214830107) (lf 139653278580836) (lf 2214830107) (lf 2214830107)) (lf 139100905971869) (lf 127558718357668) (lf 3211559)) (node (lf 29140078370853) (lf 13893165251) (lf 139104396091565) (lf 3342685))) (node (node (node (lf 630801) (lf 16643981317) (lf 630801) (lf 630801)) (lf 1433647) (lf 51132995510293) (lf 16980599019)) (node (node (lf 46732801155093) (lf 16107372568) (lf 46732801155093) (lf 46732801155093)) (lf 104465954128022) (lf 139103053717709) (lf 3326211)) (node (lf 14832345237) (lf 12685090993) (lf 16175145129) (lf 3309873)) (node (lf 8412526037914533249156) (lf 129206509478091) (lf 17114734831) (lf 3391851))) (node (node (node (lf 253969) (lf 1105992) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 14564253847) (lf 139104127525053)) (node (node (lf 10268893331) (lf 119858847760436) (lf 10268893331) (lf 10268893331)) (lf 16711622837) (lf 1144036915530023070) (lf 3162383)) (node (lf 10671579287) (lf 6644392003) (lf 109412288176133265261609034) (lf 3195205)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 132507057856689) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (lf 1333091880732491784) (lf 14832738507) (lf 8892402629997261095088)) (node (node (lf 647175) (lf 15301640199) (lf 647175) (lf 647175)) (lf 11879702697) (lf 14899789974) (lf 1153060608667254972)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (lf 16711622809) (lf 193520355475536) (lf 3326223)) (node (lf 14966841503) (lf 1613893) (lf 1126030764565946570) (lf 3260743))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 14027448523) (lf 8523817079)) (node (node (lf 139273) (lf 12080021521) (lf 139273) (lf 139273)) (lf 1482805) (lf 1126021967399051466) (lf 140204578824415)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 1603340847750594628) (lf 3277083)) (node (lf 6644129827) (lf 125908377182403) (lf 132507057873101) (lf 3391829))) (node (node (node (lf 1122439) (lf 1089608) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 114912791199888) (lf 8523849851)) (node (node (lf 10403094675) (lf 16912449553) (lf 10403094675) (lf 10403094675)) (lf 828761849185206420) (lf 6241820701) (lf 17249050865)) (node (node (lf 6241361941) (lf 16644964472) (lf 6241361941) (lf 6241361941)) (lf 1564847) (lf 15637995687) (lf 3424553)) (node (lf 88255274378863047984037892) (lf 1477220814650114056) (lf 8855504637150434525356) (lf 3490145))) (node (node (node (lf 9887797121271134814212) (lf 17046741118) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 1531274456545656852) (lf 1144052860663447770)) (node (node (lf 99516339626131) (lf 11274879016) (lf 99516339626131) (lf 99516339626131)) (lf 12416622761) (lf 1826911) (lf 3514795)) (node (lf 4228128799) (lf 1153025970829459616) (lf 136905372803241) (lf 3506485)) (node (lf 1324083581899038726) (lf 129207314800843) (lf 17114718443) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 14832738501) (lf 1007735)) (node (node (lf 9961593105864873607174) (lf 1966087) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 136903762026649) (lf 14093884496544902529118)) (node (node (lf 18143619751945) (lf 15301640264) (lf 18143619751945) (lf 18143619751945)) (lf 4094058523) (lf 193520221159456) (lf 3162391)) (node (lf 2214830105) (lf 46734412128323) (lf 1126030764498567338) (lf 3457353))) (node (node (node (lf 73733) (lf 1106053) (lf 73733) (lf 73733)) (lf 128654538801323) (lf 13893198023) (lf 25233924214)) (node (node (lf 1187977) (lf 14227767313) (lf 1187977) (lf 1187977)) (lf 1387141674136125476) (lf 1126021967331803290) (lf 1153061709118554302)) (node (node (lf 10404368998033204142098) (lf 136354072559706) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 1603340847750348836) (lf 3277089)) (node (lf 12013838499) (lf 1026937276495052932) (lf 130307900350637) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 14630821978) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 6107586627) (lf 8523833451)) (node (node (lf 801725406134829203) (lf 92369177608216) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819308711) (lf 68725718556701) (lf 3187075)) (node (node (lf 10537361557) (lf 139654620758136) (lf 10537361557) (lf 10537361557)) (lf 17114325151) (lf 15570878630) (lf 3162411)) (node (lf 125906229436579) (lf 58829040083011) (lf 69826438324303) (lf 3375461))) (node (node (node (lf 1286277) (lf 10200743943) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 121510330671253) (lf 1711436586065690684)) (node (node (lf 117110136316053) (lf 128654135607336) (lf 117110136316053) (lf 117110136316053)) (lf 1515673) (lf 8523604047) (lf 3227913)) (node (lf 6375596059) (lf 1597507) (lf 61030211084331) (lf 3440955)) (node (lf 11745435815) (lf 1679437) (lf 140203773485231) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 1695823) (lf 1007699)) (node (node (lf 1302663) (lf 16912449543) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 104576584825608357357961290) (lf 14093884494345342271550)) (node (node (lf 1261025489527668744) (lf 16912449608) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11585104751533025017898) (lf 7181459523) (lf 3408153)) (node (lf 10805813401) (lf 55530505183301) (lf 59930565189677) (lf 3342667))) (node (node (node (lf 1122437) (lf 1187973) (lf 1122437) (lf 1122437)) (lf 4094009387) (lf 16040714439) (lf 141303956185273)) (node (node (lf 1204243) (lf 15301640209) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 8389369947) (lf 141304359002361)) (node (node (lf 86871888846994) (lf 16107995236) (lf 86871888846994) (lf 86871888846994)) (lf 16980091053) (lf 130307497435301) (lf 3457315)) (node (lf 29139809902627) (lf 43435608825923) (lf 132507057823949) (lf 3490139))) (node (node (node (lf 756683911430455428) (lf 15704563818) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 51132995625029) (lf 1007723)) (node (node (lf 46732801122323) (lf 119856968712216) (lf 46732801122323) (lf 46732801122323)) (lf 12013854871) (lf 121510733455517) (lf 3252619)) (node (lf 12684894365) (lf 12819308721) (lf 16712016101) (lf 3522861)) (node (lf 125906229502117) (lf 12175256455500821782594) (lf 16175194347) (lf 3506533))) (node (node (node (lf 1679517) (lf 12080021511) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 120960574849172) (lf 141304224768221)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622809) (lf 14967070879) (lf 3260685)) (node (lf 10805829783) (lf 5033746499) (lf 61030076801099) (lf 3350935)) (node (lf 1368227) (lf 5436448837) (lf 141303419363561) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 3154485291) (lf 7449731147) (lf 679987)) (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 12148170915) (lf 104576584825607806998102042) (lf 141304358985919)) (node (node (lf 6789122479188201341064) (lf 128657088397396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11585104751532353863706) (lf 59930162520133) (lf 3522841)) (node (lf 2885984291) (lf 97926681079912863791333380) (lf 68726792429613) (lf 3195219))) (node (node (node (lf 73735) (lf 11275378728) (lf 73735) (lf 73735)) (lf 4094009381) (lf 5436465225) (lf 140754200232120)) (node (node (lf 1812127763) (lf 1966097) (lf 1812127763) (lf 1812127763)) (lf 103915996881045) (lf 51133398294557) (lf 17249067257)) (node (node (lf 1946378261) (lf 16108044394) (lf 1946378261) (lf 1946378261)) (lf 1135011022027194524) (lf 129757741613220) (lf 3227943)) (node (lf 55528357437477) (lf 1630403) (lf 139104127590605) (lf 3318163))) (node (node (node (lf 237573) (lf 16644087928) (lf 237573) (lf 237573)) (lf 3288719399) (lf 1531274456545771588) (lf 16980599003)) (node (node (lf 46732801187861) (lf 136349643374616) (lf 46732801187861) (lf 46732801187861)) (lf 101167016493206) (lf 139103053717661) (lf 3350935)) (node (lf 14832607389) (lf 12685025441) (lf 16712016041) (lf 3375413)) (node (lf 8412526040113556504708) (lf 120410282221763) (lf 16175194319) (lf 3441003))) (node (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 1450033) (lf 14966907031) (lf 1153060609606910172)) (node (node (lf 10268893331) (lf 125356405981236) (lf 10268893331) (lf 10268893331)) (lf 136901614280873) (lf 6376104017) (lf 3211535)) (node (lf 12819095707) (lf 13356277955) (lf 109412288176133265261609002) (lf 3227973)) (node (lf 1333091880732508196) (lf 7315497029) (lf 141303419314385) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (lf 97318121824421) (lf 15906480331) (lf 9445818464107209818288)) (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (lf 16174686383) (lf 16711885013) (lf 2089087)) (node (node (lf 1237139) (lf 139650057355316) (lf 1237139) (lf 1237139)) (lf 136901614182553) (lf 193520355475488) (lf 3391763)) (node (lf 8191210140627843104918) (lf 42336097181763) (lf 1126030764565946538) (lf 3342663))) (node (node (node (lf 1597603) (lf 57349) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 14027448519) (lf 2039929)) (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 33538661834773) (lf 999920078253801626) (lf 140204578824383)) (node (node (lf 6107144219) (lf 125358956118106) (lf 6107144219) (lf 6107144219)) (lf 8389107757) (lf 1603340847750594596) (lf 3440925)) (node (lf 87650737709102135901454371) (lf 125908377247941) (lf 132507057873069) (lf 3424597))) (node (node (node (lf 1237127) (lf 14227767301) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 6107603027) (lf 8389615723)) (node (node (lf 12013707411) (lf 16912621692) (lf 12013707411) (lf 12013707411)) (lf 846776247694688404) (lf 8389369933) (lf 17249018097)) (node (node (lf 6241624093) (lf 16913399932) (lf 6241624093) (lf 6241624093)) (lf 1564831) (lf 16040648871) (lf 3457321)) (node (lf 99517145063587) (lf 1477224663142154248) (lf 9298240007368015970476) (lf 3514795))) (node (node (node (lf 1286289) (lf 139271) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 121510599237829) (lf 2072701)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 12416622745) (lf 6376087631) (lf 3547567)) (node (lf 6375612447) (lf 1153025970829394080) (lf 1117024664621449384) (lf 3522869)) (node (lf 1324083581831888902) (lf 129207314768067) (lf 16040943823) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 15906480325) (lf 974947)) (node (node (lf 1302673) (lf 1966215) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 136354006204568) (lf 14093884496544902529086)) (node (node (lf 1261025489527685140) (lf 15704342600) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4093992987) (lf 7181475939) (lf 3211543)) (node (lf 10625473221738958618640) (lf 55530505150531) (lf 1941613) (lf 3490121))) (node (node (node (lf 172037) (lf 139269) (lf 172037) (lf 172037)) (lf 128654538793122) (lf 14966972619) (lf 25233924214)) (node (node (lf 1319057) (lf 14228267092) (lf 1319057) (lf 1319057)) (lf 1387141674136125460) (lf 1810525) (lf 1153061709118423230)) (node (node (lf 87421711769747) (lf 138553095848026) (lf 87421711769747) (lf 87421711769747)) (lf 12685058221) (lf 130307766132933) (lf 3359011)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 139104127639757) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 15301640197) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685025453) (lf 6107586579) (lf 8523833435)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 12819308695) (lf 105181121517887267174711324) (lf 3195139)) (node (node (lf 12684861595) (lf 139654889193596) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 130857454583974) (lf 3195179)) (node (lf 99517413531813) (lf 58829979623499) (lf 69826438324271) (lf 3391845))) (node (node (node (lf 1417349) (lf 10201653272) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 120960776315076) (lf 1711436586065559612)) (node (node (lf 117110136348821) (lf 16107503656) (lf 117110136348821) (lf 117110136348821)) (lf 2039993) (lf 8523603999) (lf 3178765)) (node (lf 4228112407) (lf 4765294659) (lf 59930565173323) (lf 3473723)) (node (lf 11745435815) (lf 5436448843) (lf 17114718415) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 5436465227) (lf 1007667)) (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 417827) (lf 104576584825608357357961242) (lf 115457101795695841518534718)) (node (node (lf 88520954929301) (lf 17046683720) (lf 88520954929301) (lf 88520954929301)) (lf 11585104751533025017882) (lf 7181459491) (lf 3424537)) (node (lf 725166411895472272) (lf 55531042054213) (lf 68726792478797) (lf 3457359))) (node (node (node (lf 1220741) (lf 10200743941) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 16040845519) (lf 136904835801273)) (node (node (lf 1812111379) (lf 15302008932) (lf 1812111379) (lf 1812111379)) (lf 103916265447603) (lf 6241869853) (lf 141304359002353)) (node (node (lf 119857371906203) (lf 136354743648356) (lf 119857371906203) (lf 119857371906203)) (lf 16980091037) (lf 129757943210180) (lf 3178789)) (node (lf 55528088969251) (lf 1468216364241534982) (lf 132507057823917) (lf 3539291))) (node (node (node (lf 237585) (lf 1966085) (lf 237585) (lf 237585)) (lf 15906349229) (lf 51132995624981) (lf 1007707)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 12819161239) (lf 139103053766861) (lf 3260675)) (node (lf 14832378013) (lf 12819308705) (lf 15638241449) (lf 3178801)) (node (lf 6641602578041397330052) (lf 12175328513094859710530) (lf 140203907735787) (lf 3539301))) (node (node (node (lf 1679533) (lf 12080701492) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 14967054535) (lf 139105067049149)) (node (node (lf 1237015) (lf 12080185396) (lf 1237015) (lf 1237015)) (lf 12416622761) (lf 17114587343) (lf 3293453)) (node (lf 12819112095) (lf 5570617411) (lf 61030076801067) (lf 3547567)) (node (lf 1433767) (lf 6241787981) (lf 132507192074417) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 7181017131) (lf 7449731143) (lf 13651140118577370775602)) (node (node (lf 1695919) (lf 10201735192) (lf 1695919) (lf 1695919)) (lf 12148170899) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 7969822186296669536392) (lf 16107864148) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 59930162520101) (lf 3162395)) (node (lf 6644080675) (lf 97926681115943859833552900) (lf 13429720636300764741676) (lf 3227987))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (lf 7315234853) (lf 5436448841) (lf 136904768684216)) (node (node (lf 5570256915) (lf 1966225) (lf 5570256915) (lf 5570256915)) (lf 6936804533563976614036) (lf 68725718605853) (lf 17249067249)) (node (node (lf 2214830101) (lf 136355146301546) (lf 2214830101) (lf 2214830101)) (lf 1564735) (lf 1062977070777794724) (lf 3260711)) (node (lf 55528894308389) (lf 1695943) (lf 139104127590573) (lf 3375457))) (node (node (node (lf 368645) (lf 16912449541) (lf 368645) (lf 368645)) (lf 7449485359) (lf 1531274456545771540) (lf 17114816747)) (node (node (lf 83417800140907063963435012) (lf 138548666662936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465954029718) (lf 995415378645057692) (lf 3416479)) (node (lf 8117414157133615939732) (lf 17248493745) (lf 136905372803301) (lf 3391797)) (node (lf 8412526040113757855876) (lf 129207314784459) (lf 16175194287) (lf 3457387))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 26941189365801) (lf 14899937478) (lf 1153060609606910140)) (node (node (lf 10671562903) (lf 128654940913716) (lf 10671562903) (lf 10671562903)) (lf 136901614280857) (lf 6376103969) (lf 3244303)) (node (lf 14966579355) (lf 13624713411) (lf 109412288167125515646877738) (lf 3342661)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 141303419314353) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 647199) (lf 15704342535) (lf 647199) (lf 647199)) (lf 16174686381) (lf 14564368537) (lf 69826975096895)) (node (node (lf 1302679) (lf 14227767368) (lf 1302679) (lf 1302679)) (lf 4228358187) (lf 1585318752055590944) (lf 3227925)) (node (lf 1318945) (lf 46734143692867) (lf 1071986469458493610) (lf 3408201))) (node (node (node (lf 873787397950718084) (lf 1105925) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 14966989007) (lf 25233924214)) (node (node (lf 401425) (lf 589841) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 1126021967399051418) (lf 140204578693311)) (node (node (lf 6107160603) (lf 128657491050586) (lf 6107160603) (lf 6107160603)) (lf 8389107741) (lf 1603336999258325028) (lf 3178785)) (node (lf 11208532131) (lf 954875284410613892) (lf 139104127639781) (lf 3473749))) (node (node (node (lf 1368199) (lf 14228168788) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 5704933443) (lf 8389615707)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 8389369885) (lf 1157564759124410608)) (node (node (lf 85837127663781805736280084) (lf 17047617662) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 2089151) (lf 15973810374) (lf 3506473)) (node (lf 125905424130211) (lf 1477224663142137864) (lf 9298240007367613317292) (lf 3195235))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 121510599237781) (lf 68726792364093)) (node (node (lf 117110136283283) (lf 119858042454056) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 8523604059) (lf 3383707)) (node (lf 2080595991) (lf 1153025970560958624) (lf 1925227) (lf 3359035)) (node (lf 11342766243) (lf 981897982156300482) (lf 16040943791) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (lf 8560118009301034123428) (lf 15906611405) (lf 974931)) (node (node (lf 1433745) (lf 16643981319) (lf 1433745) (lf 1433745)) (lf 434227) (lf 1794139) (lf 14093884496544902398014)) (node (node (lf 1261021641035644936) (lf 1966152) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228276251) (lf 6778806339) (lf 3227927)) (node (lf 10805829789) (lf 55531042021443) (lf 68726792478821) (lf 3162443))) (node (node (node (lf 303109) (lf 1187845) (lf 303109) (lf 303109)) (lf 1417261) (lf 16040714443) (lf 3080313)) (node (node (lf 1450129) (lf 14630469649) (lf 1450129) (lf 1450129)) (lf 1387137825643986964) (lf 6241869909) (lf 1153061708313116862)) (node (node (lf 120407194837147) (lf 139652607492186) (lf 120407194837147) (lf 120407194837147)) (lf 12685058205) (lf 130307766132901) (lf 3391779)) (node (lf 801734203301724323) (lf 1026937276964839556) (lf 139104127639725) (lf 3391835))) (node (node (node (lf 79791760533807327459983364) (lf 15301910628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 12470404363979179180050) (lf 1040507)) (node (node (lf 29138736029715) (lf 10201137176) (lf 29138736029715) (lf 29138736029715)) (lf 12416508055) (lf 121510733455565) (lf 3219847)) (node (lf 14832345243) (lf 17114325151) (lf 15973531814) (lf 3260715)) (node (lf 125905692598437) (lf 58829979639883) (lf 1648378493627121710) (lf 3424613))) (node (node (node (lf 1679493) (lf 11274616839) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 120960776315028) (lf 14020088513050138345532)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416524441) (lf 14967070927) (lf 3195149)) (node (lf 6375596055) (lf 5570601027) (lf 59930565173291) (lf 3506491)) (node (lf 1384615) (lf 5167996997) (lf 17114718383) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 6376005711) (lf 811091)) (node (node (lf 1695879) (lf 17046683655) (lf 1695879) (lf 1695879)) (lf 417811) (lf 104576584825608357357895706) (lf 141304358985967)) (node (node (lf 119307280507017) (lf 119860995244116) (lf 119307280507017) (lf 119307280507017)) (lf 11585104751533024952346) (lf 13060772240729089523746) (lf 3473689)) (node (lf 1335331) (lf 55531042086981) (lf 68726792478765) (lf 3211601))) (node (node (node (lf 1351813) (lf 10201636888) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 8781650092566125297862) (lf 140754200363224)) (node (node (lf 3422724115) (lf 15704342545) (lf 3422724115) (lf 3422724115)) (lf 101716973740197) (lf 51133398294605) (lf 17249067261)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 129757943210148) (lf 3227941)) (node (lf 55528894275619) (lf 13893165251) (lf 139104396091597) (lf 3178845))) (node (node (node (lf 368657) (lf 1966213) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 46734814781461) (lf 17114833147)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 104465954128038) (lf 139103053766813) (lf 3285391)) (node (lf 12684861589) (lf 17248542881) (lf 16712081641) (lf 3211569)) (node (lf 8412490009117514285188) (lf 113813212455107) (lf 132507192090831) (lf 3359083))) (node (node (node (lf 918828892453732484) (lf 589831) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 14967054487) (lf 141304224653533)) (node (node (lf 1252017190627065862) (lf 116560312827956) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12416622745) (lf 17114587295) (lf 3326221)) (node (lf 14966595743) (lf 6644359235) (lf 61030076604459) (lf 3178821)) (node (lf 1384489) (lf 7315529805) (lf 141303419347177) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 7181033515) (lf 7449862223) (lf 2056371)) (node (node (lf 927837191354318982) (lf 11274616849) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466531) (lf 138003676373211) (lf 141304358887615)) (node (node (lf 7969822190145161576584) (lf 136353669906516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094074925) (lf 55531981545509) (lf 3195163)) (node (lf 2886000675) (lf 117111747289283) (lf 132507057873125) (lf 3277139))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (lf 7315365933) (lf 12396576851988690042896) (lf 1153058409375531192)) (node (node (lf 82814444134824463330082835) (lf 16643981329) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163571364) (lf 6241820749) (lf 141304224751857)) (node (node (lf 4093911069) (lf 138554169589866) (lf 4093911069) (lf 4093911069)) (lf 8523341871) (lf 16040927431) (lf 3309863)) (node (lf 55528894341157) (lf 1477224663142154308) (lf 9298240007368016167116) (lf 3408225))) (node (node (node (lf 368669) (lf 16912523388) (lf 368669) (lf 368669)) (lf 4228243499) (lf 1531270608053633044) (lf 17114816731)) (node (node (lf 83418980732527781374738436) (lf 139648178307096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465551376534) (lf 1135028616763637916) (lf 3449251)) (node (lf 1302559) (lf 855787295642878112) (lf 132506789388457) (lf 3424565)) (node (lf 1368103) (lf 120410416439491) (lf 140203907735759) (lf 3506539))) (node (node (node (lf 253959) (lf 14630469639) (lf 253959) (lf 253959)) (lf 1369121227842879504) (lf 14899937430) (lf 1153060609606779068)) (node (node (lf 10671562903) (lf 16107601972) (lf 10671562903) (lf 10671562903)) (lf 12416524441) (lf 6376005665) (lf 3260687)) (node (lf 12819095703) (lf 13624729795) (lf 109412288176132714901618730) (lf 3162439)) (node (lf 1333088032240467976) (lf 14027432139) (lf 9445818464107210014928) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc15985bb08be1d8442686170dc21f4429446cf8d9e27e443046cf890a21144208031005a00ac3678a6908c61e843d187a90dce1b7437188170f0e1d8c3c184e309fe0f041d884828f071a3c308878294d300bc01684ad098212bc42e88490cb619fc18e8331107a0acc147875f062a1b7c3b546cf806200b401581130e261b743d18463095a1304257885d1092196c33f831d06621b3a533c9af000926d628083c69343268437087611369268624083b1006200ac4d04a658982118a531c6610c412986173863c94bf16cc03b4a5d866219fa3a4c80303fe1b96372874894b7167c30147438ffa1d0a4ecc55b13b129664f3898c94af16dc5204a55868e281a529c9590ebd277e4ac87a4939b07bc2a4499f94861d02412c4f50bda1aa238fc3c1108100064ef80008e1b07bc4e646cf907a016e017802d0056044c1598003945e1c4a000c85900b6059c000882501ee1c34367871f0256000c07a899e94a309cc04f4a4f8dbe1f024cfc031005a00ac08987130e2a1b7436f875d0f461f044db883d0e8a293c5228485133d293e1a386c110c2217427384b30a0929362ab8636949713ac524c509148f10643454a4585f218ea517c80d0eb91e0e517802f005a1e0a4dac02f005a26d431d4a2b94561d6a521c80d0f9929062dc8076947f18ac51ec1131477200451cc7c50e3128de36f87fa8e3b201438e4a358dbe1fec314441f8d1e107c3464a33811604ac37d8a31900e1c7a517c55710a928b61eb838093a318ac4e8868e94571b9c40b868e94530cc41708362944f0e9403b474585320b9c16c41858dc21d12001c003030e048c07a818513a7209c4e9496f89de0f8c25548278c8220bc41383490696027c324865309ea217442886b712de1aa20c2c9d3030a19544244a25873e11b2511c5bd00ed28262ad86d3860218e2001c6d3067a000c07a802f005a281c41e830f055e282441c81ef14430ba416e4a1f89b219ea0c2c82f104e13c432f84a70956120c0c286b106fe100c215896f07d128763368a1b8ff2285e406880a9423154c2a34a058eba26da416c9b710791b4e4ef88590006059c07a805b005e00b40158001104a03dc386870f0d9e1b4c38f86fd025620b4306860f0c22285c508499d890a18f2416c02f005a00ac50b883913f22184273882d107a0a3c502482d93f221844178827105a00bc0158825132a281c0fa8345013e104c1de808b09021214422899d0f421e8c37386dd102e1d0434a825d03f127e617686bb068e0b740fa89f89433121431d4a1785e207bc2ad82db137e0eec4a9499d806200b44ce4a15851e0aba508c839142220f4502ca05055d284e24283010c79284617c8031005e00b401581ff0e821b743d187cd08be149c422884d090a283e2a9863c941b0be431c4a0b8d7618e24efc00301ea277a4ffc4e70d1d277e017802d13be20e44ff862310c20d1c503883d141218441574a09805e00ac502ca050eb9281e14c82e105b1281636e8a038e8207fa4efc1ef139a20f414789df0c462184500c2e9068e0b724efc1ef13bd27fe017802b03fe18b44e1c9c30e8927f6279848293f70a241b449f9905e209c4fc84f509ee027a4fcc82f104e120c1de8545013e0d2c35749f78dba27d63fc862a93bf00bc01689cd13be20f23b2c6e50ec927ce1808289042927c62d8860893df0ccc03b49ed93a218aa4efc62d0ff220343ae82ae939b0a6417182da8007000c41c81df139a21642ad89de93d71b8c3d449e98d8218ea4f3c45f13cb1f443f587a693831aec36089c093c70abc4f0c7a90f8a1d8a4efc109105e209c014830100a20854144885493bb1e1c4edc80d0f45276617d863c93af0abc29389d592e61d824e9c64f10c1273641c89cd03be2104018802b0a960ec44d683c293a31fdc4e7c819102d27362ac88549397149c4bd862c939313c424149c7896619b24e2c78b13871fac3ff49c190c2190c42e49bf904e00a44dec2a1053e009a39dc7f50e7526ee36089b985da18e23c1c9b50c711d9e189873d8dce1d9a36bc6b70cf5000e0b38001104a03dc38886d70e7a1e0c00149b7851e1d1e017802d055d0226360800585da18ea001c031005e00ac0028003104a0794044825b10820ed410183c30f1a1d1a4dac2f9055e20f24d9c4851363154c31b49af8d8a21523c6c6e30f1926b63c586e10ffe18ba4d5c5a71353196433e49a785f2269636286388f031fd43c049a385c2265a4d0c78b078621024cfc845133b111422f499b8c5a25e64bc875c9333022c37c86cb0eaa09fa4cbc33106d1265614c82e705b5264e32b86b713230cc433e474f8fce1d3a4c7c28f06460aaa4c6c3950a4d262e196807692fb100c4be4989890a11fa4c3c5390a6e10342da8076930b14e429b840d074d260621989809307188c34647d790321f5a4c0c277013d25fe286857e92fb101433d497b8f9a25e640687f892bf257c0094977819a11724bac0cd055d25ce37087d092c7004c0df896292e3135403b496f8bd617a404f496d8df625ae03189698d9e1bba364c6c90025259e1f2858892cb004c4b1c0630d92201437645af900a1b222d6c5af0b5a01da4b0c3df0701257e04586cd100e1bea4aec6fb0115256e33489598dbe203a4abc37d0b052556080848092a707bc2a5495181d611c24a7c0350186052c099808d00ed) (q (ReplayFast.packedGroup 6 0xf940134b21811e024431082d305a2153c35685f092b7190c4ad4af18532188235ac8bd15e2230459086b511612c9632689fa95e32c945788004956f02bc056833d156d27c62e489f0964b1b045904b23816202bc2c6858f0c06174c45c4b2180ca01a426f4b1f943618ba58ecb130db92c6e32b86a893a7189c4e9845a963307442aa853893ef27dc22e4b178aa2182258ac5d91179265e05780ad05f2265a37ec6fd0115256e4ad86269627286c3134af78aa214d2578c8b100ca01a426e84df15e222f435acaf71192195c10886b50bb21aa257bc62309ce193451a8623016202bc056881d0d161a3c45e85c9067a1b0c57b4b118d8622f257bcaf70c092c363e0850a94eb1adc53a47c38f8a1f0a562c6bb015e02b41a38ab785da0d9a54fc6490cd9205e18e866c8dbb192455b45af802616bc39342118dba08444608b0d0c511b9e370868a8dbb2a7c56288c51192190c58684e3095a02bc05687f70ff21b9c36e881710161a3c336833d063a0d7c170832311492c3e1dd848084232c2c1084b0d953e2324108862311822c2e2428b09917a2c1e2ab86c50c6d2c1650b87be9607154c57dc2ed0c792b161088091011a134427c46df8dbe1fec3174a9f953e22f233bc0cd0ced2aae0808a6e953f019403484f109be210635a86570f9b17643d1c3470d551bb62428a4c8cef0e0c238421180d2019410884f109b9084657d88ad09c601a403284dd093a127c45e82110b4202c405786770ba61812365c489108119de33b85a10be6160a33bc5d30ced084646486cb042222e2365c0b1015e188c46086bf0aae18dc31c860915e61224173858d0b62228444e88a5153e22d2108c8c90c9612b4433882f01420844345868f0b9209942e589f11182189c3fc87fb0dba1b7c3d187cd0f8214140b1808b0df21b2c37686770aa222d4454850d159a0e544c68ab108c608f409e80628cef02c405786070cee180a4f8c0b1015e1afc294c5570c0d084605880af102e206c37386dd0f961fdc31388c10d7e084445a855d13e108462ab850d0ace2aac31b8211158a14a2580ca4f0c4d2bfe06c82ae95fb06f415589d513192aa6554862c934702bc05689a295f701a403284e095f3019c41981ab03a92bde33c8364949f293c3fd4af5872a116a579c0af01560bc454a4aab8b1e2aac35f88c495e312144604aef94e22302576c1f30a9d2bae0f9854a95d318ac3fc86dd0f9a1492573c50d0a492b9632b86b50cf91ea63d487cc95c3277c3374add95ba2304570830105f222840de88a495c32b744608ae10c722b8e36288bc95c32b744608adf8aae22f24acc9590f9d2b763d4821095b70e4c2914ad787a2126a568c6450b1e13043344211842222840de8ad715a12b66322858f0cd52b5e17088a495a70cc41624ad1842222840de88a5101606c445c8ad3118a19142c7866b063a2b4256ac44708922592569c211114206f445281b106622b4614c82be959f0a6c14e8026959b14342c883970a452b2e06682c2959312144564aab816202bc5554ac7863a0afa562c48511520e544564ac38ab222f2108c21111792b0619e82de8d9b201c366496d92da022a108c1b1015e02ac2ac81ef04210bee17d8216957f03541564abd895e116a55dc4e3094d2ae6376806292b7256c3fd4ab7864619b255ac1ef151d2ace06c845c95630e542914aaf864619aa364c6cb0d912ab631380d915532aa44004aab8b1a182445e4aa993d61172553c55111692a9606c82ac9547148c4f2845a92df19844b74aa1843a088424a8493024a04a41e883cd12c92a7e30681bd15362a764ea85249537184406c81bd055d1e3e402878e95330df420083ac943f069c16782c28b6f1b0c54c89ef0b6e287a54cc67f0cfa136c52b4a9785d22a560f7821493df0cd44f74a938812101c29a4a918bba07c42a44a8f85d20b5a502c3bd140904be09784a4951b102c1d34a8b8776151c24185dd0bb6041c04f4a8988160eb2542c5dd0c0d16f654085bb0b7a2a12543ca810b7216dc542c97100ee2a0e19a867e950319ec33e833312e129fe025811294fb12144914a7b8cae196c4a584e7125529e625584a30906031c26b813292e3135c4b84a77869217843574a75868e195c3564a7386620b02538c6230c4d29be243848094db17642ff4a6b93ee117a534c1df03fd299e07a870c948305542078a40948f0a241b0478b8fd61e2a502c5db0a8d27ee4f6868a93f3077c2a749f78c5e274e4ed87f89383094403b49af89122686181863a90830bf431d482783be0b6a3aec6690dc3273c40444ff891218f2000c4ff0c16000442c862b09fe03d43278861104e1854017802d0ff21b743ae82af140e20f227fc00110b213fc017802d0dc21844416c2af0fa31d743d4c6dd0dc71fe431746e193ee281227fc00110b203d441e8a07068e2184311833d005a00ac31587f70ffe200437386e10dc6205c3c587190d1e13fc0894417882e291a38fc2f513f51c0e018802d14c913fe018802b09c613fc24183b10e3d1b6e04586db0e051e0e1918314800303d400089c10f52121442289d30f051ea64e0861513411b3e14d86208003000407a89af14ce121442286cf067a1e0e3c187a90dc61d8c3a2882c8f0720bc018802f005a00a423184ad098212bc42e88490cb619fc33d831d06620cd4199858d107a) (ReplayFast.packedGroup 6 0x41416c48338cd60c8c25988f88feb008414e87f49057011402382dc903301cc099480d8092011c2a747ed83521fb2403c1bd131d2016238846f08161ff624e84d3049201da3fac0e70fe70b0c160825103ad1fc61d4846c8fdf0f941c042498b0609242c547ed848a07523f5c65b150d009e42b80268fcf211c3f347c990be1f223e3c85b0f8d1f1643187c48f77214c3dd47b390861eca3d7c83f0f5d1eb641b87ac8f3f213c3cf479d90761e723cdc84b0f35027e419809e8ee720cc3b940438066010a029c03300a501460198050809f028c027404d81460132027c03b009d013601d804c813f20ac04f401f803e027a00ec01d013d006e00d809e804f223401347e790fa009a3e4c895004d1f1e44880268f8b226401347bb9112009a3d9c879004d1ebe43a80268f5b21b4013479f910a009a3cec871004d1e6e44080268ee721a40134095812a009a049c093004d01260248026808f011c01340438086009a04bc097004d0116022802680c71dcc03140138ee6004a045c7bb01151bce3f386f28db31f9c36c46d58fce1b523c8c7e70f211c163fa87048da31fd436847378fea1cda387c7f50e1d1c1e3fa87068dd71fd43754517900e145a396c8070e591d36403874c8e4b2014392474b900a1d2a385c8050e151cce3fe87328dff1ff437f4799901a1fba380c80d0e0102fe40680be8f2b20343d74769901a1da2398c8190e611bde40c86f68eeb20643d642418eea09023b8c7750ee11c6e3ba871a8ea71f143d944218fd610820d2c7eb034918763f9861c8e671fc430e47318fda187228bc7c70a2d1cbe3e48516889f1e7c227472d8f36113a392c799089d1c163ce844e88431e5421042418ea609020d2c73303491c0639781a48dff1cc40d246f78e5a06920a3c725028d02fe38280be81171c0404546f38dfe022a031c6f700c51bc637880628db31bcc03140138db2004a36ac6d500251b4636880129543194c5504a8b803e2a2a525c623149529060568a40964b188c5924a878d862a1a59bc61f166d287e14f8a1e8da715843694b4f853e2d3a07ec2eb01f929de35e8a7684ff029c13f418d814a063206fc02d01bd070601781c0838700bc0e140f7807a03da0f1c03f03c5079601f81e4876b01041da439b80620e6a1ccc03107310e76018839c809f00ac027404d8056013221fc0a9087d037601680dc96ff19743104b7d8c86260a4cbc6c1132d102605884088f9f15443e74a8d80722a32579c55b15e52a2601c8a88875700e41d540538086014a221c0b1088503be01a80ee81e300d407840f3806a03ca145c0af051501460218050832b02b40ca4981809226021d3c039074d077601b81dc92cf19844b343ad80720eb21d4c03907510ebe01c83ae83b700dc0ed41d7806e075a0ecc03703b1075601b81d496bb00d45ae4b2188022c8254cc03915312dee2b0863c96f30f8c2514b77877a153a5bac5a10cf92dce1f1858296e310d4213860688531804214860896d70f8c2f285828fbb1fac3ee480b901618aa3ecc9cf0d151d7e3fe875e8df720343ec46ef8c862db42e5808b0df6201c3778b6b0b2e1654031480b90161fe2086c0cf0219290633e8a410cfd16962d185a500ed1be637c808a96df0f141e3836d07392db6263832b0cd92dae335866906560ca4262806296d313b43474b6781aa0cac156414382860ab237ac0630f761bd25b2c6170a452d8e259891696c3190c33546cd8d9a004a4b4c06312d21d5a3bdc7f50ef52d7e06682ac8ef3201c3bc4b5d8186052c0794b5b8c8e12cc334480b901a202c3354b2589ce2c925acc4f10d612d5e103836696ab0edc23e4a5f87c20e022e0c5b514bd16fe2df80750b811dfe402877e96a719842c24b5183de0b5a5a7c1f305bd170e03980710b852d36268867f1697129c2518255029a25f403b4b49901e1f04263866d027e14125a3c60b0c2a18ac4bc82aa968b136c26c807696870b0c15f815701e103f61a280fd05b126164c28b41807214e2204c40908852a8e2228aa28fdf1fbc30e4b3f872a24224eec45b13ba0f0a528c04714a12cf601a803908e12cee2228af48007000c1564b39890a11ba59ac17f09052cc60a684a88df3201437c4b2186fa0fa258dc035007211ca3f2c8050fc92c2614782aa93cb116c4f285268d671acc58d4acf8c8a163c3344a798c8619a252dc83310d22b3a3e7c0b1015e174c52d47a58ffa1e9238cc5e316351ad63fe87ce8c631ad4108808d106621a438c88c11662196c5848b35090618841698a790a9618c42ab8b20966b2cd459847158ffa1c5259bcb29137a0dfc2554b3196121c64460806500d212142704b2d8d7618ea584c719161223023fdc28f05591e263fe87888e332cc459688c90c4618ac462806500d213842568b2d1192190c3fc880d101619b418e86690b1a20043e287190ff61ff440e88bd042202c405780ad0dba229414c82e106be0b0419e80cd08ce03ac4c1847f113a172407a88a9021e180c025855911412cce05880af0b1a181430485d30aa222e42c788b496631ad432d821116622ccc2414b3196622cd635a865b16670eec4de86209663040435a84d10c4a0844597c48d08f92cb645e85d904221ad445e865f0d7a1aa2595c64b0d1926f6419886913792ca60468065164f0a840994a798906041432d829f14f2))) (q (q (ReplayFast.packedGroup 6 0x2c9431385cd0b961fdc37e89cf06821a3a1cec1a516de2ed41ce892d126e139c42e88c31126251422786ed1291113e0de850d0c521fe43fb8a43145e273c2928bd916110e761ce844f09ce24ac2428a4d12511c962428636889f0e7422787250e82206c5da868b0b961a3c19f8341037a1434606876112e614942c98776981b2ed4347833f06822c2418f87778eee2f0624280048eef223c45f89110eee022c02587590f0b09fc1014725976a0e7422781bd0a1a0a3c5218a2f0f32149c1b782af01721c923bbc85b1182250c46d85b7090e04045f3861f090210c407e84f88e4b06f42868a430a4e00c429285930b2216345178567051e19dc5848485090e0c74190885b1182223c45f89430d061bc426d8b450da20a1c0cb81d904ae08b404c8343032a0d92227c935090a2934499439d851e11445da839d09ce249442488af0a1a06f431487f9148628bc3cc85250a4e0aac15780b90b22164c1b783210e4a2ae21cecbb5051e114431487f90fee290c51789cf0d1e1a2c1a0833f0b960e74492887f115e242428681bd0de61cc429382af01720e24227439d867a18a43fc8a2f136e20043e187ff0f161e54521828f17e61ddc1ce890a8eef0a3c28681bd0a4a0aac2c68569063a0c2434184ad092d0e765df8451116a213c44189330db616dc3be87850c3e0ed41ce8c0511a90e765df804b0eee0f0c21e839c834b2dbc5da894d125e24140d284e509d22f0460689390a1a0a3c47981bd118e225c43086290ff21ffc5218a2f0cee061429282ab090e16442c9832111be245455c804b172e1be412d81fe834b24144a681a5181b252c24286370aae251a33bca43145e149c33b82ae834b0a3c49c88f3037a231c44b886108a218a43fc87ff1002290c51787c3055e0aac5e0831d06420c7c2868bf30a4a1e64293858d0b22113434186f115721b4425687070ef60884281850501be0e640d2843b0312078437c4be7890e2f7e080847e96df2f7c5b784e7125a22c4494855117cd2fce289844b0f312f960c6850a97bf2f7c5b7cbe512991dde2848b6f03121be43bb4be597ca251c4648be697cb15444a34bdf93662f7c4788949176a2f944f688c50d1617242a3854912260ef41dd81df03ea07cc54987c90c4e0a8400d87ff01fa061446e804b040209ec303894497cb15444a24bdf976a2f7c4808be513da2fca605c4b1180d302608080ee980f10f42814bf9961206c429b4bdf97f22f7c40e8a370c4e23044a18be7911a16c4502853515260e9430489ef050e2d143414bdf97f22ed434585c90a8e22342a483bd07762a4c5ff8bdf17cd300629c853504a607525efcbb50d161724347833d125223b40f9880d17be0a84175886897ff16c42ff4a939526110a5fccbf917fe15444944bff98022ed42a88bff17fa1a3c19e810105d612042a182dc980b0bac601c10105b130062438bb517f215444948bff91da2f7e5ef8bfd903a28dc313894297bf0a3c28c84510d1e1a2c5ef8341067e172c31388551176222c48788d912ba1be43fc87ff1002012c3bc8a2f0f161f0c5b7843d178a14140c5896b17f70c7c0dc82aa978b12d44b581b9178906661018201033207925b7c50309622dba5fcc55117cd2fde226844b024e257a5f9c68b0b922fcc47f4bf5923a2fce2d886010a9214dc1438bf183e607525f6c6590b4e160c33d867d12fa2fb25f7c6590b4e19ec33e853508162fb60ad84dc97d70364257845c97d3243442188a917792f9e49d88bd10ae2ef25f2c55111fd2f8e3a586c90a26088a5f0c3a307012f7e34585c9128616c42a885350bfe151c1d28bdd884a110a5edc52512ba16444b54bd98d1e1a2c2e585910b260c845ebc34117ab0cfc4b64bd390b623045de893c92d307fc101825b12d209fa5e8c929179f0bb45e6c5570c712f2e2ab88fe979304a44b249a1891626825e3c8d7113a20dc5de4bc5896a12c455c831f16112f0e13d818706cd2f0643188c9177a25025dfc0a9014a14225dec6591766136c26c85ad13de19f25ddc8b1003e006c00e879a9773212443f88af11ce24ac0de862b175e1fe25dbc28f0f312ed63278655125d2ece32c867b0cfe0cd42d64bb1831a1b643954791831a0f543c8872a975f0a3c4ed8a2f0f320abc584850f0a22036c069831f0d922ae425f8bad872e116a5d0c50f17412eae435889b0272234a5d4c727031904e622284af0a06141420b86f30e56063409c813d092a11745d3c7a50f612e964378839113e188c3478341067e189c5d1c4af0ff220044ed87950f321f0c22e84950926143c2888503016a10544af4ba18a22257a5cfc505149612fc4b64b9d896624aa5cdc4f509ee007a5ccc0ed065e0b025cbc04b04052e56259892e972705dc0ca4b918b8201dc1d2853a971f09c413a81ae971b07c42a74b8b813a10b45c4c58b049208a25c3c431085a0e025c2c06f00d6137c58d4b83809201142404a87950e2e064a0858f12712d060be8132950f250444a893891331eec3cf88958a1a148a448c93b0b1e24ca446c03716811ff600c86610ffa21e2444c43509f2060429f8480910b00dc01a82c2910317cc2fb858290fb0b04163829b03ad014e055805290f30e8c1f284730b06092425485a9129d21d6259892490671924419866890e300e41d1882a90db11c40ac846c8ffb084426787fc90d3) (ReplayFast.packedGroup 6 0x257437e86f90e4e0acc42589e31566116c22e80db12d62b5e1f98be493c7130c25f896a90970a3c5fd42b3922e22bc43f8849051e111c22486d103660abc58480db01b2115418f818d12d6142c21e890884fb078c13e862b0ff21fdc40089cf0f861a2c1598779124a24b42e48ad712511de631587f9145e290c312828f037a2ee4389c2af0c2e115c29342b38d1e0cfc1a08bbf0d161e544ed828f088a12bc38081390f32124c22d845d0a0a002c041857307de036c3c8427d83c6245c49086290ff21fdc5218a2f0f2a273c347868b056609f448c42b38b9224742a88bf484fb21ec4558845108e22b40de8b09089e0c74184891b0cb22ecc33e84ad0b1a125430b852484832ed41208921125a2524273827d0d1e1c044d788dc84fb139c257844510ba224c147881d103620843d287330f2a1f0c5598493092a23740928129024e12244258b6e84830a3c5da824104fa139c27684eb122e212443f88af12561c4c49289d712ba1bf437c87790e1e26c446980d913c60acc1e48ab303721e9c3d5878b0eca0ab41908ab91212012c1c88aa1887a0f1a159c0d9051e13f426184bf15720c7c0dc82b30eb61d8c39889eb1472117c53f83710735278e27684e7088e112443f88490d9a06cc14780d9055e1d8c51c8909009603dc08749d7867e1a342e485cd17da249a4d8c489136126a60d981b915a91c4e273828f037a275c38983c913511c4e4eb84e709fa26a40de88af10fe212406c8baf0e2629fc48449d789ce0a3c4eb89a9037a0364157876313d62cfc23149d78c2e06f422a845313ad09f613e8bd1125516be4f0846284fb2ed434585c90d1e0cfc1a0828f04fa247c44788bf088a12bc380813912221f043df87a50e661e5422d8493072a15cc49a8bed127909f65da868b0b921a3c19f8341051e09f422284af0b5e1c045b7848911aa2eac5f687c10f7e235c39987950ae6124a380c4af088a0a3c06c8ab30f421eac3ba8765092a0c2415645af837a001424483c91756233c3e083950f4a116a1e4c0d913c62aca13ec7011371090641087c310361e5440e87a5051e16bc48f8859111e22fc4958445095e139c3998ab3092a124c0928129024e0f244258935048224f432c8bed0b4e19f433d858902b6091c13884dd0452102c0d4853a84830de440d879510462a8428a83cd079e15b436686c91572257418f81b904fa0902425c3790a1a144436680130e521e4c0c6850707da10541ea45af903a16bc2738917109624942a988af10fe21243af87150f4a0a3c31b848911a6242406c82af055a29fc0d981b9064213f4559846312d20e4455c45af8b5e245c4258925115e21fc42488210f8620743af87a5051e26c424488d31212036415782ad036206cc0dc832111622ae44b4845f0706154c29c4969888e112436448b1897e301a425c8b1109620743d2828f12d2185c2868927176612b455989a9935e234a4b4c1bd103a206c3cc875f0d6a149c22b82ae8b5f20743d289690b5e26a422284af15662dbc24488d711aa2fbc2ae88d896df18dc5b7863a9353246448d89a917dd16be40e87a5174a122440e87a510360a3c5f988210f861e543af874717b211142578733092a2acc2828515024a04a4093886b0b5e06325ecc91917a7154c4dc4ba58c6e18ec4d48445095e2acc5b7c3030aa623524d4c553123125a64b481bd103a1d7c1478b09063a26a440e875f16120c7c190828f055e1d1c41087c31036185c288850f16de12245df8bd301b22e925e9cbbf115a211c43d891b11a2241c5d980cf095a1b44281843d0de12dbe30b881d0ebe0a3c1578747103618ec5b780d90606226c5d2c86b175d26a640e86b510361e6429284450b1a26a448d4969837a207435a881b051e14343cc8445108a22ac5b7848911a2241c02585250b221d7c3a18b0906420c7c4b44b6f8c6e1c062ab891c83c70a3c47888e511ce139c0f188ef13da1a2c2e4870111d223b456bc551140a2a4c5ff470189ce11145d241e3979e23b20d2cb6f176a06940f188fb107e229448188f90e022ef447e470189ce23845e289010c5214344518873114a20f441f84510ff21ffc3fb8a43030a273c347868b11fe0cf41a0833f0b9616dc37e808b0c3e1dec3ac8ad700220a540da82210e02149429381df0b22164c16b839904fe0bac5cb88cc95af1e545e9861b052e0c3c56b86d097a72fcc3cc8bc7889a1b425e2cbcb0e490c362be830d092d078e0d28b6f176a078c5ec8bd3181e30340de828f0c521fe451782ab10021f0c51c87f7139e1ffc0c2868f067a0d0419f8309178e24b45f488c311260a3c155831d136e121c46e8913172e09ec1b2818714961424282895d0df210f45e24be9945e0abc066879508de19dc256861709292f1e0de8a2f05560c741578c11090e2efc5f48bc700962e5c06781ff04f600fc1b281871496044437e870f01ed304651782af019a1e54521847108de19dc1c184ad0c2e14ac24a858d1352249a607c937116a213c5de8930981b139c42588b1125a2ef44934bd397a62524526c485149a25125e9cbc117a50db61b683b497b3078c47888a110762ef4475439d8c5223ba0f1c1a516de2ed41ce88e911ce078c3bbc8ef090a293447641e390de20e444f8b250c4e1ddc2e6873b03c61fe4286828f0f322fcc22686d1036e0884380477789ce)) (q (ReplayFast.packedGroup 6 0x212c3bc828f0e8e20843e1881b0ed2196c0d98bed17ea19fc18e82ad062a0c4c06981610a0a12fc22a8ab917c61cca5fac1bd0c62196c5fd4bed8cb60a3c33d863117e908960f1868b103a1d7c3bc828f0e8e196c1128ab717fe2c24157831d0cfe19f425684d717d92ffe345865b037a2fd45fdcbfb0cfe0cd45d54bfb89ae2eaa5fac81d0ebe196c33e867b063a0ccc5f7c2ad12e203645f4c9af106d089624781e30d16207440d87690ebe1de414787470cb62fbc18e8b09055a0c540de81b301a604ac3908333066a2fa44338631116a1b4433d82250b4e22e25f4c1bd17ea06f40d88039109e2fa429d4bf58cb6253c4b8867a97df078c345881d0ebe1de414787470cb619fc33e84ad0c62135c5f482af17db03642c688210f86207435a8bab0a560e5c5df8bb10a092fa60de8bab929e2e9642785b110ad253e32d8a570b7a24ca3dcc1bd0a49089622385130e6503ee32d848908fe11f407f80fb026612ac215837f07d22e0c2d6822516a51de6147832101b60ab20f1c83b0f7102fe0d280bf0c9e23243bc894c817f06940f1894f017e25324fcc2eb11b9113e00f801b008d02fe2278011924223c44a48ba509d613b427186290ff228bc42587ff030a0a3c00880be8e5b0ab409d8314802323c44908be9145e0abc2e48921091e2f9c46e80cf13f2230c44989210b9a2eac4ae80110a2a1cb43cc4be991e206cc4788be917572f9c46e88c31126173437c808b0eaa1cfc489827f04fb07940258200817f23c44a489210c521fe4517884b10021f0c3fb89cf0ffe061437d8769091e21744618893051e1a3419f895d0df2022c5f387550e7e237405f82ab055a06cc06780d50e9a1b344b583cb0a2615e41fe83f704fe142c0f2810b040102fe4908be711ba230c449868d067e257419e88f1129228bc42586fb10ba0a3c1908309060e25ac05f82af019e2fa45d5851304f902fe4a4828f055202fc5f4c93f0cc2188414f82a10f920f945eac3bb17c102fe37d885d10be230c4498bab0c2e144c13e80b3017e03d42418b4f077601225d5c57b07e215fa5d2c4eb09da138c47889490c521fe4517884b0ffe0614521885d1186224c49b81bd167e0c845d285c9166227e649f86610c42244c5f3829f054223743e4804b077627e40ff4ba58fee273c3ff81851186224c346833f0df21d545f3827f11ba2e5c489444f91e225242278937124223c431487f7139e1a3c19f83410d161fe4517884b10021f0c3ff878b030a0a3c5ed8bab055a03345f483f517a91d36518874d04460c6405a812a87eb248442e88c31126123c2e58ba512ba1be4269896b0e4e0fd25f4c13717492eae347833f06820c845d54bdb8b9223c4462885f03620abc0668bdb127e19843f6858b0b0a0f742d5853300ee134c2394bdb8b92230c44985cb128a1be42a887550a9209fc0ef81fa97571a2c5d585cb17ab251449f8bd18b3e2e8a5d5c92110ba230c449895d0df225ac3938bab1797172442f8ba5128a03942a885490a7207cc1d18046975724842478bab07eb11cc1c183f51226063421e8bb980960f1a5d5c4d3174b231442f89450b822e8e2a88536889f252431487f7139e1a2c2e4885d1186224c227893f0cc2188414f82a10f920f94124858b045207d45a6c3bb0a9d29362de8938929f29344a74b318a1a17345ed4a4d949a196c268867f063a19ec58d8b31167e2d342de85b111792d362688b1b116a2d2e3f58932967f06f44cd8b089663134458d88c115af1fac4a14abb837a14aa526c4d116361ee645087eb11d9078e0d281e3149a24821fac85d1186141428483f500c61ee426641e383c623243bcc7791245078e0f1894e946709845194a2b85da0d824ebc65b0cfe2d2c33d494f908e22b43f5891c83c7196c14784d10cfe19ec12a877900d22ce40f1894f15751de632d84d10cfe19ec12a8b1b169a1de42d385bb00ee05340ab84a908e610b459047798cb6134433f867b04aa2c6c5a6877902ae01dc4be84a901862d023bcc25509a22c6c32d8473081a0ea403b837d1661078e12a831d1636121459c846d019a055c2068077055a2adc51541a5976a06940f1890511ee20f443988a3120623e41f789010ef223ec31388f711f212bc22284e70ff21fdc3ca89cf092a124c347868b061e17243cc8bed0ae623f23bcc4af088a139c31387f90fee1e544e784950d1e049c19f830f17450fbe5e589b884fb1454366827d12b90ace222862b0ff21fdc4ed8795139e116c24a84930d1e1a2c09383ef08362f5213ec33f0b9a260a120c5d30a8d078e14781a5176a078c4308897118e23cc4a68923125e11142578241129618ac3fc880113b628bc3ca87990f862acc22e845b1096036c069837104fa13a415989390ef22c2418e89ab1282145436a86c90e562b5c55c4779870606c429d85b1128d0ace0de8bae84fb0dc4249850307de105455c878f0d9214541ea4241924612bc22288f3118e225c430828f048224e44d888df01b20f24559827d03621eac271871b122a012c08780f50aa614e44c2837b090509f62578445051e0f2455981b303721e844ed87750e621efc24a84930a060494094837907da2592120c28f037a0f244d788de83c706945da81e3048209f427384ed09d6245c424887f115e24b43bc89250c561fe43fb880113b628bc4e787c313ae) (ReplayFast.packedGroup 6 0x223c45f816b82d60686275853c82d71be40d0895c817f069405f816a93e312b44f84b4b8852110a55bc39507851bde12e82630402012c47a416b82d6240a1c5c6f912ba278c1c58a8115510e2e06b80d103432ae41c586cc82d7229441f87eb11fd03ee288850f0d9902fe0d280bf01f623c44a681a111ba1bdc4a48ab702d52a0622384490d9905ae06c828f091e1bdc4a48a81055a1d8c51c875b139e1cf43b081850c9e230c4498b4b062a0c4c347868d02d60984275895d14622dbc53f891296df05ac0c584fd025611241e440bb817603da5a5c33d05da244c0258a7f1786080a56bc763147227ac3b0878b12e603640258395181a26d64da8a7e95032a0455bc1bd17a624da54ec3830a712a0606c828f055e1d8c51c8761030a0c741768913009629fc101818704f60da237bc0d90c9e21744618893051e123c31687f90fee20045178ab7139e1f0c3bc884b055a0abc49b831d03661b545d7833d06820cfc2e4868916962e7c2e58187127e25141b28661050e0a142cf85510b0a15240fcc1ad0451068624788f1034226bc4a441a18c561fe4517810910ba230c4498a4d16122174461862b0ff228bc425864f11260424526819f067e0d043fb89cf10021f0c3bc894f09d625744f186f915721ba45a582eb067a1ffc0c289db051e0c7437b879906c2068413d81f908b60e440274a4d8c561fe4517884b0ef220043e187f7139e193c0d986d5175e0d0419f8689129d1bde30b862b0ff228bc425877910021f0c3fb89cf0212193c42e88c311260a3c0cf833d06820cfc183894f09d60bac0808b4b05ba077c37b40fb817e069407d864f0ca6250443188c916de16b422a40fb81f623cc526894b051e2324431865b0b7a2dbc4d784551272237c2c685ad037a03644a082af0a1a2a72526c8c9118e225c43088630cb618ac3fc8ab714991e1614f82a10f891cbe0f181f3090613bc22741e383e60ef422740fb81f60a3c24781e30e5e2b5c31587f90ffe1fdc4008a2f030a273c3e187470ef2212c15780d918262a045f7819f06820cfc4a784eb0df2257437487270eaa2ae44f1818d0a1610f40278784929f253c0c68b9e833f0a3c31587f9145e0abc06c80d310961de43a388010f861fdc4e787ff030a1da44c1868f09da13ac5ff8b4b0df2257437487270eaa2ae451889e3031a04ac285831b087a067c027827f03f1304e1478a2f0e8e304455b803b007e07fa608c0a3014e080a56bc8c110b62b5a607c1e503f530361ca845b0c2e26325ffc25d04c607ea5fac26112d91cbe147848f005e06f40d981b917ea18ac3fc87f71002276c51789cf0f861de45408bef175e1b543448341067e2e7c4a7818d01b22d2c20b85cb0a0612fc4d486f506e31e6422f83710e5d2d2e31587f913b62d2a5f7c65b1052219c2de88828dab18ac3fb89cf0d1e13ac276868d0ff228bc3bc876913b606cc017828f0daa1da44ed81b9036606f4017828f097e278c4d486f512ba1e642e682610e5e0dc418982a908bd2a0632d8831014216f445946d595021b54223845b06e21e6236ac6d50da21c8c37e812b17dd2fd632d885b118216f449a4bef84c20c6a5d9c62b0ff2276c554846312d20e5c55c4baf8c561fe451787790fee273c4ed868b0d1a13b4275833f16971be437e895d1572278c1c58a810da12ade5178a43051e06f43898bae950311240698aa88717111c1c5845a945710f41df49f1863a19fa4a7c7270e521be44f1853d882e140a22ac65b150108964d788d681f7078c112853d1456138c344845513e2196c14780fb0cfe0c74584875b0e7a2d2a07dc94f0b1a12b407d89af156e20da07dc4ad129e16345b787eb01f62ade06c83c9055e185c54e40fb92e213542e480fa9457196c22a894f145618c455b867f0d1e0c7440e8bab8ebe2c22515c4550b1a196c5d5867f063a2c243b0897317de2ecc515884297df1494295850d072a24325d5c45517561a3c19e82ed13722fd431d4bab8b1a2dbc147881d1036208435a875f0f861d1c29286170a1a2efc5d788290b5a221a22ac65b051e19f433d83330c6225c401b80390a7611544274b4b862a048c2534a2b872a14aa29ec65b036206f44a7867d0cf60ccc31889710072213c2a9853c81f701b407d88d8929f2e944a789f193e222f24a7c65b0b7a2d2a112c22509c6253c5d5868d067a2adc5f7828f145626e45fdc55710ad28ae22a89d70cf225c41278a2a88ab196c33e867b08aa0ccc256876312e227ac00a801700320bb431d8489106e1ecc06c8be3872a118a5d5c65b103a1d7c584831d0cfe19f431884d71756196c40e875f16120c7433e858d0cfe18c435a84d7051e1d1c40d85250a1a2fec414883117c52fee3f585ad1275253e11284e303c606f44a7868d067a2adc5f7c2ed137218ec5f78bf5174a275a5facb6f0cf20d8c1b0824f0bf20a2c04c848903292fbe4dc865b0cfa19ec199897117db154c427494f83c606f411284e30cb60a3c40e881b0ebe1da422a8ba516de253c318867f063a129c0918ab706292dbe32d84d71505115632d867d0cf60c74199863117dd08960f1865b051e1a2c40e881b0d6a1d7c3a3884b044a01e403f845516120abc18e80d90cfe19f4318858d17c62fb42de883709122dba5f6c9af11a92f8e2928617175d11561a0868b010a01fc03c881d0ebe)))) (q (q (q (ReplayFast.packedGroup 6 0x16721d9c75f0e8e2d9c2628ab90df213ac3a584ad0366089411187330dde15c41ba868b103e108421d8b39120d013e3af8323051e0ab424783b310261f0c5d7804f098e04f428284e317823092027c3b310261f0c40489cf0ebe212c1478747067e0d04027856f89d6068420b84c517621422027c3230ebe2c240d9828f10961d1c3a186f301161bf44ae872b0e7e1d64375896b031a1314285843d04fe013c60743b386461d7c58481b3051e0ab44258747067e0d0436e8b6d0cd613143fe8ab912d61b643a587290e12063406f800701721be439984eb044a0c643b787710f86208c52442258ade088a015c48f0ed6203c40e86dd095a0ecc3ad876314720894015803d007621ec0878711819a2ce2015c0010dba1314191866b16da123c05d8710800300b40158001021d1c4634583230cd6163419f8341091e1bbc28b8bc10e210f761ee84428e23246c33087108a2f0cfc1a086f312ba1c8c28b47118b92104c48e85570bfe160c086c3ff088502ee19f8341051e13ac27e86f312ba016c391871112d608d418c812b01760432112c225175f21ec4d0886a844b123c1d9875b101e1b7426284ad064619ac5b6881d0ed60cfc1a08c15044a2ebc3458c270a2e268441a45178dba1314191866b16da0cfc1a0828f12d61bbc11a859b063204ac05e800d001e145c3984c27935e2342112c33f06820a3c19184e309d62574613896b046a165c18c8123094e19841124c27935e20d2612cbc311a10ece40786dd095a0c8c1478747055a30740668b3910f506b60d6880f146e0ecc53888be876706b4407875f10261f0c40489cf0e7a20443ee8a370f121d0c1d9411d82020472611c5cb04450ece191828f055a18ac1d984c716ce04f446d850507830bac5b743b38c56247c1918b0903660a3c156884b0e8e123c1e084ad098a0eca1e0c88f067e0d04147832303421bcc04586fd12ba1cac39f875912d61d342ca83c10a0a06340858c2184fe303e0f282008783223c271868917ce236c06786d10a260f2c2bc41ad8dba2db425684c510f206b43af8789146e0ece43c828f0e8e212c19182ad019a25ac19f83410c56247c447895d08de11cc1c189110876303c067804b18320ecc1e04c0f923e121c46d4879851e0c8c45f88ab014602a431587f90ffe28bc3c582ad019a11cc1c18803878e229a0d6c28f035a200c016802b00021d1c3b18a39021d200e0d6881d0ed61b7426283230cd62db419f8341091e0a3c401803d001200ec447862b0ff220045178a3910961ff408886f5063213f43a8868b0ad6088a401c48f183a1d944018761030a20743b583230cd6163436e84c5095a2db419f83410c56247c42d8c210d161724377893d0cc2303c117859b126a21e43108b53053e0a8404a8228981f207434585c90ed6163419f8341091e0a3c5a98219181e0c62610c33f06820a3c19184e309d625744b582350b2e0c6449e8123183f19842534c1d903a1dac36e84c516da0cfc1a0828f06462c2442587fd036625ac37a831912ba1d4427582230dde1a2a0d6c6dd098a2db40d688db10d620d4438c33f068221c260ccb09109626fe0d9896490e318ac3fc8a2f109625ac4ae84eb175d06b636e84ad067a0c8c4df81ad111e21ec59f82eb090e040444182d9053e0a84438846c937f21644228b3f090e0bac080884d05b226fc1d1846c981f25ac37a86d90e721d5c3f08723025609fc2ce800d037a303a3fec28f10960ab436c80b50e4604aa0d6c341067e2db460a881d0ed60c8c335858d0dba131419e848f051e040460c868b175e1724377896b109608d42cd87650632200c095862b0166247c42d893d126a121c5f382eb16a61ff45c181ad05b9306e5af846e975f20743e08729175e257260cc33f0682138c2758be712ba247c4b58c179336212a60ac81d0f821c8c38e86f30e4e13ac5d7c417031a14220d1c0bf034623cc5cfc4c10dba203c51b875f051e0c8c31382ad100e252c06c89391362237a0d1c0bf0c922e7c5d7405f851e203c404875f0e661cf418a8313034615d4111805f037204ac06982b097ff0a3c19186f30df21c8c5ff86dd0cd613242658ab90ecf212c11a87670eb52ffe147880f10121d7c39e8bff06292ebe147832309821b74404873d139e0c4c346868f04c20e7426086dd1012273c34784eb09da1a34191828f0e7a0c4c130831510261f0c407875f0f4a123c3818bef175e227c43786f312ba1c8c09580db056211740cd8a809827036c1584baf8f4a2fbc34784ed09c61a34130875f051e2c243bc884b055a06cc06c8baf178712245ef439d89da130436e880f146e2f0c1ce4bff851e1de415680d302552fbe22480d308b92f0e26086dd101e1e9438188130f8620244e78a370ebe0a3c191862716121de442582ad111e22fc0d980d302d52e7e05f8649173e0c8c26086dd101e1d7c5e1828f055a03644d788ca9787130436e88130f8620244e7880f0ebe1e9419f8341051e0c8c3a38b090ef2212c15681b301a603644d78baf913621ac0b5463f891218fa5cfc1a511de10662608b1c849b14143458503030e10641b183670df20934393833b026e06325b7c85b067a138c29ec10105b2120c14f82a1077620aa0d2c4c10dba204c3e18809139e203c51b875f0f4a0cfc1a0828f06462c243bc884b0e8e0ab40d980d30c4e) (ReplayFast.packedGroup 6 0x23bc176801314322392009c44501a61ccc249819d0345000e00580bf0c920934396816b109221fc457856f14e224ac001875b0eca273c40a874d0d1d000e0b588af10fe2124396801308a2201c49289b111a61d9c347881b142e000a126c013178209323f0cbbf0342141437c813d1751093619f8341067a0a3c19186650ae612cc36e880f1012204c3af8a370eea273c3e187471612212c15681b314e2223c45f824d0e9f1ddc06786e189ce0684281895d12d61b341f6844b0925093645f888f09ce236c175824c8ae724ac38288af10fe21244cd802b1839004e1478323002605ac424887f115e245c26086dd10121cf44e783130d1a1a3c20f826109da2ffa0b5c4b309ce1b74370868e802718ec009891709661b74407875f100e2f62009c28f0646130436e880f1012204c3af8775139e1f0c3a38b090ef2212c15681b301a605ac27384450d16124c399841b0ae60de43a783d50f26018c43280128e9f0fb4281416b81a6130436e88130f8620244e7880f0f4a0cfc1a0887f115e05aa31dc1a5122e247c1bac4b30e0a1b720d1c41b06f2257a005c1a3001623cc24780bf06ea059c4a582ed14fa18ea3a5c323051e1c4615680cd0e0f1b742568b3882cf266c58e8323051e0ab442586490e5a231c43084c5146a1bc43b58707062a18ac48a87fd016a20040b3816101be28e4025811086eb068c005892311e602fc112894b06ea203c3af880712720dde392855d128d0dd649188f3044a252c19186dd06ea1d843b1878b1472248c4d788df14fa0dda0b6c16d02c604421bbc4ad08de11b40668383122a012c4da4375895a0a3c38882ac844b2c4c19186490dba2db433584ad098a266c1918923051e28d43b588c7112e21843248b0910960ab40d986f10dea0334383875108e60e0c31589150ff21ffc3c5822501be306402583c306ee0dd43cc4225816a02e418c879904be0892382c80f005728dc538400b8346123c05f86490056002c38288e48e4300743ce47059072227c14783230e5a1c14347881d10361d7c50b876916120ab436e8315062608c40cd80b5098a1bc437a86d90e6e1d4439181c302562b6404282228e0b1cb4437889f051e0c8c27684eb0e0a203c404875f0e7a273c156831506261a3405a8a328e0b13ac27684e30e5a21bc41c889f051e0c8c36e866b095a131427d85750c5623bc2428b3908da11f4066838307620ab447187610f160efa2bac28f0ff21fdc5178769139e2c24189868d047a2fd2005c6490015016e00e87c680171f84247828f06461cb43878003101e20243af873d139e1d1c584884b055a201c18a83130d1a1a3c0d980b504c213b409587210e461c1c3a780df044615d4399870500161d9c4d988b280071cb414783230dba19ac262874b00061a3c40e881b10421c543af87690f861d1c1568315016a2efc4b588230de1000e36e84fd09c612b4147832300b621e40518be71672262444d80cd01ea000c08848798dba13f427684e3064619ac3a584c50e5a0a3c3a686d9000e00f401d872317ce04ac435831502221c543b5472d851e0c8c39648238ffa1e5c38389068e1f123c14783231046203c40487150ebe1cf44e787471612212c156831506261a3434781b3016a0984276812b0e421c8c383870f0e9e037c07b82230aea1ccc382800b0ece029405181109047123c14783230dba19ac25684c50e9621e4411868f103a206c41087150ebe1da43e18747055a0c544b586d9016a1ff43cb8709120f021c0b3816101be1424088804b087d208e36e832309c613f4411805b80b62f9c41a48238ade1d34315888e8fc31f84377472d96da203c404875f0e7a1cb23f0c87b11562114247828f0646309c3bb87670d1e207440d87150ebe285c3b486dd062a13143fe816702c2044402589068eef2db45298b668ecf13ac276828f06461d3440788090ebe1cf44e782ad062a0c4c34680cf14651d3627584ed051e0c8c36e866b098a1d2c4b586f512ba1f843a6868d103a206c3af87690ffa0c523a6c28f0646173413083130b3a1dac3af88068e970a3c3b346ef91562114247891f14e215be14783230ff21fdc50b8a2f0ed2273c36e8b6d062a1a3c26284ed0ff900ae0d180bf0c9200ac472856f0eed1bae40987c30a091a262628c068adf123c05d410b890e042a05dc86f1072227c19f8341051e0c8c2b7862b0ff21fdc4008a17145e1da44e78a390dba2db43358b09055a131411e80cf01761b6455c86f50d161c8c3a587e10dde04ac2ce8319036e088a2b7c86f1072227c191862b0ff21fdc4008a17145e273c3e186dd16da19ac58484c5047a1082015c1a3017e1924015442192d615bc4ae43b38aba26e2085c10105b229bc16e829f054211b41bd8046809f138c5f3402b835a00ac5e088aa80570cf4247802b0e2a1d0c027810b007a00ec01f811105da061c1b3827b0401042e191828f0ebe0ab40678b67161206cc42587470e860cfc1a083b31022202440987dd0e7a273c3e183cb0d16042c3fe8ab906321d2c61186f882170cfc1a084c503421414045810b0e7e1d6461043cb867e0d04147832309d61a2437e895d0da225ac3a683cb0b2a144c2bc43b386460a3c3af82ad019e2d9c066880710962c243a3833f06821b7433584c50ffa2ae437a8c190df21f8427583b306321dc4411868b0dde)) (q (ReplayFast.packedGroup 6 0xcfc1a0833d182e18ac3fc8801145e1f0c4db8bbf129e20a4433841b10d50186256864f051e138c27684eb00c223c444f883910de23bc472865b094e048c11988cb0c5a03643fc8a2f0ed20ab418f89e306f20204346423390de20e444f84eb09da193c29e868d010228d43b5408186360c54119826113c62572030c061082a13f406c8081014628fc45f4081891e0202030c41509f6138c25688210c5601843ff80a311361e2c080848310470ec41e288a69043252442d88c111b6196c2538b5d00a60404175811b06ae067a36ac8c110b61082030c4eb09c612b42478c170c561fe451789b713c6018419e83791052224c43582eb0cb6040425182d909060a7c150837f00910176005805d0daa1c9c20a88058c9e1a3c19f834107de03643fe864f0c5a0e2c40087c303411b5639386d508291ef61478321157d1b5624780d90ffa02063de83ef01b213ac276864f051e18b41c587f9010228bc36a82ae8ffb02a405280a30a16044c38a87c08f7b0cfc27584ed07160fba3a6c48d08fd0e2e06c828f0c5a305c3fc880113b628bc51c89b7055e06cc1c5803d0076043a02ec00b00ba1c9e47886f78d8623b229ec83b1142108619e841a80bb002c02e8415084222fc5808bbe8843193c347833d017e216c46088db08370bac0cfc10105b20b745a782a103ea20ac39783bb13f902fe327868f067e0d0460b80bf0c561fe44008a2f0f8626dc0cf894e80bb002c02e841592421b0c48e405d8016017420a80a9014a22fc0a3cb010a15017602e8147015202945864415891e01841f7c94907831b0c4a140618c561fe451789b700c2067e44981918d86222a030c64f149a067a02ec14700c201720a3ca370c560f0446d4061817e018446d40bf8c5625e43bc406181b60c8419e84e300a60bac0808483026e0b6430f829f054203cc08d8187028e048c255837f10561f24361885680bb1f0405f8c17111e236c175806100ba193c4388b6e817f02fc018802d08c627844db40bf817e0bac09c40bf867a138c05f88290a7a21aa05fc33f067a13ac27684e306f21be44b58727031a142c21e80bf0273237436188d8817f040416c8483166e244c42187eb121d002e05f86490016241409c88f703222f1448083ef07e300ac40e43ef92022c4c47c84e7120212cc4518873107a19b41938a71149e08d20c8c00b017e1924482813911ee2f140c8437986820cfc4ae4377882e10741e24191801624140c8830f903a28dc159ca711201068e1a187908323002c48080bf0c92241409c88f7114621cc41e88e1032218ac3fc87ff100228dc50b81850f86068c3478b4906820cfc11a84ad098a0acc48286490d161724347833d0cca104c52585cb030e23f447f8661061e0c74335858d16a6091c19d8157029a129c33088a5107e13cc3c881f50a9e11d4402430f907e0d9414287910cc213cc08384a3094e2d3c1f28131012508d6347833f068219b4334850303420c941fb896c8347238431587ff030a1fe43b48a17091e228c439883d09da13ac0d184c5098e0c2c34686f712ba28c44b583250cd608d41898317052e04aa185c8a310e620f419f82b392ba25ac192866b047208f45cb88f4834713ac27688e10c5620043e187ff0f1606143fc8a17114621cc41e866d0cd20c74192832703461a3437b895d12d60fdc1fd8bb911e9068e2c684eb09da228c439883d067a0cfc4ae896b07ee165428588ff11fa061c33083650c420a14143829f054208a44b387ae8323240438288cd027223dc41f8191095a013c347833d02170bac0854191919a04e447b88a5107e19b418e81a30d1e0cf40c841a3809e233209cc8a3107a13041bb88f909ce111409c89010346207440d8821142e1e543e188330cda1254249823f07e20c9c18580630e661e4c1bc856d07aa105428141a391f2111427384c1114621cc41e868f0d160d0419f8bd311f6068c419866d047e1d34193830912d612544ae87750f7a06820d1c80f10121dd424a849302520c3c20d8ba10e6504e622284e70982228c439883d056604e440e881b10421e9450b87950f8619b424a8493064e04a4093830b03461cca159c44509ce13043138aa90ff2035c50b82b3064a19b209cc4e70d1e0cfc1a088a310e604e43df8a17067e0d0426088a310e620f43368669064a0c9c51a87c1103a10821bbc8e106ee0fbc4804791914a006c00f801d0f5d0f762ab83dc8e9b166447d83b311fd0dde26088a310e620f431387f90fee200452189db142e273c3e1866d0cd2068418e8325064e16341bb868d0d1e1724276874d0f22173447e88ff0aa219841eec5830bfe28141ee479192ba022c4b587e90b2a173a3a6c8a310e620f447d874d11e910860d086f908421c9c1fb8be483230404175836306c20b740c882670e5d1d3660683950b3206d456a845a86ef163426088a310e620f419e8341067e25744b5859507ee0fec47f88fd0a16116c0c38a8106ca065c14382850452174c5a9400b817e002c00188f3172a1b745cf8923101e28dc3af8807127218a41bb894a83470de42828503031a105439381a30a2a1b22126c10105b20a7c1508b0f1055068e22d85050a060fcc3c8401389822d8a001c00b051e02fc19186490006227c41c886f11ce12cc273816b0dba0d0419f880f10121d7c51b8775139e2c24156868b0c56) (ReplayFast.packedGroup 6 0x193c347881b142e0de21e0c64f06460a3c1e0868f07e20f2a1f4ca530db90f2e1f6864f051e1ddc0b5884510f61d9a1e0c28f06460f0440e43778d8a0fa4271837707ea309420a83cb08372f0c43544159786226a1e5c6dd101e1d7c404873d10221f741478323070a139c327898f055a212c3bc81b301a60f2a1fac4c118490dde191828f07da0ddc43d83f18982036436e83ef94a60ab21f6c8ab098203643fe43778c9e0a3c3bb84e70646093436e880f102220243af87dd0e7a0e144c782ad10960dda1f4c3e906f2204c3e18809139e203c4458323051e1d7c156864f067e0d0412687e087d30c8c1478379101e0f063af82ad01b224721bcc6dd049b130448e42338022069400586c5049a139c49486c50466138c1bc4385805a00bc158437997ce2362119c6c504650dde06781b3079508ce327828f0eee042427584e709c6222c42a88bb117a215c3b3848508fa26241bc83b1020a08cc25684cf09a61b740778077101e11c41178789070625ac515890e849b002c00881a506ee0e14362864f10ae2364494848b060605ac19e824c870b1b141c2439d89661b721c2c64f051e1ddc191888b10aa22ec49484b302d61b741a0833f101e2024409875f0eea273c3e182ad131e212c06781b30dc10dde008800b0d8a06941918377070a207440d875f142e1b74256828f11b2122c181846f019a0ac40de8a0f12650e1617686c50c9e1a3c19e88bd10ae067c46c437780220694191828f06ee207440d875f142e1c421bbc01100161b144458011034a002c362848f0c9e1a2c347828f0646215445d890f00960e743af8789131e0ab41bb81b3019e0de43668375070a2a821cec64f0ed6203c60e87610eb61e2c1bb851686eb1ef4425896a834b002c0d280108467121459c846d055203bc1bd84a7094a01cc330842b07d1069636286c1128902ee11984a28023004405d81a4835b167c29a41a591de0c8c327828f06ea069448f84c10dba202439e89cf06261a340d6868e86eb22fc447885911de0c8c327828f078224ac5ce84e702d61b741a0833f101e2024409875f0eea273c3e1898f055a212c0d9874f0fc106b6130839c81770fc400881ad0176239c2598b1c817721bc41c889f0c9e123c05d868f083e13b4538864f0e5a0c8c3fc8a170dba19ac2628574835b004420c864f06ea06940b586ef122d0696327863b034a06b21bac0110c9e0dd427383c10ae629c442488af0add0f06228864f035a1cb4228864f035a1c3a1bac4510c9e1a3c0d683750ae50db629d87ed0b1104e61508620817f06c4041c5510b6214da02ec4b500b9020649e850d12690046008881d146e020431489488103002c00889ed0781018614f862080bb049424a4011802225241e0800a8023004402e80610106237417588dd0c9e217c347833d0101020e03088f100161b1c42e88c31126004402e862d182e1fe43ff8801145e1e2c3e187bd017e24b4489864f0d161a3c0258c0b010502fe478862d0ff228bc3de88010f861ffc3c58185182e193c347833f06820a3c5178a430d1623c442e885f1186224c2e4845106da24fc09c80bf126e2f6c1fa438b80960f0a1b6c6610c420a8414f880d07ca0eec4408546817f172c05f4139819a0abc0d881bd179624da030c061027108ce0be84a882731bdc0054081890e0932030c00b00ba004404080610c9e1a3c19e8139090e2cf4175824c83230634379872a80c3193c347833f0c5a305c3fc87ff100228bc3ca878b0f8626dc3de8bbf03220db4030823306f225ac258850307da124c24b830917ee06cc58442338d1608cc1b8c04b06ed0db6327868b09e613bc32d85c90d8622f431082a1053e009c1dd801f01ef07d42a740818022017400580f70102193c347833f0d16002c3168c170ff21ffc4008a2f030a1e2c3e189b70f7a2efc030823300960ddc605838a81ef196c26884a701020644327868f0c5a20043e18bbf0ff228bc3de89b70ffe1e2c60b80f70d150aa60a580c301dd03de327823300960dc4041c37717ad004600583ef09ce0174228864f01060044496408380161bdc041862b0ff2200451c87ff0f160614273805d0c9e002c60b80f70d1a0aa403041478096051a154ca2f0f7a26dc3b484e30c9e0a3c32d84d1094e048c18d831506da02940518113055230421b6c2610466064402584eb09da257437e896b0f0210f40a3c3c506da0f1a07bcc170c561fe451787bd0ffe1e2c0c284ed09ce114400580f700c21ef44db841481ef18ac4008a39014a016405181470226044426680cf0f6e1c2c07b441589c6134432d84a7067e13ac119804b06e20e2e4b5875706f209fc01f820086e30424025843d078a0f1c1d88383090611cc082814b01dd020e041805c82870a3c0a140838106002a0a3c0a9014a051a119c6c3121d02fe0de8b308107138c040cbe702710176005805d01021c9c05f84150c9e1a3c38088051256130c25f8082817f10541f7862b017e20043e18bbe8103139c49680618d8624a202ec00b00ba018439380810466105218fc5a70d0108ce26184bf07de020e06c864f0d1e0cfc1a0868b051e18b460b87f91002276c51787c3136e0abc5df81bd03660e2c37a80830b9626a41b840818c9e1a3c19e8081115a211c20d88d082870c840a140818c9e1a3c26180810daa236a040c64f0d1e))) (q (q (ReplayFast.packedGroup 6 0xa4333859b0a3a146c55c82ab08be1b2441f80d105ee20da20aca17082a19a2229c019002e005431b87c70c4618ac3fc8a2f142e276c521828d08a619a4336859b0b3219e42908457055e110a33cc617106220a401484630a4e050433c44538c2e20c441480290992132c22985230a4e166c33cc1b515a9051601c8037028a213c22cc5510a71051600c8017002a18dc3e387c90c461634405862b0ff2285c334814509921fdc51789db14860a3422683530f39113641888290032005c014801505ea0bfc3d787ad0dee036455c82af036e25a4398851f08bd0d4e146835308870a6441f4353957606f422c82ae856b01bc00c8017002a18dc3e386231072187c52e867b0f5e16342d885a1109e214c17488710f3901be327806b00de110c3fb8353056a138220ac9db0f32146c22d42b58032005c00a86370f8e20e431184430fee0d4c423861f051a113433e831d056a1ebc17584150f591136256858d0b42110c3fc8a17089a213c429850d14862ac400c8015002e1eca226c0390032005c00a80370a7616342d886690f91110e00c8017002a18dc31787c686a712b400c8017002a18dc3e3862310720a3441888290052273c1a984430f921344422879b0d1e1a2c13288810b1a19e45d285a110a618ac28685cb0ff220043988a4317e61f0c2268505030e058c1b2895d05121b343ce81b50a49220600c8017002a18dc3e386230d0a187c33e82b50f5e0ba40014443895a006400b80150c6e1f1c3118039006e199431587f9142e19a42c6853b109e163c3dd85d30c3e16142c1801700da01bc5c283e308861814142822886a712b400c8017002a18dc3e386231072187c01c806f006e0cf41a9868f130621142e487c90c561fe450b86690b1a14ec302884f0b1e2e142218b730f7520e641c887990c6187c3e64871837a143457448399072156400b801500320a644384839853220e400c8017002a21c631b87c70c461a1400187ae907300cc01b883890cb06f4574485f81b21f441564845807200d400c8017002a11cc26884e70f3520e61448216906712b458d84c1108d208636f881c8bc31784402c3490d5518de3fe86c50ffa18dc5e647fd8032005c00a80268c6f18dc17c883e8fc3143c28886c88c6f005400b80190fc21f2436086368f1306f456b82ae8c6f1ff431b8019002a005c24487ad0c721e24423888d109e03643f087c910860e54402882105e220ea410c843051a0f060de83c08ffb1ff45f646fd8892111c37e47fd90861e244238be901b20e5400a801700321f843e4828d100a1ff41e0c395131a0abc30b83c0900b187c14687d30faa27ac3b282ad13e2118a3f0cbfb0fc11ff60de87fc823b00d4019811c8ffb156c41d47e1911a213c3c4884710860e543f0876313d61ff453248038c2e117a3fec7890ffa211a3f0c789108e1f843fec0d9106e1224181863c8fc32234427828d0066006400b8015006e0abc0de883b0602085c14480268f7b0e540de89e4871f0e5c1c789648c3b179430e47b7885a12a23c4c48516791dde0df8ae68ecf16ac2d480768e9f03ac160472d866e0ce403b472b8cfa19ec29b815b13811c9e23889228e23074429b470f8d6a1d7c292870b8c320aaa380c1d10b5616a415f82c302ae01da37ec1b712c51bde194859b0cd51bbe28882910f311bae17382d68dc30c8c25c82ad13c2117236ac4f50bda1ac231dc1ef05e2084a1d9c6c5076518b6237847102b6289a297cb991315104629785310821187630f8b888aeb007400f8044899b13344c745738ba615222b7c3a515ed14f605480a31005145e1c181a4899b06c45d14421888a125220dc1e504fe07ea20ac0d90c5a25e41564231833608c4111419d833a070a1fac8090eea124a1f8c77110290fb64f5861c87970dec1d443c193c2117a1c2c0d914fd0c3e2dd8a22861730440de88b28567196c2de42038406098e0ff825b04fd09761478321182506ce18e83628017002c08586c502ce23fa0cfc4c7064e19b20ccc7c116921a2455c410b8346059c482864f11c2240408581b311ea189c3fb89cf1306189c3ff81850ff2285c27388f909d613b4271864f114621cc0cc819f11990666025819904ba098c10041998df21bf43aa873b033106ce085864f061e1a3a085c64f114621cc4708341067e042c27384eb11f21be437e87550e760acc3fc87ff142e06141c288cd11ea012c0ccc19904fe08e4192866a82170cf4480864f114621cc41e883f11c223d431387f90fee200451b8a17139e1f0c5a48235095a130447b81b3021623320d9c64f0c4e20043e18a3716921fdc4e787f9142e1a2434587ff0f1606141a083710615068e0b381b31205067e080819f077a120a0cfc8a5107e0bac0cf834503450e16452883f08410de6236837786fa0c7e20083a88367002c36188fe82cf002c00881b302ce23ca130cb050a15059e0b3894b0d8a251a112c6eb0db9059e58e8419096608940b342338aa614da0d9c011129a002c3618011128d0696066847282d71344237405f8cb20c7a008c01100be002c36288ec80bf0694008800b04660ddc362864f02d60c8c1e0837909c613b427583cb09821b7440489cf0d1a106c20a828f10121cf41898261062a203c3af838501161bcc4ae87510e46017c2248a81025606cc60943cb87820de42718c2486f3) (ReplayFast.packedGroup 6 0x14aa3cec7b7094d14be44e801d003e006c3d64039837e00e2001c0030a5d1cb6001872c8aeb000c2ba430f80060c3a3b3c0030ecd1e6e0018bbc8e03000c380472b80061caa316c0030c591dce00189d688ab000c22a41e38006078a227c003089d1cbe001872e8dfb000c5c8409580060252049c0030125011600180448ccf000c41540978006025a023c003008d18de0018b828093000c02445fd80062d122e0c0030b810ace00182b28b4b000c2d245bd80062d0a2dbc00314ad16b600185b68a37000c2de4443800627ba214c0030fd50fa600189708783000c4c34077800601da1b7c0030b59084630f84a9042212aa19dc33b004d0d5620083e68677000c30f87730b6d0af60a6813284c7000c4064213848a08a204fc09f004d06d6198835502aa054433f81458c3e0b0208ec1550329027e17080030ee61fac36183310126011c0228049012e04741448287028a2b9404f41458006295c2d881d710fa0afc0ac861f0cfd047600186c306620da408e8a4114ae187c0a882c0823b19f430f82da813f13e4241406f8b92153a014c1bb036a259200cc0d900d900561f4898e8007000c00a82eb106d0056001801505c220fa00bc5e30d55005601480030032005c00a82ed05d21f1c3ce862f0ff228bc42540398dee0ca45a340358ab22732014c0150032005c01c884f00060bb417487c70f3a06f431787f9145e2c2400c8017002a000c17687c70072213c174879d0c5e1ffc0c287f9145e290c0de809f0fce20c4014828f055e035401a86170a4a149c1fd836f12d61bc43ab877b0732012c1318b96806b0c7400c8017002a000c17687c705d21e7431787f914860a8c08e87c9028a01bc2c68213006a218c5da86230f3100d62c680350885084e00a801700321f2401c884f0c1a14343dd86591335068e361867c80df005400c80170f9200e442781bd00de1494286898b0f75047600c8017002a000c17687c70072213c174879d0c5e1fe45178806813f00e442780030032005c00a80d905da0ba43e3879d037a18bc3fc8a2f142901b61ca89e7006501ae279847e806f041c16f40358072213c00c8017002a197432b88530b1e1f22001c8430006211c00c8017002a084c3e3806b023a1eb401c884f072a18bc3fc89db148620c44148019002e00a400a80350f92146c3d780d91006118c22f83fd0986185c37e898c806b285c4ed8039109e01bc01a8019002e005401b84c1120e2f8c15e80d90f5d01ae001821300de01ac16c8101091901ae01c884f1086211c1ca8019002e00543e3806b06860d141a38133013e218c311806d0f92146c4af848c80db18bc3fc8a430072006400b8015107225bc3cd84450972274a001c0030032005c00a82130f8e18bc3fb89cf0ff228bc50b88850f5e01b419e834710c6193c311868f09ce1e6c0a286670f9101b659e8019002a005c4c488850f8e01bc03582d905ae041c23b819500da218c311833b0f92215c0d186c316ad0cee43186650c86081c18e86370cd9081e1b1835f0bfa1b1a036c06f05ae005c00a80190f5e00e4427806d00d629d43e4833b100e0d7c103883a84272fec0014033837a0f0430c898c8007000c42d89a50ff9000e0198037042601bc01a803712c6210c3fe8039109e18bc3ff878b030a1fe45218019002e00540de89b3072a1f9c00185250a1a26d43dd40038072213c0de81f700de006400b80150b1a26dc429858f0f921b0c00182d905ae077c0fa81fb04f610a41b38173013d000e151834710c6188c00149b7802a006400b8039109e210c1ca87e7136b210c2e9854903be07fc0258989106d26ce01c884f037a006400b80151576149c2c6850d0f76174c12085490762077c1df81fb136310e413d860293530e2428785269337005400b80190f920c7433e86b70015262e32c86208427084c41d482781ea209a4c4c4870239257e00b801500321ebc4af816692f31b0431c488580de221231dc55b0c75258e161883e92bf01bc080894f83de0b6a483c90700da01ac332833a920f0c7400c8017002a146c3e484c1153d239625184350b05058e0b181650d1d238e16a8482842707bc10948cd85c2002a01cc037007214e42a887fc9197192433548998c8a19b2401c39510062ac2446c4b90c8e19b2440c4450972117243cc4c10db921c60dc89be8f1303643c4484587de19aa41cc84f0032005c00a88530b1e2262419c5cb0df1051601c803502891b863618a468cf3156c31e462b888a18aa333c019002e005420c86dd0fce18de2568b1a8c57036437046298c521cc43fb451b80de00d401b8ad288af09ac14544538c9e0d045b4444d8c9e1a3a221c6b70cf90d4e58f866885ff0c8c40541eb83d60d0c16e42b58c9219a2037c019002e00540138019002e005403782b50d861f2215ac2b50032005c00a86370f8e189c41982ff10c6190c3fc8a170cda0c8c22142ff8d7a01ba15ac06f0032005c00a86370f8e188c35e8862828b1344239406f90f220e400c8017002a18dc3e3828d106220a401c8029006e188c327806f1636211c15a87c90c561fe43fb89db142e28bc0a2853b109e0d4c41d82f505fe1ebc3d686f701b22d9c157844d036e13245d94353909e006400b80150c6e1f1c311862b0fee1fe451789db14860a342298731082a0d4c26584c90a22143c14688311052)) (q (ReplayFast.packedGroup 6 0x4615180108abb164c3bb452d854221a2262c685001500a6017802880231a14008444f851e18aa0c8c0a50321067e324819e85ff16cc2b7405d8caa0172109c65117e507e621a8b8a83d7192455741a98cc22daa085c2e903d502c613681f8815f06a410940ad8056006c00f801d04c502ae0158a5081430074227409183aa14ea047c7d1055501a6170834705ad019e32d862080cb00840e585bc80570bfc03288b500ce01a4015808f074e024408580ad0a5a17143608724812300ac03288b5016202bc45e855d0d8a1822047c4c505fe0dec050802b00ca22d40478091021602b405544c580562b8c0128065116a00ac03385530c7214dc17c8a0903a902ae2f88a1081432b14015c0ab118a00ac33880a0815702ac050c4c5114a22f405086c31345028646488bd1182188c43380a1105e231401586430c4e1fe43fb8a17139e16bc45c85950b2e18c45be868b09d6067c5eb4631805617244af45af917a01943e788b4898b16bc26288bd118a019445a80b1015e1b0c58b40ab8c62131405545af805616bc338c8bd0d7a2cca2d7c8c11192188c151867100210bfe17f8065116a14d4262c10b117902b603288b50b1a169c05642ff80ca255c45a42fb8532040417282da8217019445a858d0b6202b601588c48157195c36b408d89821c1453c402b811a019445a802b118222f42ae89a680572c7c085802b115a130433486410c41023617d88c10122023c0468791021600ac45684c1015a02ac3248323051e19bc40787a50ebe0ab406680d9113a131417f84451776122431081210cbe0c1400888c8898b183c17fc28f06460ab4069898f03621de42608065116a219c050882f08b60e0c29c8561115222841c8838718310bee048808f011a0bea085c091011e023408588c105320bee3c882178c922c7c557411f8c920c8c422410b8532042c01588ad0982019445a808f011a02443c88af9023e227406c8adf0a720e0c2d7811f113a00ac4568091011e02343c8828d06462a9208fc02b0606047a085c02b115a130403288b5015e02ac047808d0122158408587910c920c0410b81b10cd2203c3af8963051a036419182b0823f122408f410b80ca22d42b080af01560bea015c10b0056019445a855505fe2c542a342ff821600ac17f854500ca22d42aa88bd016202bc35e860685ff019445a8555162a1522015c8c90c86042c047808d01220bfc2628791155e2bcc407802b1181131603288b514b60e8c58c42ff9192042c17f8af311810bee0e882fa85ff188c321810b00ca22d440582ff063a22940e8823b85ea0afa108c23b046e07ea085cb0b1182019445a866500ce01a43248971021626f414f8b2905320e8c10881d518020f9429d85510b89042e4608867015e02b4050882f0c4225c432f8661119222e4311810b0c4e1fe43fb8a17139e19ac334819f08a60c7419284c512d60b841af833d1306107c2e6895c92e3023c0468091177612cc1a949578aa222f233cc3050cf11fc60d481d68a53033416341e783ce0b5a079c02101e5019645e806511921af403288c90a5223043d480af0162019446485d90c0e156445086050b1a255c29281bd114a0a643f8495780ca2324286801711711fc603288c916fe2b72294c6b90a51005e1a3801682cf0d1c54740658fe22304048808f011a01943c886230d0a059c338c0af01562b0c54b40658fe2230431189f50ce22314047808d012201942598bbb0532298c33888c51172163c28687f11182188c56e8ae880cb285c33888c50c8619b4567831d117226243fb89cf05c21fc44608957115a19c446286430c4602bc056808f011a0194048835f067a0a6434782c10c62138c27380e7177604cc60f49578fe2230431189ed00d20194338845109c2231426087f11182190c31180af015a0b844ab85c90d1a0cf44b849578fe22304311864310ce0284047808d105e02444c487f91002285c3e18a79159e067c2c688b9046a139c5dd8b530cc2255a4c4c7f115dd25c61af831d162619b2338c29912e219c43104971866225c2338c671134525c63188b110d051fc64b888ad0c621464032806913361fc42378ae31311266e4b88ac89313268452280ee8fe3008c3f84971931223144b884c114f2203c35a87a511520e544cbcb6508b526263608a0911420244047808d132e1e4434280af015a0bb41b4828f063a22a4005860d15f9261e2608a7892af023c046809109c6139c5dd8957094d1bae14c86ea92e322f42ab8b2292cb069c0eb4957811a01944ab808f00ce08a24b1c89d060a12244ec811e92bf02c4057858d0b1e2a9c3014957804204ca483c4cb0cd90e46264839108b5047e05680ab00ca048408f80c101e522161a386ac8a5302c405785d90a51218e58f866a90b70f9425148578aaa254a429c6230899213e1ca89ca908f0b0c06085bc90870624282420985be082416c47978b1e149221fc797087d20fe075846e9077149c30c82ae90730a2430047ad8aaa1eb200bc65d002d0c7e4ab831e906f0564546882b804603c20abc2c3057e055c415483185360b0c15f85370a72055c206882b84aa01da414c48508d92036207815b00ed20162258bc6900712940b8814902651ff60f685488fd7166456d46898d12140c282843b027e25b23dbc6b70cae17bc40247ad8ab2171a295c031005e) (ReplayFast.packedGroup 6 0x23cc0f981f5149a089c07c89050c3e1e1416984830bea28144f787f5014117d631185510c5e24e43fc8a43145e17d24f7c623120a23cc307862f0ff2290c4ed8a2f0bea24e4600838307462af449145f58c2218340de8525100e0aac2c6894d063a068a2f9ca4d044e188c31289ef0c3e0a7c2a5854f0aa217d42ed85dd0ba617cc49c87271282041c1a2848109060b740bb82eb0c5e12341b287f90b5a0c7450b8ad9129927be11386230aea21844f787270bba153a4f7c2270bb6153a430c54f0bb6177400e4575820e0d1416f42278c46225c46380f9120a2184308860d077a0eec3c2891514ba2ad44798a5713de0b7c43482eb01ea041c2ba87c511be293c1428197152218bc13c855113ea1fe41138939019e290c5178941037a26a42ae85250da2262252ec3bd068a0d0c52e4a578c46245407c890507761e141d881df03ea078c2a180fd11be18bc02589ed0ffe06c40de878b12722a741e147818f021bc2526c623128d292e174894e93df0b6c16b81070686295c1de8670859707bc1748559057318ac55a40f9949603e41de8a6508f6281a07cc62313de0ae416580f90f8a041450340f993de188c15c82cb146a23cc52580f9053229f407a8181122a2934338842d086a2e1c2a78547059e2a043f988df019a27d2540cbe10a62211a526c29903ea293253ec2cb140d1fd6279892e8597188c07c89ef1496060c54080ab05aa07bc16582b914fa0a6424085470c4618944a38551091a1fd43f987c508d22e1a540c62313de292c15c854f14fb060c21a82770e4f006c00f87c48573292c0f982b90e1a28d423d8a7d0a9d0ae631189ef03e6292c07c88df05321894479891500962a041d883bd08ea11ec16f82db0306007413781af0362072c15c893915161f4c3c683c307060e543934a8b8c1a149c4c683830e4d2a060f9829915d6153c21a8a7d169e06043388a4f171e072c2b24a7d886a060c13b801c9497292c53e83bd14c929fe082848294fb27bc3118a4b068a296c4a34a65868a02ac14c82e1068619c416d4a5d803a28ca52dc48314af0b54529ca4f0a9d29462f385e50ce1293e2ed85dd0ce1292e31189ef01f20a645258a4d85c20b5a525c8df149628d4479829903be288c1678a4d058606c44f68914949b03d447988df019a27d448a4a4b820e281a4f7c9ef1493041c52a4a478e6e1bc2520c4f7020e15142414a3f8bb21af43574a3b87ca229251ac29905c62d42519c3bb077a006c0244a3183e600742f68b7693df27bc52a4a2b89060ef40564a2789ea0282511c1f503c6120a50cc3d7086e101c1c04a158cbe2d624f7c13513de153c1de847b0ce20b844d949ef826a041407c8299059e0b540fa81ef03e615d40f1804509ea151c35789ef142916f62de80f100e2075a50ac6250d7a15924fac04b13e318bc51d810e902b1c6c40a49ef89ea11f4312848d17322f841d183d702ae01da4f6c04b0e931d2431749e78c5e1fe44f0ca1716b52766125828a81f3040407c49d783ea0d3416b41358bda17bc33840f981f204d4172829905b60b640fa81f3069e011c05589d5877227520abc1d302ae14ea4eac99b090503e6172829901f20b6c16c813503270d3c055834d03c613d4241413585ca0a6460182fb020207d40f781f313aa011c07080cb00a605ec08d872f032604d24eac62303de23cc0fa8101112e231c307860d0c160dac1dd8a6f0906248c271818301561cbc21a8b87125e151c1c184af08b61e843d3877512e6108402e8129128e154449c83af0a4e0fac01449c784ce0a2a419c5cd106527061a586aa937f03a41604499897212624dec32f065a01da4dbc48508f926d64ea880693670d340fa882f0c3e0b5a4d2c1cb0a75268e113801c93430f344b6480d8c92271a015c02b1019055e0158156906300ac41840038056000a396c02b0e5915d60158574861f00ac187476780561d9a3cdc02b0f351c0601587008e5700ac395462d805618b23b9c02b0ee51156015845483c700ac0f1472f80561cba37ec02b0df90076015801c803700ac00d401f8056007a4cdc02b173517f601585fc8b8300ac2e042b380560aca2d2c02b0b49265e0158a8a8b6f00ac2db45ad805616b228dc02b0a35110e0158442885300ac21443e980560fa21e0c02b078101460158050930300ac4c04077805601da1b7c02b06dd262615582af0a4e05041fd86f092e300ac26984cf00ed258e243847082ab03ac0aa846e8f2f14343cb405b8056007c02d495f886210d457649578cc2160a464c02b119213dc27a801a919300ac27b84f5003a2e6c3e348c58d5616bc16f48c18056000c3a748bd84aa094c16347218056007c390462b80560b6c2a5862b0a9122e625589c90946053c06348b5899e12a2456c8ad129a191c49748ad8c86193449648a9928a190c4a348a58b12160c1388228914309bc114489d8caa24a21f3c42b06fe0f9a434c10505bd219e0e38b8e905f17bc35840c782f2031a3e8c5510a910efe1ca83be8847203c35a87a5132d0436211810c8f9f07d42a447778f32206c34a4705886202aa36bc1f505da0b5a354c07109c1031e06381328ce300ac00d85748bd313d42f486a88bd717ac35546318056007400f801b0f9118ae0bf89808b5f09d4050c02b014115be01584f71736007400d8047008a0b7a262c1f70989))))) (q (q (q (ReplayFast.packedGroup 6 0x14c41d2800303f2006c19e87c90c92048c2a9801b00b6023c1f841238f762a9c166831f144e14c41d183a509e2000e3308a8f067a129c25189d1024604cc1f18071029a22843408b530f92172432489c90f8a000c3c887830ed2206c5be85530f8d27264e8804513911eee1668661151e289c52d818303f2007c3dd4a5b859a198451387270f7527463308b7900351eee57c87bb074d0c7e4e882cd154e198456d8a5b003610d418f4a5b944e0b34553866106ee12a409980711149272602489c8863f0c7c2c149d195420b323ddc07511490fc63e284e313a21f1a166c7bb07e2154c1f882cd14b6289c5748a7d0c4e0d0c1d18a7d157e025c5198a7e95d315441f8400385320b8400182be849b093433642cd87e2154c52d8a7d07e2289c31382cc957f17c4056462789c60d0c55f833d09de1a9c00f801b00b629943d7808f0c4e2ba42af8010859b0fc4513834314b60b3257cc40106fa0e9a579c101020a0114246837b08f92b7606384a4859b2afc53e8531067a15442aa8a3309060b5416681010a9e2b742e48af295eb25344a488f1011e1312579caa915e6189c4a5801112012bce3fb89cf0d1a251a52dca2714b52bbe4de82c494b7197c2788a5a95d31fdc4e7868f128d2b9e047800a95bb0a6442382da906b000441a4a7d81362c8453e4aa9811e250a52dc621094e128c0648b2106fa025a1f8c3f10f77196c34083510cf50fc65548a2715ba296c1f88aa70f752b8e14c82c28f770d0c3dd4adf95be12921f8c343157e2a9c19e8ae3146612142b2837709060ba40f784a505a2031c2a78123173217241f8894717fa1a321f8cabf0c22023c4a483f112012b9617087f294b72aa45538a270686296c3ddcae506862afc2778485003e006c3188a650f221e7c02d87bb0646202e047858f10152b962778a330ce2120252dcaa70686296a571c47f08fa19c408283b70091296e5198a5a95bf28ac2374aa781362a9a56ec4f115b90fc644883f095bb197c56dc37709452b260ec825694e70a645394aa9955205ec40c4aa995522a6456484a495af13bc00f4ac9830613bc00f83aa958b1b0c3024ac38c9e194c4a04a2b818628aa55fc6490ca624fa554c27304ee2aa42a74abd912219aa557c08f0c4d2a1e543894c90330eac1d7802310312aa61bd83aa944f289c553834300392a9e0c1817b094e12943308b20954319845474a9d91222512545c7b915152a3e13b826f0b092a2e42d894c94fb060c0bd84a494df09bc52bc61f035d293e14f89ef01da072403b4a2b829604ca513ca270a62257e14f809d013600840d481f3035e257c115807102661294215842f15d9289e04d802500420ea40398401026613bc2524783851e1e0a4fcc65b08861a024f7c9bd13ab0b8415f49bf804a0084252813300e60e9a4c4c4c11231216e321864b127d201e17b874e8f73190c32289408f4714344e5479d8a8606ba3a3c4d316711c9e330885a8d4f007439346a58512156410a46a38f3a2c8425446a180ee26f44df45f5881626f22f1c5e30be91a66243883e8beb197435845f38aaa1522185c12517910ab60758962844f13dc51342118c1e2bd20d2c60d0f7103e6150829f0675023e113869d0c3e023c07c8167069a0d3c3528a2b14620b544f741678d5e188c16f8a41144503e627b84f50d4e1a8c527408f844e03e434e86570c3e1a6c34c8697011e06940fa80f705be11e451f862f0ff2285c51789450cbe184410886dd064612b460d8012811f089c07c81670d3a1a6434d86570c3e041c01b8b4f05b2120c0ef854307620eec108808f11e2244c31787ff0f160ab44f689f8855b244c47881b1037a24dc600898507062f9c1e1804b11b9023e58f80f9044e1a7432e869b0d32041c30f8483042200dc2a18611064607ac2c68a3f112214dc0d8808e834b03e4113869d0d2e1a6434d861f146228cc2f985f5090611f42a381df008e04040d28211947e23fa0d2c22702ce1a7432f86570c5e1fe450b81a511ce0e7447841a5844e1a7431787f9145e1ffc0c28a1714860dac113865f0cae18941088551091a0e8c4a2861106461b7415684ad034908461858211124a0e7449b42118c221d1c30681bd055607fc293852504220fec4c4877b0d42201c46e46a195360e6602583988d3b275427b84f50f461a8434e8a4f815a266e27b84f5118a07d44cd829f0fea153a4cdc1f505be17cc23d8b8c918b0a8400d81f510d11e8e4ea84f509ee1e8c08282a100360d3446247a38f46275427b85ef0bb2266c518802693ab293c4ea8884949f008453f8a4f069a0d3c5194a4f94fe0a84358854510d127564ea86b10c462d3c3fa848293ab0d341a7869f146228cc056809713aa293616a854e87e30c8c0f583f10629280614f809290db11c443680ee82cf089c0f7816705420a7c3fa81ef0a9e188c50049ef806e17cc1a686a51466153a4eac9d5003d211606c88448feb0eec0244623820e04d22faca7f09ea006a2f9c03705be21a409a8b4d008900de1a78036844f03e43118625149a089c2f981df03ea07bc0f985f513de281405080fd020e1204241817d0fea300424683a308d2032c3e247f58c461fd447949ef8c4617cc0f788f303be293411385510feb245449c80f90c4624140de860d0c5e27b43fc88df14860404537898d124517d631185f303de) (q (ReplayFast.packedGroup 6 0x5c447f445586be04045c942bd8aa603220a4c6c108a9048e1b2863306bd032605d80c907d2019c23b812308160ebc1bd8531026203dc135844304ad04c6138826d0a9d032606480bb093e12b409884f11516052454e894306a625120a4caa90aaa2bc400541318176102c0918551075d048e064806706f602ec25683830746119426881491286023c0918130829302ec232806707460dec24f840b09e6120431082d313a104c654e87a9128a256c4a140c980ce02ec24e813108ed02ee033837d06f602ec06484a5057a154c0a48818857b0dec4db420d841a240a064c06706fa02ec0018477057a154c1d7807301921b5a15ec47706fa008c15e861f0dad11de27784f3003d053627984850299115e21a85f0857b12a421b874716810836489892111e224dc3c488dc826319840be40bb80ce000c05d845706fa128c32f865b0d8e1294011880306f611dc2b2848302620af41064477804a0dec1d184e088af019c05d837d0946196c32f861f004a1c9c252802306f615442ac8149070604cc03881d708ae002c306808f129224f449a89010b1e11da22bc2bd14f9052609889fc8177019c1be80230292196c25480bb057a1a020a4c0670292190432f8661040e1cbc1c184e306f615943d484ef09e6007c0f6854f0b922aa422b472f8cbe14c41d08555155227bc005420780ce0dec27784f3003e177407b414989e2019c1be84a90176000c103814888af27ec4a1414980462d040a48071057a0dec22b86c70419081e1c1800300ce0df405d872f0952008c15e8b4102921e1410385590f3a252449e893511de163c1708895136a24023cec08f11991e16011837d09522d0405d82bd06f615442aa84a9029201c422bc6c706ca115c4e3854e8e5f02ec3e3817d003d0b4621884350a9d091e16888f0825f04bc48e42438982246a033c24300ce000c1238377075201cc2058485019211bc17682d905ae07cc35140c98c3e0322131c1f505ad091e1d582438aa6019a104c0c90c4105c60de8014825f13044a240c9895202ec5934067819215444a181710192019c546846b0aaa294c2058531011e04bc005417180ce294c00181230a7e2852097ca6f15dd019e0648209025e1e142a88067059a05c207cc0f90c4104be0648551025d08ae050867105b904be0978785041203240b8c531000605c40828045053e257c5908abf171e098c23d847915be26fa0b8c1710e5e2afc3dd82de82f3004447f4171969e07d404a82a105bd04be0648551025d04c60c08242825f1e1404d8b2100060324104822b0176187c1d2853109e61294097813102f201dc04984830a861b1c0b88247035d090e0bc84a48457026c5908531074e026403a822b0176187c27984a5026205e4049879d090505c605d861f094a04bc098817100ee024c1b28243035d22d60a186dc841b081c10683648f8f19841f188e48f5f01140238a208f0b082433080c90aaa2bc43c2423b853208ea3c2c621053e0a843c2808f0f8d1e163c2829f054200443d7425f82d204aa111c319062a097c11147c58c922a3a104c209000613c42f142098006197c1044263815a2e3413146a3818201120bec58304e21622064c17d01910eb60988092859b0a84500417d8cc206a41d68377075229fc4ab88b500e6179c0be82cc875b06a43308a89075a2a6403a85890176268c45244778a4625640f5420989e21ac455384a28193000c06487c504122b6c351817d075201cc5938620880f073415f420987560ea4203847708de01cc27984ef146a08244628c08819303242b24aa7885e2c82550c08f13f52a3e1918318886f128c21b84a894fb28ac162443782fa28aa064c437000629f41bb83a9075601cc45a8b41018e05f406482df150f07d43974a7d886e000c53e42098c3e082253eca7d08ef187c27784f308ee231416f8b4f008d29f627784f3118a18dc0f98b4f08f621823d4c94b0f522a1a21bca7f000629f2203c61f06ee0ea42528073080e031c16f8b4f0a8615040fa8047086e04c400d4a7f86ee0ea420584a294fb187c1bb83a900e6102c25280c70906150c16f42d1837a240a166c01b026507e617c82c0829b26dc0a6848082f70b3423e414d89de19c2091c4f108f9000e001814d05a2198454781230aa605ea091c661004a048c0fc8183003d294e2328a8c82f729f4168814d00062a342358661151e2bc42aa81a902f6006c573805a8c4f1b7448041238cc2008c1f281228a371b0428d42d18c4e0dec16682d08c4f05342a9814d14fa000c52984d105a2060c3134a7d89e20b42313c627068613bc00e4a6f85360a7431b42d1829a0b44012837b0746154c2704a5b8dba23fa270caf30905056e270815902b60b12168c14d0006294c232853108fa11fc1de854302fe0b4408280450ce229bc3104a53951a000a4f7c29913dd289e1728ae282f71984030817a93f30a64572417b82fe05ec04982a10195272620583af08ca11f20a6c9c90306000c0a6846508160f2c27780ab090219c413b83cb0a9d27461e58a5309012726001814d08ca102c1e5847c91430b8416047c983de153a3e2c40b07511eee14f82a1012d048e09184aa87e31b044d7431f850e2b12166c18315ae09cc13b854e829b000c20583ae8247053c0bd813280070c7c3dd83a513f20c7c3dd83a3144e2a9c1668661151e) (ReplayFast.packedGroup 6 0x7cc06041218d8204820a9c55b05320ae2023c857077607bc2aa88cd0be621a4023829f169e219c33840dd866216c40d140b7943a2aba015c3a308e600ac29d40638d8a26ba007ca1713b6191c222888d0cd2116c11f814107f62ae436c80630e121df43f18499001e037415281530a261e62007c00f016e10541cd449993b6111422d83fb0c8e1e541ca83870b3a054c06e80b7016a1e642b6849882a7276c22d83fb17de14543644121891604840a982ad107e102c26f43658e1e0d92060c7f3018216f2544cb8112992a16492892d0b1e249a540c913072a24da53fc3bb142129f61338a8494e728242ed880a934f155c4d34a6f8c9619344934407880e01da52cc1d300ed239625a88e48fc3004c49684af1241144e3f085130b39145637782910b3a14543cc44a98ab60ae2141c9cd10ae0d144c041ed83da0a0c10a42fd8c3e2d440f7862a82ab0be45cc412181da0bf424581550241047e08f8900848b091425449c5938a247a529c12b04451c462aa87108c6707cc575863305ad28ee06c83ee942b290401b45b58b6a180a504c5510a8d2806011869d8b8e12a232fc65f0d3917ce0f785f293ff07a446649c592220e5449a480b8aa616ba281c55b0ff90cee322880a818b031419d43f9928a0c8c47f43f387f20fcc2814957927e143449b425f84be0c6245bc9c5078d1fc649b89030fe223c2215c42b164214d44ab88b692c3258400f49fb8a860e024a8c93d126a163c4a4422d845a2b220a9c48b107e03ac17e815309160bf44a880030c7926161bb858a8ffb179c3fe43a7930a30040ea8075074d0ae60f782f105710dfe215837f0b5d05c60b880028b7b16f43f949d38bce162a4e8ca91003909c621884350a8d05c6206817084cf09ac133854884db09b41388548939724cc46c88ed0032243a4e4c5af015626042a44047808e01242a54961877225824dfc6c1141126d62a5854704ea17c22d7c54b0b5e151a215c42f0856151a466c5490866152a0a8c15106d122de45b8535080a01da064c643019122de29c82530a690c161828b7a8f13036415846d78f66233424e852f0f221e2436b485190a2221c45b896c9337213444188b312d9171620785c493330124022848292ef0c0436285630c71256e08082f312b6300a106c92111ba0834481893711e2244c30d801891fb163c47e4671820e19c24b3c66d16c2090c2c7898889ff0c1427f495f932a02ac3a2495b81560b6a1f7c3ef0cd9255e03980710b89241e03881d3078123960c58504902f1924327894c8c0f276c50b8799102e1dca2f5c607081310243004349869217aa466c01b003e23323d9c01b003e00743d948cd803a1f9a1b8c08f06e123161be88c491730d3445c417b877605ea418c08f10611266222849890d30a844344235977e08d2344cbbf0d1118a60478628918b0dec54048bd814e26623d1c08f0f4522e62f7899a90cb023c008456f89ea15ba427c08f1395131615184c4906f023c4e945298c8a14a20b2c09702c920c632689fe8933191c24c411f851e047a40cc08f109d200e0478b3e8fe3023c4324419811e10623e3c08f15590c7e2dc831e8f8b0a3c3e247838c921e0a2f4c44517d50d5e32e85e8836b0d5c0da41e383ea078a2f1c6c30bc5146e32d851a8f770b84539435588d620da12ac37d06a900ae12a802a8f53169c29b40f18b4e14d407885368c132d2c304479d83a208ea3c2c1cb106105f6205853481e32be4057c17d015e1622061c0c3029603c23b9c28d0c3625dc16043ed87da116a2e3c40f0b8d1d7617c8b2c80cb0a6c03246d780361b5a255c3950e8e0a3439887cb0f422634255845e8e8f0e5416082bf019a06c452c472f95a2256444a4365901e2d82128c24b04a20d92390c4d10ee51c4e1a4834b00b51c060e9853a88cb0fe423241cd839a08ea370c433085e0e0404b4245848a259a103c3e50e4e081c254415b8c92056a033c5a500cd190632986408daf007400f879e8d5311cc3f982c3039225c2121c243127d10de21b84728d43193c5db4153917a25c206fc15102a60b0205cc0b901bd190614787308bc716e419986828baf290c51787130f31008601080f089c30cf4270450b8152029428544e188860ba437041e7853e079a0cfc4e1033d14a62ae89590ded13c6231845b01b62b52270c59b064a2d82255c1b10a5112a633080251475127600d8720833f067c5eb446587fa148a22ac32b120d0ebe12287f0872f0e5c2cc8522857b06f43cb428194ca0b620abc07502ad08ae0738472840f12ac0a7876682df0744380853a82cb024c04a82e1045504ce0b7813282b70c8c14783128267059408840c98eba1a3205dc2f70d41016e00d805a80cf0f8c2eb8956804701d435440038176102c06480030aa605c41e589b68007000c06480230bc6197c3588aa70a7e22e2011c0bb02b6019c1bd84d70cb603241be84ab018e008c099415b819202ec103861f00ce0dec4e48551155215441d185550a62102c4a3815b02f1081e06480bb08160a041e5806700460df4103428185020e8c0334281819202ec2058af9074e008c1bd82078956053c063813393fa04ca0a6c0fd045503260a680c90176102c0b8c553075d053605d84d112e2134c23280c9040e102c2568003057a0f2c0a684810ab60014319828108aa26f447689451266))) (q (q (ReplayFast.packedGroup 6 0x1d14375852d108e098c08381f30126276400d85a30b7a28440e986e1074201dc135c32f06bd02be047894301de01cc48e890f11b2184430788ff059203641358a110aa623b4575854b009630040fa838308be1eac38d8765021e2a9407a848308ae02bc1fc40ef811e250c077826f14c2150c375426f81de09bc164c08f128623fc039891d0c1e08244e5426f811e2c0c4a140ef877601cc48e808f1286183c23c8b4f0e8a1fd447f852d04d618d41d389ca80e7023c4a184850752154c1f4826f17ce26dc2a182c90dd621b41e58073081603bc23742c9811e250c1378a5d136d09be1d483e9011e250c2a989330ab623b4242890f11762154271826f082610d416883bd085a13bc57681df09022aac494809301ea0b3c16988d906d60e041cf804b07060b2447f87f3019a03b403b822f021e1c5c38a878b0f820f0c4728c0b0f020ed2164c6110c1a06f433b8a0284df0ea41f4808f1286154c2ad848504de0bc4240810707520fa404789430ab6154c13782f115561214240893311da1844306801b03ea1bac47f81bd10da0e0c29387d50eca0aac1f882c913d20fe21f8c08f128618441d485531266156c47683e904de006c0fa86eb11fe06f41788aab0c1a121443683830a4e1f543b282af019a2ce4310849f09f10bc63fa847b169d09be24281830156006c13b826f0a9e0dfc1dd847b00c20a7c4af8a5712b60bc443643e9811e250c24281050902150c52e88688753023c4a18305890a2bea180c18313910bc61d4807503b90ae62578395154509ae27f855b04d5019e244830500d607a40338503003509ae18082a3123a236406c8979128a22a409783f9051e0fba0edc55b05e2076a127c55b14250856245867880d7122407f806a83d313fc4bb81e88413156c17882fd00c201440edc63b152a092c0ed41e983d2156c15082b883d307a4012855b0fea254a0f4c0930cbe156c4ff81e90a9217c41358051060208520a4c3f1041213541f481490d82110c12782ed023b0da41b0817502390826329865b0a36052436085c30cfe110c4be8208856f0eec2a3416b8a82197c56140f194de2504328892e803f2acc22d801f11a9031646e89211226240c4788019126d02be2d386590c621ea407885f9090a18f44c582b7035603140b580ae81e3169c29a8659074603c2366c22708ad1afe1e789a08ca7155c32946a7974e124a2f1c07500e213742f143ed895e0fb2065c0cb0125194e35f89b882070a3c4824045820601122f5ca050bd515063298655124d016e02d867a881f041c080810505320b540fa81f303c6006c049840f0a8e282446281570702271c1eb89bd00ee037c1af440f8126006c0a781350a82179421a840f165d1a4e14c82fb020203f4543469185320b6451481730b451a26475858f11d1007e00f88d0834319640d0463f8532275231cc7530fbd17e632c80f082a30cc42db85b90bf2054443e429b85360a7614e80928c6f03a417282c081c7038c04946318d821b4a30eca59057d0a2e1b1836904d20a2a1b6c40b06d909563a9876e815f14d429b80af0fda09542178584871b1b341c6896a8bbb17945bb45c7921e2cec49945af89ee006a072c0e50125168e06f819487eb12cc1fa8b5a84f32d4c1f3858683e3006c0f889a30bce09e22cec5370a6a074c1d28076881f00941d1840e8b17094c0eb458184e216ba27fc55b09fd15b6295884c8ac32514494891d113a220425c8ae0881f1fd42a386e113690dfe3fa854f06fe02aa202c549119a17c21bfc183166908ae00d837f0c3906be17a8299012e1034202840f045606bc19882bf038a15822b1c6c1141906be14c8097081a103c1158b1905ea158c0f481c5035e083c2df85810c41083e2ac8289041d158e14c8097081a10142b0c561012502565328a348127024c04a409785ea2e644de8406812b025c04a801a8ac31fd41c0452f901a24ba181c559051202c605885d30c062f742a340b18ba601d42d1860307fe161c0588572849307bc2ac857283530c0c31f414f8bba176c00d406792de0f8c33084ef0946053c2f281a90492019c1b785c68a2b1aec4dc451385ca300a26fc7f7093b273c4184499815a1a2221bc61f107e0ab420588c0859b02c42c5417f8be6011c0f78857130205fc16d83bb05990fee2b0885705720fce150829f0fe905964b88436815b1a2c132868e813f169c32c867b0a6a016e205872a804f0d3c00d401f872a233a00ec6930c161a4200dc01d003e006c013805b0d4e1764056405b8086016c036849d011e007c00e801b013e0cf426281650f21027e021805b013e18c455787f7139e190c1fd409f80da1274021805b011e007c00e801b013e13143c843c987e6116a1b6c5a706d901b6021805b155e1fdc4e7804300b601b4353801f003a006c3d7833d0c9e0fea0d0c36f0d0106460d081910a0902862578445079101b600e801f0036009c14486bd0ab217642f540498cae16b2021c01d0036007c01380a1003e007400d804300da01244d3879080db158c4f94049803a007c00d806d05461b142ab86390606012220ac6c5179d01b62428636809312743c8852f003a007c00d87e701b20124539879f0f6601b430d86d688131b0c5ba43fb811e007c00e801b0d1e138c4cc439b924613044a641a394fa099c2ee840881830a6417c86eb140e) (ReplayFast.packedGroup 6 0xd8c06682e707022b8c18e81b1111a20244e7868f067a29a4375426b8f82203c40e866d0cd208fc13484e711162154039849882e31214207817100da008c021869c81870bb4061809b020e0a02061c29905da168c06183a904c6006a061c29905da027427783bd0906211c4ec826b149a10bc25280c3018e0cbc1c0426b85da0304135855308562b72207c171081e179c22a872700d905c6242817100da0eec3f7440f8cc2152415b854703e611d40f183ad094d0fde14c8a6287db121426082c3882a2472104c3fb041109be1758aab17ce10c41d4826e82630cc409882be805700ac0e9862d08e20b041d1829a80570b0c01582c6879728bc4c74381853207e2015c02b05350cde2fe833707010ed64fa882713d90e0626d85fd061e074c1c082c505360e8c29d43818bfa074c26d830f08d614ea048c0750b7602421b1c92902ca17a447f434f897a1bc217ec3a918050b7e34282c883131b14376400f8972003a0b6c4c7016d04f627a85ae82671af41a7842c806b224433280350776039c0c48133151228fc45c856e826700d41dd80e7031204cc08382df03de1a242a183b108ee0ed444883cb01ce041c16f81df112216343328951011e29c43ff81850f1604f41b18135098a0e0209ec04b040226c41e241338266190c0c480350776039c1de83b1076a224433281e300360b7c12c80f5081e04042ab855906c62544344804b011e29c44fa87ff0fee20043c589cf14720f14088816d07ee105c09e41338c86062401a83bb01ce0ef41d883b51122199417e81e300360b7c12c80f5081e04042ab855906c62544344804b011e29c44fa87ff0fee20043c589cf14720f1420f868f02220fdc099813d827a0fb217ec891079619944a8808f006a0eec0738189020e0b7c0f7868505ab281c005418994ba00d20c3c55903de153201ac47715da0ed4448866505fa03d40838101020a0d8c15b80350a9e03dc2ab868903be0b3c16a801b12a2012c209808f155e1ffc3fb8801030a273c51c8201021e044413d8187027a0d9c1af86bd063a2a243dc80b703120ff427e80ad07d90bf623b88910b1a1994241847b067a0ea41a3842709de2a2454282fd12a2155c36285fe88f7224423b84830cca281c1c080f70916006c27b847a8917224423b84830cca281c1c084f508f72a243e485470aae21944a844778cca22442ec8a8908ee25440a781070f72172423d8a71164a1fdc54289cf13fa260c2a28ac088f7041c07383bb13fa2c94542447791220f2e4d383cb0701115627984ef00350f2e448855708aa0d8c44886c506460a3c0b587250796130451d445591221b140d444338d7a29b21a5c34b147d10b60a7801b050a1802207c3bb077a041c4e8810487e30bbc080895307e6253a1f6c3e91262166c42843e98b2e163c4cd43cb9236163c48c43b5921a163c48543a986860d1400d428185320a021d3ca6502690e363628bcc870323f447d436391ae163c46a434f8d7a17642ff84250a8d0bf626f8aae859b18ac16b404d872a185c4278ab1037a06fc0db89690dd22ae41fe83f708c60f1c06c804c848b2abc50d8454821b1564144810d0c0508260a982088087010c03682450a6d05ee5228a6105ce0a6416b869b077605ec4db88890a9d0a8614d8620853b06c45654267836e099c377426d8c5e25ec44a406f89c611ec037868a82c713b40b1850484d313b4421400f93b6003c44042678c26185c30d85d681f703ec2928523036e0e3211ac2e905f908ae3218234844f216c4b34217804a08aa103c29f0c6506ce14c8636826b0a6428940e7853e04d2049c0e7012504b60968092820b041404940e181c2024a09ac2a1012502ce059809281570a6405589d7044d02ae14c813501560b6408389b30035064e47889ed122502ae1a780aa826b026c0c98065053206cc0828847012607441db81351422103a0f8c8dd11e227d448941b38136288a0c9c2990a2604040c982fa82cb02bc46c41398d760012098c36904d20d8a021c0430b56198409c83e5040e0eec23b813113a504e63308a630d9e0a72021c0430b560594036c66100d704e403080928087197c2d388170b1a01b4021806b1292240448f88db06460a3c422406b8cc216ac2a981b30272084417680610cce1fd410384f31015019e2e482b6808701b42cf894300ce19842d5855300d606cc4e4804304da099c4e981f107ca0e9a0d9c66107c6179416688cc80cf01b42cf8067128501b632f85a70b1a01b44828903011a23da036c65f0b4e167c31286c70b561d9c2d4821712422bd414787ad10ae27343fe843300da0e0446e8283031e0ba40d9885e87030bbc0bf42178b1a085a0f3c52d03ce024a1bfc78501c60b020b2c66107ca0e8c0b2426984d22762090c05302421b2a179c0eb144d0bc604280870b9d0b4649d81490a1a0fb449442c982f201ce047894300e602be179848917be2554057826f8a5a0bc2057c48912aa0ef45ef818312b6260414f82a106fd01ce0478943015e01cc1648553042103be4e488cd04e203ba108ca5d068a0842039c0af068a2974047894300e6154c108c54b0b0203be16a8a2280e7023c4a1829905ce01cc48e890f0c1e18344998747063a0cc44a2812f01de277c10840ef853201cc48e860b111a2af45318928815f01cc047894301de02bc173829902a6)) (q (ReplayFast.packedGroup 6 0x1fc5578801117628e41e0811301d2226a0d6c0a3014a0bdc5578a3d113506760cd80cd0146029455788011472044c44d833105ee0afa0cdc08503362b4c461419b80ae01f402c807b00aa01e44288645155e1fe450b82c5063a2b6433588b30b1a2e8c45d40bd806a0d4a042c0bd118602140ca88bf155e20043e18bbf0a16138c25684b3115e198439382a0832b269c45d417987da142a0b4cba3014f06c40a14085917605a40428bd11165021645180bd118602140ef80a7033a1d02053c1bd014e028c0fe4085810a15ca0b4c08503ee1fb40b481d903ba069c03a82531176174c13c854c82b7167c0ad81ac82d307dc3f6808502d206b445d41698a66021445d815b8ba62d4c2c3840107ce09020a1caaf1386304205ec8bb0ca622fc04280a701462abc3ff81850402077c2b94085810a22fc2ab88ba810b01fc0fb80a70146189455787ff030a1e2c10081df0aca028c05485d31046153a03fc5511175003614c88a080131b8c003c179054606d4003894b011e002c04281f7036a05e4003894b011e0f2c017819d0ed2285c3248323051e20340f5866d047a0ff436c81950e461e6403f8009001a066c12f4085945e285c45a407f942e1924191866d07961da40ad87830336124400440078796285c0f580070b1a05e44a181b1044e083c4774007945e285c32483230cda050c50b81eb0c920c8c33683fd079608f4047802f033a1da414786d90de21bd439187370ea200440fb81950f32001c0fc8009001a066c1898319068204aa004c3cb142e07ac11e8649064619b41fe819d005e1bd43a886f10e6e1b643918769051e070c56c8223017a04ac04281690461001e324800700fe00240e1880d15b2294a107c2e903de083a113c1b1037a2e8c49a41f98796285c0f5823d0c920c8c33683fd005e06741a78a170c920c8c33684bd03d60ff40ce8769051e089c0fc42318462056a0fcc1950f310536175834714ee2214357861f0bbe05320dac1b50cbe28bc50b8649064607ac336858d10ea07e42668928844f1244402819b0f8906d632f81b50d7a197c0da8519142e07ac01a85d50cba16343b486ab067a056c10c858483f3285c1ce41b5942e09aa0bcc22703f2285c0f5803502f21da40da8649064619b425682b904d5065611e8a4703290ae632e86b90baa1aac19e815b04322614414422782f2089c50b83230a5d06d60da8179844e05e2138c271060109ae1ce8928844f089c5178a170e9507e61918a1703d6163451781f8844f285c43c81b5142e0c8c33281eb0b1a09ac28c8227123a174c33086c507b909ae50b832303d61634517891903f3154c5fc41b5942e19943f086dc833b067406681b5115607e445f8a170e0d0676517819c83f328bc191828f16be07e2132c559107107e60da88ab142e1924191866d095a11cc0ddc383155e1ffc3c5853c836b285c43c419d86461fea0cac51d033905e632f806282cb1b7c40782b48293144414a8730827f04fc0a081128207239c26288f881870cf406040638186018c4a340c38186194c4a340c381860e6c4918149129a237c15180d9102e040c19183ee829324144d38946818706244a340898d820be4198806786c20da40ba81b50329000e0018067128e02242e481bb128a23fc32f892902ca1aec392844f123902260018067128e0be4505406780ce251400189ba80cf022448e81650d0a019c47f80d90cca01cc2e4817907f217cc54e81e90ac1019e0448685000629840a4806702a60eac06140678006019a0a4c00305ce1e1414c8a0d06aa05240fc8351020a281a0a4c6a30422281a044c3050007052413280890005052600181491252111448e8089890a0222132c91d04ca0ae4001826b11fe18642a98933121e05ac173833109550996132868500e50ae648e85531266000c0b5890f072a0b42135c91d0aa6156c05789ca84d312bc2e34265800617244a381bb8d6605ee3db813c82630a643488131068a168a001c1bb081e154c0dd89331276251454e855b121e23b400182bd112a23fc1ca891d090a05ea001c553037625142df8003153a25cc4088a79095a20a409741bb927625142ad88ed0aa606ec28689328377243c1348553153a05ac0b28553009624cc49482b9123a09ac0dd821f04ca0c3447f82bd02b61cf43e5430d890a1d72135c4b3087613941e7841d078a1e1c50b87950df60c3433741bb8572247425988bb10aa222c34285d10fd2022c13587cb10121e5c3f5866f03760c9c37a426b824e13a4259873d0eea125c2bb87c5082d09a62a9855b02d624cc28689470b9a172c0b2890f11da24a445d8855111624cc54e84b316b6139c13583fb10261ad40dd87c30fd609a4472896c882f12143ae88fe881f197c4a3417b82920b9c2df81e9053218f4001846d0d52133c527809308da0b9c31e8af1094227ec0bd43fb953a24ec4a389450f2e256453c43558b9229fa0b8c65f07da12240b583fb018605c440787a506a9030e1f68363090a19240b8880f0d6a12243328947123a243c16f893b0186008c2e2840f006a24cc1ca8894881f154c29a43558cca0e0c4a3891d05be118c06680c30bea0e020b8c4850cca12243368669063a16340b88a5b153a030c1c0855306aa14d21b1c9290912236424283ed121e1994456894711da01cc48e84e7009609ac3d287431102) (ReplayFast.packedGroup 6 0x16dc34185fd050e04720ddc0e7059e032a0dac0710b6a092c1e041af8bb21f42015c0eb05ca121c01541ad94b227ba013c34d004d06a6076870100ed067e502814f0f9e006a0cec8b90279066e00189428333165c2ca8054832b01740bf41918936125c09684b500f500f63e0803c831f02b402a404f814e0152026c04f1761005e00b804f0099003e00b804f001d05fe02780170d7d03ee027801701f505e6027801710e105be00b804f071d05a60278017033d057600b88bc829b013c00b84f08287005c027830a8267005c0278832825b005c4024029802e013c014411b809e0662087c01712d1043602789e281ff013c1ba40f3809e005c5eb40e5802e08aa06cc0170da102b600b86c88153005c027895c814f013c00b86f88147005c02786da813f005c02786f28117005c027808a80ff013c36c407d809e1bd203dc04f0de10166027896a80ab013c55c4041806a19a201fc29b01c20b0201ec017015a2d240c8403b888a12bc4fb401780f6223c317880114721ffc0c2801700aa010443981af10de00fc01d81ff036201540208873007600f417082f300b22b8a020c07b111e01fc0048892802f222c43b807d110601ec447807f112618bc3fc8a170082225c32f86bd002e21fc01a8b5a808301ec447807f112618bc3fb803b00821ffc3c583c508720f0c1c189cf030a1fe450b80a90146027c43780d9095a29e429080a681b3015403d888f007a11b42398487019a27d443540a980fe224c321807b111e023c2e485d30d16221c27d8ace814700fc01d860304f60a24100886e80fb15445d180a30266053c44b80d900fa2814549407d80aa154429a83a317460bfc07285ff0c0601f4144835d00ee075414d837e8147028c02a85510a6a0e8c5d182ff01362a4c0728433112e06c402a80d9014e21bc0e78077031e02a2072c055174606c417f807f112601ec44789bd10e60f2c37140d98362071c053886e81530394096815c814f01ec447803f007607fc4e18a70814701542a88535095a0e8c5d181b105fe21dc03f889300f6223c01f801510e6241c388829b017621bc4f6886a80fb06c40e7807d10dd01fe02a807f0146222c052c6c305fe154422186090d060a1c2fe40a380fe16c4445407f910601fc439807b111e00fc01d80a310de06f43a440a380aa027c11a85ad111501fe03d888f007600f403f886b0f7603344f8407f80aa03ac3dd407d80f6223c01f803b0e91015603e8055110501f643d807b111e2abc3ff878b00fe21da02ac07d00aa21ba03fc03b00822ada03ec07b111e2abc0fb807f10e601f444b807b10ca223a03fc03b007e1ffc0c281ff0362200451c87f9142e01f444b887b00f6223c01e864f05c20214449807f10fe1a4c435810f019a0b1c18e84c1016d01fe14c887b158e223203ec87700fa21bc43d807f0cbe21fc222807b111e00fc01d8aaf0e921fe40d889db1116116c59d838308b2220a03ec09f10f6197c43f84af00f6223c03e8873088a1f1c1f8886a813f1564445407d90f601fc32f887f088a00ec020887700fa277203fc65f095e21fa03ec383072a2c64441407b85da0e34445407985d605341a3813d1806187c2f04059819a043c43540538c92195449640198b421964361867d0ba6168432c8583021a014c32988ef0b0a244403c86c3132224043cd891f08860ccc19a842907b20ffc02c8605088a0a141ac835b003208a400d88db01e603fc08d40798cb2168436189910ca624d433d89ab013e110c2af840306d9016649486531255015e2648bac809f01fc44f804f117e25dc45d405585d205fa027c05511462abc3fc80071186200445d87c3014a02a436180571136013c28440578f8628e402a88a30146029405481130a12036427188ab14ea1c840bc405580fe227c051807d00f601e402c80550152015c171829902d2229c55787ff0f160f1c1c1816f1336050c455874f01d611cc18e8331095a230c32480a682df028c03f889f05c605a44538aaf0ffe1e2c05483c707060a640e8816f04760bcc042816b063a22ac46184c1014d05a644d807f113e028c052862f100228e453381108287028c0548395116e2aba027c07d00f601e402c80550152015c2718a75118e139c02788af11560404159848313360ec445389ad077d029e05280a904c219b2042c29906622752034c29900d101fe0ca88a300fe015c03e805900f6015403c808510a207dc05388bf117605a44cd819b1186050c0d581d882d322ec0ca88a3014e22fc0b485b10012230a0b4c8bb014e05a445f40a7814e22ea0cac29900fd05e645784e7118d01fe45d807f117e029e4d388a30ca6230c45380a5160e05e424284890f8222ac44d8715070901fe053807e81d309440ea407f80ae01f402c807b00aa01e4042885100fe228c0ca88c3033603a4459419b837a0af44cf8c1081d322ec2a8853901d206ec45f419580fe228c07488bf1176050e02b807d00b201ec02a80790106266c0de814281d303a44618653117503a6042816b00fe228c02b807d00b201ec02a807910a2028c05280e91176155c36281a90e4a226c45580d90982044c40a866881d301f403d807900b201542c6823307d101fe03f8195117d01fe02b805900f201ec03e805500fe266c042819d1186066c428833b063a0afc06681ac80ff066c06680a3014a)))) (q (q (q (ReplayFast.packedGroup 6 0x238c3584089872a20da029c0530cbe205a036c64d0935018e22d845d01ae05ba002c00310b224f4094812501e1000e0318003090a1d7420a81170009000e05780630586000c03680890ac5018e20a810900c604e44df82de8273105409c8152821304240b1806c8213105409c8108823b0474341416382f629d209cc4850272018c2428b07049e0b220a9c10900d9050e0a1812a8263197c009412b832212c424b41218af604c42bc4117842a0482089c127062d0426001891c8207018c4a540f187a20f340c740d980b210fa060c2990e5a06cc203406985ca0a6439681b30c39019e30b851f14d5005e14980d88027005c496801311f2001c0954017802e05ec105892b0026023c49486c300ce13e400582890ab22dc2033c6c3002e060c0bb806705120ba41b34067802e05ec105892b00262b9a00bc20b1256004c53a892f002e023c005820b12562abc3fb89cf011e07bc327868f00ce040c028811717bd005e2718a75041624ac009808f002e2f9c028800b00cf0ba40f786a51251005e105892b0026138c53a892f011e019c4938069002e2494023800a802f245c105892b002623e455787ff0f161fe451789db1486023c424850d12121de400b86a080d303c4105892b00262abc3fb89cf125e023c19e89830b9224a41d483bd030e002a033c4e3041624ac00988f9011e019c49780450021019e35b8718808b07bc2ee83a9156a2884073810714a22d32009c92902a624bc084892d00ce249c10582490182004c08984e300d21234022847c8213019c49381631251027e35e87cc80cf01a4033804585c20ef41dd81f303ea28cc022828080cf159c04f80671251027e0a9866315e1019e03481ef11ce07cc0ef86c3010a019c46983a71556176c2f18a0903ad019e04281b106620b84084809f0ffe06140fd827b00cd01a61708069125e193c105892b02aa0ea419e829905b6027c3fb89cf130617241de8a4c82c70cc432c840882ab0b8414c82d682070cf4105892b011e2884503810282a706741a38a3f125104fe13b8183086a006a095c7f9013d048e2cc80588227082c4958aaf146e199404788490fc2030a009c20b12562abc3fb89cf0532023c009861305f6040409a80fd14aa0cf4497868f09c6288a009c20b1256030448b8aaf0ff2276c009820b1256030409189168027004c22e80cd0019004e00980c18182234c015812a8183239c4848113036203044de800d019a054a060c20b1256239c484804b0cca044c0d8874903be01a4456813f125e2abc3ff8185172e096c3fb89cf02120b84047884907d603040aa80b7095a0e9414c8473019a0ed20aac27b063a08dc0aa80590826114c05440c187d601d412d820b125621240eb819702c6218c11b80c082c708e4111413f955e200451c813f02d9044e025820b12562abc4008a390fee273c3ff878b0ff2285c17082990cca023c42482bf15c627bc18e8053019a0fac4658a9f13ea044c2c680f50a0213f452a8bb9125e0e0c347868b06e205a429d892482ab0b8414c83a906be168c0b9828082a7082c49582e105320ed209dca2503b9048e18e81228257234c07582f313f2069c17d41238982048a01fc03f074204041d3813514ba2e1c2414123963e2a7a04fc20b155e24aa01eca37013e00f2072c28906c21c7c41c8175029d032632e85d50d7a27041a483570035030e32187c1101e20745a480e48183079439d807a816b0f3425b8492813f20043e187f7139e058a039c031005a118201bc7750841000e001819d006e01cc35d86ae806f17b42f786230036290401b83f3090501ce0138043877a29342414003882a000a00fc9cf0039000e00f80630cca114440b8153015e000c04f820b00860554060833d00e61a3a04fc4510cca054c031881709820fdc02180730245000e05784510cca007c0a98063102e1304273820b07ee010c020880f00061e94307809e800700d400180630982114406180c8813f1c0c22883f7000613b427584e705ce0a64260845b08ba0e0c0668381063a093440489cf0e7a027c346833d0e8a1bac1318107143e2584082409f8c221a1c1898315027602d409587230e3a027c10f821b121a0e4402a401f82e2062440787a50016183c47f80af08a21304021801e8313130452d4171815e08220aac81d0f4a09a2091c0030dce0102021c55305da14545078363008605c2062c32701e501b60578123124201b41058445046a01440aa80c509520a7c0ed418192421f8459d406d824608d40368155015e0832036c1e900da07bc2ad82490952140c1188217030209c45104155934e2512091c189128900161768485053207dc08385a3047a11f40028343149a29942f28456800b1214083823d08fa0a640aa82ed133a00141318207003604145c3839f13de26f403b824b024508f652e81e30dd508ee3678092846b0ecc4a2417d8b6605f2119c077137a05640a2423194021c9a069c0d301b6063a115c2890ab217aa114c3b714bd089e0de882c844709fc03e875884170bb41c68928840302b40cc41ff8cae1adc3db882511921c4c35641fd82b20ce4160415b8aa2056a0fccbdd0a7e0c7a052c5b1014904c610f821d02fd022632982e7010a1b04044820b026107de23f89950e8a12040c1870483d70a6440341dd812611ba0e7c2bb08e5071e11081428387) (ReplayFast.packedGroup 6 0x72c049859d049617ec2084037851a000c08b858d051e054c1988037009e1a0c361817a809f02140e981d103961eec17083310ce60cdc0fe8233023a20ac20586a30a6a0b6c2a889c6806f0a3c0a9899302060b841988611051a18540538681033612b419b81fd02d206b43b982410f42139c3ec401f806e1e82002c24100ed000e28c8003020605ec0ee858d000a139c08940058b1a060c28c81dd02f6000c002804f08a2007c010815280b308f411b801a803f040c036801f0b92192c2c985910a1a1634072814300b21b0c0788189037a02a43e581268153143439e864106262a6c18e81390d0612b409540598b9a172c2e4864b0a1a061c3ad87630e7a1f0c189831b063a0c8402c86c301e202a4341818902c212b428387bd01b1050e2228112803f040c07281030a1a007c3e58129024f26340b840e58c96164c28681870b1a0cfc1a08113088a12bc095813901ca17a40bf86a681cb12bc22281270f620172036c1030b2614340c3856b01ca01b42c681138d860436118867d0cf6090422140e582261b0c183833d0442087c286858d0c1e04a407282eb0256300c256861f0cf503962c981870b1a04e43c4876102860614257810d01ca1ce43ab841b0311044e110856b0206192c2c985910a1a1634089860f02ae0c7436181290d0612b40a1812b15fe04e20abc10302ae04a45844157803e1d6a0a1c76313d614345598139025707dc0c487bd02e104a60d881bd041e0622093c0db0f4a1d7c230852104b9044e0c387770d2a043c40e80550f4a1d7c261825d0a420532078c6c304c90396361823109c2090433d40a78d862642036c64b088a12bc39987770f620cfc1a081950925013e28c828f02a61144010c6c30662003404289910d060394118815904d601d44b281d705f60082002c0030a3205ec0ee81830b1a05a436185ad0c3e01b434185fd050e0014147804e800b14640bd816903ba1b0c2c68183000601b434185fd050e16b430f8005009f054c40382e10239001628c817b03ba1b0c2c68183000601b434184ad02d216b411881910206192c2c98591030e044c1908055000a172c2b5804f026603cc3da81270ee20c6a002c6c30d0617f414384d9000a15643044005830e16b4190805505461b0c34185fd050e12b411881910306040c325850d0a3206240de812901e21dac3b6876f0ed21f743a9881b0afe0f3c07986950c1e12540938005014e078437f41298d861a0c2fe828709b216b430f821904ae07640d385750c1207e443040f18306192c07883cf12fe1f7c3ee8753103e124c24b860f06121a52078c18700f601540c1864b0a3203cc18d8129024e029c12c822d032e04b4078897f0c72124a089c6c30b1a1a0c25685ad0462064430f81030c96164c2c8850d030e02ac1658189037a0aac3b0875b0fba1cf43ba80af079e15c408940ab8c96172c2b5804f04aa044a036c1690b5a08c40c8861f0d86040c32585930b22061c18e86750662054c147806d0b92172c2b581130ede1d4c055822b0311044e18c8313024a03ca055c1bd0b960a3c2c985910a1a013c25a805501e602ac0ab876a80db0a3c0b481030c96164c2c8850d030e01b43078113067e0d041658189037a055c0a1876b0f6204aa036c28f02d2040c2c9850d030e0b2c0c481bd02ae1dac3d8806d103a0074093864b067e050a036c64b063215c403641578d6a1d7c29385170561050e092831102fe15fc5d587da82570c642b882210255044e32586950eee206c2258769062a071c18940c7818e121c24182a9077608ea057c57f092608842258142809f192c2e585cd0ad2125c0938125009d02ae325856b022604ca001c51900060772021c279053209ec0578657033a009c0b38697008628fc54e4043804e010c0aa81f51492006a021c027026a067414c809b013a0ef4518854f0a8e120c16781050156231450c8157173201da013c0270bda067402140af84f20a64057827f104a009a057c2810d3e0d3401383bd015d0a0613c829904ff067436a86b1105e285400d41938326237213dc27905322dfa057c0af0a9d09e647f809f8d7a0d1c04f861f02cd09d60f982cc84e70bec139813481cb156407240b58ca202d2138c48f0cc509ae24784dc8027128c0094269894e004a130c3ad0025097e1ef801284b7133c009425389a6004a128c4d70025093e268801284970f6c009424189aa004a11ec4f3002508e61f18012846f13bc009423587ca004a118c65b0025088e33080128243194409041518bee0542072c2f501c907e603a81f881f714ac07d421b8c8e0fd20d1c09d034506062478180818b0c940624193832605ca0f8c1f102e5085e2438436842b163c397420d8fe205ca0b3c19d02cd02d622280b481a700b40694179805e05e20b7c03102dd030617280c080f31af403c420b85c20a02104c2750d99081e2578b3a83ff155414141f785de07da0fdc4a5002507de080813f83de253c16e80e707762d3409f84828007000c0ff41e980061d32040c0030101047e001811e83cb000c4e241dd800625420edc0030c4d06460018a7a8313000c4774187800621620c1c003127905ee001894282ef000c3634173800625220b8c003122105b6001848c82d3000c48f41538006240209cc00311b5045e00189348217000c2b2410982160d0c16a40af827a)) (q (ReplayFast.packedGroup 6 0xfe30b85110a1e015c033403b80260cac26580db07dd00ce0098aaf0ff2285c37b8a43048a0e5c02a810f0c520a4c0b780ad109d003e047800f155d00860028013145e276c521893712262a04133800511e2091c0198abb131a30344d4870b07fa08fc069400f801e1fe200cc2890ab22a5a009c053000b004c047817b0d860014198808505c2006402380dc803300141708299014e0082002c013011e0064137805b02d2045c0098019011e054c307860d025612bc00240198026023c09c8019022e0294009808f02720064002811702a618440b480bf01410066009808f02a60064001803b031202d40b485ad009206943ea87650dca1f4c3c687cb0eea1f5c0b88103032200140de8183030e183c306805d007e021c2e58120816b004c0478153007606240de861101420012041c7570405013e27585cb1541011e2d881d30d0608cc2058af68027004c023829905c2029c19886c3010616c406e8683009e03f401140a786621b0c4038b990385020e009804700430b840428299007600840a880b480b716c4361803b0046020c2a88af7068a041c02d8b4f0c3e075407480fd00e22e4c0f440478026210401d800a807f012c42582030eaa1d5c3bf80ff087a051a01dc013005f1564144802e800b1b0c118810d0b7216dc0028a82805f0ba40fb80511529004e0bd8163128e004c017803f011e011c005402f805e02ec009802f010a072c3dd80cd05c20a6401d891d1732029a023c013008a011a05dc23115e100be047800b002600bc04780450015029e0d6806f81262f541eb805f87520242017c05105d215540f680a6802724cc01780130662021402f81eb036224ec48e850d1032243a017c02f11da236400982e1053202140d887bb019a0ed4487402f802602143dd81c5008a01ba009c2df008a24ec32588ff005e004c48e406f946a1c3404a81ef02d60cf435183b90a9e1724410898280bf196404287bb05320cc40d981eb06de068402f83af00de07242c48403017501be1d780e103ae01d42c4826b0469017e19881b303420dbc32c8085039a03040e284031149004e0f782e9027e2abc3fb89cf00be0cf455a81e70c3e023c0378b4d0b922c94009402f92662abc3fc89db14862154047890f005e099c2ae8acd072a130c0a64013849e004a05ac2750b1502b61538a6a80cf034c03382ae806312fc1e4402f948600bc2ae89db0a1a023c133810f0f320a4c0b7845f054e1e8a017cacd015900b6018802d005e20ec41e40ad8aba0152023c5550be6011c13b80a6802f0a4400b4013816a09a40098487055202b205ac379002502be09d809308d211e4516405f811e20c4118824f00be110c19a864f0d1e138c0098269080202ba02fc8531062093c118868109c6004c134805f016a0c3c0a5847306fa03e205ac231049e09a400985c306ee02be23680c708e5017e12781a100be052c056c37708e502ae2be857b0b960f4a054c5e50472160a01ec7f7139e139c259803c803f12ec092801f08b50246131867105b101e600d814f01ed008e2a8819e8007000c08b80230206163403c817b0aa22e8c0d785d9141202442128a92812306d4301820517e101e601181030546010a011c17b0006008c0a981170aa201a6502819f020e082a030c997047a067a011c2a300f2000c08b806902d2163401184ad098212bc0b982310d020184035844307420242011c003022e02a4034802302f6067c083823d132e07a407380fc8047060c001811700d201e4055816909ce008c05a87950f7e22c40b840ab854608bc2cb817302f6020c2a8819f03aa2fc40d585748047000c08b8023015315440bd4023830e060c273868500f201a4008860d0006045c0b4864b0046163429b81b1015202b40b9817b0646001c36e819f0156206c40788111012057c00e875f0fba1dd419f825d02fe02ba056c53500b6188436180e706f60adc4da854b0412026c1698a228153187c1088c05014204e203cc07902f5029e0f7840480f3000c08b806d8aaa07fc0f7819f020e2882034c003022e1634034817b1746154403681ab034e23342ba89d080db1a142a8806d0a6a067c07380790c420266138826080f315440cf810501ce0264065862108d209c402c847e80db0e8c29a40698006045c052817a800b094400240238006045c0c1802300da05a4034817b015205cc260828f02a60bac3088079026a040c19e84e7014e1132054c28f02a60a34080827300b20bec07e8a2280d30a3c0a9803f85d60cc40428069039600fa053c6110c36186430a881d10361e9450b860708ba2264152815280db008c0018117051e00ac0a9403789ce030a011c02315e200da011c023006f0a3c0a9402380da00dc0bd828d0006045c2c682e100462e642a8859c8047008c119855102f901b601b817302f604e430d8003022e060c0c3828f02a601b418e832d137a0cbc14b829502e2029c0b484c1153e203c3d2845d08b6035c1c38200814f0e940e786fc80db00dc0b9817b051a000c08b818305c2003415f81cb00da16340c38297052a029c0d680a90d46082c22085db0aa217fa054c2ff105501b60018117051a0b8415f81cb001a00dc0b9817b0306061c2c686bd04e20a5c14a806d014f04dc071819906d602b2036c28d05c20afc0e5800d035a01b441586a305b20d142a880ee80db) (ReplayFast.packedGroup 6 0x194058831d001a0a2c41585a302ea1a8c503400f80060a6417082fd013a03f40418021035a01d438880b1063a003415f828b0396045408c8a330901001e0078aaf0ff2285c5ad80050086003c0008aaf0022200451c800b106a001a007c003001e002c0008aaf002e1fe450b88cb063a00a4001802b081a0e8c2998014801f000c0058001155e005c0b287f9142e232c18e84ad001e0094014c1cb0c7d0096014802d08e5005e001858d001e005c01281cb134a0a6c1d28a4f15dd005e001858d005214ec0e9802d002e11ca016c003012606a41258bd48057000c098808305320b8401081ad04b601bc239400f800604c404180210b39002e00080098aa201a400140018002003c0984001801200040058aaf0ff2285c01c402380060b8414c82db140e120c1a281e2801700040048aaf0ff2290c019831d00160024000803502ca12b4019831d00060a6452580950c7e003404b81c5015d00260008009017a00d455787f9142e232c1928327148615b43fb89cf011e02fc4c480b70a1a1194009845300460152007c0010059002e00181eb0015002658f8003000200d402088cb095a0c7434c8009155e1fe4521800b80060a64170863f001a06c4066800b0f2e242c47483b511a9002e0018299121a235c1da88ea8013014400c400180060004022810b0532000c17082750422281c04881050bca0ada000c02b019200ec0478aaf13ce1fe43fb8a3713b6285c2598a9f047e00042228073001e002c00440018002248a015c03b005616344f3402b963e00ec06483030036000c015861f05c22abc2598a9f063a051415f80cd036200f448a88f3076a237a01ec08f000100ee001822315e100e605a8040800f28dc0478007128d00de00182e10532017c11180a880672abc50d80ac8063000c0758a1f13f100b601a89e68057000c17b82168053000c1d283a30a620052011c0c502662df2010c00305c20a64038832f01be1e74145401b95e2000a00ac29b01262bba008c02b0005002e04784450972220406980d100c5002649c8007896600da002c2a30007000c0bd800300120172001c01100061af42a88a05034604f41a5801a8007002c04781030052139c008802302be054c03f86110c1e01b40c4800302d200ec03f84b302a6061c0ed8007002a113c112880f0f7e06e402687a50061000e00580110046041c04d83a9169e023c0368189020600a4273855102a601fc308860f04de008460081390306000c1d18b5b13c2086c07380b300d6203c3df83cd07a215d404880050ebe23940bc8975037500a60088023020e08f424183bb01ce11fc03680fd005205b2000c4b3100228e451b84e7007a000406140298aa2008c1088061020e08f40738b4f08fe30041308469019500860ad87ed17a1005e129825b00ed004600b802100fe00a409884b3022e00440168041101e1ad43af8153005a000c306807f030614a430881530a4a06dc291838300fe061c08f80cd12c604e40b88b67019e1fac1c4818e805b03240bd4017804205ec010807f005204c42598117002203240408041101e1ad406480030a460e0c03f8153006604c40c3811f019a258c09c8171005a005a014c021005205ea00bc6b50fd61494291807b036e0e240968017014100a601081170206054c03f8323005204a41b2400b805e002a014c02100fe054c003874102e2004408b81030b3600e40c481bd04de04e4023802880730a242ac80388027004c027401f8026007a01ec0130079026600980aa800b001404c40d9800a064a06bc00504e1035600281808083004c02040d38026052205ec0130179031e00281f08183001454040bf800a0e6a05dc00512ad02e600281dc816f001412140b5800a04ba058c013049902b60098abc814f004c08d40a58026107a050c0130e65023600989828113001442e40878026124a042c005127d020e002817680ff00140b9407d800a2372033c00512410176002894480b700144a64057800a244a029c005126d012600288f0808f0014009817302a60c8c0c3802d007e19ac08f8365101e033c0df86b501f500fe2cd8122805b004c191828f098e03541f740298096020a010c005005200b40108278805300a4004c02d001209e2014c02d007e00140148944807f0014016827911e200fc1908802807f001442e8945019224fc4ab820d0b22164c03d877b00fe1c2403e875904f2091c4788aaf0ff2290c29387ff030a1fdc098808f00221144101828f0c82089c1098399017100b60168009000a2b9c0178944807316340588034805b23fc0178ae6802300b4008817a80670ca40df870e805b00cc01688fb000a011a016c039002200b447f4039800a00444a24033800a00ca010c009126d0046002802102e605a42608153022e05c400881310192111404087bd00520622008c02102d2079408b800502e613040a9802f031200440de860d0c1e2792008c011020500860028021006723dc0048920804300140108937083223ea014c5d90d7a08aa010caaf0ff200a40038020805b2abc3fc89db145e285c01c803f148600b4019403f8c3200fa010caaf0ff200a4047802f004100a6002801304f2240c48288f5098218bc046839501121fe401a8599016e185c224844713b620642318141005209244704047883224da019c013155e1fe404782670065))) (q (q (ReplayFast.packedGroup 4 0x845158025000e035c2d2822907c20e7c2c383af0031001e11b800704be119c0fd40238002061a008c00100fd003600885c10045001600280428007003400140258126000a011c59d000500864fc8002803327bc0014017937a000a00acb990005004e1708002802303b4001400f8532000a005c0030532017a003c23716a9000600080070006009c51a800a800f0004003805c8017000c1708299140e055409a80f503be031c14e80d8800f002400080530016015c55787f913b603540338aaf0ffe1e2c060808f00ae001c080810700fa01440b6801900920e2c1d88079046e11f2005c00100b6015c55787f7001e12740058003000a023c02d8053155e1fdc4e780a5011a1ffc0c287f90df6290c229803b010a02ec13681330b9a14941c1839307121cd404580a3055a1cfc3c9807d01320874110815d04fa0702007c003067a0a6455a82e102aa281c0f980f500621fcc06680c68017023c000805b00a6015c55787f7139e114c2c688011472022401b80850b22164c009802f0092006c005800305c2085c003807d01ea012c0c581108017015407981331655001e08480590045000600280010262010c4f340018016001c55787f9142e00042c680b5056900060058001000e2abc3fc8a170006020c01081ad00ea0b8414c8711001e) (ReplayFast.packedGroup 2 0x12e4222800b0826081c27387a10f4e276c3d2801f014e273c3ba878b0f7e00fc079878f0fca007404385050e520bc41ea818d06e60e2a003c001002204c40818117000605a426081e5042a060c01b858d0846261a001c0070aa2003417f80170005001e04f802f0026003c00a800b0136176c1de801b15da)) (q (ReplayFast.packedGroup 1 0x5a400384b9056a203c0b880010f4a001c08b8003040e05a2002c0010022008c00180b903ca05c41248189000a040c08b85990b36163c0098169000e) (ReplayFast.packedGroup 0 0x600040bd40038012004400080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h56 h58 h64 h91 h96 h100 h105 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z976 u28 28) u52 52),(R u70 Z1938 70),Z2907⟩,⟨⟨(R u7 Z293 7),Z3962,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 Z1191 96),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z3209 u122 122)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4060,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u96 Z1419 96),(R u48 Z2450 48),Z3388⟩,⟨(R u71 Z730 71),(R (R Z1687 u105 105) u113 113),Z2735,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1022 29),Z1979,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,(R u121 (R u91 Z1258 91) 121),Z2310,Z3247⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,(R u29 Z1487 29),Z2560,Z3445⟩,⟨(R u1 Z808 1),Z1725,Z2781,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1079,Z2040,Z3105⟩,⟨⟨(R u65 Z396 65),Z4010,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1318 u122 122),(R u48 Z2341 48),(R u96 Z3303 96)⟩,⟨⟨(R u6 Z650 6),Z4161,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u29 Z1550 29),(R u115 Z2627 115),Z3509⟩,⟨Z866,(R Z1821 u44 44),Z2801,Z3760⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3937,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),(R Z2142 u58 58),(R u121 Z3148 121)⟩,⟨⟨Z450,Z4032,Z450,Z450⟩,(R u96 (R u91 Z1402 91) 96),(R Z2381 u112 112),Z3335⟩,⟨(R u7 Z688 7),(R u96 Z1635 96),Z2688,Z3568⟩,⟨Z899,Z1890,Z2841,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,Z986,(R u70 Z1947 70),Z2911⟩,⟨⟨(R u7 Z297 7),Z3970,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 Z1207 96),(R u107 Z2259 107),Z3231⟩,⟨⟨Z527,(R Z4104 u100 100),Z527,Z527⟩,(R u29 Z1431 29),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3417⟩,⟨(R u48 Z746 48),Z1696,(R Z2751 u113 113),Z3654⟩⟩,⟨⟨⟨Z35,Z3897,Z35,Z35⟩,(R (R Z1051 u69 69) u93 93),(R u71 Z1994 71),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3992 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1286,(R Z2327 u105 105),(R Z3258 u123 123)⟩,⟨⟨(R u29 Z599 29),(R Z4136 u56 56),(R u29 Z599 29),(R u29 Z599 29)⟩,Z1499,(R Z2566 u58 58),Z3470⟩,⟨(R u65 Z824 65),(R Z1742 u100 100),Z2785,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),(R u57 Z2074 57),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u65 Z411 65),Z4014,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1351 91),Z2346,Z3317⟩,⟨⟨(R u70 Z661 70),Z4165,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1569 96),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3515⟩,⟨Z876,Z1852,Z2806,Z3773⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3942,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),Z2158,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R u96 (R u91 Z1406 91) 96),(R u48 Z2386 48),Z3351⟩,⟨(R u7 Z700 7),(R u96 Z1639 96),Z2703,Z3591⟩,⟨(R u115 Z928 115),(R Z1901 u69 69),Z2846,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,Z1952,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z303 71),Z3974,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1225 57),Z2283,(R Z3235 u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4110 u100 100),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u29 Z1442 29),(R u57 Z2497 57),Z3427⟩,⟨(R u96 Z771 96),Z1704,Z2759,Z3666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3901,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1063 6),(R u71 Z2002 71),Z3095⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3998,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),(R u48 Z2331 48),(R Z3263 u123 123)⟩,⟨⟨Z619,Z4148,Z619,Z619⟩,(R u96 Z1520 96),Z2583,Z3481⟩,⟨Z845,Z1746,Z2790,Z3737⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3929,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1100 70),Z2117,(R u57 Z3122 57)⟩,⟨⟨Z425,Z4021,Z425,Z425⟩,(R u91 Z1360 91),Z2361,Z3321⟩,⟨(R u70 Z670 70),(R u96 Z1617 96),(R u115 Z2674 115),Z3524⟩,⟨Z886,Z1869,(R (R Z2831 u51 51) u56 56),Z3780⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R (R Z2167 u105 105) u122 122),Z3186⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R u91 Z1410 91),(R u107 Z2420 107),Z3375⟩,⟨(R u71 Z714 71),(R u1 Z1650 1),Z2710,Z3596⟩,⟨(R u115 Z937 115),(R u6 Z1915 6),Z2856,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u91 Z1246 91) 121),Z2301,Z3240⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,(R u29 Z1453 29),Z2541,Z3437⟩,⟨(R u1 Z795 1),Z1715,Z2770,Z3697⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3905,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1073 6),Z2011,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z377 1),Z4006,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1309,Z2335,Z3295⟩,⟨⟨(R u6 Z635 6),Z4152,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1526,(R (R Z2591 u113 113) u122 122),Z3500⟩,⟨Z856,(R u115 Z1784 115),Z2794,Z3749⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3933,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,Z2135,(R u121 Z3136 121)⟩,⟨⟨Z437,(R Z4028 u56 56),Z437,Z437⟩,(R (R u91 Z1371 91) u123 123),Z2372,Z3327⟩,⟨(R u70 Z677 70),(R u96 Z1624 96),(R u115 Z2680 115),Z3550⟩,⟨Z895,Z1881,(R u115 Z2837 115),Z3803⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3956 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,(R u107 Z2205 107),Z3204⟩,⟨⟨(R u91 Z503 91),Z4054,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 Z1414 96),(R Z2432 u112 112),Z3382⟩,⟨(R u71 Z723 71),(R u1 Z1659 1),Z2721,Z3633⟩,⟨(R Z972 u28 28),(R u6 Z1923 6),Z2898,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z977 u28 28) u52 52),(R u70 Z1940 70),Z2908⟩,⟨⟨(R u7 Z294 7),Z3965,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u96 Z1194 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u91 Z512 91),Z4061,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u96 Z1420 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3390⟩,⟨(R u71 Z732 71),Z1693,(R Z2747 u113 113),Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),(R u71 Z1988 71),(R u57 Z3000 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3983,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,(R Z2323 u105 105),Z3251⟩,⟨⟨Z580,Z4122,Z580,Z580⟩,(R u29 Z1488 29),(R (R Z2562 u52 52) u58 58),Z3446⟩,⟨(R u1 Z811 1),Z1727,Z2782,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3916 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),(R (R Z2059 u100 100) u112 112),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z399 65),Z4011,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1319 u122 122),(R u48 Z2342 48),(R u96 Z3305 96)⟩,⟨⟨(R u6 Z651 6),(R Z4162 u56 56),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u91 Z1565 91) 96),(R u115 Z2630 115),Z3510⟩,⟨Z868,(R (R Z1823 u44 44) u52 52),Z2802,Z3762⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3938,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R (R Z2143 u44 44) u58 58),(R Z3155 u93 93)⟩,⟨⟨Z453,(R Z4036 u100 100),Z453,Z453⟩,(R u91 Z1403 91),Z2382,Z3337⟩,⟨(R u7 Z694 7),(R u96 Z1636 96),Z2691,Z3569⟩,⟨(R (R Z923 u27 27) u51 51),Z1892,(R u115 Z2843 115),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,Z990,(R u70 Z1949 70),(R u57 Z2919 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3971 u56 56),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,Z2265,(R Z3232 u64 64)⟩,⟨⟨Z538,(R Z4106 u100 100),Z538,Z538⟩,(R u29 Z1434 29),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3422⟩,⟨(R u48 Z752 48),Z1698,(R Z2752 u113 113),Z3656⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3898,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1054 u69 69) u93 93),(R u71 Z1997 71),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3993,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u28 28) u58 58),(R Z2328 u105 105),(R Z3259 u123 123)⟩,⟨⟨(R Z602 u5 5),Z4137,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1500,(R (R Z2567 u52 52) u58 58),Z3472⟩,⟨(R u65 Z826 65),(R Z1743 u100 100),Z2786,Z3715⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R u70 Z1095 70),(R u57 Z2081 57),(R u57 Z3116 57)⟩,⟨⟨(R Z417 u105 105),Z4015,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u91 Z1353 91),Z2348,Z3318⟩,⟨⟨(R u70 Z664 70),Z4166,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1570 96),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3517⟩,⟨Z880,Z1858,Z2820,Z3775⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3943,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),Z2161,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,(R u96 (R u91 Z1407 91) 96),(R u48 Z2390 48),Z3353⟩,⟨(R u7 Z701 7),Z1640,Z2704,Z3593⟩,⟨(R u91 Z929 91),Z1905,Z2847,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,Z1958,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z308 71),Z3975,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1226 57),Z2297,(R Z3236 u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z4111 u100 100),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u29 Z1450 29),(R u57 Z2505 57),Z3433⟩,⟨(R u96 Z777 96),Z1705,Z2760,Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1065 6),(R u71 Z2003 71),Z3096⟩,⟨⟨Z368,Z4001,Z368,Z368⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2332 48),Z3291⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z4149 u56 56),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u96 Z1522 96),Z2586,Z3483⟩,⟨Z847,Z1747,Z2791,Z3739⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3930,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1102 70),Z2122,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z431,Z4023,Z431,Z431⟩,(R u91 Z1362 91),Z2362,Z3322⟩,⟨(R u70 Z673 70),(R u96 Z1618 96),(R u115 Z2675 115),Z3534⟩,⟨Z889,(R Z1874 u5 5),(R u115 Z2833 115),Z3782⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3947,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R (R Z2168 u105 105) u122 122),Z3187⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,(R u91 Z1411 91),(R u107 Z2421 107),Z3376⟩,⟨(R u71 Z717 71),(R u1 Z1653 1),Z2712,Z3613⟩,⟨(R u115 (R u91 Z939 91) 115),(R u6 Z1918 6),Z2890,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1006 29),(R u7 Z1974 7),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1251 121),Z2302,Z3241⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,(R u29 Z1454 29),Z2547,Z3439⟩,⟨(R u1 Z798 1),Z1716,Z2771,Z3699⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),(R u48 Z2016 48),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),(R Z4007 u56 56),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1312,Z2336,(R u96 Z3297 96)⟩,⟨⟨(R u6 Z638 6),(R Z4158 u56 56),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1532 u93 93),(R (R Z2592 u113 113) u122 122),Z3501⟩,⟨Z858,(R u115 (R u107 Z1786 107) 115),Z2796,Z3756⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3934,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1116 7),(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,(R (R u91 Z1372 91) u123 123),Z2374,Z3328⟩,⟨(R u70 Z679 70),(R u96 Z1627 96),(R u115 Z2682 115),Z3563⟩,⟨Z896,Z1883,(R u115 Z2838 115),Z3805⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3957,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,(R u107 Z2214 107),(R Z3205 u122 122)⟩,⟨⟨(R u107 Z504 107),Z4056,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1416,(R u48 Z2437 48),Z3384⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2722,Z3635⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1924 6),Z2902,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,Z978,(R u70 Z1941 70),Z2909⟩,⟨⟨(R u7 Z295 7),Z3966,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1198 96),(R u107 Z2252 107),Z3211⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4062,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1421,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3403⟩,⟨Z735,Z1694,(R Z2748 u113 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R u71 Z1991 71),Z3052⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1275,(R Z2324 u105 105),Z3252⟩,⟨⟨(R u29 Z590 29),Z4133,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u29 Z1490 29),(R (R Z2563 u52 52) u58 58),Z3454⟩,⟨Z814,Z1736,Z2783,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3917,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R u57 Z2070 57),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z402 65),Z4012,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1320 u122 122),(R u48 Z2343 48),(R u96 Z3308 96)⟩,⟨⟨(R u6 Z653 6),(R Z4163 u56 56),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 (R u91 Z1566 91) 96),(R u115 Z2639 115),Z3512⟩,⟨Z873,(R (R Z1824 u44 44) u52 52),Z2803,Z3763⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3939,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),Z2154,Z3158⟩,⟨⟨Z454,Z4037,Z454,Z454⟩,(R u91 Z1404 91),(R u48 Z2384 48),Z3339⟩,⟨(R u7 Z695 7),(R u96 Z1637 96),(R Z2699 u100 100),Z3570⟩,⟨(R (R Z924 u27 27) u51 51),Z1895,(R u115 Z2844 115),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R u70 Z1950 70),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z301 71),(R Z3972 u56 56),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1216,(R (R Z2275 u100 100) u112 112),(R Z3233 u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4108 u100 100),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u29 Z1436 29),(R u57 Z2493 57),Z3424⟩,⟨(R Z760 u32 32),Z1699,Z2753,Z3658⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3899,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1056 u69 69) u93 93),(R u71 Z1999 71),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3994,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u28 28) u58 58),Z2329,(R Z3260 u123 123)⟩,⟨⟨Z607,Z4138,Z607,Z607⟩,(R u96 Z1518 96),Z2579,Z3477⟩,⟨(R u65 Z830 65),Z1744,Z2787,Z3733⟩⟩,⟨⟨⟨Z162,Z3925,Z162,Z162⟩,(R u70 Z1097 70),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨⟨Z421,Z4016,Z421,Z421⟩,(R u91 Z1354 91),Z2354,Z3319⟩,⟨⟨(R u70 Z667 70),Z4167,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1578 91),(R (R u115 Z2645 115) u123 123),Z3519⟩,⟨Z882,Z1860,Z2821,Z3776⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3944,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),(R (R Z2164 u105 105) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z466,(R Z4044 u56 56),Z466,Z466⟩,(R u96 (R u91 Z1408 91) 96),(R u48 Z2392 48),Z3372⟩,⟨(R u7 Z703 7),(R u1 Z1644 1),Z2706,Z3594⟩,⟨(R u115 Z931 115),(R u6 Z1909 6),(R u115 Z2849 115),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,(R u7 Z1962 7),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z309 71),Z3976,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 (R u29 Z1234 29) 57),Z2299,Z3237⟩,⟨⟨Z554,(R Z4112 u100 100),Z554,Z554⟩,(R u29 Z1451 29),(R u57 Z2506 57),Z3434⟩,⟨(R Z787 u112 112),Z1707,Z2761,Z3684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),(R u71 Z2004 71),Z3098⟩,⟨⟨(R u1 Z373 1),Z4002,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1296,(R u48 Z2333 48),Z3292⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4150,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u96 Z1523 96),(R (R Z2588 u113 113) u122 122),Z3488⟩,⟨Z849,(R (R Z1772 u43 43) u51 51),Z2792,Z3741⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3931 u56 56),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),Z2124,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z433,Z4025,Z433,Z433⟩,(R u91 Z1365 91),Z2363,Z3323⟩,⟨(R u70 Z674 70),(R u96 Z1619 96),(R u115 Z2677 115),Z3545⟩,⟨Z892,(R Z1875 u5 5),Z2834,Z3783⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3948,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u107 Z2201 107),Z3194⟩,⟨⟨Z474,(R Z4051 u100 100),Z474,Z474⟩,(R u96 Z1412 96),(R u107 Z2425 107),Z3378⟩,⟨(R u71 Z720 71),(R u1 Z1655 1),Z2713,Z3620⟩,⟨(R u115 (R u91 Z942 91) 115),(R u6 Z1920 6),Z2892,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1013 29),(R u7 Z1977 7),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3980,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1252 121),Z2304,Z3245⟩,⟨⟨Z577,(R Z4119 u56 56),Z577,Z577⟩,Z1481,Z2548,Z3441⟩,⟨(R u1 Z802 1),Z1718,(R Z2776 u56 56),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),(R u48 Z2022 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z386 1),(R Z4008 u56 56),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1316,Z2339,(R u96 Z3299 96)⟩,⟨⟨(R u6 Z644 6),Z4159,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1534,(R Z2593 u122 122),Z3503⟩,⟨Z860,(R u115 (R u107 Z1789 107) 115),Z2797,Z3758⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3935,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1120 7),(R (R Z2140 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨Z442,Z4030,Z442,Z442⟩,(R (R u91 Z1373 91) u123 123),(R Z2377 u112 112),Z3331⟩,⟨Z682,(R u96 Z1631 96),Z2684,Z3564⟩,⟨Z897,Z1886,(R u115 Z2839 115),Z3806⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3958,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1164,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3206 u122 122)⟩,⟨⟨(R u91 Z506 91),Z4058,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1417,(R u48 Z2439 48),Z3385⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2725,Z3641⟩,⟨(R Z974 u52 52),(R u6 Z1925 6),Z2903,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,Z984,(R u70 Z1944 70),Z2910⟩,⟨⟨(R u7 Z296 7),Z3969,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1204 96),(R u107 Z2253 107),Z3230⟩,⟨⟨(R u107 (R u91 Z519 91) 107),(R Z4102 u100 100),(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u29 Z1430 29),(R (R u48 Z2459 48) u64 64),Z3415⟩,⟨Z739,Z1695,(R Z2749 u113 113),Z3653⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,(R u71 Z1993 71),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3991 u100 100),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,(R Z2325 u105 105),Z3253⟩,⟨⟨(R u29 Z596 29),Z4135,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u29 Z1491 29),(R (R Z2565 u52 52) u58 58),Z3469⟩,⟨(R u65 Z821 65),(R Z1741 u100 100),Z2784,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R u57 Z2072 57),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1321 u122 122),(R u48 Z2345 48),(R Z3311 u112 112)⟩,⟨⟨Z656,(R Z4164 u56 56),Z656,Z656⟩,(R u96 (R u91 Z1567 91) 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3514⟩,⟨Z875,(R (R Z1825 u44 44) u52 52),Z2805,Z3767⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),Z2156,Z3178⟩,⟨⟨Z457,Z4039,Z457,Z457⟩,(R u91 Z1405 91),(R u48 Z2385 48),Z3341⟩,⟨(R u7 Z697 7),(R u96 Z1638 96),Z2700,Z3589⟩,⟨(R u91 Z926 91),(R Z1900 u69 69),(R u115 Z2845 115),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,Z999,(R u70 Z1951 70),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z302 71),Z3973,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 (R u29 Z1223 29) 57),Z2276,(R Z3234 u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R (R Z4109 u56 56) u100 100),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u29 Z1440 29),(R u57 Z2496 57),Z3425⟩,⟨(R u96 Z768 96),Z1701,Z2758,Z3661⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R u71 Z2000 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3997,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u28 28) u58 58),(R u48 Z2330 48),(R Z3262 u123 123)⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,(R u96 Z1519 96),Z2580,Z3479⟩,⟨(R Z840 u113 113),(R Z1745 u100 100),Z2788,Z3735⟩⟩,⟨⟨⟨Z163,Z3926,Z163,Z163⟩,(R u70 Z1099 70),(R Z2086 u43 43),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z424,(R Z4020 u100 100),Z424,Z424⟩,(R u91 Z1356 91),Z2360,Z3320⟩,⟨(R u70 Z668 70),(R u91 Z1579 91),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3522⟩,⟨Z884,Z1866,(R (R Z2829 u51 51) u56 56),Z3778⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3945,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),(R (R Z2166 u105 105) u122 122),(R Z3183 u58 58)⟩,⟨⟨Z468,Z4045,Z468,Z468⟩,(R u91 Z1409 91),(R u107 Z2419 107),Z3373⟩,⟨(R u7 Z704 7),(R u1 Z1649 1),Z2707,Z3595⟩,⟨(R u115 (R u91 Z933 91) 115),(R u6 Z1912 6),(R u115 Z2850 115),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,(R u7 Z1967 7),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z310 71),Z3977,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 (R u29 Z1235 29) 57),Z2300,Z3239⟩,⟨⟨Z562,Z4114,Z562,Z562⟩,(R u29 Z1452 29),(R Z2511 u51 51),Z3436⟩,⟨Z792,Z1710,Z2762,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1071 6),Z2005,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z376 1),Z4005,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1297,Z2334,(R u96 Z3294 96)⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,Z1525,(R (R Z2589 u113 113) u122 122),Z3491⟩,⟨Z854,(R u107 Z1783 107),Z2793,Z3742⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3932 u56 56),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,Z2126,(R u121 Z3132 121)⟩,⟨⟨Z434,Z4027,Z434,Z434⟩,(R (R u91 Z1370 91) u123 123),Z2365,Z3324⟩,⟨(R u70 Z676 70),(R u96 Z1623 96),(R u115 Z2678 115),Z3546⟩,⟨Z894,Z1879,Z2835,Z3801⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3955 u100 100),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u107 Z2203 107),Z3198⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z4052,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u96 Z1413 96),(R u107 Z2427 107),Z3380⟩,⟨(R u71 Z721 71),(R u1 Z1656 1),Z2716,Z3632⟩,⟨Z951,(R u6 Z1921 6),Z2896,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1019 29),(R u7 Z1978 7),(R u121 Z2941 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3981,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u91 Z1257 91) 121),Z2305,Z3246⟩,⟨⟨Z578,Z4120,Z578,Z578⟩,(R u29 Z1486 29),Z2551,Z3443⟩,⟨(R u1 Z804 1),Z1724,Z2780,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),(R Z2034 u56 56),(R Z3103 u123 123)⟩,⟨⟨Z391,Z4009,Z391,Z391⟩,(R Z1317 u122 122),(R u48 Z2340 48),Z3301⟩,⟨⟨(R u6 Z647 6),Z4160,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1549 29),(R u115 Z2626 115),Z3505⟩,⟨Z863,(R (R Z1820 u44 44) u52 52),Z2800,Z3759⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3936,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),(R (R Z2141 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z443,Z4031,Z443,Z443⟩,(R (R u91 Z1374 91) u123 123),(R Z2379 u112 112),Z3333⟩,⟨Z686,(R u96 Z1634 96),Z2686,Z3566⟩,⟨Z898,Z1889,Z2840,Z3808⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3961,(R u7 Z292 7),(R u7 Z292 7)⟩,(R (R Z1187 u32 32) u56 56),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z3207 u122 122)⟩,⟨⟨(R u107 Z507 107),(R Z4059 u56 56),(R u107 Z507 107),(R u107 Z507 107)⟩,(R u96 Z1418 96),(R u48 Z2444 48),Z3386⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2726,Z3642⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1935 70),Z2906,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
