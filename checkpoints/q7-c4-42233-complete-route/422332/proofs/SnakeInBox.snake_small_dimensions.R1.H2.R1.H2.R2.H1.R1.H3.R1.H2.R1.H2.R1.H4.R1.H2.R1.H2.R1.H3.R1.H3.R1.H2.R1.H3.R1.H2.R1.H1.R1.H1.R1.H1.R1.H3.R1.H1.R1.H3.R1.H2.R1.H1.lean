import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16912621692) (lf 548871) (lf 548871)) (lf 1333091880732508168) (lf 15906480331) (lf 17249067199)) (node (node (lf 1302663) (lf 138554169589866) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 16711884953) (lf 3424553)) (node (lf 1253401) (lf 136901614182553) (lf 127558718357668) (lf 3440993)) (node (lf 8191210140627843104918) (lf 6644392003) (lf 13503584176538449985582) (lf 589829))) (node (node (node (lf 172037) (lf 11274879016) (lf 172037) (lf 172037)) (lf 3154485291) (lf 100949364644900102929465414) (lf 3326211)) (node (lf 1543675923) (lf 417811) (lf 139103053766869) (lf 3506485)) (node (lf 1269787) (lf 8389107741) (lf 59930565173323) (lf 3285391)) (node (lf 6644129827) (lf 97926681079912863791333380) (lf 974947) (lf 139271))) (node (node (node (lf 79790579942186610048679940) (lf 139650057355316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 663625) (lf 3162383)) (node (lf 46731190542357) (lf 846777897163456660) (lf 69825364451359) (lf 3342661)) (node (lf 2214830101) (lf 8523341855) (lf 68726792478821) (lf 3473785)) (node (lf 125905424130211) (lf 1630403) (lf 141303956185305) (lf 14630838362))) (node (node (node (lf 1417349) (lf 119860995244116) (lf 1417349) (lf 1417349)) (lf 7449485359) (lf 121510330671253) (lf 3244315)) (node (lf 7822230220957683957892) (lf 101717107974297) (lf 6778806307) (lf 3457359)) (node (lf 4228128799) (lf 17248542881) (lf 139104127639725) (lf 3473791)) (node (lf 30239724199971) (lf 113813212455107) (lf 25502392380) (lf 12080783412)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 15906611405) (lf 17114587327)) (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 52232909905995) (lf 3195179)) (node (lf 1261025489527685140) (lf 4228276267) (lf 15637995687) (lf 3195235)) (node (lf 10625473221738958618640) (lf 13624729795) (lf 17114718415) (lf 14630469637))) (node (node (node (lf 1220741) (lf 128654135607336) (lf 1220741) (lf 1220741)) (lf 7181000739) (lf 14966972615) (lf 3482023)) (node (lf 5570224147) (lf 1387141674136125476) (lf 1135028616763703500) (lf 3424567)) (node (lf 6107127827) (lf 12685058205) (lf 13355938164705535475786) (lf 3457393)) (node (lf 93469629776035) (lf 125908377182403) (lf 811059) (lf 10201653272))) (node (node (node (lf 756683911430455428) (lf 125356540198966) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611234469) (lf 6107586627) (lf 3293455)) (node (lf 86321931657363) (lf 11437512780695877238806) (lf 14967070879) (lf 3342663)) (node (lf 10805813403) (lf 12819292319) (lf 68726792478765) (lf 3219847)) (node (lf 99517413531813) (lf 12101424440460528091144) (lf 140754200232120) (lf 15704580202))) (node (node (node (lf 1679533) (lf 138552693194836) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 120960574849172) (lf 3178785)) (node (lf 30238650343447) (lf 16711622839) (lf 1876069) (lf 3391829)) (node (lf 6375596059) (lf 855787295642878112) (lf 1135037413930598572) (lf 1106053)) (node (lf 12282306727) (lf 1053955576194228418) (lf 1153060608667254972) (lf 1187912)))) (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 6376005711) (lf 17249050873)) (node (lf 139273) (lf 797232803100295312) (lf 1558297154224209946) (lf 3522861)) (node (lf 88520954929301) (lf 1414164371881738266) (lf 15570878630) (lf 3457381)) (node (lf 725166411895472272) (lf 55530236715075) (lf 7449976881) (lf 15704342533))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 128654538801323) (lf 1712209) (lf 3178761)) (node (lf 10403111059) (lf 1387141674136010772) (lf 1135028616360984732) (lf 3391803)) (node (lf 120407060603027) (lf 139100905971885) (lf 16040960235) (lf 3391859)) (node (lf 29140078338083) (lf 1026937276495052932) (lf 8121147447) (lf 12080701492))) (node (node (node (lf 368669) (lf 139650191573046) (lf 368669) (lf 368669)) (lf 12685025453) (lf 46734814781461) (lf 3227925)) (node (lf 117108525670547) (lf 105015642742935) (lf 6376005665) (lf 3457353)) (node (lf 10805813397) (lf 140200551833775) (lf 8389501005) (lf 3441021)) (node (lf 6641602578041397330052) (lf 1663051) (lf 2072795) (lf 16912539772))) (node (node (node (lf 647185) (lf 136354072559706) (lf 647185) (lf 647185)) (lf 12819243183) (lf 14966907031) (lf 3391779)) (node (lf 10268893331) (lf 12416622745) (lf 1603340847750594596) (lf 3539285)) (node (lf 10805829787) (lf 1153025970560958624) (lf 1957999) (lf 10200743941)) (node (lf 6715398561535624495238) (lf 5167996997) (lf 69826438225983) (lf 14630920282)))) (node (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 7449731147) (lf 3195139)) (node (lf 1187977) (lf 3557187603) (lf 14832853195) (lf 3375413)) (node (lf 7969714099905612644488) (lf 4094074925) (lf 16712016041) (lf 3391851)) (node (lf 6644080675) (lf 55530505183301) (lf 1657385143260282928) (lf 16912449541))) (node (node (node (lf 1237127) (lf 125356405981236) (lf 1237127) (lf 1237127)) (lf 4094009387) (lf 663631) (lf 3244301)) (node (lf 46730922074131) (lf 103366442524836) (lf 6376087583) (lf 3424579)) (node (lf 1286173) (lf 4228309039) (lf 7315742821) (lf 3375481)) (node (lf 55528894308389) (lf 43435608825923) (lf 25233924214) (lf 1105992))) (node (node (node (lf 1286289) (lf 15704342600) (lf 1286289) (lf 1286289)) (lf 1433647) (lf 186922681532436) (lf 3490073)) (node (lf 117110136316053) (lf 855785096552431766) (lf 193520355377184) (lf 3195211)) (node (lf 14832345237) (lf 17248542909) (lf 139104127639781) (lf 3359103)) (node (lf 1368103) (lf 58829979607107) (lf 139654890078426) (lf 10201735192))) (node (node (node (lf 9961593105864873607174) (lf 136354743648356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 122060287819926) (lf 3227943)) (node (lf 10671546515) (lf 136901614280857) (lf 128108474179749) (lf 3277151)) (node (lf 12819095707) (lf 5033730115) (lf 8523735119) (lf 12080021509)) (node (lf 26940786647049) (lf 7315497029) (lf 1720444884026638398) (lf 15704662122))))) (node (node (node (node (node (lf 286739) (lf 17046683665) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 14027432133) (lf 141304358887647)) (node (node (lf 1433735) (lf 139653681234026) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 136903762026649) (lf 3457321)) (node (lf 18143619768341) (lf 4228358187) (lf 129757741613220) (lf 3473761)) (node (lf 1318945) (lf 97322144410151951708749891) (lf 17114718443) (lf 1089608))) (node (node (node (lf 303109) (lf 116559507521576) (lf 303109) (lf 303109)) (lf 3020251171) (lf 13893198023) (lf 3350935)) (node (lf 1812111379) (lf 1482805) (lf 121510733455517) (lf 3522869)) (node (lf 50029859676187) (lf 68723570810925) (lf 59930564976683) (lf 3375473)) (node (lf 87650737709102135901454371) (lf 97926681115943859833552900) (lf 974931) (lf 1187847))) (node (node (node (lf 79791760533807327459983364) (lf 12214403126) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315365933) (lf 6107603027) (lf 3211535)) (node (lf 46732801155093) (lf 1499191) (lf 12913288357382577569822) (lf 3162439)) (node (lf 4093911069) (lf 69823216672815) (lf 59930565189709) (lf 3506553)) (node (lf 99517413499043) (lf 1695943) (lf 141303956185273) (lf 15301640199))) (node (node (node (lf 1679493) (lf 125358553464916) (lf 1679493) (lf 1679493)) (lf 3154468903) (lf 120960776315076) (lf 3277083)) (node (lf 7822230220957885309060) (lf 136901614297269) (lf 7181459523) (lf 3162451)) (node (lf 6375612447) (lf 17248526521) (lf 139104127590605) (lf 3506559)) (node (lf 10846892702916925472774) (lf 129206509478091) (lf 208915598770236) (lf 12214255633)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 8707854109071898132676) (lf 1153061708313116862)) (node (lf 1695919) (lf 11215841098488869093392) (lf 52232909905947) (lf 3260715)) (node (lf 1261021641035644936) (lf 4228210715) (lf 16040648871) (lf 3375461)) (node (lf 10805829789) (lf 111063963566275) (lf 17114718383) (lf 14630821978))) (node (node (node (lf 1351813) (lf 136350717116456) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 16040714439) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 1387141674136125460) (lf 995415378645057692) (lf 3473719)) (node (lf 10404368998033204142098) (lf 16980091061) (lf 13355938164705535475754) (lf 3482023)) (node (lf 1351717) (lf 125908377247941) (lf 679987) (lf 11274616839))) (node (node (node (lf 237585) (lf 128655075131446) (lf 237585) (lf 237585)) (lf 12684992683) (lf 6107586579) (lf 3326223)) (node (lf 99516071190675) (lf 93696104730988573316399126) (lf 17114587343) (lf 3375433)) (node (lf 10537361557) (lf 17114325175) (lf 8389501029) (lf 3375485)) (node (lf 125905692598437) (lf 1477220814650114056) (lf 136904768684216) (lf 16643981319))) (node (node (node (lf 918828892453732484) (lf 139652204838996) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 14967054535) (lf 3211553)) (node (lf 10256524826167014998022) (lf 136901614297257) (lf 55531981545509) (lf 3424597)) (node (lf 4228112407) (lf 1153025970829459632) (lf 1067481769849749676) (lf 1187845)) (node (lf 11745419427) (lf 1053962173398221003) (lf 2089087) (lf 14227767313)))) (node (node (node (node (lf 1597575) (lf 125354526933016) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 7449747535) (lf 141304291885304)) (node (lf 270353) (lf 3691421747) (lf 12765570287405265141786) (lf 3178801)) (node (lf 101715094462613) (lf 1414163271698956314) (lf 15973531814) (lf 3506533)) (node (lf 1335331) (lf 46734412128323) (lf 7449747505) (lf 15704563818))) (node (node (node (lf 319495) (lf 12080185396) (lf 319495) (lf 319495)) (lf 128654404575394) (lf 5436465229) (lf 3211529)) (node (lf 84672462880915) (lf 101716973625493) (lf 1826911) (lf 3522875)) (node (lf 120407194820755) (lf 139100905971869) (lf 15906726059) (lf 3424627)) (node (lf 55528894275619) (lf 8412670172895966150788) (lf 8523800631) (lf 12214255623))) (node (node (node (lf 630813) (lf 14227767368) (lf 630813) (lf 630813)) (lf 12684992677) (lf 186922681647172) (lf 3211543)) (node (lf 117110136283283) (lf 104465954168998) (lf 23623090256) (lf 3490121)) (node (lf 12684894365) (lf 140200551833759) (lf 8389500973) (lf 3473789)) (node (lf 8412490009117514285188) (lf 58829040083011) (lf 2089195) (lf 17046683655))) (node (node (node (lf 385031) (lf 138553095848026) (lf 385031) (lf 385031)) (lf 16040468655) (lf 14899937478) (lf 3457315)) (node (lf 100615985504407) (lf 16711622837) (lf 1603336999258325028) (lf 3359067)) (node (lf 10805829783) (lf 1153024871049330848) (lf 8523735147) (lf 10201636888)) (node (lf 1384489) (lf 7315497035) (lf 1720444884563640414) (lf 15301640209)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 6375989319) (lf 3219847)) (node (lf 1319057) (lf 450611) (lf 14832853147) (lf 3391797)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 136904835899561) (lf 3441003)) (node (lf 2886000675) (lf 55531042054213) (lf 1657385143260282928) (lf 16912523388))) (node (node (node (lf 1368199) (lf 128654940913716) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 5436448841) (lf 3260685)) (node (lf 46731190509587) (lf 103366442524820) (lf 8523604047) (lf 3178821)) (node (lf 2214830107) (lf 4228309023) (lf 8389501035) (lf 3408249)) (node (lf 55528894341157) (lf 1468216364241534982) (lf 25233924214) (lf 14227767303))) (node (node (node (lf 1417361) (lf 16643981384) (lf 1417361) (lf 1417361)) (lf 3288719403) (lf 121510599237829) (lf 3522841)) (node (lf 117110136348821) (lf 104465886920854) (lf 23622975520) (lf 3260747)) (node (lf 14832607389) (lf 12819308705) (lf 130307900350669) (lf 3383707)) (node (lf 25841275035683) (lf 12175256455500821782594) (lf 2072701) (lf 11274616849))) (node (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 14899789974) (lf 3309863)) (node (lf 12282159251) (lf 12416524441) (lf 130307497435301) (lf 3318163)) (node (lf 12819095703) (lf 5570601027) (lf 8523735087) (lf 12080685108)) (node (lf 10920688686960707141640) (lf 12249124497688531386436) (lf 14093884494345342271550) (lf 16643981329))))) (node (node (node (node (node (lf 548883) (lf 17046839422) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 14832738501) (lf 17114718431)) (node (node (lf 1695879) (lf 138555109113976) (lf 1695879) (lf 1695879)) (lf 26941189365801) (lf 136354006204568) (lf 3506473)) (node (lf 18143619768329) (lf 4228358171) (lf 16040927431) (lf 3490145)) (node (lf 2214846489) (lf 13356277955) (lf 16040943823) (lf 14227767301))) (node (node (node (lf 565253) (lf 119858042454056) (lf 565253) (lf 565253)) (lf 7181017131) (lf 14966972619) (lf 3416479)) (node (lf 5570207763) (lf 29140480991253) (lf 139103053717709) (lf 3359031)) (node (lf 6107144219) (lf 68723570810909) (lf 61030076801099) (lf 3408241)) (node (lf 11208532131) (lf 117111747289283) (lf 974899) (lf 1187975))) (node (node (node (lf 79791760605864921497911300) (lf 116560447045686) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 5704933443) (lf 3244303)) (node (lf 46732801187861) (lf 11437512784544503578662) (lf 14967070927) (lf 3211591)) (node (lf 4093878293) (lf 69823216672799) (lf 59930565189677) (lf 3539321)) (node (lf 125905692565667) (lf 1477224663142154308) (lf 140754200363224) (lf 15301927012))) (node (node (node (lf 1417373) (lf 128657088397396) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 120960776315028) (lf 3490077)) (node (lf 1237015) (lf 12416639145) (lf 7181459491) (lf 3227987)) (node (lf 2080595991) (lf 17248526513) (lf 139104127590573) (lf 3539327)) (node (lf 11342766243) (lf 120410282221763) (lf 17249050861) (lf 12215001142)))) (node (node (node (node (lf 1597573) (lf 10201137176) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 1695823) (lf 17249067261)) (node (lf 927837191354318982) (lf 11879702697) (lf 1558297154224275530) (lf 3309867)) (node (lf 1261025489527685128) (lf 3422904347) (lf 15973810374) (lf 3391845)) (node (lf 10805829785) (lf 1613893) (lf 1144045712696787118) (lf 15301640197))) (node (node (node (lf 1613957) (lf 138549740404776) (lf 1613957) (lf 1613957)) (lf 95669055742114) (lf 16040845519) (lf 3547567)) (node (lf 10134659219) (lf 1387137825643986964) (lf 1135028616763703452) (lf 3506487)) (node (lf 87421711769747) (lf 16980091053) (lf 13355938164705535279146) (lf 3539313)) (node (lf 29139809902627) (lf 954875284410613892) (lf 1666396739890462770) (lf 11275395112))) (node (node (node (lf 368657) (lf 136351656640566) (lf 368657) (lf 368657)) (lf 15906218155) (lf 12470404363979179180050) (lf 3391763)) (node (lf 117108257235091) (lf 105015777091735) (lf 17114587295) (lf 3408201)) (node (lf 12684861595) (lf 17114325167) (lf 7315693645) (lf 3391869)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 2089213) (lf 16644104312))) (node (node (node (lf 253969) (lf 125358956118106) (lf 253969) (lf 253969)) (lf 7449600047) (lf 14967054487) (lf 3277089)) (node (lf 10256632915856606773254) (lf 136901614297241) (lf 59930162274341) (lf 3473749)) (node (lf 6375596055) (lf 1153025970829459616) (lf 1135037413930401964) (lf 1089553)) (node (lf 12282290339) (lf 1679437) (lf 69826975227999) (lf 14228267092)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 5302214727) (lf 3162371)) (node (lf 401425) (lf 434227) (lf 122610379350219) (lf 3211569)) (node (lf 119307817394325) (lf 1414164371210584090) (lf 16712016101) (lf 3539301)) (node (lf 2617548835) (lf 55531042021443) (lf 202317522370640) (lf 16643981317))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 1417261) (lf 5436465225) (lf 3178765)) (node (lf 1220629) (lf 103915996881045) (lf 6376087631) (lf 3350935)) (node (lf 86871888846994) (lf 1135011022027194524) (lf 1071986469458493610) (lf 3506547)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 2039929) (lf 12214919222))) (node (node (node (lf 630829) (lf 14630469704) (lf 630829) (lf 630829)) (lf 15906218149) (lf 186922681647124) (lf 3227927)) (node (lf 99516339658901) (lf 104465954168982) (lf 23623090208) (lf 3539273)) (node (lf 14832378013) (lf 1144019320927797406) (lf 68726792429645) (lf 3506557)) (node (lf 8412526040113556504708) (lf 58829979623499) (lf 2089179) (lf 17046757502))) (node (node (node (lf 647175) (lf 139652607492186) (lf 647175) (lf 647175)) (lf 11745452199) (lf 14899937430) (lf 3178789)) (node (lf 10671562903) (lf 101716973658265) (lf 1603340847750348836) (lf 3391835)) (node (lf 12819112095) (lf 1597507) (lf 7449960527) (lf 11274616837)) (node (lf 26940786663461) (lf 5436448837) (lf 1720444884563640382) (lf 15302008932)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 7449731143) (lf 3227907)) (node (lf 1450129) (lf 3691405347) (lf 999920078253801626) (lf 3424565)) (node (lf 7969822190145161576584) (lf 8389107765) (lf 136355080077480) (lf 3457387)) (node (lf 3422871587) (lf 55531042086981) (lf 202317522141232) (lf 17046683653))) (node (node (node (lf 1630343) (lf 136351522422836) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 5436448841) (lf 3293453)) (node (lf 46732801122323) (lf 101167217803412) (lf 8523603999) (lf 3195205)) (node (lf 1946378261) (lf 8523341879) (lf 7315742797) (lf 3424633)) (node (lf 88253503491431971867082756) (lf 13893165251) (lf 25233924214) (lf 14228185172))) (node (node (node (lf 1679505) (lf 16912449608) (lf 1679505) (lf 1679505)) (lf 3288719399) (lf 121510599237781) (lf 3162395)) (node (lf 6641530511650192507012) (lf 12416639157) (lf 7181475939) (lf 3342667)) (node (lf 8117414157133615939732) (lf 17248542905) (lf 130307900350637) (lf 3408255)) (node (lf 30239321546787) (lf 12175328513094859710530) (lf 25502392428) (lf 11275477032))) (node (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 16711885013) (lf 3375401)) (node (lf 12282224791) (lf 16711622825) (lf 129757943210180) (lf 3375457)) (node (lf 14966579351) (lf 6644342851) (lf 69826438324303) (lf 12214255621)) (node (lf 1333091880732508196) (lf 13758980293) (lf 17249067247) (lf 16644186232))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 15906480325) (lf 17114718399)) (node (node (lf 1433759) (lf 139654620758136) (lf 1433759) (lf 1433759)) (lf 3288719401) (lf 1794139) (lf 3522857)) (node (lf 18143619751945) (lf 4093992987) (lf 16040927399) (lf 3514795)) (node (lf 2214830105) (lf 13624713411) (lf 16040943791) (lf 14228168788))) (node (node (node (lf 1122437) (lf 125355600674856) (lf 1122437) (lf 1122437)) (lf 7181033515) (lf 16040714443) (lf 3449251)) (node (lf 1812127763) (lf 33538661720085) (lf 139103053717661) (lf 3408183)) (node (lf 6107160603) (lf 12685058221) (lf 61030076801067) (lf 3441009)) (node (lf 11476967587) (lf 125907840311491) (lf 811091) (lf 10200743943))) (node (node (node (lf 684626317392527492) (lf 119858981978166) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686315) (lf 5704933395) (lf 3260687)) (node (lf 83418980732527781374738436) (lf 11437512784544503578646) (lf 17114587355) (lf 3227975)) (node (lf 10478020867438799962132) (lf 12819292335) (lf 68726792478797) (lf 3187075)) (node (lf 125906229436579) (lf 12101424440460528091144) (lf 140754200363192) (lf 15704342535))) (node (node (node (lf 1679517) (lf 136353669906516) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 118761551593620) (lf 3522845)) (node (lf 30238247673875) (lf 12416639129) (lf 13060772240729089523746) (lf 3375445)) (node (lf 4228112411) (lf 17248428193) (lf 1135037413930598604) (lf 1089543)) (node (lf 11745435815) (lf 120410416439491) (lf 16980484285) (lf 589841)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 5436465227) (lf 17249067257)) (node (lf 1187857) (lf 11879686313) (lf 1558297154224275482) (lf 3457325)) (node (lf 1261025489527668744) (lf 1414164371881738282) (lf 15973810342) (lf 3424613)) (node (lf 10805813401) (lf 46734143692867) (lf 7449976913) (lf 15301910628))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 8781650092566125297862) (lf 3383707)) (node (lf 10403094675) (lf 11363464594523139899412) (lf 1135028616763637916) (lf 3359035)) (node (lf 120407194837147) (lf 16980091037) (lf 13355938164155175485482) (lf 3359091)) (node (lf 55528088969251) (lf 1026932878448541828) (lf 8523817079) (lf 12080021511))) (node (node (node (lf 630801) (lf 138550679928886) (lf 630801) (lf 630801)) (lf 11879686309) (lf 1744981) (lf 3178773)) (node (lf 99516339626131) (lf 101717107859607) (lf 1144036915530023070) (lf 3424585)) (node (lf 14832345243) (lf 17114325151) (lf 7315693613) (lf 3416479)) (node (lf 125906229502117) (lf 1477224663142137864) (lf 2072811) (lf 16912449543))) (node (node (node (lf 385041) (lf 128657491050586) (lf 385041) (lf 385041)) (lf 11879702695) (lf 14564253847) (lf 3359011)) (node (lf 100615582834835) (lf 12416622761) (lf 1603340847750594628) (lf 3490133)) (node (lf 6375858207) (lf 1153025970829394080) (lf 1135037413527748780) (lf 1187973)) (node (lf 12282355879) (lf 5436448843) (lf 69826975096895) (lf 14630469649)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 6375989323) (lf 3187075)) (node (lf 663569) (lf 3557187619) (lf 14967087323) (lf 3309873)) (node (lf 6789122479188201341064) (lf 1548349) (lf 15638241449) (lf 3359083)) (node (lf 2885984291) (lf 46734412161093) (lf 202317522370608) (lf 16644087928))) (node (node (node (lf 1122439) (lf 119858847760436) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 5436465225) (lf 3195149)) (node (lf 29138736029715) (lf 846777897163456660) (lf 8523604059) (lf 3547567)) (node (lf 119857371906203) (lf 1564735) (lf 1941613) (lf 3252619)) (node (lf 55528357437477) (lf 1630279) (lf 25233924214) (lf 589831))) (node (node (node (lf 9887797121271134814212) (lf 15301640264) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 1531270608053633044) (lf 3424537)) (node (lf 117108525703317) (lf 101167352037526) (lf 193520355377184) (lf 3162443)) (node (lf 12684861589) (lf 12819341497) (lf 68726792429613) (lf 3539325)) (node (lf 8412526040113757855876) (lf 58829979639883) (lf 1925339) (lf 10200743953))) (node (node (node (lf 385055) (lf 128658162139236) (lf 385055) (lf 385055)) (lf 12819226795) (lf 14497136790) (lf 3162407)) (node (lf 12282175639) (lf 136901614280873) (lf 130307766132933) (lf 3440987)) (node (lf 10671579287) (lf 4765294659) (lf 7449960495) (lf 11275378728)) (node (lf 26940786663433) (lf 7315529805) (lf 1720444884563509310) (lf 15704342545)))) (node (node (node (node (lf 73733) (lf 100066832859176) (lf 73733) (lf 73733)) (lf 1400875) (lf 7449862223) (lf 3260675)) (node (lf 1204243) (lf 417827) (lf 121510733455565) (lf 3473717)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 1925227) (lf 3162479)) (node (lf 6644097059) (lf 97926090784102505085681668) (lf 202317387923504) (lf 17046741118))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 663629) (lf 3326221)) (node (lf 29139004497941) (lf 103366241058964) (lf 69825364451407) (lf 3227973)) (node (lf 4093878299) (lf 8523341871) (lf 7315742765) (lf 3449251)) (node (lf 99517145063587) (lf 13893165251) (lf 3080313) (lf 14630469639))) (node (node (node (lf 1286277) (lf 17046683720) (lf 1286277) (lf 1286277)) (lf 4228259887) (lf 119311307415701) (lf 3195163)) (node (lf 7822122132367603810436) (lf 101717107974313) (lf 6778806339) (lf 3457357)) (node (lf 2214846487) (lf 17248542897) (lf 139104127639757) (lf 3441023)) (node (lf 30239724216359) (lf 12175328519692063694914) (lf 208915598770236) (lf 12080021521))) (node (node (node (lf 1695889) (lf 136355146301546) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 14564368537) (lf 3408169)) (node (lf 6715326495144419672198) (lf 16711622809) (lf 129757943210148) (lf 3408225)) (node (lf 14966841503) (lf 5570617411) (lf 69826438324271) (lf 12214902838)) (node (lf 1333088032240467976) (lf 14832738507) (lf 17249067231) (lf 16912449553))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc2315c1bd0fba06e43f081ab0cb111763ec87dd0ffa1f843f4803f0ff227dc15f845f08ba185c1cc83910c5527de18b832b100227d62a085de8cb30cac15f462b8f461dac0478469016a16fc3a1862b0cb2043c4fa8187114927d608582dd01ce1f924f6c1bd0fba06e43f0874d03561fe44f688010a8227ce2ef89f1862e0ae24f7c445088e22924f6c1bd0fba06e43f081ab06560ae24f5c4dd0a860e7427744ed8e1a1fe426e867509d927a605a82bc93cf11f43f648f391e6195a0dec1ab013a02640de87fd0d4b146417e821c8ceb11f43f4839b0fd906f60de87f90e1a185e26e84ed8a7213ba0dec1ab0ff2027404c81bd0fca07a41728214837b13b40f9870d0b6216dc39e86270e4e06f43f484410c2e167a30cc7490c31185e11e85b10b6e1cf4313872709da13743d1808f13ae11043f6859508fe15d42bb87d901d201e432086170d260a2a0dec5b10b6e1d0c31586590e7a189c39387390c5e1a9438684dd037a18d614d82c8837b13b40f987a30ed6023c0ca87e913ae0e6422087ed0b3e165423f823d04c21f640f186770c2e18d433a8057037a02fc0c38108914f229c03c49e585ee08724f1c0bf0555278629c89d693bf18d402b49dd863a17824edc1e9137d2766061845493af0e6c27749d5863a177a30ac6170c29274e2db80c313a31d0c3778454939f030c155489589de225438749cd89de242e485845293970894114848f091a049409483d907aa22924e4c1b905591b5e3a386d687670e1c1fe83b2938f069416782bc938b17843a589c38c5e1d6444e49c183d2086a48ac32f122926fe17282d2825f04bc24e49bd880a0eb24ddc03f021d26e623e886a936f17342e88887096e21c24dac32b057526ce2d785b6936311fc23b49af9346115a4d6c5b1122d1b4639586d0935714dc27e49a9922617ca4d3c1d90a2526960f682d6934716fc4d0c9050e75267e0ec850e933b12044cdc2ff0b91266617c85c8932f12042e4499583b20b5a4c9c5dd11f323ec3a5464b8902172a23cc4790f2a192c011802111f2169415689918d3624e631289198e7616fa47cc9191271192e23c879511f21df4072877912460d2c3ce85af066e008400f85bb0e721d043a1862f0c5218ac3ac86d10cb217dc325810e92d710444b548f988f21e544ab88f90e8125de19e85f68c97009400f84b309a211ec1db89768c4701e4311864a931f0c74188498d888213624c5c9830be5258e4b183ce93131ba43a786fe930f00940108458930b1104269447981ca0094010801f08f211f43c287810882116437486250d9a1bfc1e384d3076e12cc23d4479804a008400f8781088226143c284590dd2189436686ff078e134c1db84b308f126162208025003e231423b84b3076e0f1c36786270e02134a3a2c29305591a1e3a281ff0c5b18b434346818e7e1a024c1c8fb0e15240628c890093030d2c491497f91261a724bec8930dd525ee0f4850e92f3258433f4977878e1e02488c1e9122125d62f988fb0df925ce13d808c92e3189c380496f85c617224b6c4bb09b225ae20985f292d30bcc2e449678e9e1a6a47cc6290da21e04012801f11f12596179893292c71b344b0c74f0e19257e3a1895d8e0e19624adc6270e7919763a3865c92b3189c39e85b892af16c42dd464380f204ac321865f8e92197a4aac685079d254e2dd88fd0bed254619582dd06d9253e1d5806a929b0b8c16a46838c521a0a4a5c56500d5252630789478a32251617e85c69287197c3a486529283178449fc73b127b1d3c3a6493b8a2a143249cc69b11d124de47d8698926b11f42e5493388fa1722469c0250042234a498c47d05fa172a497c47d125b14542e5491d8d4a18bc48e492b85e6171a494c60f0b8d249e25b85f6924b12cc23a492192421a6a491c2dd05a92486312867f03fd247e14d82c491df23bc341491d8cfa07fa48dc4c908f5246631289178e7616ea351c62d0d452456196806a922723f42dd491185be0b5a377c62b0ddd243e30885c8921b115c485c7110e561bb2484c2ad120f1bbc38386a0920b1d3c374490391f61b2a480c2f70b9523fe455869e91fb1ce447dc75b0eb123e622083ce91ef13cc45985bc91eb1cf4479c73f0e4d23c636888ef8e561d0233cc7370cf123b630888eb85d2171a357c62f0d5d23a614a88e78046008415648e58c22238e17485c88d0b1b4c34248e188fa145417985ca91bf11f446ec5150b89236e2bc85f48da718ac36948d980f20eec46bc6450d8f1cdc36348d585ba233a469c44308ad23462de88b191621a6a467c32b06e5233617182d68d171c8434548cb852a0c7415448c9873613ca463c3ab08be0afc194832700d5231623e84749187040c16348c18dae1d1c35d48bf8a0213fc20383ac916b10ac45a48bd8b1610ac04648bb89ba14e429548b98b5e17d245bc4dd0a8214a238bc75b0e2d22d613f808c91671c34458c74f0e75226644c8006915f02d422a48ad8356140a455c6290e21228e00381bb114522a60d581a8914f190c31bc0570c37186c31b46158c2a001a452c0071147015c30a87470c6922863a38614913f1ce42b0c75b0d49157e2b0855f00d522762d9833d0be9226e1f3838a913301e430c87490c85225e3218078912b1774449c6270ea1224607b8476911f07a4288488d837e0af2445c0d908cd) (q (ReplayFast.packedGroup 6 0x1136371844c8ccb1b9422644218dc210821fdc6df07f50e0e35c8382848b1a44122464d8d1e09120d1c6730345192633881a28c8f19bc0d141478cce051a31fc665028d02ae32680aa80f3192403c463b8c8e01e202bc63f00ad18e631c80568c4318ec02b40078c42001a30fc61f000d187630e8006918f00b4463470f8a961c3a4b6c5af12d92a7e2d78a9e94db004c5364a2b8b662aba46ac32b11a9251628d894481e70b9c07948bd807a22f2075c03101d506260498188818f0084063428b812a0a2a076c03101d9078e01981e2877700d41dd43a1804a0e821cfc025073d0e8e01283a28087007c0214041803e0102022c01f0089233e30888ce9413120451549bd805a26f21d8c5191411012601683b0806f00dc02440dd8052037206fc02901bd038601480e0852302741484047806e011a0c8c09b032122d601e88b481ff00e407f41f1807607c21d6c02d0759038e01480e283af00ac0eb43af805a0eba1dac02d0769075601581d483a700ac0e941d18056074254ec09b153929fe1fe8a7e876700b41d94abd8a36172a55dc3c30a251c76395871c95731d342dd469d8e7e1a7238cc74f0e311d363a6873a8c83190403c4ab78306136a55ac3cd079e0ddc1d14ab3864a1782558c26d04d60b12557c345155b12f42fb4aab817e0c94155463d80ae1bec31e4aa98b4e13ba34ac53b0bbd186630c80068c370a2c02b861b0d291afe39b86be954f097c12e82c4954b0c5c05a82aa8d7b1d2435e4aa38a722192550c3b70a191d363a7874d0bbd2a7e25b89a8953b05c40a48190953724f4392456983b2039416c45678ace01a42b446c38e8e1b0a54cc1e905a52a5e14d833d06212a560f682da9527019c032856a95231d4438085e10286135251cca3911392a3e2dd88b105512a3625384a500d52a2e15e82b902ae037a079c34901e60b5245fc8bf005a14024e6c44313991cc639885ac95130e6c42a4973807625ca543c029005a119a542c44314152a0e23e8464950305ec23d46418e8e190253fc38707d129f6014802d08d11c7e3a3871e94f70a541544a778a960e6c506c5dd12fa114a375c73f0dd51c3e2ee889309e11a6e39f870e895712ac2e8869a8caf1cfc32b469b8d361aa43fe805900ba11f4258469b94ee1f9440084ab0d3628343f04a798c1e1722522c33d058d28362eb87f914f60c742b989c48d3712ac50686a90ffa1a6c23a8a77148a119c53c8a7b8baa201253cc7e5067a1f942d9880114f217d417985cb057a18bc27c87f494f315cc5354a7790021aa43fe869b00b20174258847d08e611f417485cb14561f641db85150a321fa43fa87dd0882152c01f85dd14eb0f343a886cf8e7e1b3a520c337148129ce242847294e323c41e24a6d802e0f0407f847a8d5312ac35488010b7e1cec3a7874d148629ae2eb87f894c30bec1b446a98ba212ae02c805d095629ac3f886a914c21ff2524ca4108e91aa65358a4b14d629b4524869b0d51281604e809b066e0cf450283708d531fc425b88cf0fc2172417487e50b660a4c19e85f70ebe1cfc35482c714df03944624a6d8c2229ae02c805d095d29a60f2850e94cf24fc2df4a4d949a2772532c5150a1d298653087e90b9a201425b8a1a94c715cc51c8a0694c316bc5254a5f8ec21674394c72b0e51297622083c494b7110452cc5950c4e1c9a4d0c5b71342114a52bc1cd14ab145c28049a393461152529c53913f5233e04e809b05e6233a528c51709f919163228078949f290c526c93f0b6d29263f8805900ba12ac52484ae949717344024a498b9a201425b847d0fd220143fe85af1435291e38084da8e0b1c1c3824a4580f61e9406c80d301fd290e29d85dc948303941634a338136026417c8483146528fe307809d01360d2c1748370947b0c5c2f048a181ca02ca3acc007114219a2317c7590c5e1d2c51dc54b0bb9044e03d87a5022602b407f4a398b2a28de3ac875b0e4528d619b831706d128ce06c811e946323e42f0469b8d3601fc03d8497099d28be49e86fe945b145417485ca9457026c04c80f714530bb408e473d930a1c04313c6270e7a16fa34dc05900ba131c2e684ae8c4b1bfc38086250c4e1a6c36782ad079e288e05a8a228c531ca4314870309a5289e06982be944b03dc4d84a23871a119a510c4810fb126662408998943f244c5034a1d8a2a13f246bc8d700f1286e4c28a1992e216da50bc0c30559285639f86a8942706e415488ff1191284607b82e7023927464e885bc91ab027404d807d00f623541aa836e941f03dc08e48d5813a026c46a4a0d80ba0164258497192e21cf2505c39b08a5282604e809905d62702503c5730be5262e26e85390ae6262c2784a0585d21f92501c2f70b8d28064d987fc93ff07b428949fd83da1442388c4550e221bb2386c5bb0e76189438684f093f7137427847118c521c44278493989e21a9649c870c8ceb11043f441bd837a1ff40d587f9013a026433a87e103721a943ee467589ba0bcc33a82b9062e0cac400854109de178c449c8930e1d27e617182b893ef14643ee49ed88821652374c4410b3d06f649c81bc8c57027404c81e9042911761cc84ee837b06f43ee81b90fc227b4178874d0ff2117440084ed8a82177222ec1ab0e1a1d340de87dd037206dc0d784ed13da11743f686e90c5602d422a84430ba2) (ReplayFast.packedGroup 6 0x21ba312c1b9052a1d3c442847d1336217440c8441007e1894269474f95da06e414a847d0a8617243a7875d0bee0ba456d4b2b807e19141e683cf0d8e2b161bb83ba8e9f11f44b382ad016a2a0c23384a5075e00641c28ac508e605f43a784cf0a26022c16781f0965302944168a638b9e20a21bdc5b9105502960d18b0d014a209c41284b7104214e42208a62814b068c58680a510e621ec25b844c814b0a54052837b096e21b443884dd037211f40ed872510aa14e4578c4410ae616522a1c47d0b890dee052837b089b06e44c5437b90f211f4578875f0ec21d8c34e8a150e521c1442b85c9052a11042b9859d05d2266c4248813067a247c16381f509b2040c15640a5852a113c50f84b710da1e243f784dd037216e439d896112ce1ac427884f305520ab405285430a8a0dec18d844d13bd068e586888910ea21040d184b3096a12e456f829510fa20bc0dc84dd1652221c23e8473076e076c366899b0ed12ca643e84dd052a20bc0dc88030fa61e742dc873b0e8225844b381db0d0613c4154847f0a86151418d881b10be277c01f87d10c8209740ff41a390822224417887d0346221c56f885f03720a5423e84dd03b610d637f898483b725844b384f314460ab20d1c29510fa20bc0dc88030fa61e7422785b90e761d043a1896112ce1c1415682a915be0c6c18c84dd164a13c435884f30a86112c31c89df0c3a194435f822909a61354063839f034610d40c281db0c812c9e23f8b2181ee11d2586cb0d11be2c9c25b84bd0976209441b887310e2173c43787ef0f7e1e24274844f10aa16ec39d874112ce1ca436884410ae62c82593cb0d11be221c44488751082173c25a84b91106014e14a85bb0e761d043a189670e521b443828b25105e217c40187d30f3a13a42278441164215dc32086230cd21aec3648052964b138c22486b080a7217c220882f09d2113c1dd83cd078a00fc1d180531647062426d4b21852a16742ca8289050e14f432086bb13be2ad418d81f905512c3646f8b0d163a221a58fc1850c821aea58eca1b10bd2c3646f8b0d163a22123adc75b10312c7650d885c963703dc06e4b198876134a58bc38d162b140427e825503a12c4e1738b1181ee0b52586cb0d140e1d7c3b1895b0e0a16dc4c2885a961f0c640da82a8961b173c43f8a1b10b12c2e17488429613110442c4b078ede23ac4274b059312114a581c5cf10752c06503886495fb03a40ec81dd15f92bfe19e82c7058a03a407381d915fb077c30e850f0a2219142b883b707ae10d42104afb8b9e216257cc3a907152bde5038aec95eb1104579c2870b392bc62e78a0710ed2bbe1a0833f114d2bb62e7887e95d7040c26a4ae989062b9e17685c895cb04a4452499b8906266a571c5cf10292b86141818306e12b7e2e7888295bb11041e64adb867a173c4254ad9812e024c26c47f18fe2004c00780110d712b5e3398717139614aa56ac6550c892b4e0ec820095a30624310866c8d6f06241ee86b70cd92b3e14a890512ce1ac41568a7b09be138406280bd063218544ef8acd873a114a565c7a70fae2b1c4084ac98cd20622563c44309a613544b5863b0cda062409d8141091e115437586f6958b119c1c284769587132c266801295831e543e587fb102e13542698187030a2afe21f8439114d2abe06d8329057529f63da881a92ef212c2a088488fab16dc2d785b110a11f4601f82028f9b09e413e81a88f9307ac28947c5909a1dbc44347c1885210941c547bd80c6017c2578a7c8f7300f401c84768f6b1dbc40547ad8f5a220c2a0887c8f631dbc503884a8f5b220c3c5887c8f53150427747a58dca1b6c3c5c4dd09dd1dbe2d989768ed3206c417885f0eb7110401f83cc8e9f10b4267817d0a0a11da3a4c02b00520af201bc099006d1d1e29d854b10ed1cfe233815908c51cde07d82d48e6b27742ee854b10711cce18e854b0e4225fc2ef473180ce04d2397c02b00520b02395c03d0076144a390c1b91195094e15e82bb04a6074a384c3af08c5006e3c3801a8e0f1dfc38346fb8f361bea37ac7970de91bce3cf86f28dcb1e4c37246e38f061b8a370c77b0dc11b7e3b986de8db71e3c36d46d98eee1b6235cc78b0d7102363b7808c8d6b1dbc35a4037804e00da023c027008d010e048804280830244020404581220112021c02f008501060178040808b00bc022408d8ed20232009c01301190046008808c801f003c046401b8f7a006a383c7b500351bee3e8801a8deb1f3400d46f38faa006a372c7c900351b8e3dc801a8dc31ec400d46df8f52006a36dc7c500351b663d6801a8d731f0400d46b58f4a006a041c08300350206040801a807b00f400d403b8076006a042c085003500e601c801a80af1ad402b40078d6a001a03cc6fb00f118ee390863a8c431c84310461f8e42187a35bc7210db5199639b86648c3b1cdc30e46558e6e1952328c7370ca1139e3a484e68d671d2436c46898e921a22226c747089919de3a386768cdf1cfc33743838e7e0e0a358c74f0e6119263a7864881571d3c05546918e9e1bd2347c74f0d61199e3ad86668c8f1d6c32346738eb61bca122c6b70489051e35b81468ce31adc359465b8d6e196a31fc7070c7d1086395842087f71cac1fd464d8e5619320d1c72b034516b639a85ac8cdf1ccc2d646678e5e16b2273c70909cd))) (q (q (ReplayFast.packedGroup 6 0x29f221dc43b151300fc1e74a7d8bae2202537c3c10a25287e2a6843f0b2924260dc88d114f51bc60dc84f48c8701d42e88869105a222432184b3097a12ec23e8543118a172407286f11212145443d49098b921e643ff87cf052a06e44cd82e91032213c19e889d058e1a9c4b381db055a137c27080b70c32230e2bd88968de30a543af8a1505d2291442746438c861bc443d47598a2a2c1a378c8df10d1190e416886903720a5423e899b0b922064174884f0ede0cf442e875f0ec6110434e8a150e0a136446182ac8aff099c321407580ea210441f8837096e108441b84b7140e2c0a210c7630e0a0a164c28832848b139430c8897067e15fc45c40a58ae6227203ac295014a01d43ce87d3100620bc444886b10ea110c12288870b761cec3a1890512ce1a44358870513b2115422986b7018a02f41be82850972173c44184e50c3e1854336875913bd0a161be848d09a60fc420789df0dae185427283dc848b21ac221882f10061f4c3ce8295048a21f446e881b018611344ec828503561bc4259865b10be00fc08580e50a2a140445f838508f50a162218295089a27640d681b50dce241433986670dfe123c24684d3024a04a41c083ef1149091614a81b9089a267440d4075814a10841228075096e12f425d88610f121efc3f788730b761cec39c8743120a259c47d870514fa225c32286410cd20a1435b89d908a6115406286370eb30fd459146b7852a2c3a142c8610fde1efc3c48295088a111c30e81ad055a29ec06280c30632062431b84db0876215203ac2850b761cec39c874311f61c1403a890910e5148615684518b4e114427940758bee0cfc1a08ad90be61a44482829508861d9456386b1091a114c22a84d5000201d429283f1018a1ada142c8690b721ce447d8284848b09144348873110a12dc29085f70ede1d94427881905d2265a290c4b708861e643e782950ebe1d743b186eb0cde1a4438289d9091a123c40c81250252049c2408759143d091614a82450a4212dc25e84bb10c21e243df87ef10e229bc4368a7d112e1914320865511ba20440618a89089a27640da86ed0de21b4435182ab0636277c42a8acb807e0e5c21d83ce951312f425b8445088e1efc3c48619035a197c3f7829501860ab434c86a10d5e1bbc4ae885508b226ec01f8397030e042c31b812b01da0c6454b4a7d867e17d42bf874e91bb120446e49ef835a06d44f74a6f896e0a5453781b901860ab435086ef151211624c5c8ff055914862908909940e1d3a290c5f30bee0cfc1a082950a42219c3e587fb08861d9456387010dfe19bc348848d0a4a2bb2290c5f30bee0cfc1a08295050a110c2908765143e120456585cf0e021bfc40a866f0d221494246476588860a5406189d90dce1bc433986a3091e0c14155452183721484240844d15962034380839b0dd6114a290c5c9089a238c17f8a7c889b030c48489d8850b262c28f8b00848b1d74348875f052a113443387950f961fec4388443096e19bc247848d024a04a40938aed07021d743488765139613941ea83d70a42186430a89df112e0c640da828504891d661c084dd09c21864003866b0dba062426b83ef081e0f72226c75f089a12dc430875910da14543f787bf0f121a7437582950b8a1204408885501860ab415581ad036a0c6c4ec845915b60e5c4ef444d889a21843ac886d0fde1efc3c487630e0a1d7c34e86eb052a2374240881110aa030c15682ab035606b40da831b1632277c56d8457071a2b8e28a850095b7111422386148eb30a543ac84dd0e9d29be4ce88108eb306e43af875d0d621a7434d84f308a20ab2226c7630e0a1d7c375844d0eb2262c22189d9143e120426984411019287e2e28a6f0b911d663af86eb143e12043af86eb0eba0a5459287630e0a1a4434e88e715b6110c337848f13b2135427281250252049c3d3875903112b6e3af869d052a239c3b1870515b21d745928a150ec2218c3dd880f10a62b6c33784e50a2a23ac57f884495b71eec3b1870515b21d7c50a8761052a112c28a88eb108a0cf41638afd123d287e2e285c9143e110c4ec8a6f85fe298e28a8812943f1454431444d889a06e414a8a1f0ebe1a7414a82ad11ce1d8c382875d0b4e29bc2408ad91316030c5314a6f8b4e1d7c34e8295055a239c3ae85c91316030c17f87d714c71e9c5674a1f8eba1ac4221898b8b9e2192210c421105918962e78a071051108641284b71046110c53187ab0eea1f6c14a8a070ebe1d74337868f0d222c9427289cb091e12340928129024e0f541eb861d0c72191418c833f061d068e2598a6e814b2c340d180a5107220fc41b8b03096e20742108a1f107915f6225861c884312dc3ef87af0ef211f42e48a070ebe1d743b08a15131606bc4cd82e9101220c414d833d058e247c59280e501d2039c0ef861d08ee19141db83d70afa10842208832814b068c58680a5165218945968adb03720a542dc873b12ce0aa43a1870512ba1ce447d87410d0617dc3b7833706820cfc1828ae310e62bec14a82a9062e11fc40c885d0fa20a0c1b7818309a92bee34881db0b4e123a571c1b912ce0aa418b82ad165e11fc56c8afb15c600fc3e880b703fe0a0c019836f030625b408686450caa03b2597c69103b6169c247874e8c4b1894596c87b0b9e21da312c62515b712dc439874f8b9e) (ReplayFast.packedGroup 6 0x1a7433786af06220c3c0d08527045601440da812b017a0aba5b3c31d0c76198c4ee82950ea21d2c34e86af16ce0c42581c295063a27743a586af11f60c3c2fa85f704ce2c0c1bd4b6b8a4e08aa581c9dd0e9623ec2fb84bb097a17d418e82950d5e0c3c13383110eaa1c143a8869d0dd624f4243898716ca2c0c3ed87ab0c76225c331812b018a0abc22a819713752d8606282ae96bf12045904b038dd62d942fb84bd096617d4133869d090e0a5453d8afd0d6e0aac5b381ad018619843318b5f0d16120411582d908ea2c0c07b87b30c390dee25e89dd0ea2256c5b0837a96d3225c32f8b67852a2bf415580bd02552d9622380bd08a92d864ee87510dd6261c3aa87050e9623ec4ad869d052a0c742db8a7b15fa1adc15587cb0ff606b405e86428827010c209831d13ba1d4434e8b61052a0aac061899d100d2d864ee87550e0a1d2c47d87510d3a1bac19f8341052a0c744738a7b15fa1adc15581ad017a030c5b04b63933a238c4054b61933a2d7e3eb87a70c85104e59d8a4d1055094626a85f309a6060c209836d06e219041288669066a04e40c44b5d866e2c4259dc9dd0eaa1c143a588fb0ea2256c34e86eb067e0d0414a831d14f62bf435b88e7055606b405e85b70f961fec321cb4100eb12ec59d404380ea010c3214b3d957e134a3acc57310751a86130826b040200fc41946438ba220fa2b4c641112e15a44dd89d08ad3030405c89df072618620cfc4e109be1862021c0750c862d7441688890086206459e888501861e643ff87cf052a121c0cf82ab0d321a8435788fb0dde15a40dc81ad10f61d6425e84bb15c2225c19f830f04ce17d2570c9d91377111422386188ad3030c14a8487167a22140cf82ab0d42257434c88fb0d5e1a7c34187ff0f9e15a4188830f0bee17d40b482670976225c32f8ae113762172570c169030e04ac223844c81db029c0764569866e0cf442782e910ba00fc4dd8ae1040507f635086ef0d3e22ac5a7419f81860c6c0fe81b910f615a459b884f037221ec28a81ab0f321ffc3e7844f10ba067c5af85f50ebe1bac22b838d0a012d7e2b88b4992760f0445f419f852a111422389ef033e0e5c37384588ad30cf459b884e83fb030c14a82ad0d422574377869911f6158434f868306320c6c18b87990ffe1f3c0fe85f70bea12f425d8569109e0b1c1628ab101ce2d1e0ee8b418c82191430e839313bd15a6174885d007e26ec101818305060dca0fec337067a213c174836b06da0a0c0c181fd0ad2042259ec0c30f321ffc3e78295090e16f439d896715fa1adc15681ad16962d241a0833f0af22d1a492c69912ce23ec2fb84b3090211d416c864781ee213a021c487105a010c4ce888485b31a9c3ae82c70bee07ee0728924833f158435788fb058a17dc2fa8a2b03ba12ec5a040438b761cec4b381010f321ffc3e7830314f61e643ff85bb0e76259c35b87cf02020c0c5ab833f06821ce447d87430e0a2bf459e84bb0c82277c3188b47067a213c17383370e821a0c4828295062e0b64358836b033e0a0c0fd8453072e010a181c5bb0e76259c35b8afd0e861c1439c88fb035a2d2c5a48341067e17c459e42d98b4e16ec39d89670d6e2bf43a187050e7223ec08087990ffe1f3c14a8b57066e0d0419e833f06062cf442784bb05ce03dc5a382d903b2191a5aec5d100e92d6e5ac81ed08f6131457f4b5983da0f0c57f4b3d967a062426a4b57852a16ec39d8967055a030c35b8afd11ce1d0c382873911f61d0434188b90bee12f425d8b4d16ab190433489df16a7062421f84da96a3024404a8202969f0e6c22985a711912d36130826b03f92d1e2dd873b120a2d1a5a5c5bb0e7223ec2fb84bb097a17d439d896715fa1a3c48281ad00460a545a28b41088a114c1be86b09683187c30e86630c8a04ac1338314854f06cc2dd873b12ce2bf43478295168a2d2c1538b40969716ec39d890513a2116456d839d13bd2d262dd873b12ce2bf439c88fb120a17cc2fa84bd09760cfc5a3c6410c8a277c1c98b450c392b3e4b38961052a06e42908ace968b111c05e89d0872711141c9845296870a543e587fb16861a642b086af058e2b54053831096870a5457e82ab017a1f2c3fd8ad516861a9a56ac2c715622b540754b438d1e2d06188857f061d2cfe1c68502967b19a43208b3b92d6134a504c7e514121f6259cc99d10292cde28a88ea966b0e6c27a4b338ae621da598c2ff05d2202a597c39b08b12cb60618b29933a1dca587c99d10252c362cb8595050e2afa583c1b909e12c0e22284e30cdd2bf614a831b018a0aaa321c0750c86174457e888896030b9c40c4aff8026003c01d4afd95fa02ae25d84bd09661e6c0554a7d855604f4188479b8ae629f2122c03f040102ae416888510d216e439d89670d6e1ce447d87190d1e121c3cc87ff0f9e0a542fa889d067e213c44b8b27103202ac15482ab035a02dc05f8afb0c3218dc1e984e30a7a14a2055c89d109e21a459388190ffe1f3c2fa833f112e0cdc416888512ce1adc38c8799052a0c6c18283030c6e02ac15680b714fa0fcc27182448157221414a82a714fa227442787190f321e6c3ff87cf07e6169c2718245013e02ac072847b152a0f0401e43f38a560fcc29749a7934e07fa57ec8850b721ce447d8aec95f7197c344822b0626028c0954aed940e)) (q (ReplayFast.packedGroup 6 0x20ca084c81d11ba1d443a9874b0eaa1d5c32b872911f61c143278075050a1ebc19f83410fbe191432a833d0be22bac57380ed864203040c3814701da0422575c83308820a242ce4ae9836e2d3c4194ae78f5e1f7c44b87790c6e154458648dd867a20c4174833f06820cdc3ef87af0ef217842ee8317063e0c841b681830aa218dc44b84bb09aa1bf447d8b8c8c9f2674404463d8fbe1ebc3bc85b70e761ce43a1893d11f61c142f085dd00ea0c7c190863d0bea17dc25e82518af6094231ec7df0f5e1de41a08381867e094644b85510c6d00060218001105e0c744ee829507022dbc43587550e0a1d444ad86cf142a1a74155872110fa16e4443825116da18f44288aeb058d0e064178b6f10d627743aa87050ea21b3c34e82950d6e1c8443e8a4d110e09444ce881b174618f442883390676200c3e9879d1679094625988dd08fa11cc1db87688003000414a8043063a09443ed87750f56209425b841313ba0d0419e833f0ea21d2c40f869d12b619cc47d8a7b055617cc2dd882b05d20e0449988228703110c05e866f091a066406342518002010c1288413173226cc438843b08261fbc3df8a7d0e4221b446e8ba91021094621d838104a20cfc19e8341052a0c744738a7b0d6e0aac0d6864f096e27743a587550ce623ec3828ae7174602dc25b8ad907de2e2c3d94ae793ba1d54382874b11f6113c5c48ac995b201d426a864102822b22327c33d0f7e1fbc4238b8115d22e444084251867e0cf41a08337052a0c742ed864f13ba1d443a587550d3a256c33988fb0e0a239c53d86b7055606b44d987cb0ff609443d0cba3016e0fbe25b807509a6225c31b861907de11242464251909a1fec3e584b7102e0b9c128464f973a21c21c0c295063a0e0420987bf0fde21844ee874b0d5e23ec18785f50bee236c13384bd16cd104e25b8ba687030cf41bf8381108a27743a8869d0e422cdc4314381852a0c744ee87510e961d5434e867311f61c144738a7b15fa1adc15581ad017a104c25b84430be6123433784190a4a0e0432783dd0dba015c3d080068c9f0fbc2694413817a27743aa87050e9623ec3a886eb067e0d043df87ef0c850dfe59d8b9e818f10641c088988003104c000882f090e010c1bf80c708771a8c3ab89dc82cb0594053812a818f29344438a7d10061e7414a831d055627743a8874b142a1b3c3578311018e10ec5b98165058e214431ec2e913721722063c0a310d6206c063848315ce193c428865d058e0594095437f882600044178487052a010c18e8a4d110e27743a8874b0d3a1b3c35782ab133a206c21d8ba3052a1a74155881b016e20bc53d81ad0d6e1b3c40187d30f3a2d8c31e8b7506261a34132822b09c619bc1bf8768887702d443589b908ce0e3421d885e96c7059c5b9466592b626ca000c413090e010c5b180010afd198600886d88aff2e9c53e87ab0fb60a5418e84bd097627743a8874b0d3a1abc47d82ab06220c3c2fa80a30afd194600886f48a4f21345c9881680032e142438295063a29f45d789dd0ea21d2c34e86af11f629ec35b82ab0e420c4418785f50bee06b40518267097a04ac33086630ca21a2c063822b0a4e19bc33280011742237c3f94bb18d1e0c4253ec295063a29f25d7c487052a0c744ee87510e961a744ad86af11f629ec35b82ab06220c3c2fa85f7035a028c13384bd0256198433186510d16031c11585270cde19940008ba10b7a1fea5c2cb85173d29f655987510e961a743578a7c975b2e9c3dd87eb090e0a544ee8ba1127a203c5d5c48105b12e163dd87eb090e0a545c28ba317532e845d3c5f7174b2e5c3ae4ba3956625fc5554ba1897612f414a831d13ba1d443a5869d0d5e23ec1558311061e17d405b857e973f219c5cecb9913652d8e2098043067a2d8c411881f149a2e2c4154b9b8eaa1c1426a4b998e762e5e49e89dc96c7104c5b18042972b06d41574b9389662c9a5b1cb79067a2d8c3f58b8b0fc52d8e19e8337090e2e0432b868116c62e44018802f00661ecc08682e903060dc4141820097230c7414a869d055602dc5558a7b035a1adc47389dd0ea61d2c3aa871d0d5e1c141e98b8f867e0d0459e43d3867e0d0414a831d097617c432288970c3a18dc57d83d30a8e138c2944b8d8af217ca5b1c69d063a0a54155833d13ba1d543828b89171a050426a84b3170611f45b14b8d93ba1d54382874b11f60cfc1a080750d3a0a5435b88e716a9007e010801f08f2042a5c5c47d11c52e263dd899b0f4d2e1e00284e70ccd2e164ce880e970721145af880e97031d444ee4b7993ba1d444ad8b7913661fea5bcc9dd0ea21a743aa87050e9623ec35787530e3a256c5bc4b7f81ee046a5bcc295067a16ec4268b7915562df640b8b7b85ce2d725bcc5bb10ce0c7453d81ad052a0aac35b88e7090e0cf442687cb067e0d0414a831d00ea191444b863715f6151c50387cb096617c45938817016e187427183d30a512dde1e787e692d70cfc1a0896a96eb29ec35b81ad114925ae2dd873b12ce1adc31b8897097625aa5b9c2950d6e0aac31080a30cc604aa5b8c5d710fd25ae3af87010cd625ac44b48d191a21ada4b5c96b03121362209c043082620bc5b7c9dd0ea2256c34e8295063a16dc1558721110e030c43e8b6d91ba206a581c39710bd104e02184131605068614a87510e96) (ReplayFast.packedGroup 6 0x2922111c09701261992076cb270f6501ce14a80ed00e617dc2f98341067e088c3ed87ab104a20ac4118443140e15e435086b313a62862111c5f7067e0d0418183f90bee1d94111430386062b723e2c5f7067e0d042f985790c7619b414a87c515920c6c15543038bee0cfc1a085f3052a0c0c43887cb0ff6281c2bc86a1148b1acc50cc443158e1c0437f86eb0cde1a44229848d06fa0fc41ee43038b76291c3a1870515b101ce25b84bd09761e243df87ef104a2184438807311a216ec1c083030e860cfc3828b548f8b062455f84d88ad31ecc58987a689cf0edc1e641478ba21f3a076c48701da051c3b787c5103e21143f18a19148d051e14a84bd0976051c3ed87750f5620ac411881f0b760cf444e8b450e761ce448289670ac22b5448f8ab10186276444b82ad032a26ea0a3c4bb097a121c14a814709ce1fac3dd8867108a16f4468833d113a1cec39c89670d1e15844f182c7123e2ac407381dd112e197c3448573025608ac18a44e7890e030c5658073109a0cf4574889c80e712ec25e8569067e01ca0a3c4bb097a0a540a387eb0f76219c422833d113a16e439d8739000b259c2b08ad5058e2ac40018005014202a444b82ad0d6215cc0dc84e6828f291425d84bd090e0a540a387950f96213419e889d16860c6c18c857b12d7190455f86690312136c38086eb142a2d9456a4147852a0e042dd87390ac2051c181803100660b2c3d943038b761cec4b388e90605051e2dd873b12ce23a43a1870512b612ec25e833d067e1ecc320896b0cd22d4a076c487052a03b40a385f706820cfc50c87db0eea1eac41588230b7a030c39d874312ce1c1457e82ab09a60c6455f4a198bee0cfc1a0822307f31e143f587bb10ce16f4468873b0e86259c38282a793c62cf2111c5f7067e0d042f9829501862b2c15387950f9615e4350865f07f20c640da86b7089a1a6422389bb0d5e088c189805102550fe63e587950186040456087010dd61a7457081ad05590a9e0618acb0b7a15a43a1870500e9051e2438295097a12ec0a3882d0fb61dd43d5882b104616f4061873b0e8224144b3872908b22bf415582ad071a0c640d583f90bea15cc1538829104e156428143f9897612f419f85f10d42190455f86370d260fe4145859a828f28640a349e3852a0c6c4f14a1981862b2c50c85f515d3121c0618acb00e615cc5b84ae78d12197c14a81b9035a08ac4dd8ae1062a1b9c5c3812a80e7030c25d84bd052a16f42b4873b00e6259c5a582ac9597025c049809109b6043c32b870094330cfc25d84bd0ad22b2a321c295120a259c5b286b7055a06b4321456981860a542de88d10e761d0c482896712ba23a415681ad0ad200c4017810a81db03b4415880714322dec2fb4a19900e1eac3ed84b3097a12ec07b847b076e20845bd85f5088215ec2db86410e8218c43688041079903b60768a1915bb219c50d885294332b743fd8a1915b12b762fb8337148e2c4c40b4a478bee0d0446883810b761cec3a189670e0a23a426a84d3031219ac21f863681db03b40a3c5d110d103b607685f5028e291604b80930ff6199650c84da81db03b433280970126291a0a3ca450d3a2bf4522895b0b76205c25980f710b611ec1db87cb0f2a1bac5b286cf097612f42438295028e1bfc347857b0882225c1e2865f072e04ac31b8319062129165228381159717444424a45890e291440b87710f4e0c0a522c701028f12ec25e84b3090e03dc23d83b7148a1f2c42d857b088219040a34a458b761cec3a089670da223a4181864d805e2b743db430386062d5a076c6650c9a03b2332c95b0b762df2326cb7d070316ec4588afc81db1c0407688d116f903b607680250042116448388e881db0cfc25d84bd01da0b9c3d38b54828f19a459140ed866e03b458887a681db0cfc25d84bd16a9010e332875e80030004021884101da20d41c081470c9a1d7211dc31f0bbe08ec18748dd8af62bca350c341067e225a326c93d0a86145439a41478002010c420838101da20d40a38751142a1a843b7864c8d4312cc23e88c50b92039417488310cab0a6c522414781da20d40a3876f10622cdc39a4147828e2274326c47d11c620c21c0c00110820e043af895b136620f21c0c001107a010c42087df0f5e1de432685bb0e761d0c4ad893d0e0a0e04548864f8bee0cfc1a085e10bba134c03a831f07ee229a1c0c4bb097a20742dd87410da21a0c39d893d0fbe1ebc3bc85e10bba0c7c19083810bea1a8444b863707ee0fe45448832870312ec25e87df0f5e1de41c0464d901220f407688350c9a1dbc2fb8b7b10611936259847f164e20c414d833d0b761ce42b08a488c7b039423a4251844619320a3c5e10bba0c7c1908250821312cc5af40ed8fbe1ebc3bc881d0c7a20f408481470ea21d2c3ab893d0d361bac32b8a150d9e23ec2fa85f711b612cc25e8421101203b4418829b058e247c55880e703ba225c32289bb0c3a20cc1c7845281db12f43ef87af103a0b0c2bd86450caa2cdc41c8ae901da12f440e87df0f5e1de42bd88970c6e2b2c419442196be1204418829b05b1051e31e883d0212051c21085f6850b1f84007801300221b820a3c81d0c7a20f4084814684a312ec25e87df0f5e1de41284147897612f42ee85e106420c7c3ef87af0ef2154431b88970af617d43b0872915ea)))) (q (q (ReplayFast.packedGroup 6 0x1d4c3a5869d0e3a1abc34488cb05561adc2b442af855e27743aa87050e9623ec3a88313130a1eda189c31d052a1a74155833f06822b22157c33f06820c7414a8ba313ba1d443a587550d3a1abc33988fb0e0a1a2446582ab0d6e17cc0d680c3016e1fac3dd8a070af21a841f78afa81db00140398313097a12dc18e82950c8e1a2c07689dd14fa1d443a5869d142a1abc15582c70622028c075894302c903b625d84bd096e12cc18e829513a603b44ee87510e961a7435788fb06220c3c2fa857b0ae601e431d868d0cc60dfc0958051027a08ac0d682ae86ff000c051837f04551a2e23e84b3067a17c459889dd0ea61ca4345854b0b961d9428a88488ecb11f42e588c501ee298a345c4b30b2a110450c880c8d13008401182ae8ccb15442ca4647897a12dc18e82951746191c4ee87510e961a7435782ab11961adc188830f016e06b409586630d1623ec2fa857b0ae608aa323c29517460c744ee87510ea61d2c34e86cf0e521c7435788e70556232c35b80b7035a0c0c2f8833f097a12dc1b083d30c8702542ce4569816e06b41e940ab918a2a0c05680aa862701cc5d280730c8617dc3b783370ad217cc2bc85f7067e0d0450380730c860c744ee87510e961d5434e86af0e0a2b641894643974a17dc32187b7130a28bc4ee4643867e0d0414a8ba31702195c34e801f0d6e0d841bdc9dd145e134a1b0c097157d0c4e350868906c213540288295028204ec1578313035a08aa1b0cac109a90a9e28a885680e7001400080730c2220b2084c985104101ce0028001054e1844434807310e612dc4e484b70ffe1f3c3b240738f321ffc3e783610ebe1bac34e86cf13922174220837b10320424039884e86f70a5406189e315120ab41cb89ef13b10d8624387990ffe1f3c14a8361097a12ec1bd88190212213c19e889d124a15ec35b8afd12d50dee25d84bd0f321ffc3e7837b0bea15ec2b988970c461b2442e84410c861b344b3868f0c8d190e01f866486f712ec25e87990ffe1f3c19f85f10d422174220864286c31e643ff87cf0bee1dbc19b884f06f621741b08b1110311d9614a85f70be6281c1a0833f0eca15e45228896934f03dc2408a2891d326ec35847a183561e6e28a8b488ccb2a241e6838f0775191e061829515fa1adc57382ac8c87199422080c30e021c9c2ce828909b6061c32186370d9a191a1b0c4410be615e435083610ccb1a743678a0f0c8f0e5c54443618e022612153c2a70f4221cc25b800500021e6c40c848305fe23a43af87630d3a2854382803710ba11041b085cb109e0cf428a866510320a5415689a7016a0b1c323811a91d3001415387a110e61e6c40c82ff096e23a2575c6730df91e6e25b879b13932b7442e479b896e1e643ff87cf089e17dc2f98341067e15c42bc86230d421b0442e803f08822724507869f0d061b441e6879b1569283e4f186b70c6d272601f8b190e021b3c54483cd07320edc49d887a934f039414a82ad016a04640c184d68f370edc0dc89a6854f001414a82a70f421e6c3af87630d3a2854367870515d6206424182ff141e213c16380e50b9600dc28a811b139221ea507c483021200dc42e844109ae060c5074aeb88fa217401f8441130a0f342598913876e11ca3cdc79b0be91e86002861100010dfe14a831917290a9e000800506fe1d8c382875f0d3a0cf4308884f06f60a9c25987a1164e2062153c2a710320cf45ae884e854f1ffc3e786b7052a239c19f8341054d0dfe19e891306fe12cc308884f16be2062489c33d06fe12cc3d0c1010c220dec427847d118a11cc2e580fb0156127c25180dd08ce0e1428a83ae815711f45418463015603741c2849d00ce175c21183e886ff1844576437b85d2077e308884e800b0014489882b063a0a540ef837f10ce27743a586af11f60c3c2fa837b0bed077e3fd87cb0f2a20ac18e829503be21c425b841313ba0d0419f87510e961d5434e867311f61c1446582ab0d6e06b43d08ac886f7099c1bd4913973a00120efc44f16f229f42278b79175d01ce25d84bd0d3a2bf435b8a150dd60a5419e82c503ba077c5b28b40800b0014489807295c311045444005800a244c570436188fe0b9c07b8b1106c20472574c87f09ba21e2570c85b15bb1d8c3828984939302d44e449139226001244fc89f0b712b1e21e853d0b292b16092848e8c4b0f345628a88800b00143128af7110923a63b7884f16ba17da312c6250fdf184c00047c5807e0f2a312c0050c4a00142fb83370ede1fbc2dc873b0e86259c38288e90d6e15a456c87c49583062431d866c949307bc28947ef8b7a1cec4b389e311d21d0c38287410da223443f785f6948f03940854a19964e210a4e9c7d7164e1f8a076c0ed0f4d1fbe1818ad9171d02ae0a580af01b900160028073936e2212002c4b700e6113c00280ab10e519960dc887a800b12dc00285d11049088e145859e800b00142dd873b12ce278c47487410da212ec25e84b711a2088c2fa85d10f7e1fbc2bd8abf0c8a1b1c42a864d807e0fe61e68ac5079d088e46885bb0e76259c4f188e90e821ca425d84bd096e17c411185d10f7e1a8431b8b0d0a7a1d3a181c0350c99001603984bb097a12dc259829504460c0c3df882510222c9c2dd88470e761ce419e800511390c0e25982950ba220642dd8b2708fe1ce44278561067a) (q (ReplayFast.packedGroup 6 0x2ca45b086e116c7030c4834b61805200ac5a94b5f805200ac2d885b7149a1cec3bd893d147a0afa5abc00d001600242e685d50d72110c5ab4b5d8b72199c39c4b578f7a006a5aac029005619625a9c2f305792d361398290955b0d045564b4b954e16725a4c28d05011cbe18b831d0e5d2d1653385dc96870c7455c472f8e5e1dea59fc343156222e259ec4a108d12cee0c384da96470c7437d4b1d83721c32586c469094212dc35c4af78c4e1d7a1bfc1b90eda1d9c00e837f15ee2322581c4df09c218520fec1b903fa0ab24a5c1b90736232415685a71295172618085c8811b1334265834d01192bee014802716fd2bde26f84e111492bd624082ff0b952bb61ce839511492a1e23e8a8695cf06ec4fd455d8aba156c0354acf81b20aea199c331066601aa565c46710d52b262ca88f50b712afe0e684fe94fb25843924a638d361a742788a5f8b520aa2529c1cd0aba156c15c82bd02ae01aa451c1b31145291619185570bbd0a5e27082970d6128a617182d2920f0c74155890708a9286e307899c943305dc07f4269858e09a41644a0f83d20bac10c494f88ca119c0ad894e93df0044009803893a7025c0488b7693a3110c24749c983720ab405a8464916316f445882aa8eaf152c2ca46ef8e9619cc24646718ce21d5a2d6c6ef0b5925fe1c283ae92d706e4529494b920e115a4a1c617124b260c5034913805e00cc3e181b903fd190e04b864292130cfc468c57b0be9158e2b1894a88432d440dc87f287031564015802d0a050dfe1ce854d0de102ae1c6861680030f4c055805310821f7c3d78779103a00041bf84b3097a12ec419844111a20e0432086230fde1b243a8893d0d9e19342108808870315ec143838091a3110425d84bd09661f7c3d78779067a0cfc2f888310c822d7c404803f0fde1d443a986cf0e522a241e68595071a0edc29b854b08e620e42e084fc8fdf191c3f1c68b13be1d962a885dc8d170c842f0437f80a62104419837f15ba17da337c2ff090224b21bfc053108220cc1bf8add0be519a61d186bf0c710dfe0298841067a20c419f8341066e207405583d3106611043ef87af0af2188c364866f101200fc334837f0ea119be1748b108cd3191c19f87af0fbe0d042bc86410ef219bc36786688d130a242cf466f8ae2110401f83cd076e24ec39a46698e022a4458c89de8c8f0c7c312c5530bbd15fe2698a2f0bb90f4e05585db0fdd02ae0298001107e1844055438194be17d21bfc6cf0c4902ae02980ab107d028614d82c715aa111c05089d0855f244c1e640ab907a0abc055884086fb118c18dc38707fa0eba157c053106502ae50d84b70ba220da029c0050156014a0b4c73310f902ae21d816910d627743aa87050ea20a5418e882f139e2bf446588030fa61e7405582af0dd60a5415580bd15fa200c3e9879d08a619bc1be8b0316e902ae4ee87550e0a02aa0b4c82f006e2934443831d052a0aac05a885f089e11044dc846713ba1d443aa86cf0e0a05a426d881b03060bfc08f431397362772029c005000222243088005105e200c3e9879d110e014c43585b90e760c4c567887c8627001402988870b721ce439d8967120a21ac1898000855f06b44f78adb087e19a41574313911220bc1c088d110061f4c3ce82950bca173c4418313017a0c6c333845309ca138c30e8b030c710c6e221807286270ab40d58b3f08b10abe26d81630311088e1dd83cc8213110c22940ab930a217a029c005111220bc44388030fa616e43a087430e521a0c38280ab00a621f40dc890904460c6c2508875096a12e442f844109b604245608287169a1672029c005110e00142e788830ba221d425a84b900a502ae00280ab110d088e2dc873b12ce0a540dc82ad016a2584234838d0b9e068630b888282d30e34570885e82130014443882f0b721d0436886830e76259c40187d30f3a042443e81b90ba221d425a885f08821f4454482870732283c44b4109800a221c2e88875096a014c56f40ed88fe1192055c005163901ce2e88874800b001414a8073063a03b43ed87ab0156208c4ee87510e961d5434e86af11f61c14084841306220c3c2fb88db0bea05a41338b6882130a5419e881f021212cc5af89cf100d02ae07680730156104c2bf40ab800a03b43d587db00e60d0419e833f103e0ba4055880709062e4c2e589dd0ea21d4c3a5869d0e5223ec2f985790c821a4c28a8821104e232c220854b0376088a055c0ed000a0cfc1a087ab0eee1f743ed80730202068425984b7097617c441286410d2611f423980ab093e128c4ee806b0ea608d4394828b0b3a110441041a193ba1d54382810881db01cc00280ed055e104c18e829506262e9c25984bd09760dfc4ee87510e9624f450a88fb0bea0f4c0d087d717561a2a1e9c03100661e9c165876483430a543a586af061e099c18887510d3a1a2403c863b112e1a3433181a1088e26ec09581ad16c10dfe1898ba70966104c4308b8314fa2eb2189c31d052a2e942fb864706fe0a545d184130f762e82157c33d055e12cc1898b830d160f4c3d3876596be1eca345c7d716be1f8a1e9c9dd0ea21a743a586af0ea61c7414a831d0d1212dc46582ab0d6e2bf40d680bd07a50c4e18e829506fe0c4c3dd8647818615a64ee83ef92fe0aaa1bfc7eb01862b2a189c295174612dc18e89dd0ea2) (ReplayFast.packedGroup 6 0x2401c40858012021201dc009007500f6004803c8edb0024546474980122a2a319c009122901ae004806a8abf00242af40458c660112395c0090e551cbe00487b88e5711f43dc46f5829a04d236cc0090e551ae60048039007a11ea312c5710a250d6e195835b02a20aea2dec15106dd10ee0aa8190856f16c41498a8e8333160c289411b85760afc17b81d280c3110451c402d862a00ae0cd81e2804f0e741ca88a2803b06dc0d788a4801b030c030400b8876232a004c01d004e002416e877a801300340058009004e007417486f5005a1e3c17286d90b7e1cec4b081b9052a00ac2d384f112d6152c44f402b801a002c0048027003a0ba437a82e50db216fc39d896102360adc0cc802b0f3e16bc35841998012002c00686fb005a06643c742b78012003400586fb005a1e3c0dc84f1033313742e786e4823700340058009004e007417486f5005a1e3c17286d90b7e1cec046c9670e4101861cd890d00c5017e07e82da805700b43c7800d001600242e985cd0f26150437d402984de0dc2013c783004e1e1c006800b0012066437a801d00be2bec36f802d0f1e0e6c2df873b120a0034005800900521bec5aa86e101861162014c93d120a00b43c78029001a002c004802b0b7a2cbc15b80c30dc1017e0138199003a017c16a80f70909017e016878f0f061e1c1cd800d0016002437a801d06961e7c2d7805f0df62d54312848480bf16fc39d8961005a003400580090236175c35c84431341009e013800d001600240cc86f50b7e1d0c382873911f61cec4b3893d003a1d24370805f066e0d2c3cf85af0bee12dc35c808d13ba1bea02fc00d0012002c3d287490f06007402f82d501fa0644030879f0e5e1bec04686b90e9b12dc4c2472f8bb628f41bfc61306d9018600e82d30016002400686e1005a1e3c030805f0b9a1bec19a872106d2082c3bb41998f0600340058009033200b43c7800b001200343a486e107361d3436c872f121600b43c7839b00c61bc406280bd0a9e0dfa031c1b9129616a44644027804e018c3cb472f805a1e3c0058009001a1d2437085ab03fa1dca031c009001600343b386fb005a1e3c3a4876d0dc1009e00e80270056018c016878f0b7e1cec4b0800d001600243a486e112d61cbc2a588e8932b0e4426f84f291d30024006800b113f227c372472f801a002c004802d0f1e16fc39d89610e921b844b586e50372259c27885a905521cbc44fc5cf0df5018e03187768eff03944ca421983b208623b6c7330ed91dce3bf87728f4b11fc57d801c8eff00742408afa8c4b002c004800d0dc21894029476d8e9a1dda3b3c6110b8d1d3600e8027005614645074625803a17ee07b85e783d20b5a2dec5bd00c2017c2ed83348b7b0c5c006800b00122d542f086fa882705840b185f687030b4423d406383d20862016c0630f2e00b40158ae280c700b40158503082600a403185cd0bce1e7c15f85af0001018e016802b0a060184006800b00c6002437d856d0702174c3cf4381870200b401585030a6e1d344d94381805600b43c1800d001600242818029062e0afc37085bd0dca0e0459145bd8a6e0184031851f0ada16fc3a0872913da15cc2e6879e833b06740ca82a8882700b40158a5487df110c22a43638cf2078a1a2c5730be907f606181fc86270fbc2ef42678ae622ea08dc78f001a002c00487930a821e92074c5b3068a0b1c0b685f6818f0c8c31240a181d20b1a046c02d00522cf200ec77f011a099c063801d0ee61e7c006800b00121bd437d811b067a16cc3b687670b761ce447d8561155a17d446d80a08237002c004800d16aa1b843cf833d053616cc01480270036001417d8313058e039423f811a86271e7c2d9889e803b003400580090dea1bec00e831300350076004800b001a1bec5aa800d0016002437a86e10f3e16cc016802b003a000452a878e803b030c19e829b0b661db43b3801d0b7a1cec39c896711f61584156876f0bea236c16382c5032a05b455880e7112e067c47443138f3e16cc0168029001a002c00485bd0e7223ec586876e818f0024005800d04ce1bec046879f0efe2d54370831306c6031c0ccca870035031e25b833d053616cc3b68767003a110c4ec844d0dce23ec2b086730cce17ec163848d03322ac407480e7018d0d8e004800b001a099c37d861116510c4e004800b001a099c37d800b001200342e886b884cf02343cf877f067a0a6c2d9876d0ece0034005800906261b84209831d13ba27143a8874b0d3a285447d86af1456236c188830f04ce225c32f8362928314642e5436385560b1c09e8164862702343cf877f0b6600a4006800b001200ac5b082bf0dea0c5c4a085ba811b0d8c046831286af0af41ab82be8f7b0de41ed43138efe0034005800906c6173418986f50012002c0068b5f0df50c4e004800b001a12cc030805f0c1e2d8437083350baa0a4c004800d00161ae45b086e10df61ef43c389070ee60bfc1b6818306250d8e5ab877f001a002c00483630b9a1bea483c44316c50d8e2ed8b690016002400683630dc20a4c5b387970baa1ae43de878708862cb44834b698016002400683630dc2183430786fb0dea2d9e2d88a4c86c700a401582bd057e0d8c1ab860a86c700a401582bd06c60afa5abcb570efe003400580090b9a17f42ea86fb05361ef43c38b5f0f2e))) (q (q (ReplayFast.packedGroup 6 0x1f403d8677050a20042a587fd005a201404e809b00b6016419a831d07a60da233bc8010a961ff433b85b70e761c2649e85dc8cef064c3ec802d100a16c43f282b781ee2602046c7fd03261f640168805013a026c15b88010a960234178837306e20c5c1e9c34b0bbe1f943a885b112b1023603f807d00f60a1440081930fb20f4c17d82e70fba1f9404689ac87a7027404d805b00b20cd41b942b7805a292a0c9c1930fd106f614982c8833f0e6c44a41938326152c1e9880083270adc3fe81bd0fba00b4402860f013a026c1e988010cee067c3f082f306e60c5c2ef87510d02064a0dec02d129220120c9c02d100a0adc3fe860f032600fc0cf81ff0fc225a42e981bc8cef1a74228c7510bb90f4e0168805056e1ff40c9807d00f601fc4678949050a1f7401f81b91242067a15bc02d100a173415b435d8696276a15bc801005a20142df873b127a13b4135c5d30ff1064e0ec82b70a1e064c3f287e909d211041ae872707a61ff428e85b10b7e07cc39d896108a21fe429c80531592167c2dd823d04d619ae0f186770c571a4c14545bb89c2065427843d386ba1c9c3f481d9056e144c1db850f0a321f741e98451805a174c40243d3888200fc1e686cd12c21fe426e85390b3e07d4278435d8fd211040ec82b70a260edc28786cf12b60f342df803f13ee1ff215bc02d100a064c3f484e9095615c42c187f90882137429c85950e4e1a6c4ad82b713c216fc3ee87ed15161ff215bc4dd08821a6c367895b13c22a242df87ed071a15f43fe4193805a20140c98a3f0ff9064e48c819300fe01f403d81d9005a20141a582d305ba0a144b3819f805a201439085cd1001064e3ee81d9005a20141a589be81c302d418b82ba80a7137429c870c805b1c243fe807f00fa01ec1ae82850b5e17ac02987090ffa16bc2dd873911f6047407087d90e76259c03f807d00f60d7414289e3155a0a540f985610d1e1e8c04781930fca0cf43b7889d058e247c25b8ab1112e191432f867902ca00b20c9c7090ffa16bc2dd873911f60474556807f00fa01ec1ae8285052a03843ec873b12ce258427487a3011e016c3b582e50c5606ac0ea87e9055a26540c98909016e226208ec4bb1719038603f807d00f60d74142811d052a1fb408085bb0e861c1439c856111f61cec4b389610e121ff42d787a3011e1dac07087e514560adc17d87dd03720ab406280bd08a21ac40cf86530cd603ac0c4826912da225a15bc7090ffa01fc03e807b06ba0a1414a85bb0e72158439d89670b5e027404d8099056e06ac0dc87dd042a076416282c9066e03941b48aa5022d03861ae87090ffa16bc2f584e90136026402d805905ce03dc08b80e1002a0f4c0ea862a823b11fc08e42b78526027404d8099056e0ab418b80b506d2290408b411d8b761ce42b0873b12ce01fc03e807b06ba0a1438487fd0b5e026c04c84ab14221f94149811d05f627243ee411d813a026c04c811d023e03945438a35058d0d7638487fd0b5e245c49e87090ffa0d7440085af0bba178427685550aae0c5c3fc85bb0e721d0c47d85610e0a01d44f382dd0fca28ac3d1808f0ed61a2c44e829b13be2ac432049e78e121ff42d7809d013601f403d807f06d20cdc2fb88d5896e175c3f845bb8e1228021aec7090ffa16bc04e809b06560d741b482dd0b761f9439c88fb0b9e02943fc435d8bd6235438487fd065612ac2d785e90b9e0d743fc82b909ba14e40d5870c93170bc456748d58bca2352384ca130fda12ac274805900ba279c38484651552184451988010a9601fc03e807b050a017427484ab0e12026c04c8059150615f405a80dd071a04045088a0915160a4c3ee81b913161bc2519c7e90882017427484ab14261fb44f382f31466172c3ec85190fba00fc541857d016a0e341d78a8907821b5423b865b148d279e50989e6923b24741644aa9933625a406e4709802e1c22547c01701b9284e50988010a9617743a8869b0dd61fa41cd8aa908a5284e30889470fba01fc03e807b119e0a142f5809d01362a3c1b98295062e1fa400085a114252a3e17482ff0fca1f6414981fd0fd127d62a084dd13ea13c418b81ab05712a362a789de951712ac02e857d08fa2a0c1d7838508ee044c4a04a87816a0aac06c87e094fb005409a4a55872e114a529c5150b8d22e62bd83431171283e0e382be941b1d7c3ae86eb127a114c2ee89ab871a26aa4bec97d07dd27be53385de8823104420f8594911f145c44749d1857a02b43a449c5830a1352106c2db041a0b524a7c54109e1250e2d789429297152c5a248958a96225248ac53b14192436220839b0b2a29f4277490b81b2119210bc1e5042d23a627985a90559229629c8528914705644de889f802e037a3d2c2bd0572055c3d247b9857a0ae427f850102ae101c3d2c25700d5097e12f88d08f3f09fc1aa80890b1915f623e8462853f10240ad806a84db11242be4149893a05c40a4813482cf1a4424689d10bee10640b380a304da191444b861d033e0a7c35844fb8bd211a427d82be8f2f155422e47078fca004400780130e0d1e4e012802309e91b7e2dc88b30c2d0cce3ec80110026003c36f400980120cca3c7c00913dd158e00485628abb00242ae47878012294a3c1c009129d1dee0048b588eef002457f477380122d6a041c0090105020600480808073) (ReplayFast.packedGroup 6 0x11a3fcc02d116901ae016806a8abf00b42af47f5805a128c24f806a8fe311fc233415581b2055423240738b9a01ca3f6c4dd129d1fa6056803908e60e2c22f83b500ce037a10ac02d008e0852328c02d002619423f2c429085a27fa3f0c02d0eda15b23eec02d039a2afc28084070f49198601680130cc119d601682d70a2219d428747d9953616523d4c0ad01fd136655a8b1f09b118fe13e81f089a303ec16d43db83821f32058c17701610b2e28b800084b713745ae40f981f2020211bc75d1139065e19e829b059504a607c8133016502ee27687530e3a22ec45b874b0ce61ca43a8869b0eaa150426e889513d613c42ca8597072a065c11b843904b60d8444b86b3137618641ed812901762b1419084d10c7d1e8e214809a8eef07bc17482d28ed713743d446fb853620c235ac065096102c605881348d530e6c52e4699805a003c3c74677805a0044009800f0df519d60bd88b48c4f09f404cc02d0131180e0f98602800b0a8c00244ad8a8a2b9a254c4a900ce12b2301c5eb00010076011801c804f008c01345e385460002002c5eb0009171e14a890689ef024c56044ab8b5e17ca1d8c4dd114909ae26e89e0842f02c450c40dd805a003c00980110db1027606680b2813700b44b9409980221dda016c02d0fd1023e4c882a880ff06ac005407d85ba0d2c169405d867a247a02dc015038e1d2202cc0b508b100b604d802d0fea016c02e808f01320eb402c821709ee15b403dc6110a85016604d805d01320eb41358805011e0e3401687f500fa01ec03f844100b21fe42b9809d1002184450285d1128a266c3f887dd0fb212dc2fc89031511016604d805d01320eb401687f5011e145427f83b1005a1fd428a84ab00b21ad40e3847d1506172c17f80dc876309ac04d805d01320eb404784ab00f601fc2eb84cf1131026604c809b070a09ac047802d0fea01f403f82170761026601687f501360ea43f6826b100a023c1c6807d00f601fc2e386111002110404c853b0ff2175c3f88443160a044a2e3c019005a1fd4047805b0a2a171c27f82f3128e07421d8c58d127509ae2e685d310021fe404ec53b0131023e135880101320274047426b8b9a023e0478804822712dc269408f8ffa16bc03e807b00fe11044d9873912b623ec0898801013214ec2a885530ff22354047409d8a7609aa04dc02d0fea027427e83b10ffa110402d805d042e15b43fc85370b7e1d04394809b0b290ec6255857d0fda00b43fa809d09fa085c28081ab00fa01ec03f85e3050a180c1d887e5129220142c6850f040e172c3fc8573052612043ec80c3055a270c34c460380b6017401687f509fa085c2b6850100fa01fc58a81a50a1e17342c645e380b6017401687f5013a13f410b88cf0ad9085e01687f50a6e156410b45c581ee0b8416b42ab802a037204ec02d0fea027428a87fc813b189c04e42178132200204ec09d0ebe110403e807b00fe085c400853b0aa2154c3fc85d30bae20143f884b7011f1d7c08e85af0e021e8c047876b152213642f986370826230a08ec5af0239085e2e688050b5e044e2e785cd100a01f403d807f0ff2281c25b85d10fe1027639384410132165440085cf0ff2026e2b98a4a81330aac08987ed0f46026c04c808f168a1ff410b82f30fba1fa404e85dd0ea21d4c3aa86cf0e521c1422086e9130a136c2ca828904c212cc2088163112e171401f86770fb11716047876b079a0f3c1db83970c6e11cc0c38a20813b044c3f6802d0fea176c03e807b00b601fc02e80b5013a17743a886eb07de11643f8838d0bae245a04ec0b502261fb45a287fd05560bcc3f4809d013601f403d807f056a0dcc30785dd100a1d443a984410dd61ca42ca83ef0ae629ac3f842ab8b8a1ff403f807d00f60a1408987ed0136026418e82950bc61d44375869d055602d406187d90cea180c22187f10902047c2ea8301000a201233ac5a30c070a5418e82ab017a232c0d58afd005a1fd43d1808f0ed6114c1c685010a361fa43ee8a55071e2dd22e2c07f00fa01ec1428a6713a90c4e18e83128b070be43254217805a1fd428d809d013225b2089c5c5005a1fd408980170752295c10b87fd00b21aa4231846908fe037210bc4ab0af9044e2e281130b0607a43f282170d6a00b43fa851709561f843fe85b10c0619d428647e1913217fc2a146038b8a044c2c183b703d21f943f4802d0fea145c2ed805b00ba255c3a086d108820f141c684fd0ba615b22c1c2170d6a1fa401687f50a2e176c02d805d0a1e14442c183b70ada110427e84ab071a180c3fe8a710b7d180e44c86030a85085e01687f50a2e027404c81c1042d044e40285c5005a1fd428b809d013225643fe83b10fca044c3b7875d127a27543f0896d839a27924acc5af0b8a00b43fa8ab916860c5c3f081cd12430bbc15c4899950602b44624113895612cc541847d0b96044c46245c58b8a226248bc56d0a0522665a287fc8ceb15c433a8ac88b8b11f401687f5125a00b43fa85151132183c2e2489985e60ba43f288050e1b16cc000419385fe24b2046c60f133500b60168805011a183c0c946f1860225020c9c08d03261f6417f808d0326265c3ec46778902047a1e9c1b90de223fc53d41a7834e074a046c02d100a023430681930fb201f403d807f100219dc14283d305f61ccc3ee43d380fe)) (q (ReplayFast.packedGroup 6 0x1b140d680b70c311e3e0f782db07e611c43e446f3801e07bc2684671863a275433883108bf70c7434a435d86ba06d2279c05f07e60d4430389910a2513661e0803c893314e4486443d81fa2012212c7170996003a1f9c05f05b613444028a6f0071017e1a9805e87d7145c288423b81fa0d2416d4215878617ea0dac0ef0b5e21040da801501f613cc26c885f105e08541db899101e60d2440d82db0b7e00fc0ec85090e821a1c36881b907962c5c43e42158b5e217c10a8716844700fc55a41b58b5e1fa40da847b10be0856259873c836b1fa407785af10820854212881b0fa6200c3ce80e501fa08ec3798375015607640f781e9013220bc206885f122e16fc01f8687017e02dc3a081ad036a185430c86d113be1b1421e8222815703f40728425103614442898587015620bc2da885f0a3a245c1d48af9016a11a41ff8499084e0faa055c0fd0a26161c441851113b6145c1a3887d0f1e02ac2df423b8b5e03f43f480ef042a109440d81ed13fa0fcc172851704750fce2d785130b0e220c2b880e51082200c3ce85a1105e233c3e681a90f1e087c206885f0b7e245c39d8741088202fc38c87290da2167429583f30c9a0904483c6c70c71233e2d7882f0b6a217c28e89170b7e071427c80b50e7611a449e876d1197290c44447e98b5e0854212881b076e0f0c1e086f310be07b42df87410da217ec4df82db105e0394237803f122e288c1e545fb86920d1c3fc80dc884b03dc4d882e70bf508562d7886b0fd210942d7821501ee232c40d42158b5e232c40d82e705ae085458848cb81de16bc4658840884b16bc0778841084a206c465c0c30b7e1cec48288ca884b03ec26c84f30166005c00a82e701e600dc46784249197168c22a47e98b5e21ac2d180b5134517ee1e089a50de5179e17385fa89e707bc1a384d089b30b942f3442585ae03ec37942b38cea276a10ac8cb139103be10a80ef07862784238892281df16bc48382b309b203bc37980fb124503be48385af056613644ca882f042a03bc27980e502fa217c3f48699084a10b43e085130a1a0b3c4548253103602d448b48a995f213e44e847e983de270a279c92309b316bc0778907042a05fc3f4809b05a207a415984f308ee14342d7840d03b212cc2da85bf0e821d0c34186d10e0a20bc3e988030f3a206c42f851d090a00fc2208b1909d2113c100828709b11fa62d78907042a0acc28984f382fe10b413f8381801e004c37942b3842a07b41598911132a11c41c08512856716bc48381ed042a03bc40d85b5105e217c01f87e9076e0f0c235847105b60b5c0bf801104ee06a40d581c7056621f427987130da60f2c1c6839b159513ce2d084f311920e3456547e983da27f4289842d07022a540be86990f9a071c28e4381885a05fc13f8010842b26b410a83c313c102ae213873b07162584055423b90fa08ec48c42158b5e241c38b89ad01de206c16e8349068e278410a83810fd2217c45486f303da071c16b851303520ae42c38327046122a61c0847b01ca0b4448b8513016a109c15e84f907150e061c086748fd308540f9894e8e2f03ec23d423b8e3225842d081ed05ae144c2b88587110614e445d84f1043e22a210ac9070b5e26b416e834913c20d1c19b80ef105e07a448880fb0cea144c28b85710b0e109c441823b010a06fc10a81a9051e08c211dc5af10fa14e442f88030f3a169400c838b0fd20e344da861711121c2c45589610e2e1abc3a98725117608ec2ef8ac70b2e089c190861a93c30d2404d82dd068e1a6416b49c983da1bca2c3c5870b0a1a624d6c5af120e03bc4d689c385ba0b4a4d6c81b135a265441781d912be0b3c4e182bd03561a1c42f49c381ca20bc40d80b5122e217a4d6c0fd1245241e483898181fa2602285c4cd01fa142c23d499585be2a624c8c3c10786003c01e497583da00442c48aba920f241c4c0497388f60f0c06e496d899602624afc1ef0ef611ea4acc3e1085e100c1c5495782b2037a483c805120e144c1e1869905ba2292483c80501f603bc16781ef03d207b43c7877b00721434483894e8e931d2406f806503a5253e2da851c922f00fc2df895f0215241e26584730b6a12145578af907520f843d2806a8d0f00fc34385be9207217442c88ff8a762d1246ac24f052103be07b80ee900b16242c5869881df03bc46a82e105ae0b540f781ed06a600ec04d83bf10091e960e787a50a052016402847a81df0b8407782d705aa23541a9809b06a21dec265847a91ab0b8458885c501ee07bc0f481ed119600ec06580b3006e05e4467c1170ee6063c09b48cb8b5e03dc2d183c1136211ec435885f096605fc04d87c1071a114c4828434918f20bc4208a5710f9230e4ba84d6917b09bc14848b786520c9c03548b588fa11ca390c96b11fe1c82452c351113307bc16947e3837e0ae225fc53713d912ae2d7873b0e7224f447d890911321f8c2bc84bf09551f8e1a086478c8e1f8a44cc73911f6242439d893d0c8e17dc46d84c10fc719043f1429f87aa229a016c02d053d1e9601687a48f7300b43dc4009805a00223c7c02d0f1d158e01685628abb00b42ae4787805a1e1a3c1c02d0f051dee016877a8ee700b43b94011805a0042007c02d001d004e0168012900b00b4561476d805a1db2319c02d0c65200601688c68ffb00b445e4047805a) (ReplayFast.packedGroup 6 0x292444442cb8dc20b2a055c09d0baa02ac4c784b30dc20cdc52e8889110a26b447e87b094bb1b8452485f70ebe1d844ad87290faa21fc42d8a4b8a762bc2524c883149e221a4c7c6e104f60d540458a7f09f20cdc24e89b106ae19c609085170ce11b860478a13110d02ae04e85150baa09ec0308285015519de2c680dc850b12cc1a38337098a004c00786770ca22784370831d011e0a142db46718ce2240e4448005107d19c633889030b6e1cec347898f0eb31d6442040ab813a01841a385d501550ff61fe8387075919c643f883d052a14ec338470b81ee03ec01c8485070a11ca166c0b1093902ae13d84f9066e145c4c8871708f602ac16882cd01ee1274289870b024215c44818a4791122214502c82d011e180a481c903140a16dc520c887000a20f2502c73b0e7224f447d85f512db220c2fd88409207023c502853b10fd1e3e45b82be850b1cec39c893d11f6177c2fb82848ee3023c000470b93a20b5a1d9c01f0ee10a1629d888284f7022453f89e683af168c0478903110902ae53f8387010902762e883b303ae01842ea80ab06aa1e3c0eb80ab050a0d5413d879f066e0e3454189b108fa12cc50885190a2628d423884d9013a25b43858001147f16842d984ef109125b643e882f12da06e44204285896602ac1c68337050a284c3b54a35921611943d480d31167136423b4285910e068445987d4815702ac0eb8284946713d44fbc85715e221da142c3470509254e4fb849c81570d1c0eb83371466264423e851d063611ec38b82e503d2127434c80b1010a144c0908aaf0ae2254c05585f50ebe1d744ad893d0b6e21e443f8885107a14e44ea40ab8156221a4a9c5a5011e22144a9883c850b28d41a384c508fa004c007867713c20a1436d86510dca0c740478541157128d626289910d3211da519c47508e61a6407d83bd007927de4d8846483af02240eb478f8baa0ecc19b808b010e0d1c53f849d13622a0c090838d0a3a010c3a38a21140a1e3c4fb883c8f1f1d1c5a1878e94430bbc15d82bd062e06ac510404380862212510c74713ca1d4434d895b09ea1f5443c4a058b4a023c338883c92a71d1c338476b940a1eb42fb875f12b616e43b543b3876605e439843b392a60ecc510849c944721f4435888310be222426e819e944305fc2628013009106860d0887c936302bc4d849f7852a19c24a9c27b04fe254c28949e58e8e177a4d6c08f0b6d1eb63d688888e6301241da80170e61254e1c2804880c326b40eb801104ee026c03084f90351075e0bf8179093a175c53f40618bae26b453f85d504f609fc04389f70032005419b838d075e019c03489e5026a06ac24e85d109661f24238846b08ca254c28c81d7119a03644b6806114231d1c508887a80c31c2c27a884910ee215c2b980608e171c2c4b088fb0e4a17dc2d98a1990862bc4425496d90fa220c42f8889105e206c3f6844112c700fc4b149538ba206ac19b834712da284c2fb89530ebe21e443f88850d361fb2509c08f0b6621324b6c87d110613744b64a118a722202504c08f10fa1b7c44149f7935a27da502c70b115623ec3a085f7140316e444349f7803201241d684f907fa27964f289e782fe05e424e49e58022026c4e4c277035126fe4d580db038601aa4d8c14b026926b6044808b0baa0d544d684f90fcb022c04480150bae07b40d487e50462019409a849d0846109c4ff49ad8112006400a83af00ce0ff409a84c50939185e30b887a931f0a544c746178c2e22021e9c31d07a526ae45b89a585ba0ae24b9c019002a127409a806707591dae43f88790ed622124b6c887011e221c47b887c929f0bdc3f1494385ee0ae2481c87f122a219a473c2b9057e0bd406f48cf89ba23da458c889110a22044a1887a8fd314240d4478f90761b7c41c41978b66065a021c5d51112175c4408573011e010c2ea88890bea227419b89db109d0cd6033806906690ce619c833b112d18260e682ef058105b60c284d502da04321c0c0110701181e0478469016a22c22ffc5ff0ea50fae0f283ea83e31434289851703e1181606188308bff1ca4368859513560f12004c47f087a036423284050eda00240e482c081eb11cc23a83c301ea1a622d8c47f121516be4c28842811f16c404785af10a2173442785ff0b7d18060a084f68bff023c2d885af10a21cec49e8a430ba6212a279c5170a1d04960928ae4887b03643f8435d899a25b20dac5a1160d023e0da808f01de06b41a883530c0e25cc4ba82d109e506b6305843d05b6142c4af40ef899a132c30486050f1e0372047c1b501de0d742e985cd0c0217f404781ad03de292416d83b701ee16fc481873b0e8224f436885ff0eb620b22ffc9dd084b174c206ca431075023e0da80ef06ba17fc30085d30b9a03f402f8a9505aa11ec0ec8509076e0f043f4808f105a21742df87410da210343438b00881b217441681ab037221ec58a88bf071a2c9c1f9c3cb007e2062047ca6701de06d42e685d30bfe03f423d87e900be14242d2831d13aa14dc3a384ff0356023a0d6c0ef036a17f42ff86010ba617344ba80dd13220fcc206842508f6076401d80e501ee06b43f4c83b11fe20fa0d6c1b506ba17342df873b127a06b44ee882c835b16942df873b12ce239c3a086d1127a0dd40da85d30b9a240c4ee87cf103211043268687122e))))) (q (q (q (ReplayFast.packedGroup 6 0x293c12341d38882214a0b8c515076905261b785c306d104d624b806180860e1c1c281490ba2018424e81350a2a07ac3984135870a22d206ec13513621bd4032811a813b05c441f4061898e12cc02185d70292006400b806104960b2c28a838d076a1464034806703a6288c0ab8a110eee037404e82f3062e0dea0abca1102ad0dee1bf89e50f621d4434d8a3e8597092c2598019071a0ea428c847d010e1ddc16542db92c21c944f642cb946a037650882db01b9092e26284c90025084e216858c82e32174434882d10f607f440c415791022174434837b10f50526021806102ae0e1c2ea85d10c26127400b8149070a092c28e847b02e21bd4109424b870e175400c849d002e0e1427c83a908f61c2c0b8824b05950e9e49e896c84971bd44c141eb82e2246a0abc5d1008601842ea85d702ae0e3425983850a3a1a9426284c90026079c289857103d628442d0808f0dc221e44ca84ef112617ea0abc5d70baa13e41d483a70a2e0e340eb898f070a13240ab89ab0001055e309845b04961e3c03283f302ad07ae1c689a903d50fce5a688bd0a250f4e29c837b89ba15cc486431b906a06e441141eb90fe21e429c887f10f224943c54177885210b4289412f94e220b2024c5731111010e2e881770baa010c030838d0092146418d83af00ce10140f5847d08ca175c508837b01ba04bc25982db85b616cc51f884f046620c21bdc2e905aa0b4c0f6846c83d70c6c1d78067080a14641c6847d08ca242c06985d7142204bc26484c50e5e12cc33b81eb145203fc23b83b705e60dec1e9875f06fe1b3c42e83f310590f4e3da87b1147e16cc389881f10861b4c3e2437f8ebe1d743b0869b127a1ca451981ab13e50dee508887d105e217c40d88830882258c3c542db8f62091c3af869b0f16001441c40dd90fa222441780dd1081012602481778a2a010a097c2cd08e903762a583d2813b0afc15c82f901bd010e06e8043094226f2021c0dd080a010c27c838d0a2e26f423085d5025e2214443885b105611043c78001013a20f42d987510d9e0dec5448526825f175402180dd137a118428b840509f2023c3c7800081bb174409785d70baa010c06e82db05960eac27c81770dc213e41c685410b6e21fc42d8885109a11042b9837e8b6f0eac51385b101fe16fc39c88fb0f6212cc40084748a83221c417885f0b62110440d87d507fb23c4544437f8a7628e216dc4f90a2e0eb403386e1131e0004125c24b09661ec43af876112b61ca42dc887f10b6292c442424b87fa12744d880b108ea0af4178848482ef22dc49040dd825e175c2ea804309f201840bb80fb00721f9453f86770f9a0374238846f12a625ca0bbc1770ee60b6a123c005107505de0f782da82e305f41bf412f8bae022453f80610086175412383ab09f2132424e812f026605dc035808108f614243098171049606a21bfc1770939091e0448a7f09f20eb404380690462132424e813302ee02043f4847a82e31274097813302e201ac040836f048e06a2109c37f04260dba120c2df0571063e2ce82410b29055e0ab85bc8233063c08c40dd81ba1f2436c40438ba2010a236c0ad007110be44e88488087175c02144038eba1dba19ac133010109ee2a589d48467224c4ea404380c2147413d8042841b072415c4043809217541c683af0d4a010c259820d08be11b445886e10a82288411985b6841b1a9423284b300ce1324262820d0dc21daa119c73b085e2922106c995041a1bcc58d4043875e019c1c685d50636184c0248403093a02c423a845f00ce02c4034847b0a1214141e1804314420cd454c8a9b002a04cc007823316912a6e09a84d9010e08c40d44a99841e08441b54a8b811e26a2543c477015a1cba4c1c9b1057d1bee14a86fa8a8321e443f8885109a15043b789830f1510be4b0842e94f707bc3b9476b94f6213419e876a94f71b842db873b0ed6258421787ad867a213a217c33d085d11b626284c908da1bcc16d8a9500751a9644386a50f5925de43e888311121eb444984ec885f212442589770f15100e18d83af093a019c20180b105b62a54284850703de00ec2178133001d29c60dc883e94df0bcc15d4a6b90b22a2440a44b18a76212a030c5d700c1116e3708000813b277441e406180c2125c04e845b00320e141d48515096127264358005106912c62ea84b08ce3277420644b188f605ec258879f050a026c28944b18e1611ea0adc4b102b2056c15f445b813a018433885d50a2a116a142c0890509116e23084f90a2e116c37083570001116e22d84f908e611d41e1850902f603ec01c89c90d31297645b86088ce326f4030427f880a0ed422d8472813b19c40bf8061013a116c202897f098a026c23b869904fe2972533c8b7057529764bf85128ce3018404e845b080a25fc239435585ba0aea142c08b06a909ee20283ae815718444ce409d80c210141da40618bae174404e8515013a02ac1d583a90baa09ec27c8061066e0a141aa86e10106289c33884b3149228042fb875d127a16e42fdc87f110a17ec41e4a018dc22802338c09d09f202ac1d580610752175413d828506aa020c513808b14fe1b8419b867109390a1613d8285068e0ea413d8677010a264438b4a27916e289a055c09d0a2a02aa10bc47b08e6120410b4a498e761ce449e88fb0bee25b64b68888931f) (q (ReplayFast.packedGroup 6 0x264395801b0d8a12043718333088200e4383803b1492146436d837b0736258c54486e50d96066435c88fb070212cc3b7403b801e0044009803a80730044009800f05d200e2362c013001e0044397449588c612541c5468988ce10145414109959e0424439443588e205f431344038b660012129c53f0d11059e221899914e2059c3c687f310ae21f44098827088212dc01f89850e021bfc38186eb0d9e1a443948a89079a12341cb838f082a0eec36286b307ba2bc429f8637018211520b3c4431332059c1cd8ae708a6206c48284b70869059e2218999101a217c3c087b7104212dc57984d509a61f340c2843f08720bcc0b38843072a0cdc10a82530ebe1d74375893d08aa02d451e42538bee17e42d085710af6163c4ff836104a606dc05a8710872b0bcc514892303da1d220b3c4b70f6e1f9c3c084030b66061425b8443120a114c22a83950172041c00e81670ebe1a0410181ff05120a1c5a34af3896e1edc3f384430e021bfc37e86eb127a23ec2298455072a02d41798a3d108616cc0b3c1670be528f637982bb147a2172573c4430736110422986ed120a1b4437f8a890e9a20ba4b1c39b0882258c135411f8c22047a572c2f70a32172c23e88550ece249e430890b873621cc4938a768c7f24ec268c63f0a210f6e44783c103d2145c2158a4f09a200ec54a83db0d3100b61d48469005a140a08fc483023e222c21e890b080a12ba103c93b078214543cd81a5040e0baa571c889096e21ca3a4c253015a1d2256cc6cf15112b3e42e839b10f5107620e818e959712dc4234ac98c222b220d1c1a30ca9005e23b847302fa005a106c20d00d52b2628c8542802f1ea407f8465002e12941d74a8d8a9a2a32561c5cf11112b060e7806a8ee31dc44434ab989ca1ac2217c5190565108e4b9842e87d3108c1f4497b92f6223c1a487f885f70bec06a8111098d239e0df832b11cd131e45b84c700d52aa60f3828d043505561798aae823f036c17c848302aa047a552c44310e919ae17e894084bb065412e823d0cd52a6e4ea88369533275441842c7862620f20b0c5d5098a11ac13e415f82c2057c16341a18b7e1cec4b081a10b7321ac2dc887c94ff145c55f4a3f8a7627ac51f878a8dcb004c00780110dc9267e4cf82c494e3146450149fd83da27f42e182d294cf21a4530c1d30b6d14b638c852c8d73003c35c425b811e096a52cc57715e5293e0f484f2949b079421548a7872e229a524c5150c4d28fe1ca801d0fd928d60e3850287eb0fd42694a339102137443d41c5838a13fa160c0d9058128c62118a7f09fa1f644674a279102014c43d4a218a7229621dfc3bf0025285e5a6836893eb063453049f383ce13ca1c4c3890a19222e24182f91116010c2e542eb917e2c540e8806907590ace0f482eb0565279621183890c4d1d263a48252935314dc27e8a108933137424c49a1833e21224c7ca310be5260e22085b684f310a4216850c84df09cc137850e84eb09d413c850e92ff15cc42c4973966621f2486c62701361fe4287403b807600f4288489b921a21da1dfc3bf1135254e30889468d73004c00886b8801b21ac42f8841105e206c006887c924f169c44a427d8a22143413e858c924b14640f38510923715cc432490d8d522162313c5110c4e1432211c42708461432215c50f0856144247bc0470439233e45684fd080201aa458c293139d22b6280825509f922a63c887c70fee229a451c78d0f861fcc4534893881215b23f4c83f109e0a4c41f8a1710311f8607b82ed0fc22c423f2c29303f902764348819013a20fc43d882d10ba16ac006469981fa1a62180c3010c95072e0e584fe876b101c1da47e181360b5a01cc03900760b5a3ecc06700ca15b23eac51b05ee1f723e6c18709a91f160b28a968f7b28bc4c2455990fa156444147b591f21dba371c00f00260044371477b818a11520b3c44302cd0e1e1c3877a85eb023c493400985ea0022327cad90c9d059e010816685b316cc16c47a5811e2d723bdc38511511dde04788ce8ee7023c47b46038546180a3b5c08f13410c4e14a831280a7023c02946df811e1b7a398c08f16391cb60478a4c8e17110c4ec46f588121f8232ac5b30ca90fc60f7877a85970fc416546f385ba26d212bc461114500b612b802c8db310042b5415982b2127235ac36504391a960e682408cef18b43964667838e22fa10cc1ab0431198643188350e66208a0a5c19f0b4e29da057c0af0296037a2d6c5ad08a5194602184628bf70bcc53c442f885e21f22dec46d04a516e61cd885e8b6f1f642ee455792c224f44fa4555802e03fa013c0c5004d15060e785028a4f109c1f44521908a20c44ec880a849b10ac213838b010908c6126823089af0bbc53344c7851e0da20a9c229168103c60788038804f02f4013415182a2054c15d4497852a199a22dc96112ce1484358439d812e024c26d4249873a09221f9c4ad112629121f3c5550bb90e762ab831f0bbd0dfe20984d686f7003c33042498d162bba0d3c249034d0dbe1ce855509dd0b2e20b87bc84ff278416a424b80d21e920f5c0d308d1075e29b88ac82e3264c2fa415b801e194209ac3e70025018603486b4808701842028135008614540b8897f1169010e2ea85d1026a01842eb8043070a09fc1d4838d03ae0ea428b84f9080a263c0ad8a41148e) (ReplayFast.packedGroup 6 0x143c2c68273008e0bf410d40678a3224040b080ad00ce175428c80dd093a255c0e4801909ae10140df40678a3217541c4811b00ce037c0e440dd815a02bc06e81c987d2020206ec0ad0a32175400c80dd0112136413e411b8baa0f941c440ad8ba2175451181c9002a083408d80ad12220f4c0e48015041a046c05689110ba228440ab84510ba2055c50885d513260cf42d984230f622274259891b08f60edc354420d8ba2175428c8a03041a284417b8317056a0d941ac89951446011c0ab821b0bbe07643a8874b142a1abc1e98a97032e0484450420d9286011c10641c980d2072445b894288770dcc1b5817508750f4e4258849108a0f4c42146a98d9e226c35483450b66210a293c86b1106206c42f887d12c620ba1f4c2f711190e26293838907d11ed61e0850c8a4f109c2c68527010e27923cfc5a10b66210c4d0884e8f27222442f8a7710f90dee2d9837a801b251c006851511d622fc0d587068f0f0a1c4538a888e9306ac45f470790d621d440d870710a11cbe4ec8453007a204a395c7331075004e00985948e2328bc2f0470785260042377c6ef0b1a022453646ef86ba084a372c75d0d9a110446d8b2a853f0f5c14f46e3896e218236dc8550886214a36cc8250886208a362c80f0886204200bc47308ee005c0be87a908cd1ae64b288368d6b211c4368855104a20dc40887e510c1141e0dc801083fb0a540fe40b381660202216c29510810f86552886a850b03f407b80fb05a207bc0f683f1001e0204142850d070e092c1c588bd07c222dc035815106d10a16040800f100a141c2c2842d050a29ca2e2c5c501ee03cc53d466785aa25440b984008c8f26cc4b8898c807b00f440744d189a21432313c0190ccd033e06780808c1b2664407456f8c222512148c36d06e609c4148456b95b21c022acc85f09d2147c227856b105e15bc29b85590aba222439f89d5071a1d44367844103261826544881a8adf2b0c03f84fe8ad7113c17e89b91579157e27081e28a67161455d4279878609e445a419390d6120c0c940e18e021bfc375893d07de03842f04531924e21b2263c4cd001d0346068808088c712f4323443590d621840e98112885725f42ee440182a206421dac6ef0bb90bee23b843508e50ace27f84fd039e0eac035428580320ea40df4255903615cc40a420b867a05c2104c2790c4d032e06585d70a3224ac3078083010a08242ad8069129e146429b811b056602d4105886110d221ac42285dd049b12dc3da420b8416110c22a86e70dd623ec3a8818d0bba213c25b876e84172b9443642098196020c17782b90f0e09542b7418d8bba2222065c0cb0106021429b83290aba175c28c892b06b2265418b82ef0b96183c023820d035606341058ae50482082425b89b8848312dc42f420b90fa12dc436420995ca0e6c22184530dda22ac59a418d831a21d4435885f007221f20c6c18d0412177c3a887550dd61c143b788471092210c10584431089082e2698a0b03a5082642e887b10e600e4434418d8ebe1d74375893d0bbe042443440cb8196035628c83008197032c042808301aa157429b85d70319079e3c9878c831b0c5c0c681e7135a1cec49e85df10e62b3c221876a83cf221443884430499063643389ef10d1032e1778241019606343f18080831b0f04177818d0b0a082415c418d81060bbc298850d0a2614640f3820b050a003c0c6834f0c260dca104c50d0412144a126c87914ee216a120c2ef05750356033806506520354304856e8107173c177832b01060aea0dfc4d90a1a093413e4083810a020c06a8563076a032c4738081037e1834177824109b20e2c20084c705f6045423b428583ce082c4fa800e8483032c120879f050a136428985330135090607b8910837f0bbc041832b0b9a06fc0f48911132a1bcc12081110cea08161078372837f081428b82ef01060cac4da82b9019609540df80810ad61b6420386b8840b08141958920840b0cac17784630abe0dac14682050a1e10ac2c6455f82ea0a14486446386e60db4102879f0a1d020e04282ef08c607a448889950de6085404180fb07b6037c28985851525118e0f5808508c6157c24286c48abf021419582ef0b9e0aec3ee86b488c70cac04282ef0a6e26d415c80cf0abe17342e881eb0dc207340d58463135a1cec39c896111f6108c49c84f509ba21641cd886488c721e4426887f10e2219c42d84dd0536118a362c32b05de1b1415c81bf11651b1619582ef01fe05ec0b98369041e0ae235aca9301bd14ce0bf8a8083d714642b3408585de02142038401081207ac299832b057206fc35a45678c2224aa299c085080e10240f58a570d8a07940df81a90a66159a362c085080e100435ac6b90101083617785190d6a24aa041c9e1132902060408082810b0bbc55788b70419020e0428083001d1ae626c838a8b2f183c475443795ee1dba170c2e11621028614d85950b2e10dc55383390142225a2d6c73911f60bd20fdc1fb0ca9118e221839b0b590f6e52783db03d2223c3fc817b05ad113628d82b2870300c401981bd0f650dee28c80048667146c494419986a6003a0adc2f3121d02662038462807b0e6c406403b85c60aea01cc9850037262454240139546218a008c4430899003e007815b135a1d0c38286e308821ae425984d2801f00440078013007a))) (q (q (ReplayFast.packedGroup 6 0xe7412082510f6e1e0442f8853101a0d4c2b9845308b2169c2d18447018214ac03a8909044a054a128c39d0882134c26d816304a21eac4178807104615cc25d845308b2166c2d18445020e097c46c83c684a311045788608848320a45848a6a841b176c29b853b142220a45848859102a145401f836709f9075623e85db090217842ee83170a6e175c3388a11025200ec28a825709f9001e003820d14860754437870104a10836003885510ea1d4c3aa87290e0a0944525886e83ab001c42a882508821204408803f0d9e0f3c1c685db08fa0904298400788fa12040038273071a075440d820d007a261440986ff127a09062ee85371439075623e8481000e09cc1c6844104fe21ac2dc83e1072e0e6c12084b3056a1c043a884db0bc217740c182e9062e14dc28184fd0b82075215ac82f007e11f4435844109021bac367870b07de0f3442080b5076e0b8c02d803b08f603ec1c585150652233a120c9850e021bfc37586cf127a1a442f085dd1486090c120427f888212dc08987010dfe1bf437586cf127a1a4447d85e10bba290c51d82430aa209042d184490db2110c2f983a30af21aec361864c84830c5c012848f091a04fc1bc82410fd619a2120c4410e160fbc05a803b0fbe207402b803f0dba0f3420a83dc800f176c254824110be1b6c429880d04fe001c38086ff0dd624f438583ef0bc220cc05a85de800f0b0c58584d3087210fc21887e70f021edc1c682b50dd61c2c1f78833016a02e401d82bd062e22dc0d585e10e9623ec339848d07a2102c29b80070ae6281c2d08ad6800f0de415a869b07420f7427886dd09c2001a15ac6f70ea2290c51d83a084ff09cc3db82410f021f9c42f86db10a6114c37389050dd623ec33986ff0ea22a4424684d30bc217743b2840f0b1e090c57785f884e709cc40781d3104615ac21a42738886114c37689050da21bfc139874d15c220ba128c48104e60e7441288750f121efc42a8441130a12ec1288a890d9a1b3c49e872711ba118a128c8550bb611f4298838d0a2a13f429b85dd08fa12043a887530e961d5437586cf11f61c141ce8435130e09cc13f85a3088a111c36c83e108861b6c55680750f7e110448482b509b614543208897071a0e5c0c3850109fa277c30c81ab0a6e0a2418f825084ff11f43a886eb0eaa1c1421a848104e60b3422a8453016a0e3413f803a874312dc2468113130a0fd41bc840f074223041ee42cd8002168c4ec8841106e1d34419427f8a2a13f4194855c82530ba4094808901fa09fa094c2e9080204a41fb8899001d04a6174808b098a0f0c23d89d111aa04a41688427093a02bc0588329007504a617483950252145451882cc8bbf0c5c01d44298ae60ec208dc2e7144a2c9c21483f70235171e19581d5057116b615e81cf0f060aea2cac5950b3e08f4130861a8b27042c08680bf030a0a7a2c6ca89079a0e341db873f0b1a119a230c5710b262b4c28943318eda0cc423044a7922e1dfc34344618eda073c15f876d039e129c2b184610a05153e2a784f0886712d421984d28b1b2a3c1558a8684cf099c44045598f5215541d7846689eb207441288230b8e201a26cc8551066214c2e3880c89af21bc43288150b8e20ea264c4c90e69132e1fb8b1089931d5438287530e5220e42a585eb000220cc4f684c78bda2612238c4b31169116e26584c685a30b442894451899213140074413853a2ae21fbc3470692003a1f5c5ad13590fa64ef8a8d037613d21e9c67505a501061cd85a70ee6275c0dc81bb03662b6c31889df07ee11641e780c300810ef64d6893f15650e260478b3e86db081c5324367871a0f3a1b2c1ab13d10a5e24185ca81af06cc06b829686bf11044f6859f08220984320435d897a104c26a4353897a271217bc51712f6276a06bc5a70b56116a066c0d70ac613f41d583a9019a01aa0e2c4070ad9059e0408468810b021455f40cd838a0332096c0ff0165034e22781668103034c04040ff825a020207dc0fb010103260648080819b0334040409f813e020200ac01501fd0ad636c86db15121b12142c285114a0d72142c285056a0b5407e88a5001d0ade416868710b90ad61a9809a850b022415b805b056a03ec4e88081039a0ef4402893b05090bb640c882d122e217215ac08912bd0a3606189ae84fb110c1cb876a84e7206c406820d130909c630788e28437071c0d4420d896e20420eac37303aa0db2105c21b04161c3454c80010ea21bac106420b90d6206c10588408437222448185b3109d08362d185b30a41082e0618312841307642794131826202020f8c559108107961f581f083ab09c446a40838a2e020c55f41c9810a29fa0dfc037023f047c4cc401980320f0431f418185da120459088910302046e39b811a8303120444883c3164205fc3f04133842a0d24288820905a2257a094c32906d1046e26c84711529038e1cd89cc81bf27041af899480cf019c06ec519126102b624186f080cf0354056851905fa037c06e88f705fa0054033851903aa01940718047155204a400740dd815a146426283c30e2e037206fc2fd051a251c1b3835f015a14642ea842f1282058406e827d001e11bc099818081bb17542e88a2307a616cc0ab8a11078614342b8820a815b175405680190a3213643da89250a2207a437740ad8102175428c8a4d03ca) (ReplayFast.packedGroup 6 0x27443e856f0156184449588ed1082006400640df88a60e3450e409d8932217a024c88314860122042c44f0a2a04a4441851510ea21f426e853901c6217a024c5d50ba2222200bc049002e021406f82f305fa02742a1860f0c2225cc44488410e6620ba04ec0df05fe0ba404282fd05e601240a985270d6a173404e84f509b2135c2bb85750416204c399880881bf005c49a8767010a01244948a22810b005c57a8571002e021449d83b70092037c2a189350c1e0bcc17e885f103620bc220803f079a0e9c36640df8ae2005c042850f09d2012406f892911061f4c3ce880310be222440d886b0aee15d42208a430ea21d4c3aa86eb0e521c144c284db02c6061c320863b0df2130c221870b122a29541c689df03aa231a06fc2f3040d021628786110ece159c2a1820680cf0bcc4944049802e019c024891b00eb0bfc14b40498ae6019c02488810bd612044bf82ff125a052c4b940678bd615cc024888100ce1d6403a87010dfe1b3c49e89d50ae6012444085710a6e1d1c2c78a1d12760e341db83c512fd01d62b98049110217ac033875904aa15e42bd80751236030c1a98085085e212c149856906260c9419185511151021600b85710ae6012444085eb04aa01d448d80670eb21ed406183130e8e1e6c53281a505d501d62f580670eb209542b98049110201d441480850e6625ca042c57310520124440857112760edc532897f1612076401f83cd0d9a1b5449e862d040216442ee4075802e24c2033c573002e15c458480751052037c089886f00ce295c49d81cd070a021445f40df8ae61fdc2bd87c70af201244408017008e24ac17980751052037c42586fd11f628ac32086ff127a1e443f7407583e6005c2f5825505e6172c2b9897f161200fc0f386cd0d961b4449e88fb0e06044c437893500e9075614485530dd101d64bf8573009222042f5891b0296075403a842283cf15cc584897f002e15c455083cc8093174412085730bd6005c2b886110ece159c475894705fe1d64425882904aa0a4c024891b0a0e00443d08b32809301ec00bc0170ae6012400b821703ce11f4472884b0b66091a10bc0490ba2005c12085a30886246c10b824788fa14640ad8246848315cc43741e7802e246c2f5851512e6085c42c839b03ce241422941e7802e1464414885903ce205401f85eb0a2a25cc1cd867f0d9a0f3c1e583b708c1085e2b9801683cf005c2b980490202184459c40178092173400b416d888225ac38987150da61a8c544864d0d6e05b200bc017110614544b984dd0a72217c02485d110ea038c4dc88e48173199c2e383490801005e441851512e6137429c885f0a3201242e8887501c621ac42f8441105e11f405c884112d61c4c36980ab1036005c01f84e6817311f40ad40498a2a01240f385730092175428a89731102146442c8a110baa220c2bd88290fee1f1c2ee8755127a1c1405c8255130a0d4c2f885ed0dc902e60a588650bba1d4434d85d5110620a4445883b036a091a024c515142214640248881105221dc395886f10b202e4441819f8bba12dc3de40b990de17ec2ee87510dd62a1423e8864809314545088519017221cc43d8a3310ba01242ba844101c621a40608727011a2064416887b0ffe1e64129847d0bf609c441f812f0df625ac0ed87150d9a1a8c544864d02db278c1cc8906818320b443d869b12d6083441f40b98a2a284428c816d01721dd43ed8821104e137451d819f08821d4c3aa88230e1e22543948705011a0e644038b3b0b2902e60b6860f0a2a284405c85a709ba149443688570fe61f0c1da85750aee177422084b90ea2188c36786c90c9a2c3a05cc16d0a2a085c3db88550fce215c51d87510d361bac4b588330bf6090440680b908fa214a05cc3ef0172030451f42418c1e266210bc16d0a2a284410b85750aee090422082510f86204c04685dd10c61d443aa86eb0e0a134c26d83ef09721802128c60f01c61c3c0dc8251011a11f42fd880884a3183441a424190da20440cf808d10c1085e30785150aea15dc105886d0e421ae4493420b807e110452187510eaa1b3c38283cd15120c0c4c2839d06ee082c1dd420d88fa17ea0b6c5730a2a25cc26e8a110a321f4c401882f10be15d42bb8a2309da25dc38784410ea21d4c3aa838d0372195c36787290e0a1d64374843d03f2206c326816d11ad082e25c88d683cf079c021857d02a5079e2ea897311061374033882f0ba222240a987f50e1e06ac0dc8759064e0bcc15c41538baa04a62e88a228033145400c40af863a22c203ac03d0baa120428a81610ba228c400c80af143a26a445688930ada177424e83ed0ea21d4c3a587550242085c367872911f61abc38283b70416189c19a899104b21da450c85b3067a28ac54b8075068a0c7c19088a8815f145401e8019090205842e88a31071a26f424e80af0252178418b8a6f0ce104a62ea84810ea21d4c3a587550dd61b3c394871d11f61c141068152807b1754240844d007a07543a887530e961d5437586cf0e521c7447d8705041a090201ec00708fa07543aa87050e9623ec3a9871d0e521d4436786eb0d36176c240803d0a2a058428a8a1d146222b43ec88930252127458a80b1152a279c53e403d873a176c511874713ee079c1818153007a0d4c128891b14cd09461cd88590ae602ea120c38d02a7)) (q (ReplayFast.packedGroup 6 0x22fc0d583030d0a07fa087c0f50c221f3a07ac0f50f7e1ecc08787af032e1f4c2d983810d5a1c143a687b6832f174c3e380170f6e051e29d8982821f0bcc04a40f5812a0bcc2e887cf0f6617543e985b30f5e0e0404bcb970d4d02560198031012a1efc2ea87d3012e1ecc0cb86ab0da20c0a04bc515126a02543df892d0bae00f40a340958a2a24d43dd84430c961e9c019802f06061b3436a89050c5a1c2c22987af071a295c28087ab035607fa049c5bf11e20c0a048c48f060a17da038c14b108501be51d885680db116c07a404b84e2012c3ed82730ff614643b3804b0fb609cc17e87fa809f0b7c1ed404d86562692025c04b035609fc02787fb002e01345a8404f848e012a026c6770c85012e04987df021e1fec0268071009e01bc025806d04fe22a404a8091012e08b43f389ad0e821ca434186d1040207641e689d3076e0e3428185370c4a1662116c07100de01b4027804b009a228c210897912d5043e13f80930fbe0134038804f00de012c03688a9045a1c9c34d86cf12d61fcc28a82570a01024e08787fb16a6043c3fd827f012608b600b864281270a1c3eb80b50122024c116428784fe043c3fd804d00e2013c037804b00da22a404a809705f203643f387eb002e1674393869b04d61fcc28a87b8821f043c3ff804d00e2013c037804b00da09fc4548095012e14ec103410f850e02d40488093135a1d0c4ae810f0fae0cac17882b8850f09fc14386590ffd0a1e0268071009e01bc025806d115226b439d893d057e0c5c34a427f8b9e09c63ff82710ff609ce4d687430e0a0e72138c095012e0e7438087030d9e1ca42cf85370a961fcc50e8257871a274a123c1ab135a23bc5a8422d91e6043a0c6c22d07c614d2091c5130b0e0b5a089c25f0515038e006811280f708f42ca828b0d261b5c32083dd024612e4248400d801a19ac03d400d848e01ec4a9807b10d622240c6851b01c6210400680cb157d0636444885f029621f2071c44d10a20a4c2ed886b0a360c0440d80c301c621d438383ef03561bac27f87510a6e063212ac3fd0b7d09462208ab4848f113c4dc421785fa2af2108c5bf0e7624145b2876b0ef62bb2071c5d501c5081629b85dc832701ec3b84163887212d426941139112044c2a582168227221c42f85bf0e821b442208613048e2224102838d079e1d0c382873b10fa154c2a8853710061e740c9873d09b6058c0a186210cda062401f882f0226145c27f4113927a07340894193910e16fc39d893d0325081644485530aa214dc443885f0b7e1d0c38287410da21a0c39d893d088221f444488030f3a1cf426d818302c6178418b81430c72188435f866d0312084443588030f3a1f4c27e850303560814417803f0fa20f3420d8786842321f43ce844f156a13f4281803f105e08161088204848f222410bcb45110d081e4d688f50b3d07c62f484fb01b6158a0f3c4390aea28820c9c5e1111105160a18145021d05a64128603106d059e19585c70572100404388d4825b0cdc1ca410b81f204b2067c7510d3606d203fc0d90b5901ee03d807f0156222203fc03700f601fc435811f108220bc24082ff125a05a203fc07b089e0604067810b1112145400c8583117e01fc420410b889e033c2dc89770bae0f843c940cf815601ee03d85cf001901ee03d80cf02162144149886b1036030c071c1531111033e03d884101c60f8443a82f3021621ac42f800d04e61e4c1c6805b003228742ad855d116e033c537410b80f6222443582e9021616e40b3884101c60646003892c82cf222440d82a3018610b40a9c31d0ad1042e03d888910d6206c0a9810b1081054e06184590dd62e02085c07b10be038c139887481c7175c071407b80f6042c45a84b308fa217c47182e90c222224220892d10fa152c2bf411393ba2102085c07b076e11f4417881b10be00fc00685cf1112054c516887c80f7042c274847d125a0034179807a821711f4089810b116a11dc0be87a90d11042e089882f10fa206c42f803f076e042c2be84a51112054e2208a751475042e1db847d10be206c1c6840507962a0c36a86d1016a196c381810a8227044c094c47d116a11dc0be8558822720bc40d847d10be00fc1db8441079a1b54368865b0e060f041d78467016a042e08580e508ea12cc4c2407b90fa14540f84049838606a2006c85f02261744071884100921d4434d888300f620bc4b5887d0a2a003203dc1130ade044c02487510d36220c43e826b00f5044e44188890a7601243a98729002e044a071c0490ea61ca4441801701c621f429c811393da217a071c0490ea61ca4441801710be038c28a856681c72224042c53b13d90036006807a80930124435807b010a206c07181130252217c4178441007e005c44188890a7627b439386cf079a0edc1e7838d10d614545188501143a22b457c81c71126059a094c51b1261044e024807b12d9038e024807b111228ec43e40859106012403d8889010a13b443e40858092064a03dc5d110ea21ac401879d0fa6220c00b807b0a321454417885f10fa110429c86111336206c01f80850e361c9c1d8859905060a1c144809d108225ac389895d0da6164c1e680e5076e26e423b409d8c220bcc195836b06e605d41ad8190810b20bc34d896b108226e40ad40499106021402488cb001b113c1f08883002e) (ReplayFast.packedGroup 6 0x2524416887b0baa02143cc80c10e360ec41eb847d0bf605b441f41ff905a04bc0ff410990ba07340088819088217544348109159e1bb43688a89129220b20e6c85d0baa183c04682ff10d2294c43d81090dda22ac13581c58ba62202008c011038a20fa008c819041e0a8c2ea80850a2a07342cb886900321bec45f81ab0021073628a860f0a85071628a8066827702f4062804a823f0bc41604085823e02142e68872810b047c2e9801710de0214436813b038a218209dc11f0276083441b413b90de0214436854b02762094119896a823f021443681cd10e6152c006813b104a047c41b8169019e2a6a08fc855027600dc0e68873030e047c430428f8e4a1c8c49e88fb056a2ab40b2411f810a21b42a5813b104a047c408870903d508762bc819683d700fc22086cd0dfe0f341db8471130907360c388610c22173c437801712ca04ec412808510da20dc16d8854830f061c2e7808510da21bc00b81c5893221520c3c18710e506462e98016827704ec06e8860827704ec06a8810827704ec41b818703d621ca0c3c855010a21b42ed890a8277021443680c310aa2cbc4a988730dd61d440428a3b10d902be1a188d0810b021430888730c1e003405782f3019604ec2d98191108d032e17986110a3607341808047043a0a3c52b8abf0196071209dc0850c1e003419f84bd09760ce44308855088218444398789104a00dc1a482df02ca065c3a887530e961d5435986eb0e521abc38284db06a207540c180f50642061c09d8811152e269c42343518e5211042a88393072e0fec57883de8693237451b8908867f021405782f310aa1844439860f001a261437f86fd127a23ec2f0876f062e211c4fc81cd032102be28a8837015e1454042861110e60ce441b89dd0ea21a7414a831d10c2183c0068169139e16cc598864b102102be042861110e60ce44ee87510d3a2184180844d102202bc42343398a2a11f4042860f001a085c2e582f305d20ce2042c855067e14540338837069221cc2e98b970e4a21bc00b80848693173419fc00d067e251428a892b00010cfe2d98b37108d0b6e29c82db12d50ce642385b302d10cce5628aeb0f9908961138225053d0c9e11481b8841f0bf419940b985c60134308809d041e02e218fc64d057f1b1c0c542b1807e0f34150c6cb11f615840d1c1a30edd09fe02b86c082ff11d4466894d08ee05fc3d14277888218a44f642738d66065a118c3c115f1086e56089aa83330d440cc417b81b615040354179866216c20acc5d7026f005c2b9887e826b171416e892305a6226407e83f103da114423980fb026a0efc15d89b108be056444f40ff8bba1a2c2a4854701e9026e04d85cd110e26dc43887950e3214ac42d853f15ba03fa04dc5cd110e26dc2d084e309ca281c3ae86910136216a07fc7190d2217cc2fc85a10b460d0419f852f158a0a7a04dc871088203e444285cd110e03fc04d8ac70a7a0f54296872481ff14fc0c787250e461c6447d852b0b4217ca07cc53b0b6d026e3ca85cd110e049424883d701362b142d185ab0896281c46181fd0eba050c13f8bb0813703d413981b90bf20a843ae868f0629021e49b82b080f70f0c1e0807b0102036c0bd81c70136140428180870a121574118821a80f70f0c1e0827701f2243403d846f08ce0eac27c878e80f70f0413b80f9016601ec234814f093604da03dc27707860f041d5807b01fd03e607c8179016509de0e3835682f7020422f809b02f605fc23a409b801e026c13b821a81ff01ac0e7878e80f702cc0a680ff057e13e4486404b837203d2017c02f009601ea108c02f00960842189c04b15a10106017804b00810c1602583e882db012c0b64303805e012c1af429f809600bc14f42f9809600bc3c342df805e012c23140a1809600bc05042d7805e012c57642cd8096186a124c04b005e0922013c04b005e009a164c04b005e0ce2092c02f00960492161c02f16050af6025802f095502ee025802f017509b6017826c803b00bc025801c856b012c3f74297805e26ea143c02f15b509fe017804b0d4109ce025802f15dd09c601784f684af00bc1b04247805e193a116c02f00962b52100c02f0c3d07f6017861883b700bc30e41b9805e18520cbc02f0096225a0c5c02f009619120b2c04b005e19020aec02f009618ea03cc02f009601e202bc04b00ad04fe0258638821f012c31b40f58096277a068c02f0096272a054c7470bb9029e42286e30edd025604785f3113a2b2a049c04b005e1a3c047829b113a1dbc19e8655071203a420f8ad500f202a4053868d0d622a5c18a823916d5018e1878315027e059201ac443134500ce1a6800e8063062c06880ff02b900be01780930f9500be07a8947021e1e9c07a87b7012a1f0c01780350f5600c423e87bb073607f41e587af0d9a258413587c70ba6175c06987be806303d43db80950f86043c3d389690f5e244c33f896100621ecc17489330f76030c0314031812a1edc3e1810f0f4e244c33e85610cfe06e4019803105261f9416487bb0b42076a087c0f50f6e02543e18033005e00c40c0848113321ecc3d782930b921eac48981b90cfe24744cd89610b4223243dd40f58c22183c3e987b70f9e02543e1854b033e1efc18186cf0e4e27b42eb8016812b02541748515006600bc07a87cf0ade1eac00c810f0a86)))) (q (q (ReplayFast.packedGroup 6 0x8ec04780a30e7223ec1a2886f0786048a096c437108d04ae2e6808510e22464439893d0ba6290c4374109810a21c44d988fd014903fe484805e81c3050c26d40df86c6062a066c5bb053a0b1205dc2010cd902c6166859c814702144d6887080eb09d4117407185de1f7201cc07100ea2114003884f0c22174442384430b9a210c42884411596134c01c870110921bac28a892b0a4101d603a881f1086028c41880b101761ccc42440bb9086028c058883100ea207c038880b007e1454220847d04f20bec1db83cd172e1b32058c83100ea207c421884f0c22173c425801705b6237c42440a385e601d440f8071101611f44978a79121e2124428884f0a96067c0f580850aae175c42540758a3224c4422800712a6213a038c0710906028c03a85c31282028c058883100e2023403a85c30906243c427881f0a2a21242a585e3019e2a62058c071037e01c405180750b86120c4a0407580ea01c2051c99b00e102463b68235053e14bc185849080e30bfc4cb8845000e077a037c0cd08c9019e38087510ebe2a4412340618b7e221202fc16505690166149826880ab01542198a1f0a9a10fc10384d304c212e4145803380f21a5a014c7430e0a1ce447d835c802b103c20c85b6800f001c4a480150a2a018200ac00700b2017c30785d3089e019c49582f3002a16242c5850508b6003c1a7847b13a205cc46a8370802b0bcc2fd860f0066005422d84cd069a144c2008028802b0bcc307860b08f60d3c00a4033878611ac305834f0065019e3a3844f000e175400b898309b1018600385d50c1e174c227805f00b2019c26b8019117e294c175836d034a13642b88511076e290c22085fe80bf286c0034059800e03bc02f80590c1e182a02fc5890b16003c285805e80b30664023c3c305a211ea01dc7111309001e023805905c60034227842f030201bc0388085000e00f44b7806101c2134c1ca833706b217e401d858f016a10aa038c0470302113c217800d0bae005c01e80a90e8e1d4c3aa82770e521c144fb8781101a21641a980ba80df011c0c0844f00b210bc00684b7030e175c01e80a90ea201c437585a300dd01c63a38017008e0034227812d02e101be4c385d7002e12f425d84b705c6114c22a838d016a00ec18b85e10e9623ec357806f0bea0cdc4a68a29113203f44e383bf01f501be2d285ef061e0c4409e80a30256198c32e815d044e088442c8a5501e90166023800d089e016403787510dd600042d18071007a1322038c0470302113c01e872e80df0164023844f007a1cd202cc42f008f003403781870bae011c2d98843002e12c44c14047808e01bc0c385d70a2a00342ed801700b228744d4820502e21d4c19e872914310166023806f030e175c00b8515001a0e3402c80010ce20c043a8874b0dd623ec22c889d0c0a202a02cc00d00b212ec259844f008e01bc0c385d7002e14542ed8a310faa189c00c863f075a26f41e183ed093a0cd4007825900e222743be8843109612c41478af080e312f425d81650ebe1d74375893d130e17742f0868b01fe090c4544059808e01bc0c385d7002e145400685db0f62263c3af875d062e0c74375893d081a17744d482f305760e3402c406f808e110c0378515141901be023806f088601c429b80de80e3003425b85dd0eaa1c143b7800d096e16ba037c00d096e110c37389050dd619cc37f87510bc202442d985ae808f011c042800d096e176c3cf80610bee01bc3aa8705130a0cf4421406f9476003425b85f7067a2122030c75d0ec624f4382898500dd011e006804700c2175c00b889d00e101863178047808e1d7449e85d70151011e2eb8422807b14541748597125a001c2eb803c80371454069401180c2011c0088889003621cc2eb815680370044030885d10d2011c43d848700360532030c0dd01620ba449a8061042a142416940618022011c03080b101960ba449a847d11c6206442e844110f611cc23b817d021227f407d8135099e010c24a4135905a00fc0bb87c103b20e344aa81fe82130d1c168813507ed032e174847d02fe03f420080cb08e604241a382d113c204d62c28212821311f407e80cb08e60554174893511c622644fe800f01f61f041d289ab116e01ac1278148819708541f88a288163011c030885d088220b423e88190022222442780b105e603041db82b0818311cc23b817d002902c6060884e80c302b40c0884f037e0302023c10900c21134008888901621eb442785b30a2a0c0402388690b6a251c06582fd026a1d7c0ac85f4826b213c34e8a150fd2086448f40b190ba042428a8061060220640088869030e0534380894701961bac385883e80c3145457a885d105a110440c803f00c21ca4368875b079e0edc1c6893b143a15c425f4061802221743818761029a02c4030884e8163004444485b502b22272030c70300222174084814d026a1d84376851510d2222409985d7110228c41a280b10b46018444980de829b2b8c4c24135866e042428a801110ba22243d685d7146202c40308893130a28742f78405120622dc09a40b18a2a0ba42e585d702c2127454e82d508de02c449d8065029a285a084c85d08fa085c28a893500ea0ba44278011105a11f4444827905f60edc150875a818300443868888802b00542aa85bc8023174c00b8881021221740e688190022) (q (ReplayFast.packedGroup 6 0x1c6439488fb14b217cc2fc89e30b420d0404841998eda0cc401e85eb0a6e064405586030237046c06541918a2e072a0c3c2290269060629f853d01e9019e25b806682fb05f40bfc171011905f62d285ab013a173403e80ad028e04dc503875d0d22026c291830d092505de2748176811305a42e985cd008e03c42fe8a11008e02244e181ef1302003a044c04705c203bc044808b078625d4289850d08f60b3c07d8285070e25641258aaf00d5011e0cc858901de011a0bbc09d0a72006a0b9c13b103105c629d809c82db110426d4169807a16fc39d85cd127a109441f416783da0f4a017c02f0b3d058614482f881bb27cc06e4131890e12ba002c1310009056e24f800482b3128c0024157894200120aac3e50009051e2e880048287175c002402f804600ba04dc5d1013504f61f3824882770adc046412b85da023207cca27011903c607781ac819f033c3d840e7804204ea06eca4f03c9018601282d680bb16cc02e400d81e20032003c00700c1026e003809a81ab001c57440d3800e0b1a067c0071425032e00386e08193001c50040c1800e291a05cc007148102b600389b68157001c41540a7800e1e5204ec00710fd0256003884c8127001c309408d800e2212042c00710b5012600384848087001c433403d800e20f201cc007102d006e00388788033001c28e401787361daa009c007110a220443d8869159e1b7a006c0c90165001e009800708fa17ec00682f302b624d400b80ad125e24040658039010a030419e876f01b614141e085090eba0204347812b0352070c035809500321764049837d0a690066003801308fa0bcc49780ad0bf62404065808501820f0404089350a12003401c833d002e1dbc3ae868f025606a40e187f50ca1005e003801305e612cc23e8935116a23142fd800d096e1454002888b12020f0428480cb0bae16f401c8017067a2274021875d0afa1a3c3fa812b00910046195833103e1001e00c80ab0032004400d800710c6152c0e98a1b001a060401c8a39002e175c2ee88f9014d006e337801980260bcc00c80070022184404e801b0ade059a00dc019000e00442e680130032001c00885d1000a18440694019803616d400c807d0ba6005c4328147028500660e98013003200442e88567013a02e414180a70ec21ca42ce85cf002d00662f5801b03a6203c3c280130032001421a819f0e021bfc2a585530aa21b3c49e88630d1604fc3ea86bf0446208a00cc1d30bae005c07c88648027023400d8019001a00f42e8861112a6001405580010b4616cc01c82e914a6110406788351046218c407831b007e035439385cf002e004a06ac5a50d361a0434e81b504060aa429b8283062e0372067c4b7130a1c043758a850e5e20e201ec011011a001c41a8b970dfe1a9c14a81d30032003401e80d5085e203c01c84db0caa040c0a9403d811a00440038835003200344e488230b6600e4067803d10c50066046894901ce17340088007106a04f400c800a81cf183c1748a530ba606440a1808d0bb6039a0a6c1f504b9042613f8ab481bb10ec2f4408d88fa02340088ac911ca00e42e68108811b023406e85d30e8e005c4c1801a81bb0034046801b01ba00042d98039030213245cb86cd0882053406781551025033e13d854b019d055623e801b007e16320a6c01b08822e5c39286ff104e131c3ab408d8a2a237c307800d125e24c4174870d0071006e00d8833052a023442980070022053400685d1000a18444a98821000216cc5858a53133a215c283880c803705340468853000e00442e880050c22006c2b3414d811a214c00381438b9a004209ec011000e1982046c47d011a29e417e88210ba6216430785430bf6173441980110e420a9a046c143001a04f4179893508fa056c00888e10a32023442b80cb0a9600e414d833d0e120b620a4c4bb05bd050e006813d0b6600e40c080ca827b20cc09e86110022050c49a837b0072145421788570e6620820a1c833027a18440088b970eba1a9c0d18b0a827b20cc23e88e3126600e417e8402811b023405680008033145400c8748826b0494248412d8baa0012095c0390536087c0d389f1061d04a629582250a5102b605681be82131c3400640e79422001c5304099827e039c0ed408588fa021423383af070a04a204ac4090131024e20483ff0a69021623e868880fb00344434003811e236c14d8093000608b2014c5a709d626ba002c0290b9a21d4002808510e204b4042887100fa173443a808f00020b941ed8855021221b2002c5cd10ea0214438807d011e215404a886d000a211c0008109810a21c407f886f048211045104005810a21c403e8837135a1ce42b088fb0e761a3c2e68875097612f40478293000a0cf402e8655071207cc0cb818b0cbe19e4015c02b00c502560428871135a1ce447d81090b9a21d40428871012a173c12041098b9a21d4042887100fa023c17b816881ff07a429983f713b503f61918312814710fc332407d80fa00a60958875010a21c443989b30e7223ec08e873b127a023c3c4802901fd01f63a7807d0146042443a40a3810a21c42e688ff10e501f603e851f108e0214438808f025607a40f788750146013419588d501fa048e19b8af7068903f616e82e112460da407e8400814704ac2ec407d908e0b7403e8875010a21c44e183f7066e) (ReplayFast.packedGroup 6 0xc940628568808326b439d893d148a25841de836f01ea0a1c3d2829900c2039c3b94025801204bc5a740098012168c04785cd00fa051c25b85cf010e027409b808515e2026c39240098012173403e85cf010e02740a384b7140e1d843948af1010900464b089050d622b343bd81b6801317340e18025002221ac00486f3016a0102004c009028d005e4d687410da21a0c220803f04aa05841c6820703ae080a004c1c300120044435882f006a26b43a1870502c6214439c85610e821b44394879d011e217c220827d130a0a6c26d84b30972050400b8101030d005e42f881b009200fc15740098012020c0124011801200940e18011066205e42e785e51036220c041882f002e2144379804d05ba02d40d584a710bd005e2df87430e0a1d0436887290f3a217c220803f16762a2412983cd071a0ddc2818469035602d40bd8687122e0fb40ee8098801300940e1887d002e0022020c035028d005e02681ab00a62b7a004c1c30012173c0d040098386009419580091316206a004c1c310a221f4004882f135a1ce42b087410da21ca4047885f088200fc1e6825506ee173c441853900a6079c52c8129040d00260a381c3002e070c0208009004901060f9887d0f3a206c2df873b0e821d0c38c87290e0a015442f84411676173c44184dd0a72014c1038077006308f416640258386064c01882f7004900c601881c300e500c602081010386173c441884110a201bc018819280df0a4c3ce808f10d6110c01a89ad017a1cec39c8743164a104c2b0870503fa058c07540318082173c012803100dd01060a381c31036064c0e185cf004a21042df873b120a1c2c435885f088221443a187050e821b444b385170062294427f838d03560f3c3a2810702d900c601285170386217c29b85650ac61bd452d832f0ae203744f987b514d200c44c84025808200940e1887d1082173c44184dd0a721cc42f3882e8083070c420881b0b7e1cec064896713c60102064c1c31082206c2df87430e0a1d04394873b12c221f43ce808f089e03244418a0912d612b402981b3035216ac0e940c98386009407f8192804b070c420885101921cec39c87430ac21c140e68a09004a068443e888302020e344b0896b0a72259c149879d008a055c303885f08820e6407081ca808b079c4b0853913f606cc149808f164a096c22581a4804b070c420887d039a220c064873b12c214e44fd81b312d61d0c4ae8967120a21443ce881b03b621ac13588b1004a1dec0a282970089076e0e1881b108221f40e6888301921cec4b0853913f606cc50484ad12d61d0c38287410e522144149879d089e074e0a3813f811e2c9402a825b089609b40dc813f0d762cec220839e83a30394134404190d61d04368873b120a258443e879d0b72217c020828c839b070c28f8ade83971104149808f14b6081c55882cd037608fc15441c3828e173c25b8a8b0e7a25fa0e0c3f70159008e0478022837f26b439c88fb0ac21cec0808a2b000500ae05780e9032e062c32f86790055000e19e8003113900ce22080328057017432a829b067a00aa0dbc457060a02f416141ad811e15cc1a288bb0612096a0d4c4dd034f125c39c41a583fa03ae07581a38972057c26a40eb8ca6065c075805881cf0a944d7402981ce00a41564181896a060200bc86b10fa110c00b885e804b258401284ad120a137404780d7050e1ac414c806108ae0a943bb419f89ba15140db84f0804b27ac0cf40238bce0002010c0250042008c4748778833f12b407a419988861dea0a6c2c50d62267c2af81f3003104a60a681f9123e0f3419d82bf077501de03b8577025106462a6845c830f09c41898ab1031d060625c819682ff00d4046417d972e08da0bbc57b043901be23f81910a2e1db4037412793da0212068c58b13e500ce25e84bb0be216740c7825f0066044a056c8990d320b52043c08700fa05c42e6808c810f0274043804302e204dc04680ad028e110c04d86ff013f2614042409b828e029c34880d10135021e043817e81230ea427e4087813a17ac0be81770a6e024409b80850a7e14f42208147096e021c1c68127013e02ac0c086cd0eba06942f941818a7a14fc04d8523030d027e0938177003614dc04e817d012204dc29f853d010e0eac1d48147096e0bdc28b8191019e13fc035875d038204e404f8198824f05dc00d8537013a05f404881370a7e14f404383ab071a051c25b8085014e112427183d90346067c05582f70322033c035875f0eba04e41c18691013606041dc8491044e049c0b2419f810a11042f580a7033e069608d8a890071068e1ec84b70d9a1b2c348809b11f6124418585f8833f0f642718449096e11042f983490ebe1d741c1869107721244562812702ca0602043c01b0bd6051c25b8087010a110427e850308d2145c0d580b50156067c01e80b9010a113c05385a3023600e401f8333055a015c34f86c10da22ad20cfc01b09fa145c0558469010a110422780a7131628d401c8081007e0dd411883d1030e1b3437f8ab50f9a09fa0c3c0a70d22061c04d40878bd60c5c195832d0c660cbc01e83ab09fa140c2348517035602d40e882ab0236021c2f94199814e026c1938180812305dc00d8537033200e40ab84b70eda0cc401e809d014e064409b80850156261422087010dfe1c0c37e869d0d22))) (q (q (ReplayFast.packedGroup 6 0xb423f87f101da01b41d580d101ce1ba40558037023207d4010402d811a0c7404284410072058c26d81a3020618d402c819d0416037a014c001010a1104009812d011a008c0b885dd0eaa1c143a98729013a004403582f7007202ac52c81630415009e220898514aa136c22984b9062606241c781b10175008e2e980128043039431a4013800200f401a802101960bdc0468b97063a1bfc01380430046004c01c80b505ce03dc042803708822adc08b4027811a2e5c39286ff0d9a032c17b80ab09d201f4053844f023600e40428027088200fc0ea84c701460422011c0c30bc215a43a885ab0dd62762010c0010172000401a803d00fa023417b809502fa02342b884f303b2025c02e4013852a054a003c34100250006014812d0046008427480010106026414980bd011e00b403980070e761d0439c8743120a1ca436885610e0a1c2c017804508822cec0258033005602fc01f8057010f10cc18f405784a21aec3608165083a015a019c08f052604b4482870b008a012c017896703e600cc25a818b0cf21b1c1fc84db020a041c0de8745032a078a019c08f052601140258b3b163200cc4c6404b95622d2a019c1f3008a02f401985d3013615d40c780b0806713a40c581970d7e043c128818f020a15c410481bc805b00a409680010106008c04c8293004202f40478101008a16fc220873b0e821ce43a189050e521584382802d00de09f40cc816309b6068c0c3402d808a16fc39c85610e821b44394873b025a13a4149808f089e11fc036825901a200ac39e84b30302174c23a84730d7a026c07283b7164a06f41e283cd074607dc29e859e8053038c0008083004602641498021011e00a403980070e821ce439486d111f6158408e80af1456062c0b286c70d260114220864d07f200ac025857109e607640de82c5020a00cc323402981c6008c00081bf0131008e0008083004601cc2df80210e761d043a189050d061b444ae8029025a1c2c0378045069601cc07782f7005603c405f803f0bfa0edc28989ff08f6076407282cf01f603841228917021a06ac14180b5030600b41b440298002008417b80c0804701ac011400180520002035c34b16250006047800101c6008417b872d0ef220c44d6873b0e7224f447d8a2b023a22e402f404b831e044c2ce402f897206144c68044804b05640ad806a802713042fb40118026008404680350036004401280a90ea21a6c34e803d004a021c2d0808d013a0fcc2d2803d09e206cc277838d011a029c06980b50fe200e40428aab016e1e5c1c8804a804b168c2d0808d025a00f428f854b14761d443a9869b0e5206d400a80850a9628ec3a8869b09e21d2c33987530e5222544f686e904c200ba00ac411002a0ed2009c021011a006c01e854b006a04b451d875100261d4c394869b0e96029c07a809d004a25ac3f6844b089206cc0dc8693010a27b43748577051503d6010803d006a147c046801b0a9604b451d8751002617ac042873314761d4c394854b0dd227b413087550e0a0a2c349871f02c61602017c44103220e4401740358042006c01e808d0a9601f413d8b970e661d4435387250eba02ac34d803501fe04dc093403580fa02342a580cb012a2ab44848034801300240bf40eb801205ca073c0090261001e004800681c7002407140e1801204ea06ec0090255035e0048a32819b002407c40c98012185a063c0091421031600487ac8183002406040bf80121d6a05ec0090f31026e00488808127002404940998012213a046c0090119020e004883e80e7002440c406f801221a2029c00911110116004885c8083002443d402b801220b2013c31d052a02fc2b4402180120084013805302d100860138169135a1cec5cb89ad0e7625844b38021004e05a4008844f0056174c00481f3135a1d0c38287390ac21d04394873b12c204b40478a111466220430b84f1034e12b40d985ab027e20642f38045109d00ae4d6873b004e00244b08169105a25ac0e240298e5a05a2013c009004e00a4020806f004e023c4d6873b0e72258438c88fb00ee01cc00481f3135a1ce447d811d0ac21cec347808f01fe213c149802a80ef002443d88810c2e099c2148a07068a099420b82cb02de09ca039c009140901be0138073135a1cec49e8ab3018e28ec4d687430e0a1ce447d873b00de023c3c6810f096e2a7c38481770b1e0dfa039c009096e1cf442e406f8aa22d12030c56111f60cf40fd85f680ab002443d873911f61cec38c808f110210a45038489035901063968026806b0cf402e88db019a037a014c72d1111009e4208839135a1cec39c893d11f6002441f8779011e24240a4811d027a17da008c0090022006c046804302960212012c0d5092d004e19181bb14c500460128011107200240294011802200a402040118012001c39d87990082004c09680108027023c06b896712c2110c01a876b0422009c2a7831914bd0046004808f0082001c39d80d70e7223ec3cc80e3023a004c4278293145602bc0cb8297159e0042009c013008300244a5883e804b00240204013935a1cec5cb8009135a1cec48289610026217407f8024808320d43968868805326b439d890512ce24f4522802912c2008402040298b5200a2029c72d10f5013618984da808326b439d808f01ae0102014c5a709c2137c56680288093) (ReplayFast.packedGroup 6 0x1d5438287530e521d4434d85770aea035400d87ed0f160e340078039010a1e5c220820b0dd22cec01840178006006451d801a802704b4000800300fa04dc0018007003200464c1808480171d4434d826b0109002600080030139001e0008019000605c2000c5d30006000404a807d028612dc3b787630e0a027a000c00300fa024c0018019010a002c0098143096e000402184430e9a00ec38083170dd622bc00840018016005c2ae8009075600040e08069000d002e2e980030286006c03e800b012a00641268a3a803f136c0a084b904e1007600180a68033000c0464001946a000200bc21b000100461aa8000801f10f4000400985ba0002003c08b0b0a0632001c011000e000c00c802b003a04b40378045001e026414d85bf0e861c1439c85610e821ca405e808f0882002402581a309b6058c0a0801704e1007600180190056001c008800f01320a6c22780450b7e1d0c38287390ac21d04368872909d204b405e808f001a1104039804b167600fc0178087004500660008003000e00440968a7f14ae101c1c6801500de110c4d780b514b900560e48000801f00040278047001d00460008003008a01044d6874312ba1ce42b087410e521cec3478961000e004404c829b025a02f40478019005600542d38443089611240c8806f0ba6026c06380cd0192067c0d7801d071a07f4092843d00e600fc05081450aea0b241884015802a1ac200cc003000e01140088099053607cc02089ad0e861c1439c85610e821ca4047844102da012c0af85d30136031c06681e70b3e059411e862a802b174c06b40118002011c4ca800e800f000c0298007018a00441f5805280232bdc029808f068a050c04d4007800e000c0088001009e014c0078af7066e0bd2008c0070006014c000804f011e050c04d8123001f000416e892313860b8407281d901ba0d9407540078006014c05e808f008226cc39d87390d1e23ec2b08909000e0264062829b014a1dbc44e805d0caa03a446d857102ba01e40c586630cf61a34007814d091609b40cd8314801f0a6c031819b045608e402887c4800f000c02989b3000e0154005c02d01fe0062003c00300a626cc39c88fb0e761c644b0808f028601da002c0010a2e01c2001c00b00020014003808f135a1cec39c8743127a15844ae8705000604b45a285e10a6e02241218a7f0642174c2a884b10536068c007801f1486058c42c8829002e2192007ca430f222c240264003935a1cec49e8205168a003c07189ad0e86257439c88fb0e7624f404780030766005400289ad0022050a001c00f000a26b400880e30e7223ec0478101028612c45568002801f001c00289ad0e7624f400080930026086c03482dd14fe003c02d85e1062e0d54148889f080205d4236892280231cec482802711a600a2007c00105ba132c04580f30126004c10d806914fe178418b835505720a440e38111022a264423b4005935a1cec49e8205135a1cec49e85dd0002002c0128005000e26b43a1870512ba1ce42b0873b127a023c04485d30962178418b82430aa2003c0e38a35141e047c22f83b306420a6c08780350966060431e8268801f002c00380250112174c2a889ad0e7624f400285e1048612c400787430e0a257439c85610d1e023c0088503035600cc00683b300420a6c1908243021e00d425a8181059209a448f80e504c602cc0908314806b134c29d8b088067002c0008007001e004428181ab135a1cec49e8005004a02242e985e1048612c43a1870512ba1ce42b0808f01b205ec04083b307da008614d81a30642043c1ba823107820f4401084b30302074423d402185360c8434884910042123409a83070b4e07843244025800a001c4d6800d0e8625741d98028801f00040028007039226b43a1870512ba1ce42b0873b127a13fc04882b3039e071c19480db13160d541d980290ba6134403a85dd000e174c04784b10bc2090c00080db027201ec1e1810b001e1ff412c826f0502076431a891f02d6008425a805e8043095c2694005800e26b439c808f168a000409680e30a6e050c0028021038e28d41d5878f100226fc03084b08043000429b80110a06073c010802508d10086000808102f605541184005800204b404981c909fe024415981c70102001400981590166119423784d0802b033c4848148800f00842e980150032001c016c00105ba059c0998923015a03ec2c287b4802b174c07f8007935a1ce42b088fb0286023c0718015000e19540018479057900a64ad808f00ce038a013c785057a21aa011c057079900863a38b44802300041d583a909f2004200ac77d0579004e00082dd00ca0ca40a886a50521000e39c856111f6000c39d401181021e3a006c00105e211fc03f400b85460006009812d000200f4053808d004605c414a85dd0ea21d54375869d0e0a002c021808516ca110c4ec80490882261452a802709b612e407e82a8801700040468013025a008c0b885dd0eaa1c143a987290ea21b3c04e8011007a021422080d30042002c05a85a313da1ba400a85710aee08f40068039130a082c25c83030c550036042812d08fe1fc4076806d071a0eac1d480d101ce02ac0a781f9001a0f241db87c8804300040088029012a004c096808d004605c404285dd0eaa1c143a987290ea2285434e803d052a0274069800b016a)) (q (ReplayFast.packedGroup 2 0xc0428983001215d42bb800b0006000400280ab0006002400c80130086290c3aa87050ea21bac0428441130a082c00f83ee8017000c0048013003215dc2ba808500020054055800d041600e2000c0070032000c008800100060064004800f0086006c00580a8801f000400180090032001c009801d002e) (ReplayFast.packedGroup 0 0x70032))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h32 h44 h46 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4012,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z976 u28 28) u52 52),(R u70 Z1941 70),(R u125 Z3241 125)⟩,⟨⟨(R u71 Z308 71),Z4160,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,(R u107 Z2259 107),Z3510⟩,⟨Z527,Z1421,(R (R Z2591 u113 113) u122 122),Z3760⟩,⟨Z735,(R u1 Z1659 1),(R Z2832 u51 51),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4036 u100 100),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u29 Z1006 29),Z1979,Z3327⟩,⟨(R u1 Z370 1),(R u57 (R u29 Z1235 29) 57),Z2361,Z3569⟩,⟨Z580,(R u29 Z1491 29),Z2706,Z3823⟩,⟨(R u1 Z811 1),Z1716,(R u57 Z2920 57),Z3939⟩⟩,⟨⟨⟨Z162,Z4062,Z162,Z162⟩,(R u6 Z1073 6),(R u56 (R u48 Z2028 48) 56),Z3382⟩,⟨Z434,(R Z1321 u122 122),Z2398,Z3641⟩,⟨(R u6 Z644 6),(R u29 Z1550 29),Z2758,Z3862⟩,⟨Z875,(R u115 (R u107 Z1786 107) 115),Z3095,Z3962⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4114,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1120 7),Z2161,Z3445⟩,⟨Z472,Z1404,(R u57 Z2497 57),Z3684⟩,⟨(R u7 Z694 7),(R u96 Z1623 96),Z2788,Z3884⟩,⟨Z909,Z1879,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R u70 Z1951 70),(R u125 Z3253 125)⟩,⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u56 Z1176 56),Z2287,Z3519⟩,⟨(R (R Z550 u28 28) u44 44),(R u29 Z1439 29),(R u115 Z2630 115),Z3767⟩,⟨(R Z760 u32 32),(R u65 Z1679 65),(R u115 Z2849 115),Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4043,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u29 Z1022 29),(R u71 Z2002 71),Z3335⟩,⟨(R u1 Z383 1),(R (R Z1291 u28 28) u58 58),(R Z2376 u112 112),Z3575⟩,⟨(R u29 Z599 29),(R u96 Z1519 96),(R Z2721 u61 61),Z3829⟩,⟨(R (R Z840 u89 89) u113 113),Z1727,(R u57 Z2927 57),Z3944⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4070,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1089 70),(R u57 Z2081 57),Z3388⟩,⟨Z448,(R Z1346 u28 28),(R u107 Z2421 107),Z3651⟩,⟨(R u70 Z661 70),(R u96 Z1566 96),Z2762,Z3868⟩,⟨Z882,(R Z1822 u52 52),(R (R Z3101 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4121,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R (R Z2168 u105 105) u122 122),Z3469⟩,⟨Z480,(R u96 Z1408 96),Z2541,Z3708⟩,⟨(R u7 Z701 7),(R u96 Z1634 96),(R Z2801 u120 120),Z3898⟩,⟨(R u115 Z933 115),(R Z1901 u69 69),(R Z3210 u122 122),(R Z3992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R u7 Z1967 7),(R u96 Z3303 96)⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1212 u120 120),(R (R Z2300 u46 46) u61 61),Z3534⟩,⟨Z554,(R (R u29 Z1451 29) u61 61),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3780⟩,⟨(R Z787 u112 112),Z1696,(R u56 Z2863 56),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1054 u69 69) u93 93),Z2011,Z3351⟩,⟨(R u65 Z405 65),(R (R Z1295 u28 28) u58 58),(R Z2381 u112 112),Z3591⟩,⟨Z613,Z1525,(R u125 Z2728 125),Z3835⟩,⟨Z850,(R Z1743 u100 100),(R u57 Z3003 57),Z3948⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4076,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),Z2126,Z3415⟩,⟨Z454,Z1365,(R u48 Z2444 48),Z3656⟩,⟨(R u70 Z670 70),Z1578,(R u56 Z2767 56),Z3876⟩,⟨Z892,Z1852,(R u125 (R u121 Z3137 121) 125),Z3976⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4137,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u107 Z2214 107),Z3479⟩,⟨(R u107 Z504 107),(R u96 Z1413 96),(R (R Z2563 u52 52) u58 58),Z3715⟩,⟨(R u71 Z714 71),(R u96 Z1638 96),Z2806,Z3903⟩,⟨Z945,(R u6 Z1912 6),Z3231,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,(R u7 Z1974 7),Z3319⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1226 57),(R u125 Z2310 125),Z3563⟩,⟨Z575,(R u29 Z1486 29),(R u115 Z2682 115),Z3803⟩,⟨(R u1 Z802 1),Z1705,(R u56 (R Z2882 u52 52) 56),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1065 6),(R u56 (R u48 Z2019 48) 56),Z3375⟩,⟨Z425,(R (R Z1317 u89 89) u122 122),(R u48 Z2386 48),Z3625⟩,⟨Z633,(R u29 Z1545 29),(R u56 Z2754 56),Z3858⟩,⟨Z860,Z1747,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4108 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1110,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3437⟩,⟨Z463,(R Z1373 u123 123),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3663⟩,⟨(R u70 Z677 70),(R u96 Z1617 96),Z2784,Z3880⟩,⟨Z898,Z1869,(R u125 (R Z3155 u93 93) 125),Z3980⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4150,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R (R u107 Z2221 107) u123 123),Z3501⟩,⟨(R u107 Z513 107),Z1417,Z2583,Z3754⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),(R u56 Z2814 56),Z3907⟩,⟨Z963,(R u6 Z1924 6),(R (R Z3235 u61 61) u64 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z977 u28 28) u52 52),(R u70 Z1944 70),Z3245⟩,⟨⟨(R u71 Z309 71),Z4161,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,Z2265,Z3512⟩,⟨Z528,(R u29 Z1430 29),(R (R Z2592 u113 113) u122 122),Z3761⟩,⟨Z739,Z1661,(R u115 Z2843 115),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4037,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u29 Z1009 29),(R u71 Z1997 71),Z3328⟩,⟨(R u1 Z373 1),Z1269,Z2362,Z3570⟩,⟨Z584,Z1499,Z2710,Z3826⟩,⟨Z814,Z1718,(R u57 Z2921 57),Z3940⟩⟩,⟨⟨⟨Z163,(R Z4065 u100 100),Z163,Z163⟩,(R u6 Z1077 6),(R u57 Z2070 57),Z3384⟩,⟨Z437,Z1322,(R Z2408 u43 43),Z3642⟩,⟨(R u6 Z647 6),Z1552,Z2759,Z3863⟩,⟨Z876,(R u115 (R u107 Z1789 107) 115),Z3096,Z3965⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4116,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1122 7),(R (R Z2164 u105 105) u122 122),Z3446⟩,⟨Z473,Z1405,(R u57 Z2505 57),Z3697⟩,⟨(R u7 Z695 7),(R u96 Z1626 96),Z2796,Z3885⟩,⟨(R Z921 u51 51),Z1881,(R (R (R Z3183 u46 46) u58 58) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,Z1952,(R Z3262 u123 123)⟩,⟨(R u71 Z313 71),(R Z1184 u32 32),Z2289,Z3522⟩,⟨(R (R Z551 u28 28) u44 44),(R u29 Z1442 29),(R u115 Z2639 115),Z3775⟩,⟨(R u96 Z768 96),(R (R Z1687 u105 105) u113 113),(R u115 Z2850 115),Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4045,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),(R u71 Z2003 71),Z3337⟩,⟨Z391,(R (R Z1292 u28 28) u58 58),(R Z2377 u112 112),Z3577⟩,⟨(R Z602 u5 5),(R u96 Z1520 96),(R Z2722 u61 61),Z3830⟩,⟨Z845,Z1736,(R u57 Z2928 57),Z3945⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4072,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u57 Z2083 57),Z3390⟩,⟨Z450,Z1348,(R u107 Z2425 107),Z3652⟩,⟨(R u70 Z664 70),(R u96 Z1567 96),(R u56 Z2764 56),Z3873⟩,⟨Z884,(R (R Z1823 u44 44) u52 52),(R (R Z3102 u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4122,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R u107 Z2201 107),Z3470⟩,⟨(R Z496 u43 43),Z1410,Z2551,Z3710⟩,⟨(R u7 Z703 7),(R u96 Z1635 96),(R Z2802 u120 120),Z3900⟩,⟨(R u115 Z937 115),(R Z1902 u69 69),Z3211,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,(R u7 Z1968 7),(R (R Z3311 u112 112) u120 120)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1220 57),(R Z2302 u61 61),Z3545⟩,⟨Z556,(R (R u29 Z1453 29) u61 61),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3782⟩,⟨Z792,Z1698,(R u56 Z2869 56),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4051 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1055 u69 69) u93 93),(R u48 Z2013 48),Z3352⟩,⟨(R (R Z417 u89 89) u105 105),Z1309,Z2382,Z3596⟩,⟨Z619,Z1526,(R u125 Z2735 125),Z3837⟩,⟨Z854,Z1744,(R u57 Z3012 57),Z3949⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4102 u100 100),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3424⟩,⟨Z457,(R (R Z1370 u89 89) u123 123),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3658⟩,⟨(R u70 Z673 70),Z1579,(R u56 Z2768 56),Z3877⟩,⟨Z894,Z1858,(R u125 (R u121 Z3142 121) 125),Z3977⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4138,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1146 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3483⟩,⟨Z506,(R u96 Z1414 96),(R (R Z2565 u52 52) u58 58),Z3733⟩,⟨(R u71 Z717 71),(R u96 Z1639 96),(R u56 Z2808 56),Z3904⟩,⟨Z951,(R u6 Z1915 6),(R (R Z3232 u61 61) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,(R u7 Z1976 7),Z3320⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 (R u29 Z1229 29) 57),(R u125 Z2312 125),Z3564⟩,⟨Z577,(R u29 Z1487 29),Z2688,Z3805⟩,⟨(R u1 Z804 1),Z1707,(R (R u56 Z2883 56) u64 64),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u48 Z2022 48),Z3376⟩,⟨Z428,(R (R Z1318 u89 89) u122 122),(R u48 Z2390 48),Z3632⟩,⟨(R u6 Z635 6),(R u29 Z1546 29),(R u56 Z2755 56),Z3859⟩,⟨Z863,(R (R Z1772 u43 43) u51 51),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4110 u100 100),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1113 7),Z2154,Z3439⟩,⟨Z466,(R (R Z1374 u89 89) u123 123),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3666⟩,⟨(R u70 Z679 70),(R u96 Z1619 96),Z2785,Z3881⟩,⟨Z899,(R Z1874 u5 5),Z3158,Z3981⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4151,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3505⟩,⟨(R u107 Z516 107),(R u96 Z1418 96),Z2586,Z3756⟩,⟨(R u71 Z729 71),(R u1 Z1649 1),(R u56 Z2815 56),Z3908⟩,⟨(R Z972 u28 28),(R Z1926 u46 46),(R Z3237 u61 61),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4014,(R u1 Z16 1),(R u1 Z16 1)⟩,Z978,(R u70 Z1949 70),(R u125 Z3251 125)⟩,⟨⟨(R u71 Z310 71),Z4165,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1164,(R (R Z2275 u100 100) u112 112),Z3514⟩,⟨Z532,(R u29 Z1431 29),(R u115 Z2626 115),Z3762⟩,⟨(R u48 Z746 48),(R u65 Z1670 65),(R u115 Z2844 115),Z3917⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4039,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u29 Z1013 29),(R u71 Z1999 71),Z3331⟩,⟨(R u1 Z377 1),Z1277,Z2372,Z3572⟩,⟨(R u29 Z590 29),Z1500,Z2712,Z3827⟩,⟨(R u65 Z821 65),Z1724,(R u57 Z2922 57),Z3942⟩⟩,⟨⟨⟨Z164,Z4066,Z164,Z164⟩,Z1079,(R u57 Z2072 57),Z3385⟩,⟨Z440,(R Z1344 u28 28),(R u107 Z2419 107),Z3644⟩,⟨(R u6 Z650 6),Z1553,Z2760,Z3864⟩,⟨Z878,(R (R Z1820 u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z3966⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4118,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R (R Z2166 u105 105) u122 122),Z3456⟩,⟨Z474,(R u96 Z1406 96),(R u57 Z2506 57),Z3701⟩,⟨(R u7 Z697 7),(R u96 Z1628 96),Z2797,Z3886⟩,⟨(R u115 Z928 115),Z1883,(R u125 Z3186 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,Z1958,(R u96 Z3294 96)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1194 96),(R (R Z2297 u46 46) u61 61),Z3524⟩,⟨(R (R Z552 u28 28) u44 44),(R u29 Z1445 29),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3776⟩,⟨(R u96 Z771 96),Z1693,(R Z2856 u120 120),Z3925⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4046,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1051 u69 69) u93 93),(R u71 Z2004 71),Z3339⟩,⟨(R u65 Z396 65),(R (R Z1293 u28 28) u58 58),(R Z2378 u112 112),Z3578⟩,⟨Z607,(R u96 Z1522 96),(R Z2724 u61 61),Z3832⟩,⟨Z847,(R Z1741 u100 100),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3946⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4074,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R Z2086 u43 43),Z3403⟩,⟨Z451,Z1354,(R u107 Z2427 107),Z3653⟩,⟨(R u70 Z667 70),(R u96 Z1569 96),(R u56 Z2765 56),Z3874⟩,⟨Z886,(R (R Z1824 u44 44) u52 52),(R u125 (R u121 Z3132 121) 125),Z3974⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4133,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),(R u107 Z2203 107),Z3472⟩,⟨(R Z500 u43 43),Z1411,Z2560,Z3712⟩,⟨(R u7 Z704 7),(R u96 Z1636 96),(R Z2803 u120 120),Z3901⟩,⟨(R u115 Z939 115),Z1905,Z3228,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,(R u7 Z1971 7),Z3317⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 (R u29 Z1223 29) 57),Z2304,Z3546⟩,⟨Z566,(R (R u29 Z1454 29) u61 61),(R u115 Z2675 115),Z3783⟩,⟨(R u1 Z795 1),Z1701,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,(R u48 Z2016 48),Z3372⟩,⟨Z421,Z1312,(R u48 Z2384 48),Z3613⟩,⟨(R (R Z627 u69 69) u93 93),(R Z1532 u93 93),(R Z2749 u113 113),Z3840⟩,⟨Z856,(R Z1745 u100 100),Z3052,Z3950⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4104 u100 100),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3425⟩,⟨Z459,(R (R Z1371 u89 89) u123 123),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3660⟩,⟨(R u70 Z674 70),(R Z1586 u93 93),Z2770,Z3878⟩,⟨Z896,Z1860,(R u125 (R u121 Z3143 121) 125),Z3978⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4139,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1148 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3488⟩,⟨(R u107 Z507 107),Z1415,(R (R Z2567 u52 52) u58 58),Z3735⟩,⟨(R u71 Z720 71),Z1640,(R u56 Z2809 56),Z3905⟩,⟨Z952,(R u6 Z1918 6),(R (R Z3233 u61 61) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,Z1003,(R u7 Z1977 7),Z3321⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1231 57),(R Z2324 u105 105),Z3566⟩,⟨Z578,(R u29 Z1488 29),(R (R Z2699 u100 100) u120 120),Z3806⟩,⟨(R u1 Z806 1),Z1710,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u56 Z2023 56),Z3378⟩,⟨Z431,(R (R Z1319 u89 89) u122 122),(R u48 Z2392 48),Z3633⟩,⟨(R u6 Z638 6),(R u29 Z1547 29),(R u56 Z2756 56),Z3860⟩,⟨Z866,(R u107 Z1783 107),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3958⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4111 u100 100),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1116 7),Z2156,Z3441⟩,⟨Z468,(R u96 Z1402 96),(R u57 Z2493 57),Z3670⟩,⟨Z682,(R u96 Z1620 96),Z2786,Z3882⟩,⟨Z900,(R Z1875 u5 5),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4152,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),(R u107 Z2252 107),Z3508⟩,⟨(R u107 Z519 107),(R u96 Z1419 96),(R (R Z2588 u113 113) u122 122),Z3758⟩,⟨(R u71 Z730 71),(R u1 Z1650 1),Z2820,Z3909⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1938 70),(R u125 Z3239 125),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,(R u70 Z1950 70),(R u125 Z3252 125)⟩,⟨⟨(R u71 Z311 71),Z4166,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u56 Z1170 56),Z2276,Z3515⟩,⟨Z538,(R u29 Z1436 29),(R u115 Z2627 115),Z3763⟩,⟨(R u48 Z752 48),(R u65 Z1673 65),(R u115 Z2845 115),Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4041,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u29 Z1019 29),(R u71 Z2000 71),Z3333⟩,⟨(R u1 Z379 1),Z1286,Z2374,Z3574⟩,⟨(R u29 Z596 29),(R u96 Z1518 96),Z2713,Z3828⟩,⟨(R u65 Z824 65),Z1725,(R u57 Z2926 57),Z3943⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4068,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1086 70),(R u57 Z2074 57),Z3386⟩,⟨Z443,(R Z1345 u28 28),(R u107 Z2420 107),Z3645⟩,⟨(R Z656 u46 46),(R u96 Z1565 96),Z2761,Z3866⟩,⟨Z880,(R Z1821 u44 44),(R (R Z3100 u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4120,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R (R Z2167 u105 105) u122 122),Z3458⟩,⟨Z477,(R u96 Z1407 96),(R Z2511 u51 51),Z3707⟩,⟨(R u7 Z700 7),(R u96 Z1633 96),(R Z2800 u120 120),Z3897⟩,⟨(R u115 Z931 115),Z1889,(R u125 Z3193 125),(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,(R u7 Z1962 7),(R u96 Z3297 96)⟩,⟨Z315,(R u96 Z1200 96),(R (R Z2299 u46 46) u61 61),Z3531⟩,⟨(R (R Z553 u28 28) u44 44),(R (R u29 Z1450 29) u61 61),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3778⟩,⟨(R u96 Z777 96),Z1695,(R u56 Z2862 56),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4047,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1053 u69 69),Z2005,Z3341⟩,⟨(R u65 Z399 65),(R Z1294 u58 58),(R Z2379 u112 112),Z3589⟩,⟨Z610,(R u96 Z1523 96),(R Z2726 u61 61),Z3833⟩,⟨Z849,(R Z1742 u100 100),(R u57 Z3000 57),Z3947⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4075,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z2117,Z3412⟩,⟨Z453,Z1356,(R Z2432 u112 112),Z3654⟩,⟨(R u70 Z668 70),(R u96 Z1570 96),(R u56 Z2766 56),Z3875⟩,⟨Z889,(R (R Z1825 u44 44) u52 52),(R u125 (R u121 Z3136 121) 125),Z3975⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4135,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u107 Z2205 107),Z3477⟩,⟨Z503,(R u96 Z1412 96),(R (R Z2562 u52 52) u58 58),Z3713⟩,⟨(R u7 Z706 7),(R u96 Z1637 96),(R Z2805 u120 120),Z3902⟩,⟨(R u115 Z942 115),(R u6 Z1909 6),Z3230,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,(R u7 Z1973 7),Z3318⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1225 57),(R u125 Z2305 125),Z3550⟩,⟨Z574,Z1481,(R u115 Z2677 115),Z3801⟩,⟨(R u1 Z798 1),Z1704,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),(R u56 Z2017 56),Z3373⟩,⟨Z424,(R Z1316 u89 89),(R u48 Z2385 48),Z3620⟩,⟨(R (R Z630 u69 69) u93 93),Z1534,Z2753,Z3854⟩,⟨Z858,Z1746,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4106 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨Z460,(R (R Z1372 u89 89) u123 123),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3661⟩,⟨(R u70 Z676 70),(R u96 Z1614 96),Z2771,Z3879⟩,⟨Z897,Z1866,(R u125 (R u121 Z3148 121) 125),Z3979⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4148,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3498⟩,⟨(R u107 Z510 107),Z1416,Z2579,Z3737⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),(R u56 Z2810 56),Z3906⟩,⟨Z957,(R u6 Z1921 6),(R (R Z3234 u61 61) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4033,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,(R u7 Z1978 7),Z3323⟩,⟨Z368,(R u57 (R u29 Z1234 29) 57),Z2360,Z3568⟩,⟨Z579,(R u29 Z1490 29),Z2700,Z3818⟩,⟨(R u1 Z808 1),Z1715,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3938⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,(R u6 Z1071 6),(R u56 (R u48 Z2025 48) 56),Z3380⟩,⟨Z433,(R (R Z1320 u89 89) u122 122),Z2396,Z3635⟩,⟨(R u6 Z641 6),(R u29 Z1549 29),(R u56 Z2757 56),Z3861⟩,⟨Z873,(R u115 Z1784 115),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3961⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4112 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1118 7),Z2158,Z3443⟩,⟨Z469,Z1403,(R u57 Z2496 57),Z3675⟩,⟨(R u7 Z691 7),(R u96 Z1622 96),Z2787,Z3883⟩,⟨Z903,(R Z1878 u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3983⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4159,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R u107 Z2253 107),Z3509⟩,⟨Z521,(R u96 Z1420 96),(R (R Z2589 u113 113) u122 122),Z3759⟩,⟨(R u71 Z732 71),(R u1 Z1655 1),Z2821,Z3910⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1940 70),(R u125 Z3240 125),Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
