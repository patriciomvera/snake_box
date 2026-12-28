import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 175926021685296) (lf 1603340847750594596) (lf 3342701)) (node (lf 7969822190145161576584) (lf 8560262138234951729288) (lf 139104127639781) (lf 128656283091016)) (node (lf 1368103) (lf 14832836757) (lf 208915598770268) (lf 1368103)) (node (lf 3959840787) (lf 8389369933) (lf 3195163) (lf 3959840787))) (node (node (lf 1695903) (lf 1017924579749298371) (lf 1612349146650951718) (lf 3187075)) (node (lf 2214830107) (lf 1053962173398221003) (lf 69826438324303) (lf 136354072559706)) (node (lf 10994736874783114616866) (lf 122609976533143) (lf 141304358953183) (lf 10994736874783114616866)) (node (lf 16644513972) (lf 8523604055) (lf 3424567) (lf 16644513972))) (node (node (lf 10268876947) (lf 56630687899719) (lf 1117020816129425608) (lf 102264782405656)) (node (lf 6375612447) (lf 15906480325) (lf 1144045712428351662) (lf 138554169589866)) (node (lf 4094042157) (lf 8120901657) (lf 3162371) (lf 4094042157)) (node (lf 33539064504365) (lf 1144036915261587614) (lf 3457353) (lf 33539064504365))) (node (node (lf 118208171532435) (lf 1035945575462789314) (lf 131407411962059) (lf 128654940913716)) (node (lf 2214830105) (lf 16040714439) (lf 25233924184) (lf 2214830105)) (node (lf 11745452199) (lf 12765570287955625000986) (lf 3293453) (lf 11745452199)) (node (lf 1040447) (lf 6913024067) (lf 3440993) (lf 1040447)))) (node (node (node (lf 13020446866) (lf 4765294659) (lf 128108474425541) (lf 3482023)) (node (lf 50031738707987) (lf 58829979623499) (lf 139104127639725) (lf 139651399532616)) (node (lf 843815) (lf 14765719700) (lf 1711436585126035516) (lf 843815)) (node (lf 1387137825643986964) (lf 14832853149) (lf 3457321) (lf 1387137825643986964))) (node (node (lf 1543675923) (lf 13490495683) (lf 135805324288167) (lf 3416479)) (node (lf 6241394717) (lf 6241787981) (lf 13503584176538181550126) (lf 128658162139236)) (node (lf 129204227498147) (lf 1108007568621101206) (lf 140204310388927) (lf 129204227498147)) (node (lf 11584834534455804051498) (lf 52232909938767) (lf 3359035) (lf 11584834534455804051498))) (node (node (lf 12147957909) (lf 12027736546106405347394) (lf 136355080093896) (lf 126454038577176)) (node (lf 6375858207) (lf 7449747535) (lf 203416228479026) (lf 2080894)) (node (lf 15906218155) (lf 136903762043081) (lf 3227907) (lf 15906218155)) (node (lf 68723570860061) (lf 6376071201) (lf 3359063) (lf 68723570860061))) (node (node (lf 1253401) (lf 44535120453641) (lf 1071986469458690218) (lf 139650057355316)) (node (lf 10805821592) (lf 5436465229) (lf 141303956299961) (lf 10805821592)) (node (lf 16040452263) (lf 122610379350171) (lf 3244303) (lf 16040452263)) (node (lf 69823216705583) (lf 15504023779) (lf 3391845) (lf 69823216705583)))) (node (node (node (lf 147339658756124) (lf 6644392003) (lf 127558718603460) (lf 3252619)) (node (lf 102814874558611) (lf 129206509478091) (lf 1135037413930598572) (lf 128657222615126)) (node (lf 11678310562) (lf 1761367) (lf 17181941980) (lf 11678310562)) (node (lf 1482900) (lf 16980353181) (lf 3309867) (lf 1482900))) (node (node (lf 10134659219) (lf 15369576645) (lf 8781695141208057757862) (lf 3539325)) (node (lf 10537361557) (lf 14027432139) (lf 140203773485263) (lf 139653278580836)) (node (lf 129205167055019) (lf 5973401673) (lf 1153061708850118846) (lf 129205167055019)) (node (lf 12752216218) (lf 140202699612375) (lf 3375425) (lf 12752216218))) (node (node (lf 1677910035) (lf 118211393167559) (lf 61030211084331) (lf 138548666662936)) (node (lf 12819095707) (lf 7449731143) (lf 16712130791) (lf 12819095707)) (node (lf 3288719399) (lf 14564270233) (lf 3449251) (lf 3288719399)) (node (lf 8389107757) (lf 1585318751787155488) (lf 3490135) (lf 8389107757))) (node (node (lf 10330573015638421438472) (lf 128106595147973) (lf 1941613) (lf 128655343566906)) (node (lf 15235113123) (lf 14027440332) (lf 141303956054201) (lf 15235113123)) (node (lf 1450158) (lf 122060556427418) (lf 3227925) (lf 1450158)) (node (lf 105015844126878) (lf 15772475619) (lf 3359079) (lf 105015844126878)))) (node (node (node (lf 13691617436) (lf 15235326147) (lf 56631493189671) (lf 3449251)) (node (lf 120409073868947) (lf 129207314800843) (lf 1957999) (lf 139652339056726)) (node (lf 162730271342600) (lf 12617969311018801217558) (lf 210015244632158) (lf 162730271342600)) (node (lf 170428463366166) (lf 6376087631) (lf 3473717) (lf 170428463366166))) (node (node (lf 1220629) (lf 47833655337027) (lf 136904835916005) (lf 3441023)) (node (lf 1302559) (lf 14027432133) (lf 1144045712696983758) (lf 138553901154406)) (node (lf 1053944579064430763) (lf 48934106505241) (lf 141304359002361) (lf 1053944579064430763)) (node (lf 4094124085) (lf 140202699579599) (lf 3547567) (lf 4094124085))) (node (node (lf 5838659603) (lf 127008023044291) (lf 13355929156955920744490) (lf 117659824472116)) (node (lf 14966841503) (lf 13893198023) (lf 16577781975) (lf 14966841503)) (node (lf 7449468967) (lf 1794139) (lf 3178765) (lf 7449468967)) (node (lf 516155) (lf 7181475939) (lf 3490139) (lf 516155))) (node (node (lf 119309428007061) (lf 128106595131529) (lf 68726792478797) (lf 139650460008506)) (node (lf 3557138469) (lf 5839151123) (lf 1153058410315055288) (lf 3557138469)) (node (lf 483379) (lf 1810525) (lf 3424537) (lf 483379)) (node (lf 139650795946142) (lf 15772442787) (lf 3506535) (lf 139650795946142))))) (node (node (node (node (lf 1335443) (lf 175926021685280) (lf 1603336999258325028) (lf 3244399)) (node (lf 7969822190145161560200) (lf 8560262142083443769480) (lf 130307900350669) (lf 1638472)) (node (lf 319523) (lf 14564237461) (lf 208915598770236) (lf 319523)) (node (lf 1482805) (lf 8389369885) (lf 3244315) (lf 1482805))) (node (node (lf 1695919) (lf 1613893) (lf 131407277777123) (lf 3219847)) (node (lf 1946378261) (lf 5436448843) (lf 69826438324271) (lf 138553095848026)) (node (lf 102816082665643) (lf 135804653068439) (lf 141304358953151) (lf 102816082665643)) (node (lf 16644513944) (lf 6376054815) (lf 3473719) (lf 16644513944))) (node (node (lf 10537312403) (lf 56630687883331) (lf 136355080093924) (lf 109961363914776)) (node (lf 2080595991) (lf 15906611405) (lf 811091) (lf 139653681234026)) (node (lf 7315267629) (lf 14564384969) (lf 3187075) (lf 7315267629)) (node (lf 33539064504349) (lf 6376104025) (lf 3162443) (lf 33539064504349))) (node (node (lf 86871620378770) (lf 1035945575865450695) (lf 131407411962027) (lf 1474612)) (node (lf 270365) (lf 16040845519) (lf 25233924184) (lf 270365)) (node (lf 12819226795) (lf 12765561280206010400794) (lf 3326221) (lf 12819226795)) (node (lf 4228341807) (lf 6913024035) (lf 3490145) (lf 4228341807)))) (node (node (node (lf 4899151881) (lf 5033730115) (lf 130307497681093) (lf 3359091)) (node (lf 10404224882845128286226) (lf 58829979639883) (lf 139104127590605) (lf 119861129461846)) (node (lf 6912532515) (lf 14497120404) (lf 141304224653533) (lf 6912532515)) (node (lf 1507509) (lf 139103053766861) (lf 3522857) (lf 1507509))) (node (node (lf 1812111379) (lf 13758931139) (lf 131407143297191) (lf 3441021)) (node (lf 6241361941) (lf 7315529805) (lf 140203773485287) (lf 1867876)) (node (lf 129205167038635) (lf 1108004270018969750) (lf 140204310257855) (lf 129205167038635)) (node (lf 11584834534455804051482) (lf 69825364451415) (lf 3391803) (lf 11584834534455804051482))) (node (node (lf 12147990677) (lf 113812943986883) (lf 136355080077512) (lf 128653061865496)) (node (lf 10805829783) (lf 5302214727) (lf 2023651) (lf 138555109113976)) (node (lf 129754184655018) (lf 119311441666201) (lf 3260675) (lf 129754184655018)) (node (lf 4094074925) (lf 1585318752055656528) (lf 3408215) (lf 4094074925))) (node (node (lf 18143619768341) (lf 12101460473106039095364) (lf 1071986469458493610) (lf 117660227125306)) (node (lf 2885984291) (lf 5436465225) (lf 136905775456441) (lf 2885984291)) (node (lf 16040583343) (lf 121510733373595) (lf 3260687) (lf 16040583343)) (node (lf 8523341855) (lf 15772459235) (lf 3424613) (lf 8523341855)))) (node (node (node (lf 1417373) (lf 97322144410151951708749891) (lf 129757741859012) (lf 3375481)) (node (lf 120409073885339) (lf 120410282221763) (lf 1067481769849749676) (lf 1753174)) (node (lf 15436464295) (lf 47834326425623) (lf 16980476124) (lf 15436464295)) (node (lf 170428463464486) (lf 1135028616763637916) (lf 3375413) (lf 170428463464486))) (node (node (lf 10403094675) (lf 15369609413) (lf 9076843046387410583718) (lf 3359103)) (node (lf 14832345243) (lf 13758980293) (lf 140203773485231) (lf 128658296356966)) (node (lf 129205167022243) (lf 8120901719) (lf 1153061708849987774) (lf 129205167022243)) (node (lf 104466155389082) (lf 122610245099679) (lf 3408193) (lf 104466155389082))) (node (node (lf 2080579607) (lf 127007486189767) (lf 59930565173291) (lf 139648178307096)) (node (lf 14966579355) (lf 7449862223) (lf 16712130775) (lf 14966579355)) (node (lf 7449485359) (lf 16711884953) (lf 3482023) (lf 7449485359)) (node (lf 8389107741) (lf 1585317652275527712) (lf 3539287) (lf 8389107741))) (node (node (lf 84122774184073) (lf 128107668906183) (lf 68726792478821) (lf 1523770)) (node (lf 124256223805603) (lf 14027423944) (lf 136904835801273) (lf 124256223805603)) (node (lf 434227) (lf 999920078253801626) (lf 3277077) (lf 434227)) (node (lf 139650796044462) (lf 15504007363) (lf 3408231) (lf 139650796044462)))) (node (node (node (lf 385055) (lf 13624729795) (lf 1612349146651181126) (lf 3473785)) (node (lf 837756402579759250) (lf 129207314768067) (lf 69826438324327) (lf 125358956118106)) (node (lf 162730942447624) (lf 12617996333166656798742) (lf 210015244632126) (lf 162730942447624)) (node (lf 1396149972701069334) (lf 8523604059) (lf 3522869) (lf 1396149972701069334))) (node (node (lf 29138736029715) (lf 56629748359235) (lf 128108608659657) (lf 3506559)) (node (lf 2214846491) (lf 14832771277) (lf 1144045712696983726) (lf 139653412798566)) (node (lf 1417261) (lf 66526426882073) (lf 17249059068) (lf 1417261)) (node (lf 4094124077) (lf 140202699579551) (lf 3391811) (lf 4094124077))) (node (node (lf 5838725143) (lf 127008023109831) (lf 131407546245323) (lf 119858847760436)) (node (lf 1318945) (lf 14966972619) (lf 25233924184) (lf 1318945)) (node (lf 11879702695) (lf 52233044189267) (lf 3195149) (lf 11879702695)) (node (lf 8523341883) (lf 6778806339) (lf 3318163) (lf 8523341883))) (node (node (lf 6789122479188201341064) (lf 8560262142083443769540) (lf 68726792478765) (lf 117661166649416)) (node (lf 6778363941) (lf 6107586627) (lf 1121531562716496056) (lf 6778363941)) (node (lf 417827) (lf 6241869901) (lf 3490073) (lf 417827)) (node (lf 1144019321196232862) (lf 8634112179769926238370) (lf 3539303) (lf 1144019321196232862))))) (node (node (node (node (lf 1597587) (lf 175926021586976) (lf 13134568224772871192612) (lf 3285391)) (node (lf 1269787) (lf 8560262142083443753096) (lf 130307900350637) (lf 136352864600136)) (node (lf 385063) (lf 14832672917) (lf 208915598639164) (lf 385063)) (node (lf 1387141674136125476) (lf 14832853197) (lf 3277083) (lf 1387141674136125476))) (node (node (lf 13825851550) (lf 55530236715075) (lf 128108608643271) (lf 3375485)) (node (lf 2214830101) (lf 6241755211) (lf 69826438291503) (lf 139652607492186)) (node (lf 129204361732267) (lf 1108007568621101254) (lf 141304358887647) (lf 129204361732267)) (node (lf 1531963) (lf 8523604047) (lf 3506487) (lf 1531963))) (node (node (lf 12147925139) (lf 56630687948871) (lf 128108541542600) (lf 117657945423896)) (node (lf 6375596059) (lf 8707854109071898132676) (lf 811059) (lf 2031736)) (node (lf 4094009381) (lf 16711885015) (lf 3195139) (lf 4094009381)) (node (lf 68723570860085) (lf 6376104017) (lf 3211601) (lf 68723570860085))) (node (node (lf 117658348617879) (lf 1035945575865442498) (lf 129207851638955) (lf 136351522422836)) (node (lf 270361) (lf 8781650092566125297862) (lf 141303956300009) (lf 270361)) (node (lf 16040452267) (lf 12765570287405265141786) (lf 3162383) (lf 16040452267)) (node (lf 4228341791) (lf 7181459523) (lf 3514795) (lf 4228341791)))) (node (node (node (lf 1245321) (lf 5033746499) (lf 130307766132933) (lf 3391859)) (node (lf 10404368998033204142098) (lf 12175256455500821782594) (lf 139104127590573) (lf 125358687682646)) (node (lf 6912598055) (lf 14765555860) (lf 140754468831452) (lf 6912598055)) (node (lf 12349513876) (lf 139103053766813) (lf 3162411) (lf 12349513876))) (node (node (lf 1812127763) (lf 15369543875) (lf 9076870068535266394310) (lf 3473789)) (node (lf 6241624093) (lf 6241755205) (lf 131407411994831) (lf 136354743648356)) (node (lf 102816082649251) (lf 1108007568553853078) (lf 140203773386943) (lf 102816082649251)) (node (lf 105015911211163) (lf 69825364418639) (lf 3440955) (lf 105015911211163))) (node (node (lf 810733705035423890) (lf 118210990497987) (lf 1925227) (lf 1245208)) (node (lf 12819112095) (lf 7449731147) (lf 2015458) (lf 139654620758136)) (node (lf 1433647) (lf 136903762043033) (lf 3326211) (lf 1433647)) (node (lf 4094074909) (lf 1585318752055656480) (lf 3424599) (lf 4094074909))) (node (node (lf 10330573015638421454868) (lf 99135164195684672269221896) (lf 1062978719843958954) (lf 125356808634426)) (node (lf 6644097059) (lf 5436448841) (lf 141303956185305) (lf 6644097059)) (node (lf 401455) (lf 122610245001371) (lf 3326223) (lf 401455)) (node (lf 140200551866543) (lf 15369789635) (lf 3457381) (lf 140200551866543)))) (node (node (node (lf 1679517) (lf 13356277955) (lf 129757943210180) (lf 3408249)) (node (lf 120407194820755) (lf 129207314784459) (lf 1135037413930401964) (lf 136353804124246)) (node (lf 3288653861) (lf 12617996333166656897094) (lf 140754468831452) (lf 3288653861)) (node (lf 170428463464470) (lf 1826911) (lf 3391797) (lf 170428463464470))) (node (node (lf 10403111059) (lf 1026932878649893058) (lf 9076870068535266164902) (lf 3383707)) (node (lf 14832345237) (lf 14832738507) (lf 140203773452495) (lf 1884262)) (node (lf 837765199746654370) (lf 5973401625) (lf 1153061708313116862) (lf 837765199746654370)) (node (lf 12550750362) (lf 140202699612367) (lf 3440961) (lf 12550750362))) (node (node (lf 47830836387863) (lf 127008023060679) (lf 13355938164705535475786) (lf 102266661453876)) (node (lf 12819095703) (lf 14027448523) (lf 17114783975) (lf 12819095703)) (node (lf 7449468971) (lf 136903761928345) (lf 3547567) (lf 7449468971)) (node (lf 68723570810909) (lf 1859683) (lf 3359067) (lf 68723570810909))) (node (node (lf 101715094462613) (lf 128107132035269) (lf 59930565189709) (lf 136351925076026)) (node (lf 3557072931) (lf 6107619411) (lf 1153058410315186392) (lf 3557072931)) (node (lf 3959857203) (lf 120960977551514) (lf 3375385) (lf 3959857203)) (node (lf 139650796044446) (lf 15504007331) (lf 3424615) (lf 139650796044446)))) (node (node (node (lf 148439304618014) (lf 15235342531) (lf 1612349146651181094) (lf 3506553)) (node (lf 981871590655615122) (lf 981897982156300482) (lf 61030076833871) (lf 126458467762266)) (node (lf 1400875) (lf 12617996332616565440534) (lf 210015244501054) (lf 1400875)) (node (lf 136901614280857) (lf 6376087583) (lf 3359031) (lf 136901614280857))) (node (node (lf 29139004497941) (lf 47834058006599) (lf 136904835915977) (lf 3539327)) (node (lf 2214846487) (lf 15906513101) (lf 1076488969238724782) (lf 1917034)) (node (lf 7315234859) (lf 8120901705) (lf 17249059064) (lf 7315234859)) (node (lf 4094124061) (lf 1004422578034032798) (lf 3342663) (lf 4094124061))) (node (node (lf 118207768879251) (lf 963883583378350274) (lf 130307900334251) (lf 125356405981236)) (node (lf 270367) (lf 16040714443) (lf 3080313) (lf 270367)) (node (lf 12819243183) (lf 52232909905947) (lf 3244301) (lf 12819243183)) (node (lf 516143) (lf 6778806307) (lf 3375457) (lf 516143))) (node (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 68726792429645) (lf 125357748158536)) (node (lf 6778429477) (lf 6107586579) (lf 1153058409375531192) (lf 6778429477)) (node (lf 417811) (lf 8389369947) (lf 3522841) (lf 417811)) (node (lf 4228358193) (lf 1876069) (lf 3391851) (lf 4228358193))))) (node (node (node (node (lf 1597603) (lf 175925887369248) (lf 1603340847750348836) (lf 3342703)) (node (lf 50031738724379) (lf 1663051) (lf 139104127639757) (lf 138551887888456)) (node (lf 6912598055) (lf 14765719748) (lf 1711436585126035516) (lf 6912598055)) (node (lf 1387141674136125460) (lf 16980353243) (lf 3424553) (lf 1387141674136125460))) (node (node (lf 1204243) (lf 55530505183301) (lf 135805726957799) (lf 3391869)) (node (lf 4093911069) (lf 5436448837) (lf 13503584176538449985582) (lf 126459138850916)) (node (lf 102815948431523) (lf 999917878962077846) (lf 141304358756543) (lf 102815948431523)) (node (lf 34638576115739) (lf 8523603999) (lf 3522871) (lf 34638576115739))) (node (node (lf 10537345173) (lf 12027664488512367419458) (lf 1117020816129425608) (lf 125354526933016)) (node (lf 4228112407) (lf 1695823) (lf 679987) (lf 2064508)) (node (lf 7315365933) (lf 14564384921) (lf 3219847) (lf 7315365933)) (node (lf 68723570860077) (lf 6376103969) (lf 3342673) (lf 68723570860077))) (node (node (lf 117658348609682) (lf 1646665) (lf 1071986469458690250) (lf 138550545711156)) (node (lf 10805821596) (lf 1712209) (lf 141303956299993) (lf 10805821596)) (node (lf 12819226791) (lf 122610379350219) (lf 3211535) (lf 12819226791)) (node (lf 8523341883) (lf 7181459491) (lf 3375461) (lf 8523341883)))) (node (node (node (lf 1638537) (lf 6644359235) (lf 129757943210210) (lf 3424627)) (node (lf 120407194837147) (lf 120410416455883) (lf 1135037413930598604) (lf 126458199326806)) (node (lf 127005338427555) (lf 120960776175764) (lf 17181941996) (lf 127005338427555)) (node (lf 12349513876) (lf 16980353229) (lf 3260715) (lf 12349513876))) (node (node (lf 5570224147) (lf 13758963909) (lf 9076870068535266394278) (lf 3506557)) (node (lf 10805813403) (lf 7315628109) (lf 131407411994799) (lf 138553766936676)) (node (lf 129204361715875) (lf 1777753) (lf 1153061708850118878) (lf 129204361715875)) (node (lf 12752216234) (lf 122610245099727) (lf 3350935) (lf 12752216234))) (node (node (lf 1237015) (lf 127007083520195) (lf 61030211084363) (lf 136349643374616)) (node (lf 10671579287) (lf 6375989319) (lf 17114800375) (lf 139654889193596)) (node (lf 3288719403) (lf 16711885001) (lf 3350935) (lf 3288719403)) (node (lf 8389107765) (lf 1585318752055590944) (lf 3473751) (lf 8389107765))) (node (node (lf 10330573015638421454856) (lf 119310502125765) (lf 1071985919098699946) (lf 126456320278586)) (node (lf 11476983971) (lf 1513254010252525640) (lf 141303956185273) (lf 11476983971)) (node (lf 401453) (lf 122060556427466) (lf 3178773) (lf 401453)) (node (lf 140200551866527) (lf 15369789603) (lf 3539301) (lf 140200551866527)))) (node (node (node (lf 1679533) (lf 13624713411) (lf 1892455) (lf 3424633)) (node (lf 120409073901723) (lf 120410416439491) (lf 1135037413527748780) (lf 138552827412566)) (node (lf 162730942447652) (lf 12617996333166656897046) (lf 2089087) (lf 162730942447652)) (node (lf 170427658059798) (lf 6376087639) (lf 3424565) (lf 170427658059798))) (node (node (lf 84672462880915) (lf 1630279) (lf 9076870067985174806694) (lf 3408255)) (node (lf 990879889489084564) (lf 15906480331) (lf 140203773452463) (lf 136354877866086)) (node (lf 1053937981860438178) (lf 66526426882121) (lf 1148553160883421374) (lf 1053937981860438178)) (node (lf 104466155389082) (lf 140202699612319) (lf 3522881) (lf 104466155389082))) (node (node (lf 5838675991) (lf 127007486173379) (lf 13355938164705535475754) (lf 109963242962996)) (node (lf 14966579351) (lf 14966989007) (lf 17114783959) (lf 14966579351)) (node (lf 4228243495) (lf 1117012018962432152) (lf 3383707) (lf 4228243495)) (node (lf 1564735) (lf 6913040483) (lf 3391835) (lf 1564735))) (node (node (lf 101715094446217) (lf 128107668906181) (lf 59930565189677) (lf 138550948364346)) (node (lf 55528894275619) (lf 5839151171) (lf 1153058410315186360) (lf 55528894275619)) (node (lf 3557187619) (lf 122060489179290) (lf 3408153) (lf 3557187619)) (node (lf 1144019321196232862) (lf 15772442819) (lf 3457383) (lf 1144019321196232862)))) (node (node (node (lf 1433759) (lf 15235375299) (lf 1612345298024710182) (lf 3539321)) (node (lf 981886983818403986) (lf 1053955576194228418) (lf 61030076833839) (lf 1785946)) (node (lf 58827831894059) (lf 122610110881991) (lf 141304358953199) (lf 58827831894059)) (node (lf 12416614552) (lf 6376054863) (lf 3408183) (lf 12416614552))) (node (node (lf 1243008891927830546) (lf 56630151028807) (lf 136904835899593) (lf 98966247473176)) (node (lf 4228128799) (lf 14832738501) (lf 1144045712696787118) (lf 136355146301546)) (node (lf 3288703013) (lf 5973286937) (lf 17249042680) (lf 3288703013)) (node (lf 8389107771) (lf 1144036915530023070) (lf 3424585) (lf 8389107771))) (node (node (lf 118208171548823) (lf 1035941177416278210) (lf 130307900137643) (lf 126455917625396)) (node (lf 2214830105) (lf 14966972615) (lf 25233924184) (lf 2214830105)) (node (lf 16040468655) (lf 12765570287955625001034) (lf 3260685) (lf 16040468655)) (node (lf 516127) (lf 7181492323) (lf 3408225) (lf 516127))) (node (node (lf 7969822186296669536392) (lf 8560226109437932765320) (lf 13429720636300764741676) (lf 126457259802696)) (node (lf 55528894341157) (lf 14832836805) (lf 2072701) (lf 55528894341157)) (node (lf 3959840803) (lf 6241869853) (lf 3162395) (lf 3959840803)) (node (lf 4228259873) (lf 1603340847750594628) (lf 3309933) (lf 4228259873))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b614c83f1095a119a437c29905c9189e31384de8eef13643bb486d88be0dd2435c1850b2f18642cb45fd8c5217f2434c4cf0a61189e313861490cf034c0d84865825606ba2b2c5650039218e0a4813683ab0e0c0ea85048bb707ac1d3851c8ac300442ed856090c30eac17a83148a8b1514000485f898e18ca42ec0ef035d216e1be85008c4f18a43138502892304cc0d7448f891e005c2484859802a004c249473186f20e1c1e683970cb507d606a80d90e6107ce0fa801f03e51f8612084db0fc20c6a42bc05706720c622fac5f50c3218e428d48558e360612385c3910e15214e26e874b083d21460bc81d90325183630684c8909f07b4298484d868a0c22424c0fd10921fda425c3d707b21aca2b2c6210ac921262cc8184908f085c14f47a388361e8c1ff46178992185c18a48458a7e14ba421c175030921064148314907314e441c483f82e61c3a41ec4730a01139627284cc9077140423884129073133c2974837826606d241ac4ab0a5d17ae30c85ea8af318642bc4833833e13ea2dfc6190b7d20ae1a1882a90630fa4266418d808a06322d3c5b90b4d20be26c84cc905b0dac0d8482b89b21ba2414c5f70b9d209e3f58518904b10e420748238a72143a410c4d50999207e26b8324903b135c26646098736182428c481b89ae14ba38cc1950e32064a2b4c5690039150e2a184da90330fac20945e38bca178a40bc09906ee119623281b48e8f001404c8746902b06bc23184cc9027135c19447858f0a0612408c0e50c6617762ee83cc901f11c4207480d838a14122eec5c90bb91d6626987588f13155c3c4480b87ae1672404c50501fa201e3188751030920163d685188edf1dbc315480387f21332400c17303091fee01c87fa8fff11c428747fd83ae12642984551868215420d1c1a10092068a3fdc22306151fe63f184cc8fef03f439a47f5869a1ec23f9c10908391fc60f087a50fdf064c3f6c6390b4318642d047eb8c721fa630c85f48fcf0fc423347e58ba217942d247e3800600141fd46178b9618a4306455181ca137c1e685510c2d1f862e486128fbf1d5c0ca47dd870e14423edc71d080118ce02b83168aaf155c31987a48fb30f642004747853e0dda2dbc4d70e8d15562aa85b68faf0e8428c46df8dbe17aa3eac61509c51f4e24d841c8fa3064c08a82008f9f089c1ff47cd83b206523e5c4710a25188e23985028b3b042420f45758b3a18d42ba40df81be00f403645458c4615122adc55b0039081e0a2813f040d1f260b981948f8f03740ef82048f8b00f40c346e1860206422acc5590021150e37086168a83150c2a047c384820c523e0c1cf0a09170e31085c28f7f155c31986ec8f7b043c21947bb821e10ba1c5c38d07151ee611b83470655166e0ec82028adb166c2b684dc8c1318e43b684da8b8318242e047b787d210423dac1e10a351ece1a984f88f63067427c47af8a021eb63a686248f57155c319877c8f530e843d247a7839e1d123d2c1e10a391cee12083a10efa1cec18a45cd8c3217322e4c6350b911e8e2f885e68f430f7c3cfc24108351e761f584cc8f37011404c80368f330e1c2894797860a06422b6c5550c3d153e00e854f0ad91e560e281aa8f2702641bb4791842a097a3c7c099036d1e3628e878b8c66155c3c4c61309b9162e2aa858a8b0f18642c347878e9a179a3c2c5050f071b7c2cb478187ae106a3bfc3d7083d1df61d0851c8ef70ee43bcc4b50a5d1dde12a842c8bc3059c01245518aa217822cac6290b2917a631485e88af717942bd4775846210423b9c22f060d1dc62ce86350b611dbe26e876d8aa2185a2bfc6210afd1dae30b86190b690b4e28e82d30a35160626987308acf007404685670c4616023b4c5570c6614723b3c61b0bee10722c4c1bf0a09154e2a985888ecb0a641bb47638a1e0e3c1c88761891a00623afc6290c4d1d763a685928eb70d1427d4759868a13e23abc6f90b251d561ca83288ea70ecc19647518aaa166a3a7c4030b3317b42cc474d8c6a18ca3a5c5f10c251d26201871d09c11d1e1d8832c8e8b0df42824743847e106a3a0c1a90b53155c2d4473f887213d239ec34f09e91cee2e686190c710ea617a83a9048a0c5239cc37906bd1c6e38d85948b1f1614302858e8e6f05d40e281848be318d42f8473587ae1002399c049033a0632398c345065101ae0b986330c72155c2a885930b6216840c3820300d60652397c2e10e4d1cb625b82e100491cae099846e8e531344266472782d60092392c2b702920062391c165035d1c8609181b28e3f0fbc266471d8bd21c6e31486148e33016c02c87148e2f168c2fbc6090bed1c56085810d0dcb1b94000471389ae07bc1dd85368e2306c406c83708bdb154c2f6470f80ae0652386c10903251c2e1c780188e1314ac266470789aa1c161f884cc87170e2c00c470382ce03ca2adc5670a8f00442a3855a8a831504000470187ee0a6c23646ff800200442a086210ab11bf60c986fb8c261be631a859c8def05240d746f58a261bce244848700311bc614c86ef876a0dba376c1e70a351bae0e785028dd30954192424b84961b9e14b82208dcb00742a286230acd1b8e2b3801c8dc3140436fc5510c551b7610c821708cd1b6e02281908db3012418546d7865e0c1c11886d586660cf433d46d386661a32368c0b10031) (ReplayFast.packedGroup 6 0x5d40e286190c5618942cb85a90e9a061c0d5851d00560e9c04685830ae20e9401f461986b205560ba81c5101a0e040aa851d0c7218dc2cb85a10b5606ac45c80c3032917fe0ea862b0c4a165c2d48896874b0e941d38175038a055431586250b2e16a43a68187035606a428d85678076159a0aac3a5074e05d40e2880d0a060e043a085470ac21b8c2ff81550a3618e431b85970b5622e40d5415582ea07142518155035211fc2d685970c311d060ba8740918718bc2f183cc918300e442648bf868a0d4c322445388a6048245ec231060d22ee42181410dff03d437f48b982ea05040c3854d00561614046471b8e36137a3a0c141027a1d042c948b789a210da45ac5110a1e12341c548b38b2616543a6877d0d2e134c1a687558b3e18dc0ca851d009e1d52456c355115922c62af85e708010d2e1a582550655163e046858f024122be1ec8690915b10fc27a48a986aa228a453c6f3114b0fe40948468912f061c05181aa91070fac2428412814305d40ed81b901411f7e07e856d1085101e07e84068f7f165c3b6818709be00e4197830880ab01543aec7dd0d8d182631e85550c6e16ac31c859702ea076c0dc86088acf05542b340a1830e06ac1008873040600ac050816d0d3700fc2b8856885a300ac16841e785b6211a0a0c175028106061ca804f0b01015602a8662810f0bf42a440558d92021c02a81810f7e079c34d41818eba1a6c1cd81808ebb1d740ba839507361a842c0804f03b61f7c30548758df206520f3c39b03cd1f561a284d309e91f462f4859508061fec0c447bf89ba229430a4087810e1b243d5c39b0d3d1e2e3df861287cb0f94398c2fb0ba1021e04386c883830d1c1834087810e070228ac37b05da0f2a0e0c1db0a3a18e43b684dd0d8905060e080f981f20612043c055068a134c27a8439010e1a8c36786b907360502063c1090fa5021e3b1834509a613d4183840d0a290156063808700aa1b2235dc34f046200e4185417f87d6120420740558d1605fc32d865900aa0cbc19886571146197c0a0c1090f4a076c3f6889e80ab0bd40ed877d0c7218ec31e85a10b9a178c2aa8315062e1aec02a84d10cbe042444f405589ea0d4c1a7863f0cae039402a823d079a0814101837f06f605040b6855a8d7710e421f865f0482195a0bfc1750d1605fa304c187035621cc10180a1005602ec168c08d007e15c42c142a38ade00fa043c0870cd21994314865903b61cc426f4087810e1b22106c2310d11021e34580870d2a079e3c58882834f18e43b68874810f1a2c0f388830c721db404388750d41021e31e8555034e16ac2ca817503b606e44398187035606a44218201010e022407580f902da00fc2b7858d0a820f9409041e98ba21f520f3c175034e174417a86a10666137c309874d1105069e0d286150c6e137444b40c78d16031c32e86b1030305d40bfc8830c7218f42cb85a10aaa076c0dc87d11085031e34581e7018e229c33340c78d161aec34587ab0cd2199432d862905ea0a8c26d86090c2a184c2dd85d10b921d340bf8181062a0c5c28e82d1018e07a40d3856906ca08342a447ab8d161d74366860b0e3621d2398c7ab0c25079e34581e70d771a643ae865883cf079c352875d0cb515ce01f854b0ae5079e0f3832f05ea1aec19886571146197c1eb86690e62220a35dc32f05ea0cc40ba875d0d12182c2c9855f07ae1aec451c4d11145079e17a88a90cd2199c15181e70efa1cc631c817909910a8e17a83db07ba076c3be86370c7616ec2f1851106f21cc4385835f07960d84071813b0546022437f48ab8de6143a454c75d0d91229e3ae86ce914b165430548a3887a13d2165c35509f100061eb83dd000109262e8863680030b2c12480010b79228632d83970cb11d760ed860b0eba1472305c1b90c151a2e450839b07421a2a450c699072e1a9244fc17903252276092846a91370b5c16f82828637015c18d4899821e10da44bc67511061b3244ac2df05b60882449c0d700c9224607283ce911f0b7c13247d387be1f4a445c88b0d8611cc358488d81a6026a445c6c3110e1ac2444c84b08e60ffa443c3d907fd221635e84730d55220e0f3851c91030b8c260887f803e0f0243ec3f709991f863f0833d0682190a3f0c64f067e1a1231ac7e10c6921ee1f9842c90f30fdc1fc800890ef0c2c05a83068c230e1430847e186660d043224621842e08ac31046358d2a0cd432746298cb20ccc33243138ba2107c18981968c43119c2eb84968b37067432680e50b35186607e87368c230d9c1c485d70031183e1a7860d887a13ea305c17501fa0612302c29b044117961a785d9887e13ea2ebc467029211ba2eac17903b204240c98771040116be36e83eb04660a7423340118b5e0042000c5af00010076302801c8a9b18142a6454b8c0a152a2a4c6110a9115c630885708b1b18842c644c98c3213222e8c6290c19084e31482128b7718a42eb45ab8c5216aa2afc6350abd16e631a85d48afb16e42be456b8bca17622b1c5e50ba1132630784c88abf182c26442138b76084a00ec56b003900462b180108abb1574008454d8abe0042000c54d0001152e2a580008a931524000472b87f21caa19bc3370fc11e8e1eb87a290a70f5c42947bd87ea1ef243ac33309bd07d626981f4908f0acc423487381ca080a438c29906dd)) (q (ReplayFast.packedGroup 6 0x248e19e84e2924307141664807839e201a48fc1c50a0524760f088e88bf7088c20845a78b4e17ea48dc43909a213ea421c1cf0599166607e84070b32210a48cc33311b5245e1a8830890ab03f442a4915899e1332489c173032d24460778110855f001402642ab855e0aac1e9490f87ae10722fac1e107ae04242fa841c921b03f40b981cf100e1baa485c4d3099924261cd87a4920f086c12f4621845a1882482c09906e1240e0df85029203078438748ff85360dba47ec21d04bd23ee10e826491f302640da440188e6100247bc1730ba123d6186804106ad23ce0e781868b8f171c17748f18c561fa420d48ef808a0c3246ac8d5040523b604c837491d7086411a48e18432239a3e7c2f504922372381c17b0206225a21ac4cb0869180602483088be3135447045b18dba16c223fc703035d0e0e2f885c9070511f60ce800c87930ecc04a8370878f0d14183408785f6021a1e1c47d0f9d0b4e1698505078e0f0c1d642d38c5618c43b6855509be0f2410140c18a360b4c06081530dc50046008860108fd1f663ec837091d305cc0c941b3816606ca473c2c1046923961a8804c91c70acc14e48a78166027242ac17310aa137239bc3f109aa10da284c04b03210c660e78508859f0c64167831682ef03dc0bb818880db015c036415582aa1cda257c3f1095e229a470c4ab0a61237e0b780fb022d21260dc8175109123761d5851c91b70bd41cb831691b30b8c23348d789620ed429b40c1817e030428e48d58ebe16ca09ec3eb0279234e2d086390f5103e60e580f891a307b40d7413f8396061409f8200919f0d1c18548cd82d607e2465c13103da06da464c1cf03c205cc31c863d0b2e16842aa81850326231e08a88c5839e08023b5c17303be016c0ca43ad89be1dac101423d875a08f418a48bf80fe020c065c0cb00cd22ee0cf84f8859b00ec28141eb83d6014c0ca428d870e0c32105c2cd04160a322d3c5a7032d22e602d83168ecf04243b384dc814f081405382008c4f071431348b381fe072c0c248a7826211a244bc1e103251f6e07e87db09b9215e06c80d3036520a61ed83dd0a811f7e041807f0196039a3ecc2db06e9174e07f87d88b9f121424180188afb04241f0819700b215220ffc829083d046e08480570482002c42b85cf0ba6154c2be85a7023601bc0ff81988f8b090c12286e48f7f0854132478382e6073c424477d836206d40b188628dd30f5437483fe8ec306540ab81df0ac91d561ee81770ba11d06269834506491cfe067806282af06540ab81968df70cac16f87908dd3088c18346198c4a16e41af461784e2085411a460f89a21cfa306c21b05b20972245c48b0ec118261ef85d08b8f00442e345ff8462176621d87b68707106c261831483930e0c0e485048b7f085c2d8c2b30469006e00d86628b5b114c18645a983b202322c6c4ff0a7515fe1bc830884730d3c1d2401b80361b220a0c2390281159e1a18306874f0e1c18442d18b2e061a0edc3550bb106ae3af859e82ab1e0c406403b8f06061a00dc01b038a05d401d839b074e076c2b385ff02aa18ac31285970b52061c16881aa8acf0e6c0aa86310aaa023201dc1db0076182428e43a584620c2a0a0c2f7062904861aa860c81430d24374401b80360282062c4d10c1d028606280a10c7218dc31e85970aaa16ac0ba869f03b606e41018201030e210c0d581a90282038c0b6802b01ea00fc2b7858d0a820f9409040c5814218f42aa857e8143076c3d5851c8037006c1ac81db0b5a18240ba851d0efa0b4c1ca83a70d2e134c1a28581009e031432881950eaa22cc37c85ab0b620282062c51d074e0b4c28d835902ea06e42bf83a50b6a16cc2cb85ab018a061c2b381a88b5b076c1ac85ad0c12146a2d6c01b06b2069424c85ad0c120e1c28e877d072a22fc1b7837106120c1c159821708a6011c02086d10136008400488a7108d16b61c383590c120e9428e8085072a0dc22c8c34f117915362a6836e8ae315c401f401b8a7a006a2bfc1db06cb06e443942a586c20a941b2456188a60dd22a6c0d306e90aa61e882a90799114e058803300990e960ba81b910e606ac2d585b2873f06e40d5426d8212137437d889e841b120428941c3855e151a09ec481082503160ba81c30f89006e00d8662811b06fc439401b80361b2202ac3330d31006e00d805503b61a7c01dc37d073620343d6851c80370e941ac817500aa07140ec85ff0036164c3a886f90b5218c40d581a9101a140c09e83810a9a16140ca80c3005a023200dc20d0d9a17fc0ba81c5030e006c31586250c6216842d48555035621cc015803f0ade15fc0ca80c30119006e0e28175030e00e42ff880d0a060de41c0884d06120c3434c832f06a60d3c11186530d1200ec00588bb05ee08e413681410ac2164442180f502ea06ac0d488b9003603142298616841b07143ef86b1041a1d44318861f101a137c1bc8618841b07143ef86b102ea061c01c839f101a18ac3b6820d09bd0e7e0e28175030e00e40a087df0d6217fc1bc83810f7e0c24186855d0b5a0cbc11885710356137c34488b90056187406180bb007e15ec005806e819303241cf86e284db16b42df85cd04da0f1418a420d865e0cf4106830a8c330cbc19e88bd0d1115b62b68186874b01540ed85ff074905560aa85ff82ea07142ff43a586b2) (ReplayFast.packedGroup 6 0x140436340b3816608ae068809a838708ac4aa81c303f108ae4aa8871038607de1da8024838707dc11581c302c623e4295489d920a0022438c1c3045607dc48288ff00111da621e84c08a5705ac36e800883ef14ac4aa822b081226fc0fb8955045614ac2048709137e21c4012452b92aa14ac0f845b186de0dc42df86d5139514ae0e1822b02d604d436e85b1052a002413b830902ba058c3b4413582d6227409a422b838608ac295822d131e278604c800893bf24144eb836e93bb009416d88ec88a311440d449db89ba276633a892d0d99272633b892d0d9d14ae29581f28ed3010c3b4452b8456102438489c8873f05d41cf422b8a56070c4c7809913ae024c0d6895513b207e40ae800904561da24ecc1ed0dde00924ebc217001114ae289852a927f24fc32a494d929a197a295c52b03e52756022800893a3085412e45998d82126c35c452b8386263c06889c9076a14b429585e10b31272e13b83088b33034436a8599131308642664599844600244c4830909e6063c2cc86629313133418487f9084a09dc4c449c9931e03441b78847004607c236ac0330da9222e44285028bcf222c36741c38386255401289d10f1a272c2f3478d87de27222f3c9d103862554012898f012605740b1878d0bcd274e0e7865c8f1b26a43c684448f0f13bc0c545e793a2144c0e1884706de0e544aa802503da075c11189d30bce1e1a3c6c22f0ed3052c00c45e78bce1e3436745e789ba179c30987691115274e4e881c312aa00941fa89c893a3070c4aa802502c617844e883ef01e50c7e18f825c93a3272c00f89d104ee000c4c786d50611274600f8007000608d400a809b131d273e44286c6939b140c33681c50cb9272e1fc89be9393059c09680f2938f07b44e2c1ef0049270e35386a912561fae3f580c6938326ac28e49bf82d6058c23447878f0e1b322f3c5e70bda1d3430d851d09ba1b324dec02303f526ee00d86728dab02c404d46858daa1a1419886948387070c4dcc023004207c23cac1750f29166635e86730d561b1c23981c50b3126de1ef841c936b19bc32f83650c9126ce13b827106491e1e35f86ad0d6e1b2c49587870975015636686cf00aa136c38e888a933b1aa424d86a68387008c0e187d9035a26a44ce83ef022526760e189a90fb2024c0d68445045e26723d1c8850d921ad435e86ab0d26269c24d87a293631abc35c8667022f05cc08b49af8d9e0e8434b49ad87421a324d5c6c907421a4a4d4c3f50e511f4e36486b50fa61af24d3c6b504821a0a4d0c1ad0227044c079499190961aa41ef86a68387070c01089a107de1f640d6899101e526764ce801893331b2434983a1133126961d08694933b008c4ce49a38d7a1aac362866307b21f6a4d0c7d9012606b4011844b045e267400c499f8da61ab202ac0550d9926760b8814a93331b2435e86ab07b214743c383fe851f0f643a441c38a262664267871f076a144c00187d9035a024c1b7828f038526664cc83ef0462266e410844893330ed429f87790885265e2cf861509b6193c41f86948ef313543bc499589b20caa4c9c1f9036126460b381f880cf033c01a80668e971d2c26e41e583c6079437148fd87d20cac19482df11f9263e3ec884706e91c6e186830700720cbc38d8186931b0bd41cb83330629262e2558536931310dc21883e90895261e415898587760ee4012498380ba00da4a8c34312a126061858877009925fe1bc830684a712d4129497d84b200224bdc1cf040522562e984328543088444a82a08e8b14fc299408d837e02343a285b2918b0fd4413c3f30011070e01180210032027414c814382e2123c0a540c186e20dbc0498295003102a60e785b50c5618e446282030dd61f040a180c10152070a1d6c0e507591f4e24d88270fa51d163af874492f304bc0124977896e14c24bac48b0a2525ce0da80d1013925c6144855a8347062c0d1819092df027400c80d1114f049c0d747358082245a37ec1b5035e0344453414782121bf426e40ff81fe1cd40a3818484a7094c218496d87120e1400c496b85ea0e5c3e1440187b210024b4c3ed07de00224b3c3b512cb0edc012496385820b0c186496183c21b224afc4cb0ee9219e21e827f04f60d5400647518de611a22f7c2dd06ee16dc1b7858b816624e2201c03100c507f606c8866822f04241eb80fd0806179c2f786f90b161d440c9811703fa06120b4c1690221257619887c2826b119c09a846a92b7132c2948466826b0fe40b1813492b314441c888aa871b0e344554957896e14da49cc0cf1271255606c80d106e1254e04981b492a30944192494f8042008c0fc494d893619824a5c3df08a9252628087ad0f49251e3d68902900b201441e4945893617d24a1c1790ca9250615a829e927f03f4336493d81aa07c249dc37706de02cc04d4939806a026a444c533111214ba49bc63f0b52195249ac3d707fd0b5609681ae85630b5415882f09267017c1944931877212c4297492f82d612f2444c0d50e5d174e0b4802482370ce408d44bb889a222221ac4770ba510c621a8430897312e401184ba925b145c00d462184321882000c21100011dee26b877a9257126c28d434b89b20d2a090c4d1024122661fa88988e6f12ac39b4929899e1b22483c2d9120d238620588e08e7f00d439f4927808200da492c0030099))) (q (q (ReplayFast.packedGroup 6 0x23a24edc6c70d92039c09a89d98c6e13ae3af89b0831f13ac0c7474f8e9e06ac4dd49cd8882263c42380210da91d3e00d84090e9d272e18189c989e6063a3a7c4cd084713ac0c541ab8036015426789c9035610e421e85bf046a0afc22084cd0612108c3a749c9803614e43ee474f89da14c20d5c01b139206aa2c4c6a70c16197a0d5c1ab044619cc35a86ab0e9e198a0d5c4450d8e19cc4e583790d6a21440d58588939709dc26780cb0612200c4ea49c980362696267898a8e9f0f5c07e874f0c15006e4d28387003521460848850937b1b1c4d8c5890ce52696289801a925b0b7c12f4679925a19ca01ac03500110b4e0ec86788457269436641358dda08aa00dc1350346276c4e489d90c261d3400d86550cf226c40e781e105a5236614c88d893631e94364499d8d1e18cc3244999811e006209ac135046226644c5813493331354224498b8812133203dc1a100f51b4e4238709076a14d22d8c0251132002209ac799026912b6233816508d9109e0c3865c86470dbc14c83090b620c8c00f84c0824b12cc092846883f7025400441358da60154225844304e207ec1828135095a09d626a898a83f71b4c225844304ee09c4117805503f612b44dd83f106121334022804b084e09d2256c3f1095a17c41db85250e6e11a40b0802483f71b4c1b8844b088609dc1178309064600cc0fd800892871b7c48f486f939e136c30a85e90ebe1b1c1ff89cc8f2714fc29846d3889609dc36980cb060a04d60c889ba819704d44c780cb06111c2616e88468da7112c13882770886088c38484d50f260de436983d509991e4e09a898f06120edc36a476986561b0e01880088bcf0fe44bc8468895f023c04a827584ea0062220c36f01960dd2191c3710da200cc13ac8a5001109b60b9894281a7263c1d380cb81a61b52041c083031a032c03f41f38d621b0c36785e70dbe20f20e1c5bf046a0afc1b741718cee0764136413586de16c4010884680ab05c4116805481cf1ad424d86bc80ab039c0b88135115e086410a8055045224540fc816b02ce22dc222417180aa039c0e1817104ea102421c896d122a07ca13ac17103860afc02a80e70c2e08d44b68275087a04ac19181f307f211041b581b4888311ac0b5876905c61e4c004432383da07bc437802482e301540b88409115e24540fc80e700aa070c15f8171081224541828323095d05c60e182bf00aa039c1bc8223046a0c141c3896d087a06440b8844090e3264431585eb0c830ffc3554441939e075c43889b082e307b42678171099a0fec093814a80ab015411680e700aa04d44578219042a085c0e182bf03ae088c17f83870452273c1798441133a19044cc41358432085c23689bf0dba06b41bb80d902691906320895a933b07b401283b5096a0b924adc4d906491f5e0f681f68f1b04ac23643238812039c0e182bf00461e340048099006e1d1c19184cc80ab1f5c0e1896d01ce0afc02a840904621124417895b025611a4213879c92b712bc0fc88af81b2272a257c023003e1e341e08747001101560e182bf01ce25b43eb837905fe0e1c0eb82230c2e08d422184af00aa04ac1f88469084e133202ac05513da1b4c1d088af0d1912be0eb882b12b60e5425789ec93370fe44f5495b83f2035406c8326903f0ec4384872f10351f5e3eb82310812266a3ebc1c3070e0bfc15f83790446185c384881f0fad21be1da84b110dd207e1ea84430e0e1b4a3ebc82108851c261d8881e83e726fc095846908da0a6426040e781ce07ca115c7d70cd5039e0738409122a08aa1d6c675101a1992115c1c30e12039c118830505fe0e1c4ad822b01ce10244df81c306f2075c00783ad034224f403f495b8f2e070a384c0e708122072059c005053602ca320c0d909b20ebc2f0802502d610da115c641045603644de81c312da08ac06c83af13d11906073822b08121c22294c673101a198a05ac0b503211186118844884f305ac297422b838625b44e5815d03e104d6171802481cf26740e180e706ce04d406c81f081cf039c0f941fb884e200a073c1c3133a08ac114830504f209dc0fd8529099e039c0b5846081cf133c4b68389114a14bc27780e701aa27ba073c0e703e2020c09a800900ca0dac01b452992da0e1c29f895b02d614a4230c1f101a20ddc23084cc875b18d432086770d96199c32881b90759190631a89e30c8219d432a81cf0759278e31a81bf0a0a278c3af89970cc9256e452852f0996256c4df836b127a27aa4f7c0d113d700dc004426d8cee1ae413686ca84570afc2df823507120ddc002822a83f7070c15f861703f6135c1d8832504ee27aa0fdc99d038627bc06c8367026a07ea4f7c99d03860afc30b89eb04ee0c9419384cb01aa26fc0fd49eb8b7e0e2417f89ea937b26f41e049ed939e1b1c280862b0c4a17ac3a6851d0bcd26764ce81f293d70c9c49c8376933b070c4b6899d01b20ed44f4c02502bb058c0ae814a933b070c4ce8005042e02ca4cec9cb03860afc11a899d03e11b4e4e786c513ca185426d86d307fe17b4316850113cf0ccc34b49e5939e14aa4f1c4db0c2a1d7c28283ad0ca102ce059837693970084068884706ed26760e183870712008c00f816b108e0ddc04d899d0a5e1fe421e853e933b1354267844290e32644280862b0c4a17ac3a685e707fe267428d452b8ebe) (ReplayFast.packedGroup 6 0x1dbc4d8483b86f220ea509c88312d926ce2e7881892a3135c299816b04e61cbc2f780248103033406a8080916f12f429b4623920619ca2e1c4d712a112ee1ef845990a21c5c2ce445783de22da189c2b506ed0ab61b8830d01a21b52056c5e90ebe17f4056420b853226ca0a2c6130df2186c2fb8615021205e4189411d80b61f12056c83d0976188c2398401055a02b40a281af0ab204742e1845704161162508c715083d283e002829e941b1a34502864694171a5c5028650940f281c3484a098d4e2144336427387620354068827306ed281e3258a0581ca01b2501c6770cce1c060dc81750e3509ce26b82730e0128060f68491001127fe1b886d5061927f629481708f1b004c3c649fb8762206a4fcc05d001127de023891693df0c244f7830693e7114c18449ef88a6263a47cc12b11f127961a8830690db024c43685c4871b0e3428840f181e2110a4d9c5d70181229e04c88a693070ccc347460186a218024a9c1630361243e09581b4914f01044c1460587ee0a6c2eb446d8b8a0a5423645c592a60062177c5c50dc60bbc06e83ce818325b4060434187ee0a6c45342ab836206bc04989b2854f18742f186150bd203941a082ab07a60a9c49a44a587ee1812083c107094a243a4d9c12b00312696183830d06a2114a4c4c0fd0801253632f86a7039e188a472c04f00dd03c6078853d11691bb6376867281e31b2407886c48db30d4436c478b865e1b6431a40f191ca03c40c7878b1032173c242878c8f17039c4a684dd01ce1e2a4a6c66f0ce21d9e1ef876691cb03c433c4273865a09cc19448818f3225b42d6478d8096239237bc1c502ea06a20c7c40d031d03c63c680f10b9e1b1426e86130e9a0e2436480930f4a0e541b9845f036903c60d1878d081a11240788495002a0adc16188ed105903c636480f10ded1f4e0f086cc8f3325b41b84297852e1bba3c6c7990f19031e08480c702e61c5c44b478d8f1a1b2444087d3128b1b6c4b4492b8db60022472c96d0619229e126822085270dc41b7809305260062440c0f10fa613944b44879812e06c2078c0f10d8920b64b68805861a2394183424b849600223e9c01b082503c60eb80f08f1b006c40c4701920e0cb236ec307061a01241ab44e5813206c214bc2970011111e14b802486cf132c20940f189ba184c3b6874d01e104de0d881b502c604da078c51b129a03c449580a90d7103c605486c0803703c415f818f003610e421e88eb0e510156012809706ed006e07883870fa60154223801a80ab03c402a882d031e0d9c07887d312da0de41bb809909ca0864295c3f5001113963c684b9939e1b14191c4dd05e714ac30a41f3839e199203dc00f00f506ae3478691021226da0c7c989031e133c0d5898906ce03c415f81f3031e0154267842912da1b7411481b105e6139445383fa85e70264130c879099907ce0c789a51311063e4c4836701e20afc13086170e820e1c1c4822303e6006c0028217043208a41bb809b0042063c19141f393120d9c07882bf04c2185c3a0838706f2015411182f303e6279431b89ab13e90bce4b6894502561c02130c98901e225b41b382bf00aa102421f822d05e6006c44081b106d6025c402826105cb048c0d742618972098417280248f3f0f5c3cf49898fa6110a4a2c96d11020fe445b47d381e225b402a822d0fa522de4f081b0910320b43c647d3803606c404c894488c31ad408487d286cf03c41b4805506ce08a44d9436781e211841b384d3057e1b74230880589a6262a36ec8eb09990d9e1b380f108c201542678369036206ae4c481aa86cf03c41c38461116e086439480f112da27bc1ca837911020d9c36386c90d7a039c40286aa86cf03c41b386dd08d604ac00d49ef81e20da402a822d136706c400d4977876a0edc44e802488c3118445bc0f100aa006c3a7c369036112fe17184be81e303c445b874e880f101c4438660916f086411682290e52111244ec4d512ed21760ec866c8e9f03c4230c22d088f08a42254429899e14ca078c89d0852006c02a851301e227cc4ef40f183ce23b42a680f1076a26cc00440f183ce0dd4049854d044627bc42e81af024e04b40788019004a0b7c17183af116e111c1178322888f08cc00c442988521184223874f003601540d781b10256024c4fb49dd876e026446589dc8e9f11843a749f7845e00624fac0e70a3127ce45382b288c310a423042b386de0dc41598093003127c6093811293df079c4f449ed812e06da214c429113b006c02a84910036015444e89e906da06c24f4c8ed0011227644e801a90ab1afc35488550cc110a6214874f803601544c780990e9e00224ecc2df05c610da3a7c98f0126112c117874e8853006c204898f046602640498019099a10a4004812701e504ce09981b6939726a400449c383c2270a4d9c2d50049251645380088e9f229c00c4079832201e40c546df89761b7c31144c18d1e2514348418f88ce12b4260401b8f321d3c0d5801b031e26ec21e85bf046a0afc4d9487f804621fa4d9c9cb0f471104184418f8e9e063c22243238f461b1a0c7c1ab137606ac00d832306f20c140c786c713b226cc4d589d98d9227643d2432384ee0c2419189cc93670e544d94323845e006c13b83090096006402282710e9e06ac19189e909a6200c3b449e98012220445249e38fda)) (q (ReplayFast.packedGroup 6 0x169e48183190ca905962df88e108dd050e267816500460ed4214852f05ba0dbc1bb896d0b4e27740d687dd0285169e0b283b50f0d05962678165097a2594297411b8b4e131c08d47b1843e1332323c6470cda01b4346478f8c921a3c036866e8b130c34220804d043e286a15dc5890cdd05ae470801a82cb133c0b2853113f6133c26681ed02d61f742678969091e12ec1a784f5019605744b6416b899e13343f1873d09750596267816b0a660ec40b287dd06a60aec023804109f201dc3d884f5099a23ec4b4848f088a006c416827d002e0bc215dc4f5074e0c2c5228a4282cb133c266816b02ca1e3c3ee84cf0a660ec447d800d12d2123c523834f0502006c13e82bb060d291e0d784ba8f1f133c3c784cd099e1f8c39e8533076212ea522c4f5031e0c2a25dc4bb0d691de61da87788e7b10fc39e4a43891e006a3b2c3b50ec9169e120810900ae169c2ce4a4184ba174a050c4d1014128fe518821b0ba528f614d893a9133001c012825d096e2262090c19d024103be1fa8025138e12dc0774a3b896e0024127887a885f07b442442bb85760bc212bc4b504ae10b20afc5a10f91056e0af815b085d28e60b08165085d1a66346883f0c8d194e34c8669107e194a189c099062624123a3c12703690c4e1898746946b174c2f0872f085d27b61b78371012e174c10d80088dcf095c373489582e61972087c8950b6103be217810f01de27b401245d38866174c2164a3185ba0b6421642e1885e0b8421949dd86ee02644d847ad85b209ea124c1730491140e28e87ad0a050b961728018852724140968123052600224a9c44509e900ee0b9803a8cfb007c01089dc8267008438981ef026617ba2fac9530369126e33e867f093617d2330c4730cc10ae631587c084a30c941948a3104a228d2141c3250652241c517428185060a0415c82f0943f287c3394a37833a182a51ac73f12830ddc4a0837091cb23941964a3381ce27d431c87e90f021ad2518c3250652086c517c73f06ed1fbe192890706dd146e3f7851a807700ec2824a2d82fa1522358c9c30d6123e62ba886d919600921c5c38b11f200221c5c38b0a26121c4364495802a004c24a4a2b8032024c09b45c589061712514c4130036103a513c3b703de14ca512c1730991280607083cc919707bc09945758aea02644654133812e04cc4fbc01f076e115c4eec29b00a915d6259813114020fdc14d846e80db03940f1857500d91f962f9859c8c6718cc3f281e293b724a427a49cd8fca20fa2b9c801030e03dc2b942bd857a0bc2064c4c3019115f61f1857c9383145c4e0409f8006027a069c38701a5266e1fb899a9263135c49840cb81960c1a436c86d003121c6442887092df132c089473b86621cea04fc96f013d26961c389a481a7034c3f549b387ea20824bfc305139924860ba89208f9b05cc3e6496b871227da4abc9dd120902ce05988fe8faf03643eb48fd899623f2471c33112d5212626a89568fd70e1c183431f85be0c7a10bc21711c51d5e24f810d136d1bb628982b70925182e269834d09f5106636486ed0d690d961b28771107d066e20c819a83b706740ed42d1937214da100c77103c705e4100415585a202a2058c1e302aa1f741c384ed06120dc418380b100361bcc4e644238ce61ad435586630c162142139c005142e0dda0aac6b503c6055421f84230eae09cc25d475783c6055421184cf0f39108e21189ba82ab1b1c355842303c611141a786730cc603f4424815506f211c400d830684e7078c26782728c171d5c30544978586125a211c1e30846063c4bf84cf0fd625b4211818f03c6220c21f8a23097719cc34986bd134e12ea4bfc1e30846063c3c6843f144626cc0c584f312fe276a4d9c18f13651fae18382ad09da14ca3c3c4cf1449108e0f184450846133c3f58787144b10a429789b9125d1fae26788030fd608a449547eb899e200c1a7830b008a21f4004442388461b24376c0e70dd9108e22281e30fd608a436d80090846200a3f5c1e3088a0d3c211830b04c3011413046ed8d7a1fac376472780ca00da139c68909da10a422d881b04e624c43934083809206741a980829447134c1a2868894431f442f946898d120ca250ec3c706f2140250cc00500c51a2619289070b15126e340849b0d11116e26b881b0a66116c497458b86de162c1bb41e383c61b120fdc8ff03f60dc250bc2dd053d078e0f18443142e0dc42248a1d0a2628642454a1f90a21ad250ec371031e269250dc015053d28660588190942f0e1c0f14a1587da13324d8c9690999227e1c389fe8b1f2164289420183b21c3a0a7c061004902ee1008203029e02ec2c7483b8cba0f5c32f47678372198a110c2e105ba088400445ef8042007c25e445b85c217ba0f1ca1503c6227c25e801f0932110c0c789ff070a116c14f83ed10761ae43b386c090771dbc41d489f942a110c01082dd08b7063c4ff83770daa0c2c197837389b618543af86c706f226c20f1c443142a03c425984b107d6126440e83730d2e1ae433b8025066602e40bc810909c6186c30985f70df217243f98197113e130c02c81e301910dce221818f07d6285422d84dd0c2a1d7c1b9841288b7284c4ff437388e2173c22d8501011e0de41b94a15942a1b1a064c3e107c615143e280c9062928560788443031e14fc29a82ad06f2) (q (ReplayFast.packedGroup 6 0x3bc186804109aa065a022c4d5076a0edc29f8380806f02ec0228037076220aa01bc0bb0e0e059c05d84cf006e094401b804501760d3c2ff84cf087a13d429c89cf02ce031403b822912fe2504184896d02c602540128849091e05720b1c34f087a26a41274037808a02ec1a785ff099e10f427a8539139e059c06283b500ee08a44e5834f087a03142ff89cf00ee25fc1848369069e0c241bc82230bfe273c26683d5006e013c44981210d8e14a431585eb0b4209b40ca81d910ba24fc2024077869e0c1c1858379070a00e4178828508fa01dc0b1818e82cf01141a780bb087a26a40b382f9085e0c7c0888252863f0c4c127c24f04520022127c307070a0024178824f04f50be60b380bb1352133c022834f087a13d41da83b70a4e009451d80990e9e263c1834045817601141d885810e82096c12c82f90e0e162c14f8941002a24e217cc0bb07621d0412c825b1352059c1898008808b01140b3c7070175011605d84cf106201120a5c3b5076e2902022c0450176133c0a5815b0385052e0a58045063e0be42df80bb099e0ed41db89d102de1e8c2788025096e059a17cc0450b7e052c05d84cf063e0be421781c307e6095c02a42f98296011418f80bb135216fc26783b5076e27440b788ed05f10c7e27785a685f3133c41385d282df0e141c388eb091e006c2e940458176133c0b7830b008a01044d48196808b01140b7c16f02960d4c278845682cf1de42978531076e07c40b3831f146905be27b82f90fd60c1c1858379007216d4399816e8b6b13dc17c80458616052c02280ba8b3b038c10140459352067c3948045104d0be605d842f0296133c27882f889ef052c27b83070b230da42fa896689ef0edc1da80bb099e13c41c0c381096e259a1c0c84f0049052e05d84cf1062052c267859d06a616441c084f70b4f1f745214591829616fc05d859d05fe26a44ef86ef13a216422cec4cf09f213ec29c8a428b2302ec4d485bf099e0bfc4768967096e07b4004897709da21ea2b0c53701a225041bb84a5843621ea168c25d0859094625a82d0829709440a5838108af1f7410043818a72080610086c6832f00240adc3f30999052e05d84cf106209440cb8381017626a422b83b7076a052c04c85f50049052e05d89a9076e133c4b381ed113a002429c84ed07e628fc51c815b02961584186414b891e052c4b64381899e13e418385270e9d0c7e21883f3063d065e1288381032d115e394818d831a209a1c0c0bb13520b34413891485f31de417bca2700490b36002809908ae019448282cb860200da0cbc18b032d09461a98733032f1fac183830b06f200e40b7c1d50d8d050e3df828081f30c1c185861100820fdc00440bb828614e436380bb099e03e41d883450e8204cc0cb816f04a2170c12688a70507009400481ed05a905be05d80f90762050c29c8133032e0d1426782830e66229c4d8816e83ab046c331416f868a05ba0cbc4cf0aea200c165416f939e0b3208dc1cf007503e605d811b01f20d3c21f82310eea12941da896901320ddc15887ac81f3133c08d879d0d6a046c0b7866302e6073c34989a70d7a0f7c2ce85f30ebe1654304850503aa03e40c282f905ee0e0437f416f899e02ec38f8733099a0fb422b896900ca1e6a08dc1430a7202ec267811b032e200c2c88575099a21f40b78024832f273c0cb87330d6a1aac3c186628aff00e42bf4197869e13344e789910d6a193434986ab0d7a015c08485a70b3e17cc0cb81990eae107c0be81df02f61f122d3c5e90ebe1ba41bc883c88470ed4258829904160ddc1fb89e08237108c08d42cb859600941fb83b50962082a211c3530e661ad434989a70d56108c3314591804227da211c3d702e6167407e8a20859b198c0e786ab0d7a05cc36f87fb05990b2e2ba84570012009404c876482df0ed440b800882371ad432686930d061aac1eb811a8177133c2d380b105960d4c39984fb017616045118075119e08c421140bb8ce60b2c0a185390e66198c36384230b2209b41ac81cf0d6a12ec0ec8a1f089a17542cf85a102de16542d585b5030a02ec0c340eb87d61dd205dc1cf12f61bdc3ca80e301d600ac05d4591869e169c05884cf0b2208c42528775070a0c2c01089b907d625a436a82730a6d1dc63cc896d13e5169e26783b1076a0b2c39985a7084610fc25245a789761e742d3473d80820c2a2d3c733084512961a7859104621dd41c288fb05e209ea165c1430a720b2a0c7c67703b2063a100c64d0d2619cc10085a885971b1c32681f78ce6287c3b885a8831f19dc328866706ca1a5a0b1c5a704da18ac31885970aaa23cc49b4143899e050c0b18575144e063c46b8024831f15d4513818f03ee14ba0c7c4b1138d058e26781630286063c39e8422831f0b2c1a984f5088a063c509830685971f7433186c704da067c27b8445031e284c1868819007211c442141638fc6050c2678787094a058c23e82cb00191f8e3ea83b112a2206a3c3c5330a62235c1db852d89660092252c143099e200c3ee89b902c60d3c27a80b10a5a129418383090c422752252c3850c220bc447d82638f2e09f20b1c9b90286133c131879d0286133c22284f502c614bc05984b3038607c449e82ad099a0344180899a82c7133c40183b70a5a07c40b186e1094a05962df816508d5129625288ef0011) (ReplayFast.packedGroup 6 0x56c060825304a200dc29f8067041612c4436420b80ce056c0608253006e211429a84cb03de082c0124253870e12242894251806e019c259815b003e15d400380b104a2093c29f852f0a6a132c4df847104a61a1426d86150ebe188a129c037000e019c00f815b0aea02c4127817084a3001c0ad80670aea02c4259801f006e27ec29f824f870e227c47f817f0385088600386b482b700dc0ad86c483c7136c275861482b70ec401b80070d0a056c0cbc4db0c261be450f415b81de019a099c5290d8d03be2ba8966805f136c30985c90c3617dc2e08241066e05043e1826b070600bc02d84c305922842052c527070e0aac243851280f31a4c0f1864c80cf019c01b86c480cf01e400380ef014a019c1c38037026504e611b826911c904ce29f845a814b019c1c3807901de001c05240af8ede04e2052c4d7006e14fc42281330a6624bc397881f05ba0cb41a38a2e80f301e401b8067070e1a141b9407980ce0294182819100ce0e1c0038037015e075c0f681ef00f102be0038067070e00dc29f80a50d0a0de407785350a66126426584df0c2a02bc3af831f0d8e198c4078318815f186c2fb86150ebe02bc0cb815b0a0a20f44e9415b8d221a043cf86a88273141428087c10cc2274a057c6b90d2e1a1c3d086c0814b00dc342806712da0e1c1bc80070a7e02bc0eb81ed03de01e4052815b0db6132c09c415b8d0a104c238825682731a142668969014b273c12b40798d0a01e426f86150c26187c2ca86f90aaa1b1c33186b5039e25ec0b987c9004a04340c38873014a037401482c70d3502be07780070a6a14cc27284cb035e048c0938221097902161f7840e80cf001c077836f120e0dc4129825101de0dbc01b80670a7e02bc04286d3115e07c2042c0ef015e019c01b868506e2021436e8138815f001c03380370a7e0944077836f06e2241404b84470012009416e88450a6a132c4d0407989be184c37c88e90cc5019e01b80ef06e20dbc003825d0162056c127897f074e0d5c0338975015e01e403d415b8b7e056a12ec0ef0fba00dc1b8836f012609740d78523099a144c470847109161b744d1425d8e4a144a129c4d70fde0cb41a3873e84a3008c077836f108e007c4ff829311a1093e186830706ae01044b484108433136c38e8934832f253435940ef806e0ec40778379070e065c362868509b618543af89bc832f0ed407783b7049e0092077c3b1000e03bc25d41398ce6137c30a85ab0d8e198c0ec879481df03bc1db83b5006e1b1409c81e7045a063e4768282825b009409689c7035d04e601b813907621b74363866302e6073c38d413981de0ec401b88b50a421c7c09c81e7045a27a209cc30d060e0d5c087c04712e903be1d8803705e604e41d88007006e043c111898f01de058c290851081df264434280ee82c71fe42c7888c82b71b7436286730e02198a09cc03707620bcc01b800713220ec4342815b0a4204e4111851101df273c07741398dba0c3401c85110271056e00387d7099a259c087821905aa0fea087c03707621b741868039021e04e636286c70cc605cc03b410f8dba144c23889a281df1b1426d80cb8c2a17a432040078e0e001a02ac4d51061001e26a8831000d011626a8250800f01141d884d5019612d425b8055070a009400380ee81e702544a0400781a2035413989410ea6001c4be40ef80aa0e1c01b8045076213543a24055819612dc02a8045076213541b783710b7e27fc1e480cf118a1d4c12c80090856285c00b813901e5032e02a8045032e0ec40ad80ef02c6070c44f80ca81df0ec40ad8037004a0bdc1c382f880ab01140cb83b109aa00dc2178055031e12d418988c501de0e1c12e84b509aa094c396810e81df13541b889ed012e03ba0c7c3b1085e135401b8713108a00941c3818e84bb14fc51340458e0e01120b7c4ab09aa14bc01b816e808b13544188037008a0e1c1bc8685006e0a5a0adc4d500421582065c4d50a5e00dc29f4045806e1a14065804509aa0dbc14385bf02b60ab429b849904b9056e1b785bf09aa227c3768021002e056c14f431f881a006a17cc36f0046007c42389fe85ef135425b884484bb273c12e84db0d89097630a85fd0d7a11541ec86aa8297240c336890d0ca9032e01b80cb02960974179c379070e0bca0a5c4d507d21edc116814a84bb032c01b84d5076a0edc17b83f304ba259c25b82f9086217843c942f9806e01140698357076a0bdc1f984d5076e22640048041051a239c28942f7819600dc1db83b5008a13540a585d3146a28fc10a872d0a621104146853e819700dc26a80cb06f20e1c41882f38d0a0a5e4e786c504af0bcc26d40cb89aa0ed41db8899008a00dc41083f307d205ac06588f50011011602283f1095615d44b3820b138a09d2129c3f30dce0092127c1ed0e9d011626a8831008a065e01b844a82df0e1c29f404589aa0114418816f00ab10bc0e185bf02c601520b7c04509aa0ed41db81e701de27442e983f307d205bc4f4418f86de24140ae416787ea13320b1c4d507e6095a0aec4d502cd0116022842f09aa05741c3837106de241404b844702c6059e51883f5052d058e26a80ef00110576022803709aa211425a842f0a7e0bda05dc6bf0d5a11cc3654077839e15b2022c04500ee1faa022c037008901de01b8357008a0e1c26a83b5076e))))) (q (q (q (ReplayFast.packedGroup 6 0x25b4003803706a20c2c05980b101d6034c17880cf00e6135c49940d380420a6449d40cf816200e4178827b046e099447d829b0bae126436284dd019e186c4c1899f0bee1e02067c26d09b6185430d85950bee1ad420d8781107619b435781c5084d02ce00a80af82e221b204dc01502de0e1c1c2896d000e00dc011801f0aea12cc17880b1142601cc04d8005108a132c26b85d700ca09941b582cb04f5026e00a8023003e15d40398007006e28f44c08343014901ce058800706a20c2c13d8285008201cc51e881304c9004603b80150de223fc1b78371052a02bc3c688ef0032026c05982ad001209d400840b3812e009204dc01f0aea026a057c07702450296132806680ef005403b8a1300ee029401b83b500ee0e1417883b1002a001c4b384b30c220fc447d8066814b0054003835112ce12cc30883f901f101de05783b1002a001c05980770c021e341868441052a0ac406780191106034c0034077815e029401b830d00721b141368a0300ee198a069c03700cd02ce3838014815f03bc00a40a5876200540038037070e1fac1468351008a1104383820d025101b633a869500da193a022c0a5071900be29f8534802b032c01b86c5000e00bc118804501a602bc0228007005e08c41118015006e0dbc42385c30d8e02cc4c8887110de222c3148333038a19aa059c01506de00bc42382d9000e170c01b80450e1208c4247801b044602bc26a842d02ba0f5439a863510dd011601780af12fe0e9c1978197005e00541c3836f108e02bc022402f806e1b1400a8007005e02cc05785d9016210441f783ed00120e1c0a2837702b62504158827b0042170c1a883010e4d05162ec837900660c2c197834309be18543af85290289056e16c821b128100be01b815b070e00ba0adc0150247001c059c9e50165032e01b81a2815f00dc0d180370d8a00540578055000e08c40ad896d02c60c2c06581c7013201041bb82b105b2003413e40cb802a02bc003823102b625b406589c7035e048c0124163802a02bc02a80070462056c1c3896d006e07240e38163031e11c41b341c9800e0d0c1a880030599071e0118007046225a44f8824a82c7001c1978015015e08c40ad816306f2150a0c7c845125e1d120b1c3870d8d02be01b80af0d89056e1b8890501262012065c1ef10f102be065838706f202bc363414b82462342065c01506e2024c1b78905000e00dc40289df0566211c3848127004626cc065896f1089032e003890506e2024c40281130446144c26e84710195005601b86c5000e005411883b1006e052c1bc838702b61e2c2c889450822104c21d847109b618543af8501028b0514360415b82b6052c1c38379076204cc26e86150ebe14a44f3413389c618543af813282b716440a541458d2e1ae433b83df0289052e00a83b10dae001c45e835104620c3401c84df0c3a15ec3498a050c99005601b80150d8904a61588128802b00541c380d3939e0de4191408f89aa23143dd402f939e268a00ac3b7076a009400a86db011e0ec400380150c0200bc100408f805e001c3ee80d30a42023c114898f04ee09bc00487bd02c5023e01b8007002a1f74290802f07620c3422086010562023c094c067019f086c447408f918a133200ac02f0762001c01b80150e6a18d40478223019e21bc089c3d510422642067c3b109be198c30a86130bd21be405687cb07fe0f54410884a815b217434c408f806e0ec400387350c6a00141da830d08820a7c15b8513139e280c26f86150ebe052a00ac02f0762001c01b8015044608a44bf898f0012245c446863510b226cc289899110dd00561da8007002a0bc40178037060e0c341a884410b120a7c10d882100cf110c006827e802b00541178804805f0edc1da8025076e0ed40f68067005e04b40d78123145500be01b83b1000e180401781ed06b208bc477830d0072023c31a84db0c3a15ec30a8991141628340568a06811f2314410406783da001c03381b101260b92033c015002e08bc0d88099105900be2898037091e21640d181ed076e0ed4003802f00ce0a7c0c74067845e0adc4d28374805f0014114882d134a1c82003c037000e1b12008c12907f2044a003c15b00ce001c128820b0022135c344832f038e00bc01080cf06f2078a017c06702b6001c05884d7100600bc01b808f0049071e033815b000e02c426b8803005e1b1a047c53f126100be1c381fb049d004601b806702b6082c00380b1011e08843418685089a07c41f585fb07fa136c30d85c10c2a1d7c3498673134e00bc0e4826b078a0bb42828501038e00420f8c68509b6186c2fb8693134e202c35541c387d61042047c03700ce056c047820b000e02c4363838702fe23fc0e186dc82e312c414c872b0845033e47f837104be033c2db40b38b5a0dc204ac91f101a11c41bc846711fe0dc414a84ae811f082c047815b00ce001c01b853f03e212c412b809509ae14cc05980d504be1d4a04ac683006e1a14003815b0416019c0f886b509b6186c2fb86150ebe095c24c80b102e219cc481852908e20de447f8371012a002404286ab0f3e1a4a0b8c0070416023c01b817084af094403381f1096200920f8c20b011e00dc29f825102b6001c29a881b03e21a1426f80d10c2a0dc43af837913f9023e003815b0162019c1c38371049e023c37a420b80ce) (ReplayFast.packedGroup 6 0x1b2435880eb0982090424d40b58a2202d41c38104816b143c2888003016a22ac3be80330321041628785110dfa0524385409d813a04120d4c973035d065e1a28255087a20ac0c7c89b05010616072833f07a505c626b879c80ff0674024807e82df2104210416d81fa1f42099c3a1026505a61cb8810816f07840b980b682c7004c095875082bf0c2c15f884c825f1a5c3288335025d057626c832101ae174a0adc4d30fe9055e0b4843282ab213418582330725053e348864b066a281a08fc11f035100560de8014825f04bc32840ad85ea02b20a2c4a50a5628c4168412f8d9e26bc09787a48267078428e8335025f18e42d085cd0253217c480412583c20b4a091c7a503c2057c31c406386560c9406b8062820b17d44c940f98bea07e2078c9610f92198a077c379078d03ae4c880e70f6a03a631c87e908361ad2069c34509a61bec2c040cf8042035c3c8874080c7100c0318309000a0e3c11a403189a60c2c4c08031000a1604496832a8197015c19a88da817f0d4c39e40bd847608fc37240a786fe2802013c02700b215242b481dd020a05b446f80a70ab902e61f385d0816f073c0aa40b3877a001c1e040b1800e03c2057c43f12bd02b618886a50d160df440840a5839e07843e080a90c62165c2d08555030a231c44b409b8b4202a204ac3e9105d01de05f80bd032901ce003853d0eb9019e26a883480c31d2c20d4045812e250201bc1d9136900be2ae85590a9200bc02c8156805f15942a08059059d009e1d188b8802b06ec2a3401182b60dda003c0cb008a009c00a8007006e01dc00884d70b860d0c19480610149004600380110462005401b804500e600bc36284dd0c26019c37c8a0880e7001c1178231002a13540b7827507e212ac378895500e501de0228027000e00441188223002a00dc1c3837112ae1cd4019870700ee0e9a033c6c500ce023e199869280cf088c35a83d700cd01ce2f08a350c2e10da033c74901fa198a022c015076a0edc0128575008a0ec41008037000e011400a83b5004e0edc01284b30aea1cd41b486110996249c362804f04da14fc29884dd03ae21d43094045802a0ed401383b7004a15d41d88011000e00dc1c387350e0e019c1188635070e088c02240678cca19d434a864f03b20d92022c7cb00e5009e00a8027008a05c40694045806e001c0088027008a08a400a808f00ce232c00483f90d8a026c40e80948137005400380110452019c004808f1196009c02280370135025631a822f015a08c4111809509b502b64cc8798813708c4117822312d6006436284dd012b185430d85e90ebe17dc35a809509321aac1eb87f2812b0fe44528471126a197433680950d5d019e01380070136019c26b834300c60ca2033c09b011e00dc00380110462009c02282290446005431a88f900120fe40128979096611a4238807300cd026e0478027002a00dc04d84d7014b009425988448137001c008822f12d6006401b8231011e009c02282290446005447c800907f20094362812509ba11c430a85e90d6a24d432e866d0d5e267c313408f804e0e1c1b88011008a001c11782310446005401b806d0026024c4b5877100ef144c23883430c6a01cc33286750d5a1adc0ec807680e7136c30a86130bd21be403989350d1e192432f866f00ae1f32039c0ad0cb901b61298018808b001c11782290462005426a816f04ea0fc425586f112aa28d430b85b0804f001c00880150452009c0368009076e0ed41fc802509661842013c037002a00441118007046208a4013804501de0edc1da83b10c6a259c25980090bce11c403384db0c2a17a435a89350cba19b431386ae80db00dc00a80110446001c1188229004e011407783b7076a08bc4b58917003200e400483f9004a1b1409284dd08e218542f486b5126a197433689210d5d019e33286750d5a1b2c35b89431269011601b83b1000e00540088229004e0edc1da8387008a019c03685250a2101b61c38223046201b418480730de901b631a80390c8e1e3c289847100d901ce114830300e501de4cb85e9126901ce01280e9001204bc1fc846f06da02da036c21900d9019e1c38007002a08a41db83b512d61bcc28685250bce0022013c3b7076a135425585b112ce0024138808e8023009c36d8015000e004426b834110060022008c007004e1b6400a8077002205bc1c280370f1601cc05880d303860bc404d849900ce08dc36280f909b5019e0e18066813725b430282650dc209ea039c015005f15d4059402780ee004404d801502de001c03980af0162070c01384d70b860d0c0a78328804f00bc01b801500ee00440b7800700e6029431a8387013602bc0138379093212c40918025017204cc33286cb0d6e1a5432783ad0486091431580570e2a03aa017c037002a01dc008800700e602941c3809b015e0de43628635019e075c01740cf84da136c30a86130ebe1be429486970e1e1942052c3510e7901ce00a8077002205bc06780b1038600441c2801500ee01cc4c0832f000e0d0c06780d305e200dc0b7838706f2029424c8123046e019a091c0f909b61ab436586b7075a0f5c47840f98c3617dc35a841b07ae1aaa052c037002201dc067801501a605bc1c282f112da001c30280a481d7168448940cf802a01dc008809b015d01ce03b8011013600540b78387070a)) (q (ReplayFast.packedGroup 6 0x22fa02ec7330cc600ec34180270d6a020c003805d0d3e046c3e080390c56233c2e688e30d25020e39986630d92020c1bc80a481071ccc331835301060c3a080c0070d3d02862df862111ce119a03fc17307ae05b202ec00706fa1a7a01dc05d0202001c34f837d00761aac02e807f014100ee02e8101000e1a7c26781db0cc6073c1be86bb0075040601386b50212017436489610142026e04d88e881b70f5c46e87cf0c7205ec0be85a10fd2066408e877e80bb02840b986c700ba14e4364802702aa1a7c063c39b00cf1b2435a89610f4a1fb4386405d80ba1a4c2698355004e1ad427c88ad0d5605cc08483d701fa045c11187d1119e17cc03a87b90efd017636380a10306009c35a805d0fba1a7c17a89590d7a08ec063892880bb05cc01386b50622017435583d70a721b244b087cf02aa1a7a02ec0270d6a07ec4b086c9135604244f1851c804f051401386ab00ce1b2402e81730d26036c08088d3112d036e1f4843909a21dd40f1402780ba019c01386c7135603f4364869300d205cc4b080db039a055434f89090f9e048c31c83db07ba01642cb8541054606220aac3530223000c1c383a701e7011c37a40db81fa20042ab8592804f009c033858c810700e405b402780ce01740ea86ab01b6067445480270d0501f617a83d90221009e36489610cc605cc07e80f30d8e1a4c4d583310fba1a7c17a87cf11ba008c1ed83dd0c7218ec31e85870b9a178c2aa823d004d019e03e81550d8e1ffc02e807d1152003c0ea86ab0d26001c34f82f500ce1af41ec8083022305cc07e88b080cf13441f884ab0be2019c10d814303da044405982db0e55020e041866282ab01f40aa81d586a6183a0aac0070d3e0df43558155033a01fc331415580fa036e26887b280fb001c29c83530d3e1b1c1be805d0d26036c315862f0b2e17342f1807d06621a0c0908663039e00ec400803901fa08e4355407d80ba0df4349839705ea236c18a804f046e01f206dc7c1014101f61e683cb01b60b9c03e800f10ce048411886630d5601fe0e78173101101f603e807f007207520a2c05d0cc60484007808281431ccc331405d80ba0d34122872880bb051428b834d00ba14e44ed405d946e198c0b986c7028a001c34f837d039e1e1401d803900ba0d3407e86ab081e0554383849480bb28dc3318173028a001c34f834d09a20fa427a86ab0a7203f4363837d0141010e21e834b0086017446241458e660512122c8c5084a01744ca41458cc625840b986c9069a134441783f107d22314355805d01fa0ca419580f304b61b1c001867903fa0efa087c0d9036103ce05481cf10d503a61bc88c08143201c3e0409984921b22026c96d060e0c244c7822f0da1012e0f081cf0a050016002837713ae2602021c0a10eed0016002802101e5008e36481230cc5000e003838700061f7404c87eb078e0a341a984ed069e139c22082870a2611c4011848b091a012c0218881072a21fc25f81450d92039c4fa86370bfa1af44a586b480470e1c0018099051a110428982b70fd60d4c011845301d20132011c0990fd6008c3ee40e98fb2283a04cc0030fba25fc1d3834f09ce0e1c28988e10999000e35e87dd00060e1c00386c9021e1aac1ec824b049e0d14276834f09ce026434989ab009a0a344c785bf012e0dbc43f80b3097e0b7c12280e7134e03a44fa424b821e1aac00386c90006198c1c38353060e0e9c020824b09a6094400489df042a0e54195804f024509461a98307044626a408b86b48497043c35580070d92000c33183871356092c4d489f50d6a18e42f5851308e21fda125c007070e0d4c18389df0a2621fc43181c4821f0e1c1258353021e0e9a125c0030cc6001c326824b049f0e1c4f7424b8d920d14124c6931356015c0914099870e0262026c58f009909164d4887b001102660038099120a1f6438883c084870d3c451423f8ec6144211dc6630d7a05cc3048109018e0f7c2cf85f30d921c3420e85390ff902960b980a4846712c429642218d3e0e6c23041bb8a7206ea10ec28b12e1086e2f8806701b202d405941ff848207fc3e14219868a018e192832b00c6035c201830a804f145401341438a62036429740a1869210f412a80a105c6050a00ac0150dc5055e0ab842c8417196445083a1000e19a20fdc4cf0a7222b20c7c18f064907e638b89b683e314e421485310bde0b8c05941e7872e18ca056c6a5066a02b20f1c2e10866274420841c984921e920e3c2bf061501fe1a9807e838b06d40d780d103f106f62b188da83771dec4e3877b085222741dd80248353010c004418b8c32216a0aec3e10e610526114827a828726540ae895a8223009408889d8820b1a7c34986630c9a1b1c19a839701ca0df446187c081d70ccc1e640b5937214c4171853280271b6c0094003802600140018387120a23b4477838b03cd027619a88108027027428980130a12122a009c013013a02d428980eb09260b0418340eb8de6012c18440b5816a008e278818a8027027428980b50a721ccc00b801309120524246818b035e06d40d4800d09de13c427480970e7e1fac0fc84cd11d6008c462814305021ac42c08237072a28cc364409d816a14e4399850b070e1bf43858391071e04ac093800d03161e5c00484ef09e213a404e8415099a00840fe821d07e60bc43a0827d0d6a) (q (ReplayFast.packedGroup 6 0xf34448832f067e0b9c27d8683029211f440e8197025a25141fd401d817e003436480070d3e126400586bd002a1b1c1be809b0d2600c407280a9098e05f400e847908f6273c22781e303a6156404a86b5093a127c084856500a60e740cc835f0ad6169200ec0e506fa14043188555040608140e881d302a600741cc828b031500761be85010c5e178c31285b901ca00741ce818b079a0a2419f854705dd007600e821d0b0a022c1b140a9817e003436480070d3e126400580150d8e0df404d8693099e13343ad894508fa273c0aa8501032e18ac0fd86b4806305e40ec81bf0b5216cc3af85ab08a2141a00ac4cf0a7220e40a18015002602d43ea80b2802b04140eb80070cc601bc29c87d4801b02fc05480310d8e000c34f800b01ce13441cd80bd0d7a128425180bf00461d6c006819f0f4a065c00986390c7618f434186730b42178c2aa851502f2166c0f58014817b02fc01180e7067e0cd4341811f0d2500c627f80e709a2145c0058031017e0d14054c1330d2500c629d84f480370fcc1fa89d4801700c407380bf087a1a0c005801b00061a7c1cd833f01ca1e9431c863b026615e42f1869300e203a41e640318d921264267801b0a72050c41c8031016604140eb80031372004c065406f817e1a7c05486928063006c24c86c91072133c29c8107130a19cc0a680e1087e1a0c01880bf0d7a002c19f80e507be214422c81090b46169411b85530af604640378071009e014c0288039017a03d433189c9065500c601886b481c3008c01886ab0d92006c24c88390a72041c1dc84cf01c20d2400684f9033e143c15e85110d6a287c08485a30bee1dfc11b826281c31114018c01b0d9200c429c843d0872133c070815b0432109439440e1803612643648839006214e41dc84cf0286133c011819f022213e2018c01b09321b2408281d7099e14e40a18839000602cc01880cb817e1a7c3498663015327340654031899e14e400980b48037060c05480310872060c35586bd0d8e0f64247801b139e051425184a1017e1a0c005818f0d26073c20083c301f60d1418580ef067e00e42bb86370bb601c42b280e10ab1073e0c78693006210e40c186c7091e006c4e785ed0c5a28720c7c133017d060e0188439139e05140aac0bf0d8e1a0c34f80e500160cfc42d837d0c5618bc2bc85e300de0f340278395004e16043494031817e051434180e70d920cfc36380070d3e0df435a84cf0046126407281550d2611140c7810709da1c7c01881831215063e0fb80be83070604204830a828b10f421f80e713221b1c4e786ab00461af436486b5001a127c24e80070d3e04241be80bf04ce1404072862b0c5e17ac2e687e90bc60ffc065877f04461a4c11b8209048e0d2413e85bd05ce153c1ce83ce8153001c3644099813217d41b8837505b6009204cc0970e2101ae05485a1000e1b240e78183017e03c44b0809900d60512054c0070d9225840544031868a13fc11e8345006208c40c780d280630d14183887700620e4c161841480630d1421c843f006108f611e830b10ee0abc361423d89a6262c26988328477090419c831a83030fbc0c0423987320dec17483ca820f135c40d853103da261206dc109020e036a10dc425099907fe2018a19046a0c2a0fdc5a10e1903be2f4875f07fe140411180ee829309340a441e5857e23aa0acc41f02b2106a0f1c8d50a09076e4f089ea83ab0ecc1d78024817305ec05c419d83c202a20c7c19f1235026e17a809a83131c3426287f283030fb44ea416f91121d020b4c0d3061505561cb85dd11c505160c087a4823f0d24269800d087a09540c7411d92461c74443411782f215242a2856903ca047a088c3450165041629c8868806f00dc337408d86220232056c133015903f619a8a04812312ac3f3400981220022020c041001100ce0198008818f008c08240bf80461932052c1e10d9d026e19a8168811b267418b87c300ae190a041c6c70ce6193403ac1d9011a1a7a033c067000e01744dd40678a12173a02ec5cf01261214033845f06ee173c04985f503fa0174012406787d61714236405d87d6001c46c8483129e0aaa013c311072e04044d54023804e1ad4399866300461a7c00389610d9201743638109013501761a9802302221a7a011c0230e66198c02e817306a600ec34180270d6a019c471869301a6182c3ea8075018e213408486c706f2020c15c40678b9617343af863912121b244ed85390f4e1b1a011c0230d920174399866300761a0c01386b5088a103420480670d7a02942d2856311c6207434940a58d6a04241ac81730d0623a448981df03ba013c069869304820bd4198839703fe05bc2be84990ad20b1c2d740838d6a1a0c2d085cd1226238c02780d30d25019e03388230d8d019e35a810902e61a0c0e7837d00ce1414349862b01a61684027891280cf090417a83df0c121f92011c05d0e6600ec01385170cc605cc01186930756019a011c51701a6013c1cd802280bb0d4c02e86c70fd61a7c39986630076003c05f8173004e02940418047018e13f427c84450996122c20940c78a72031c36440a580ba1b1c399866306a600ec01380fd0b3e165405240fd8d6a04240b988e9112e25844948539047e254a052c05d0d8e1ccc331817306a621dc1858039031203f4355823f091613bc20a4083919e) (ReplayFast.packedGroup 6 0x2f44f5814500ca0d4c073803b11d502f601f8041060222ea050c03f017a01944f581a900320b1418188ba80bb00fc266894f00ba243c38585f5004a03544cd81a90de901764a7803f013a04e40eb86c701f201741a281f50141017634f86c9004e03641be87c100b903e602089eb01aa03e20a4c03f099a118c0da4145828601941a981c70179050e1a2815e827f08cc4664139800a001c07c40bd86a602f2097c75f10b504b61ec861d0bc618542fe86030aba08e423a828909521152069c70b01a502ae15483cd0ab202ac088c1cd030d043e072855107a60e5409c410d86860e9207dc513035e04ac385409f8722027a069c0fb01a503ae029856481bf077c37140db825a157a06cc62b0c4a16843a6851d0ca5034e1838309045e06a400c40cf807e17941a7819f099a06041d240cd85120d7a05dc10d03ba064a03bc61f0aaa184c37c81df00ee080a05bc1730c2a16540c3861f0aaa184c37c813f0f9221cc2ae80290ae102d61cb80ea81470d0c45e40a1804a0efc194873f0be9025e3e08662805700ac051808a810b0a74235404f8dc6013c06f854680bf05844884017802e02a41fb83f90081005e00b80a1010a08ca00bc007012e0f1c00b82b5092e119c25684b1130a009402f8580816710f4394816b003602d4279830a81631854309815d0df21c62057c2270ab102b60a28412814b0e44073809f871e1c2c1c3809f0e8d027601f8148813300fc2664097868a0f1c43b8392802b0d1400a4085819e034a040c2bf0c2e035a03dc03f0e3d01be29c806f130a041c0f6872280e7262c018404d807e07c429c804d125e050a037c03f02de1602036c3b90b8501ae26c821a804f009c349405d80d61962026c03f0166009413c84288093198c0ec806e808b04cc04e866906fa001c32d40218c9a1a4c04c869e803f08bc2b340118c920cec3474005800e025c002802100f6007c0d880d901aa0dc41bb801106f20e1c10f8191099a0c04024803f064e04bc44280450d9a01b44a4401f80f6007c27f800300e5007e04b810f012e007c02680210f620dda00fc07b000a025c00f805d03aa0dc41bc84b880f7008433e829b0a9a25b4095885680bb001c002809700ba06c406c837106f201144d7807a808b1dbc022407b814a1a5c36781a70a390176366806d0d9602ec3e981f30a05011644285008043025c0038021008a1e640958110808b036443c4021804207f4022400580ba001443c405d809a025c02e879d115e06c202ec0970362013404b802101b20dc45098a150089001606c800500ba02b405880d9012e001402e830b06e2068c06a80cd012a176403d808080bb025c06a831f115e08b402e808513d5020617f85d906ad001604b80d906e2068c1808305015a02c421d8005001e06840404005812e0dc41828301071224945098004815b008420881c307da0112036c69504560e5c00386a0807f00fc05684d10d72055402686a305ea133c36480a50e761a1c3d4863902f602bc03640ad82aa133c36484d103c21ea431c86370b9a1fa43af817b015a0df43e0865f11c6195c05780db0cb902b60bd80ad06a6133c02686c90cb61f042bf80b682f71ccc056c4cf09a600fc0978155009a02b4326415589a61a4a01fc03f02f219cc009807982e6198a01fc4cf09a6013434586c90f4a00fc31c85a1002619cc269873300f1016e0c1867a807f134c34984cf0d92078426784d3009a1a2c36487a50c72055431e85550c6e13242e6805b099217342d08597099e134c026868b0d92134401f817b0d3a24743e480ed00b220a42a086a7041e02bc43083310cfd05ee2e685a107c60f842a0805903360c7202dc4cf09a6013434584d11076197c057895d0cad00fe41f85bb03260654076805b00b215bc09f81270ab200fc0c381b90e1a1a741bd82a506be022c108854b0b09055634982f50d3d049e0e6859c81d3196417a865a812703a4347406d8d721abc351866707ae0bd4512404d89a6133c364804d0e6605f4349406b826618fa026c04d070e1b1c0358662809b134c0bd834f024e013405784cf0d920c2401c815500da04944e0867309a218e42cb85a110a20aea036c09300d9055633180b70d8d049e1c28772809b05ec26884d3015e062c26786c9009a0de444287af0f4a26b43d484c0809b0d3c02683070612263c114897f0066049c0aa418b82f6000c26984d1069e02bc26786c90d7226bc35785990a3218dc0c5807f0ccd062e399812e830704cc321417b89a61a4c0bd868282fb04cc326417b899e1b241d084d10f4a18e42e686b5047602fa049c3870125055626784cb08fe07120a9c0bf03ce1a4a0a6c043033d052640184cd07ee24aa0a2c3ef07da039a096c17b1459046638585128223007c0e241058a72256207dc229060d03d61f4872881e70fa4412409986fa026a049c093013103a61eb868c80cf0fac03340e780820c2a033c06714510386079830881af0d1426987410656035c0ff40bd80820c2205ac3f5031902a61a2884d03ca0c2a00ec53b0fa9005629d860e801b14e427a400b80160034364801d002a133c0118031833e1d6a00ac499002a001c063401d8016003436484990d7a005436380070d3e0df426780bf006219cc04d86930e2600740eb8537072a0ee405485df0ebe20f43558945103902a605f80e5099e)))) (q (q (ReplayFast.packedGroup 6 0x5e00a87890736007400b404385d60e641e8404183b219ca01fc151025a040c043403b80da052c4e38985130e22da01ac1dd01bd00ce30f8555024e02da00cc99102020064271861b0c26187c2fb86f90b92155434186bd0d561ad4326811d051e11d400f88e308ee1a4c26b8757006615642b281df0f8e014c08a81988067138c30d85f70eae007c30e85e30af6184c30a837f014e043c1ce841f00c215a4085844f010e084c06d40318926046200bc0170a2100b607180dd0ab500ae072864c804b017c39b402389ae01b41a18803138e034c24480fa803f0f7c24e8742803b0e1c34f400f801e2672008c38f003d003e008800e8007000c42a401b80061a1200cc0030fc1005e001853c802b000c362401380061122007c0030d6d00361eb87da8017185420b81730162024c2e84009894e153c30340078006068a002c0470916144c18280ac800700240058003000a19cc00380488017000c0168009000e14e401180168013000c00289ba80071ccc04e80050ce6002c00486c9000604940bc81090a35000e00186b48013000c35a800d0006004c002801500110036009809d00060064007800c8033001404e80030831004e06780030d6a001433981d9000a19cc0bc809d00061c342d185f71322002c3f9400381ea000c0098023068a047c01f8167004a018c12c89d48007000c349401380061a4c00e8013003214ec0ad8439007e009400d84cc80331ccc00c401d946e007400cc007002f001404140138242047c09086c7000600143398645048614ec00380748007005c0098311007e1c1400386c9000a19cc00189cf00161b1c4a38134802f004c00287330622019c0018200802b0c44100401380260cd405f40138d3e0bd4188800502a619ca007c31100121ad2006c005007e003a004c0090d2605c41a2803f088a00343ad8017004a09840cf400f83e226e4026400980160424002867310a207e435e4005800a004c004800b002a212c0078693004e02fc23087f3066a015c003869f037a17e200ac0050d69004e0078693002a1b24003869f00261b1c1be809b017d004e003800f000a002401f801303e2075c0654015802a1b1c007800903c2004c00180ca802b00ac00a88c90cc5005600c8009110a1ccc067802b0c72002439987e9000a003c00581ab004e016c19880148033002400289c3005618dc3af86eb006218e43f480190fd216840f080050312197a00cc005001e002439980cf035604cc0c180190f421922018c009001500ae00780270f490066399864a802b17342d081e1011a04a4263870d0c91003e004800f0d8e000c002801504421b2200ac00f00de1b1a007c00f0d560024002800f1322221407785f3001626443f986b4801f003c1f68098801f00fc38f800f0d86064400786c3068a0c2c4fc803f00e5003e0078345000a00fc2c0832b13d60b7c02080cf04bd003e1a2800500f600cc01a810d02d1001600a847101e6005423880050012069444286c70006144c28786630d3e0de429c86c90736003c34982f50031003e0048015110a1b1c2388513071e0e442878005068a26a4015830b006210f42778081001e1f7a018c345061600fc0188043015208d410a8156805726a41a2801508e2144c1c780090006001401f830500760294015803080770fcc12c82a1064900ae0358768802b03d400a402182e615ca00ac0090056000c00a8005004100ae0028015001200ac003802180421a7a015c0150d8e009c004800500161b2428c802b0c7100560048005002a1a7c00380030a7600b63ac8023033d00560048005002a06ec363885b0c5600ae2f586bd0cc626243554015800a00543648009001600141cd85190c7218f42f585a10aaa1af405f89610cc61aac3418407086a03c43818127044a089c2ae80510a91008633186bd0d2601f43554015829a0312002c0130e6600ac29d80150d3e0014059872913521f5400d83f300ca076a00ac359002600ac36386c90e6600241cd80210f4a005431b8885025d00ae39980130d8e001c016802b004100b600980070d8e1ccc08f80208057025440e801b004b0d140a1830b046a085406b401982e61e9409181c90fe218e431b80ed0b2e16ec1b0835f005a030c10885490b0600ac088808a8013002401d803f1029002601d81b1008a00fc01d849110fa00940958009006600640c8814300961c2c063404b807e00ec24884cd10fa00cc022812b001200640a1819108ba009428980c6804b04c40958005018225b401282db10fa27a2022c03b092200fc022887d006606da022c04b008a0b0c15a846a808b00ec02581b30089012e01f8309061a0d3c3ce8164808b00ec4328018807700fc01d81ad01a221f402289e1006600243ce813f00ba012c08286f3071e253c042404b807606b4022803f10fa00cc3ce80d1027e017400489e100960e4c148896308d50176184830d069e0592025c03b035a00fc43e804513c200cc068813f0d8e271c364805d08d611c40c886630f56012a02ec29d042e0ad41864045807e200a01dc837007e21f401f84cd08ca00fc266879d013a04e434f805d03de07b401281050d8e00ec293837d0d8e028401c86c30082046c2c08659041603a4022863e8143031c03680a8807701740f781ed004a052401f84cd0f3a0274083852f05ae06d4095845d0142) (ReplayFast.packedGroup 5 0x1619e84e10c3617dc35e801f0c3a178c08080050a2a0f343ab802c800b1af43318101067a138430f85550c3a178c2bd86130df2186c2fb8615000619341a38005119d0046341823f091a142c19e84e10c261724007869309ae1c7c008830d0382114c09b401188162072007c10111c61ad2006c01700aa0002004c3eb047e083438581630a3e1e72001c39d07be0394021859502e602ec0ae86090aca0bf41ad8715030a107c176826900e200f42ac81cb040e2002000c015000e198c0008009000619b40ba86a710ba051a004c001000e09b400180170cc6040426e86150c3e16542d58555001200342e8400987ae0f6c337803703b206e403481270011000e0018707002d000e0038001002e000c355400b8372137c30a86130c3a01dc01985950b5602e41f286f90bc608e40c387c90052045a001c6630202000c17e82fb00161372001c66304da137430a85d107b219c40dc8002801b0bec17e800b8c2a165430f85550ce601043b3812710e60082004c39f01120082000c015002e000400480230022135c01d803080131aac00d800f000e00043318009068e137430a807f0d69002600b8007001e0004331800b089a1a0c26b81010a2e137430e85e30af6184c37c861b0bee18542ca85e90056193435a81730176010c01f83d701fe01141ce804f0011002e3418007002e198c080800f02e6006400084d70a2e089426e861d0bc615ec30d85f70c2a1af4326800b003e182400e855106f21f2c006401d85fa0e741ad8715021e214a007c6ab001e006e19e8682801f005c3838007002e198c000800f068e137430a81730d7a0f640b6400f8d0604040b984170a2e002e26e86150b2a22cc30e85e30d7a00ac32683d907ca010c00e85d103ba077c01a82fd0aca151407b8177051e00f40574001802a1a4c00380170cc6040404784df0c26172448c802f00021a9c30985c907520bd437c8615112a02ec3b58059001603242e84001802e00bc047800709be185400d80270202184c2e4891905ea0c54025810105ea16ec13380790ba20f5c007805906a2000439c80e08097005c08082f5000e198c26f8615132223da017c08f000e005c331870702020bd40b9811303d1006e00a86ab002e006c34984dd0c26172408089a71319006e00b8007004e006c331869309ba18742f186130b921be430a85e902020bd43aa80490e0e00ba024c0e306fe02d2017c10105ea1a0c35e81410a2a10d40b9876b005d011e1ae839e80130e541ce832d046e106c0ac8008808b02ac0758760802f005c364403f86f60a9a00ec3d90c2605cc2af86150bd210d430f85550df20814093803f11d1)) (q (ReplayFast.packedGroup 3 0x1040dc833d0016138430a861d006616ac2f180470a29000e0008003046204f40028001002e000c2ff82670202144c1bc870b0276003404786b50d26138430e85e30c26172430a85bb072e0bd402483a907961af406685c6801b135c01d40058002005c001823f000e198c28580a3011e138430a861d0af617fc1188101117a0c341a8803902e6053c002860900130bd434940058d1e03f432440038002005c00486830002001c00b800d00220cf427085130c26172400786930d6a1c2c09d809f06f2198c19e84e10c3e155430e85e30af6184c37c861b0bee185408086bd000a08b417f881d11fa27e432680030aa1) (q (ReplayFast.packedGroup 2 0x1d7c1be809680030004363400389ba1db40ce4001802a00040028231027a000400b80050006001c33181010bfe1af433986b502ea06e426e856d0c2a00e4304810d0011001600080050016004c0bf400b800200142408017012a0fac2558469012218340124005800e005c3318003020209b433986bd0d06) (ReplayFast.packedGroup 0 0xe00540008005002a000436480030cc5001608084dd0c2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h52 h56 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u20 := (R (R (R Z4044 u56 56) u84 84) u120 120)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3817⟩,⟨Z578,Z1849,Z2784,Z4108⟩,⟨Z898,(R u106 Z2156 106),(R (R (R Z3179 u58 58) u61 61) u64 64),Z898⟩,⟨(R u57 Z1235 57),(R u48 Z2343 48),Z3443,(R u57 Z1235 57)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1687 u105 105),(R (R Z2619 u52 52) u59 59),Z3866⟩,⟨(R u6 Z635 6),(R Z1902 u69 69),Z2820,Z4137⟩,⟨(R Z1027 u5 5),Z2214,Z3243,(R Z1027 u5 5)⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R u48 Z2388 48),Z3575,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u106 Z451 106),Z1754,(R Z2694 u120 120),Z4018⟩,⟨(R u7 Z695 7),(R u70 Z1950 70),(R Z2857 u120 120),Z4160⟩,⟨(R u6 Z1071 6),(R u48 Z2242 48),Z3317,(R u6 Z1071 6)⟩,⟨Z1486,(R Z2433 u112 112),Z3656,Z1486⟩⟩,⟨⟨Z513,(R Z1796 u67 67),Z2738,Z4058⟩,⟨(R u48 Z752 48),(R u71 Z2003 71),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R u48 Z752 48)⟩,⟨(R u71 Z1148 71),(R Z2299 u61 61),Z3378,(R u71 Z1148 71)⟩,⟨(R u32 (R u27 Z1541 27) 32),(R u57 Z2502 57),Z3760,(R u32 (R u27 Z1541 27) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u1 Z1644 1),Z2570,Z3830⟩,⟨Z599,Z1860,Z2788,Z4112⟩,⟨(R u27 (R u20 Z907 20) 27),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z3184 u58 58) u64 64),(R u27 (R u20 Z907 20) 27)⟩,⟨(R (R Z1293 u28 28) u58 58),(R u106 Z2362 106),Z3512,(R (R Z1293 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z370 1),(R u106 Z1721 106),Z2629,Z3875⟩,⟨(R u6 Z648 6),(R u6 Z1920 6),(R Z2831 u56 56),Z4148⟩,⟨Z1037,(R Z2219 u105 105),Z3255,Z1037⟩,⟨(R Z1450 u61 61),Z2393,Z3589,(R Z1450 u61 61)⟩⟩,⟨⟨(R u106 Z463 106),(R Z1769 u3 3),(R (R Z2698 u84 84) u120 120),Z4026⟩,⟨(R u7 Z706 7),(R u7 Z1968 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u70 Z1093 70),Z2257,Z3321,(R u70 Z1093 70)⟩,⟨Z1491,(R u48 Z2442 48),Z3716,Z1491⟩⟩,⟨⟨Z527,Z1806,(R Z2748 u125 125),Z4062⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u48 Z2013 48),Z3085,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1155 71),Z2306,Z3385,(R u71 Z1155 71)⟩,⟨Z1549,(R u121 Z2516 121),Z3776,Z1549⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u1 Z1659 1),(R (R Z2591 u82 82) u122 122),Z3854⟩,⟨Z612,Z1881,(R Z2801 u120 120),Z4127⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),Z2170,(R (R (R Z3207 u94 94) u122 122) u125 125),(R (R (R Z945 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2374 106),Z3524,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),(R u106 Z1733 106),Z2643,Z3879⟩,⟨(R u70 Z664 70),(R u70 Z1935 70),Z2846,Z4152⟩,⟨Z1045,(R u48 Z2228 48),(R Z3259 u125 125),Z1045⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),Z2420,Z3614,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u27 Z477 27),Z1777,Z2704,Z4030⟩,⟨(R u71 Z726 71),(R u7 Z1977 7),(R u121 Z3027 121),(R u71 Z726 71)⟩,⟨(R u7 Z1116 7),(R u106 Z2264 106),Z3333,(R u7 Z1116 7)⟩,⟨(R u32 Z1496 32),(R (R u48 Z2460 48) u64 64),Z3722,(R u32 Z1496 32)⟩⟩,⟨⟨(R Z553 u28 28),Z1828,Z2753,Z4085⟩,⟨(R u65 Z837 65),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3097,(R u65 Z837 65)⟩,⟨(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R (R Z2325 u105 105) u125 125),Z3415,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R (R Z1581 u91 91) u96 96),(R u121 Z2525 121),Z3784,(R (R Z1581 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u65 Z1676 65),Z2610,Z3861⟩,⟨Z625,Z1892,Z2806,Z4131⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),(R Z2194 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R u20 Z975 20) u28 28) u52 52)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),(R u48 Z2384 48),Z3568,(R (R (R u27 Z1347 27) u28 28) u59 59)⟩⟩,⟨⟨Z421,Z1748,Z2675,Z3883⟩,⟨Z686,(R u70 Z1944 70),(R Z2853 u120 120),Z4156⟩,⟨(R Z1054 u69 69),Z2232,Z3291,(R Z1054 u69 69)⟩,⟨(R u32 Z1482 32),Z2425,Z3620,(R u32 Z1482 32)⟩⟩,⟨⟨(R u27 Z490 27),Z1786,(R Z2725 u61 61),Z4053⟩,⟨(R u71 Z732 71),(R u71 Z1997 71),(R u121 Z3039 121),(R u71 Z732 71)⟩,⟨(R u7 Z1129 7),Z2276,Z3372,(R u7 Z1129 7)⟩,⟨(R u32 (R u27 Z1535 27) 32),(R u57 Z2493 57),Z3739,(R u32 (R u27 Z1535 27) 32)⟩⟩,⟨⟨Z569,Z1841,Z2761,Z4089⟩,⟨(R u20 Z856 20),(R u57 Z2080 57),(R Z3101 u122 122),(R u20 Z856 20)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2329,Z3434,(R u57 (R u27 Z1229 27) 57)⟩,⟨(R (R Z1585 u91 91) u96 96),(R u121 Z2532 121),Z3791,(R (R Z1585 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3821⟩,⟨Z579,Z1850,Z2785,(R (R Z4109 u56 56) u120 120)⟩,⟨(R u27 (R u20 Z900 20) 27),(R u106 Z2158 106),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u27 (R u20 Z900 20) 27)⟩,⟨Z1269,(R u48 Z2345 48),Z3445,Z1269⟩⟩,⟨⟨(R u71 Z313 71),Z1693,Z2621,Z3868⟩,⟨(R u6 Z638 6),(R u6 Z1909 6),Z2821,Z4138⟩,⟨Z1032,Z2215,Z3244,Z1032⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R u48 Z2389 48),Z3577,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u106 Z454 106),Z1760,(R (R Z2695 u84 84) u120 120),Z4020⟩,⟨(R u7 Z697 7),(R u70 Z1951 70),(R u57 Z2926 57),Z4161⟩,⟨(R u6 Z1073 6),(R u106 Z2251 106),Z3318,(R u6 Z1073 6)⟩,⟨Z1487,(R u48 Z2436 48),Z3661,Z1487⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z1797 u67 67),Z2739,(R (R Z4059 u56 56) u120 120)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u71 Z2004 71),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u71 Z1150 71),(R Z2301 u61 61),Z3380,(R u71 Z1150 71)⟩,⟨(R u27 Z1545 27),(R u57 Z2503 57),Z3762,(R u27 Z1545 27)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u1 Z1647 1),Z2573,Z3833⟩,⟨(R Z601 u5 5),Z1866,Z2796,Z4123⟩,⟨(R u27 Z913 27),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3198,(R u27 Z913 27)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2363,Z3515,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z373 1),(R u106 Z1724 106),Z2639,Z3876⟩,⟨(R u6 Z651 6),(R u6 Z1921 6),Z2843,(R (R Z4149 u56 56) u120 120)⟩,⟨Z1039,(R Z2220 u105 105),Z3256,Z1039⟩,⟨(R Z1451 u61 61),Z2394,Z3591,(R Z1451 u61 61)⟩⟩,⟨⟨(R u106 Z466 106),Z1773,(R (R Z2699 u84 84) u120 120),Z4027⟩,⟨(R u71 Z717 71),(R u7 Z1971 7),(R u121 Z2936 121),Z4165⟩,⟨(R (R Z1105 u82 82) u94 94),Z2258,Z3323,(R (R Z1105 u82 82) u94 94)⟩,⟨(R u32 Z1492 32),(R (R u48 Z2456 48) u64 64),Z3718,(R u32 Z1492 32)⟩⟩,⟨⟨Z528,(R Z1820 u52 52),(R Z2750 u125 125),Z4080⟩,⟨(R u1 Z798 1),(R u48 Z2016 48),Z3087,(R u1 Z798 1)⟩,⟨(R u71 Z1156 71),Z2311,Z3386,(R u71 Z1156 71)⟩,⟨(R u27 Z1553 27),(R u121 Z2519 121),Z3778,(R u27 Z1553 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1661,(R (R Z2592 u82 82) u122 122),Z3858⟩,⟨Z616,Z1883,(R Z2802 u120 120),(R (R Z4128 u56 56) u120 120)⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2185,(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R Z949 u67 67) u84 84) u91 91)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2379 u112 112),Z3563,(R (R (R u27 Z1344 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z399 65),(R u106 Z1736 106),Z2644,Z3880⟩,⟨(R u70 Z668 70),(R u70 Z1938 70),Z2847,Z4153⟩,⟨Z1048,(R u48 Z2229 48),(R Z3260 u125 125),Z1048⟩,⟨(R (R Z1478 u94 94) u125 125),Z2421,Z3615,(R (R Z1478 u94 94) u125 125)⟩⟩,⟨⟨(R u27 Z480 27),Z1778,Z2707,Z4031⟩,⟨(R u71 Z727 71),(R u7 Z1978 7),(R u121 Z3028 121),(R u71 Z727 71)⟩,⟨(R u7 Z1120 7),(R u106 Z2265 106),Z3335,(R u7 Z1120 7)⟩,⟨(R u32 Z1497 32),(R (R u48 Z2461 48) u64 64),Z3724,(R u32 Z1497 32)⟩⟩,⟨⟨Z555,Z1833,Z2758,(R (R Z4086 u56 56) u120 120)⟩,⟨(R (R Z840 u82 82) u89 89),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3098,(R (R Z840 u82 82) u89 89)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z2326 u125 125),Z3417,(R u57 (R u27 Z1220 27) 57)⟩,⟨(R (R Z1582 u91 91) u96 96),(R u121 Z2528 121),Z3786,(R (R Z1582 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u65 Z1679 65),(R (R Z2615 u52 52) u59 59),Z3862⟩,⟨(R Z627 u69 69),Z1895,Z2817,Z4133⟩,⟨(R (R (R u20 Z976 20) u28 28) u52 52),(R Z2195 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R u20 Z976 20) u28 28) u52 52)⟩,⟨(R (R u27 Z1348 27) u59 59),(R u48 Z2385 48),Z3570,(R (R u27 Z1348 27) u59 59)⟩⟩,⟨⟨Z424,Z1749,Z2676,Z3885⟩,⟨(R u7 Z688 7),(R u70 Z1946 70),(R Z2854 u120 120),Z4157⟩,⟨Z1057,Z2233,(R (R (R Z3314 u96 96) u112 112) u120 120),Z1057⟩,⟨(R u32 Z1483 32),Z2427,Z3623,(R u32 Z1483 32)⟩⟩,⟨⟨(R u27 Z493 27),Z1789,Z2729,Z4054⟩,⟨Z739,(R u71 Z1999 71),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z739⟩,⟨(R u71 Z1142 71),Z2277,Z3373,(R u71 Z1142 71)⟩,⟨(R u32 Z1538 32),(R u57 Z2496 57),Z3756,(R u32 Z1538 32)⟩⟩,⟨⟨Z574,Z1846,Z2762,Z4103⟩,⟨(R u20 Z858 20),(R u57 Z2081 57),(R Z3102 u122 122),(R u20 Z858 20)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u48 Z2331 48),Z3437,(R u57 (R u27 Z1231 27) 57)⟩,⟨(R Z1586 u91 91),Z2537,Z3792,(R Z1586 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2566 u58 58),Z3823⟩,⟨Z580,Z1851,Z2786,Z4110⟩,⟨(R u27 (R u20 Z903 20) 27),(R u106 Z2161 106),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R Z1291 u28 28) u58 58),(R u106 Z2360 106),Z3446,(R (R Z1291 u28 28) u58 58)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1696,Z2623,Z3873⟩,⟨(R u6 Z644 6),(R u6 Z1914 6),Z2824,Z4139⟩,⟨Z1034,(R Z2217 u105 105),Z3245,Z1034⟩,⟨Z1428,(R u48 Z2390 48),Z3578,Z1428⟩⟩,⟨⟨(R u106 Z457 106),Z1763,(R (R Z2696 u84 84) u120 120),Z4022⟩,⟨(R u7 Z701 7),Z1952,(R u57 Z2927 57),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u6 Z1074 6),(R u106 Z2252 106),Z3319,(R u6 Z1074 6)⟩,⟨Z1488,(R u48 Z2437 48),Z3690,Z1488⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R Z1798 u67 67),Z2745,Z4060⟩,⟨(R u48 (R u32 Z758 32) 48),Z2005,Z3083,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u71 Z1152 71),(R Z2302 u61 61),Z3382,(R u71 Z1152 71)⟩,⟨(R u27 Z1546 27),(R u57 Z2505 57),Z3763,(R u27 Z1546 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u1 Z1653 1),Z2579,Z3835⟩,⟨(R Z602 u5 5),(R Z1874 u5 5),Z2797,Z4125⟩,⟨(R u27 Z916 27),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3205 u122 122) u125 125),(R u27 Z916 27)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2365,Z3517,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z379 1),(R u106 Z1727 106),Z2641,Z3877⟩,⟨(R u6 Z653 6),(R u6 Z1923 6),Z2844,Z4150⟩,⟨Z1041,(R Z2222 u105 105),Z3257,Z1041⟩,⟨Z1468,Z2399,Z3593,Z1468⟩⟩,⟨⟨(R Z468 u66 66),Z1774,Z2700,(R (R Z4028 u56 56) u120 120)⟩,⟨(R u71 Z720 71),(R u7 Z1974 7),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z4166⟩,⟨Z1110,Z2259,Z3327,Z1110⟩,⟨(R u32 Z1493 32),(R (R u48 Z2458 48) u64 64),Z3719,(R u32 Z1493 32)⟩⟩,⟨⟨(R Z550 u28 28),Z1821,(R Z2751 u125 125),Z4083⟩,⟨(R u1 Z808 1),(R u48 Z2022 48),Z3095,(R u1 Z808 1)⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2317,Z3390,(R u32 (R u20 Z1168 20) 32)⟩,⟨Z1575,(R u121 Z2522 121),Z3780,Z1575⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u65 Z1670 65),(R (R Z2593 u82 82) u122 122),Z3859⟩,⟨Z619,Z1886,(R Z2803 u120 120),Z4129⟩,⟨(R u20 Z952 20),(R Z2191 u59 59),(R (R Z3210 u94 94) u122 122),(R u20 Z952 20)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z2382,Z3564,(R (R (R u27 Z1345 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1742 u66 66),Z2645,Z3881⟩,⟨(R u70 Z677 70),(R u70 Z1940 70),Z2849,(R (R Z4154 u56 56) u120 120)⟩,⟨(R Z1051 u69 69),(R u48 Z2230 48),(R Z3261 u125 125),(R Z1051 u69 69)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),Z2422,Z3616,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z481,Z1780,(R Z2721 u61 61),Z4049⟩,⟨(R u71 Z729 71),(R u71 Z1988 71),(R u121 Z3036 121),(R u71 Z729 71)⟩,⟨(R u7 Z1126 7),Z2269,Z3339,(R u7 Z1126 7)⟩,⟨Z1500,Z2488,Z3733,Z1500⟩⟩,⟨⟨Z556,Z1837,Z2759,Z4087⟩,⟨(R u20 Z847 20),(R u57 Z2076 57),(R Z3099 u122 122),(R u20 Z847 20)⟩,⟨(R u57 Z1223 57),(R (R Z2327 u105 105) u125 125),Z3432,(R u57 Z1223 57)⟩,⟨(R (R Z1583 u91 91) u96 96),(R u121 Z2529 121),Z3787,(R (R Z1583 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u65 Z1682 65),(R (R Z2616 u52 52) u59 59),Z3863⟩,⟨(R Z628 u69 69),(R Z1900 u69 69),Z2818,Z4134⟩,⟨Z1004,(R Z2196 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),Z1004⟩,⟨Z1417,(R u48 Z2386 48),Z3572,Z1417⟩⟩,⟨⟨Z433,Z1751,Z2681,Z3886⟩,⟨(R u7 Z691 7),(R u70 Z1947 70),(R Z2855 u120 120),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u6 Z1067 6),(R u48 Z2240 48),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u6 Z1067 6)⟩,⟨(R u32 Z1484 32),(R Z2430 u112 112),Z3651,(R u32 Z1484 32)⟩⟩,⟨⟨Z504,(R Z1794 u67 67),Z2733,Z4056⟩,⟨(R u48 (R u32 Z749 32) 48),(R u71 Z2000 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u48 (R u32 Z749 32) 48)⟩,⟨(R u71 Z1144 71),Z2289,Z3375,(R u71 Z1144 71)⟩,⟨(R u32 (R u27 Z1539 27) 32),(R u57 Z2497 57),Z3758,(R u32 (R u27 Z1539 27) 32)⟩⟩,⟨⟨Z575,Z1847,Z2770,Z4106⟩,⟨(R u20 Z860 20),(R u57 Z2083 57),(R Z3104 u122 122),(R u20 Z860 20)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u48 Z2332 48),Z3439,(R u57 (R u27 Z1232 27) 57)⟩,⟨(R u32 Z1589 32),Z2541,Z3803,(R u32 Z1589 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3825⟩,⟨Z590,Z1852,Z2787,Z4111⟩,⟨(R u20 Z905 20),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z3182 u61 61) u64 64),(R u20 Z905 20)⟩,⟨(R (R Z1292 u28 28) u58 58),(R u106 Z2361 106),Z3510,(R (R Z1292 u28 28) u58 58)⟩⟩,⟨⟨Z368,Z1705,Z2625,Z3874⟩,⟨(R u6 Z647 6),(R u6 Z1918 6),(R Z2830 u56 56),Z4147⟩,⟨Z1035,(R Z2218 u105 105),Z3247,Z1035⟩,⟨Z1440,(R u48 Z2392 48),Z3579,Z1440⟩⟩,⟨⟨(R u106 Z460 106),(R Z1768 u3 3),(R Z2697 u84 84),Z4025⟩,⟨(R u7 Z703 7),Z1958,(R u57 Z2928 57),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u6 Z1077 6),(R u106 Z2253 106),Z3320,(R u6 Z1077 6)⟩,⟨Z1490,(R u48 Z2439 48),Z3696,Z1490⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1799,(R Z2747 u125 125),Z4061⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z2011,Z3084,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1153 71),Z2304,Z3384,(R u71 Z1153 71)⟩,⟨(R u27 Z1547 27),(R u57 Z2506 57),Z3775,(R u27 Z1547 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u1 Z1656 1),(R (R Z2589 u82 82) u122 122),Z3837⟩,⟨Z610,Z1880,(R Z2800 u120 120),Z4126⟩,⟨Z937,(R (R u106 Z2169 106) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125),Z937⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2372 106),Z3522,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z383 1),(R u106 Z1730 106),Z2642,Z3878⟩,⟨(R u70 Z661 70),(R u6 Z1925 6),Z2845,Z4151⟩,⟨Z1043,Z2223,(R Z3258 u125 125),Z1043⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),Z2419,Z3613,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z474,Z1775,Z2703,Z4029⟩,⟨(R u71 Z723 71),(R u7 Z1976 7),(R u121 Z3026 121),Z4167⟩,⟨(R u7 Z1113 7),(R u106 Z2263 106),Z3328,(R u7 Z1113 7)⟩,⟨(R u32 Z1494 32),(R (R u48 Z2459 48) u64 64),Z3721,(R u32 Z1494 32)⟩⟩,⟨⟨(R Z552 u28 28),Z1827,(R Z2752 u125 125),Z4084⟩,⟨(R u65 Z830 65),(R (R Z2034 u8 8) u56 56),Z3096,(R u65 Z830 65)⟩,⟨(R u32 (R u20 Z1174 20) 32),(R (R Z2323 u105 105) u125 125),Z3412,(R u32 (R u20 Z1174 20) 32)⟩,⟨Z1576,(R u121 Z2523 121),Z3783,Z1576⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u65 Z1673 65),Z2594,Z3860⟩,⟨Z622,Z1889,(R Z2805 u120 120),Z4130⟩,⟨(R (R (R u20 Z973 20) u28 28) u52 52),(R Z2193 u59 59),Z3211,(R (R (R u20 Z973 20) u28 28) u52 52)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R u48 Z2383 48),Z3566,(R (R (R u27 Z1346 27) u28 28) u59 59)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1746,Z2646,Z3882⟩,⟨(R Z682 u94 94),(R u70 Z1941 70),Z2850,Z4155⟩,⟨(R Z1053 u69 69),Z2231,(R Z3263 u125 125),(R Z1053 u69 69)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2424,Z3619,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u27 Z484 27),Z1784,(R Z2722 u61 61),Z4051⟩,⟨(R u71 Z730 71),(R u71 Z1993 71),(R u121 Z3037 121),(R u71 Z730 71)⟩,⟨(R u7 Z1127 7),(R Z2274 u112 112),Z3341,(R u7 Z1127 7)⟩,⟨Z1534,(R u57 Z2490 57),Z3735,Z1534⟩⟩,⟨⟨Z567,Z1839,Z2760,Z4088⟩,⟨Z854,(R u57 Z2078 57),(R Z3100 u122 122),Z854⟩,⟨(R u57 Z1225 57),(R (R Z2328 u105 105) u125 125),Z3433,(R u57 Z1225 57)⟩,⟨(R Z1584 u96 96),(R u121 Z2531 121),Z3789,(R Z1584 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u65 Z1685 65),(R (R Z2618 u52 52) u59 59),Z3864⟩,⟨(R Z631 u69 69),(R Z1901 u69 69),Z2819,(R (R Z4136 u56 56) u120 120)⟩,⟨Z1019,Z2201,Z3242,Z1019⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R u48 Z2387 48),Z3574,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1752,Z2687,Z4016⟩,⟨(R u7 Z694 7),(R u70 Z1949 70),(R Z2856 u120 120),Z4159⟩,⟨(R u6 Z1069 6),(R u48 Z2241 48),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u6 Z1069 6)⟩,⟨(R u32 Z1485 32),(R Z2432 u112 112),Z3654,(R u32 Z1485 32)⟩⟩,⟨⟨Z507,(R Z1795 u67 67),Z2736,Z4057⟩,⟨(R u32 Z751 32),(R u71 Z2002 71),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R u32 Z751 32)⟩,⟨(R u71 Z1146 71),(R Z2297 u61 61),Z3376,(R u71 Z1146 71)⟩,⟨(R u32 (R u27 Z1540 27) 32),(R u57 Z2499 57),Z3759,(R u32 (R u27 Z1540 27) 32)⟩⟩,⟨⟨Z577,Z1848,(R Z2776 u56 56),Z4107⟩,⟨Z863,(R u106 Z2154 106),Z3158,Z863⟩,⟨(R u57 Z1234 57),(R u48 Z2333 48),Z3441,(R u57 Z1234 57)⟩,⟨(R u32 Z1595 32),(R (R Z2562 u52 52) u58 58),Z3816,(R u32 Z1595 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
