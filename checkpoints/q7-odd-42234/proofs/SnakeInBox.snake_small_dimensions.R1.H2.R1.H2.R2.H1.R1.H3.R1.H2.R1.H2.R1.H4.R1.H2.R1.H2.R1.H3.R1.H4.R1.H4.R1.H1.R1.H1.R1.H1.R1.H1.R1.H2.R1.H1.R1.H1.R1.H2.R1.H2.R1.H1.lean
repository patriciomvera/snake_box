import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472481 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 131956428636256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 180325276237832) (lf 106993846205060452603936802)) (node (node (lf 117110136316053) (lf 3375413) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 8781650092566125297862) (lf 1117024664621465828)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (lf 104465954128022) (lf 14564368537) (lf 139104127590605)) (node (node (lf 8338730055520019054755) (lf 128653061865496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913260) (lf 139103322218709) (lf 1859763))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 1237139) (lf 3211583) (lf 1237139) (lf 1237139)) (lf 1466419) (lf 6107603027) (lf 13355938164155175485482)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 12765561280206010400794) (lf 7449960551)) (node (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 6510338127) (lf 136904768684216))) (node (node (node (lf 1812127763) (lf 3522841) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 51132995625029) (lf 68727060930667)) (node (node (lf 14966579351) (lf 3359091) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 9224371956933029675162) (lf 1080995317913600174)) (node (node (lf 96218610196643) (lf 126456320278586) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 53332555735073) (lf 141304224653533))) (node (node (node (lf 29139004465171) (lf 3309861) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 5302214727) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 990910679573102740) (lf 110016824881924623630434348)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 53332555767837) (lf 141303419314353)) (node (node (lf 10920688686960707141640) (lf 125358553464916) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630279) (lf 9445746397716005191888) (lf 141304224751857)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 58829040083011) (lf 15369789603)) (node (node (lf 954862087250813074) (lf 3506485) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688745) (lf 62128917192783) (lf 1117024664621449384)) (node (node (lf 85837127663781805736280084) (lf 3391845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 136904298930389) (lf 8855504637150434525356)) (node (node (lf 55528894275619) (lf 98967321215016) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 139103053717709) (lf 3080313))) (node (node (node (lf 647199) (lf 3326223) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 1053962173398221003) (lf 128108474425541)) (node (node (lf 84626873552489231146975240) (lf 3547567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3959840803) (lf 6107586579) (lf 130307900137643)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 138003676373211) (lf 7449927759)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 12913153249393756454942) (lf 16846250203))) (node (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 15906480331) (lf 1612349146651181126)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286613) (lf 1531274456545771588) (lf 59930565189709)) (node (node (lf 53328528793625) (lf 3506547) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648923) (lf 1810525) (lf 62129856946225)) (node (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (lf 6778691653) (lf 1585320401457250336) (lf 1153060609606910172))) (node (node (node (lf 46732801155093) (lf 3309863) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 120409073901723) (lf 3178845) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 14564253847) (lf 132507057873101)) (node (node (lf 6644097059) (lf 3506557) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 68725718556701) (lf 8892402629997261095088)) (node (node (lf 97318121824421) (lf 136353669906516) (lf 97318121824421) (lf 97318121824421)) (lf 1468229558850871362) (lf 9445746397715736690848) (lf 141304157634800)))) (node (node (node (node (lf 2751668233) (lf 3227913) (lf 2751668233) (lf 2751668233)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12175256455500821782594) (lf 15772442819)) (node (node (lf 152834129715218) (lf 3359035) (lf 152834129715218) (lf 152834129715218)) (lf 1369155862660481064) (lf 7584096337) (lf 59930565173323)) (node (node (lf 14832345243) (lf 3539301) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 1117015867454554264) (lf 1957999)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 12819325103) (lf 9298167940976811344028) (lf 25233924152))) (node (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 5167996997) (lf 130307766132933)) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12148170915) (lf 14295916739) (lf 9224444023324234498250)) (node (node (lf 10805829787) (lf 3309935) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 121510733373595) (lf 132507192090831)) (node (node (lf 1026919682631049378) (lf 131953475846196) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14161600707) (lf 15101321423) (lf 2072701))) (node (node (node (lf 12013723795) (lf 3211553) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 14832738501) (lf 128108608643271)) (node (node (lf 50031738740763) (lf 3162451) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 121510330785941) (lf 68727060930661)) (node (node (lf 123705863954585) (lf 3424633) (lf 123705863954585) (lf 123705863954585)) (lf 7010609527555859234970) (lf 53332555816989) (lf 1657386792527724592)) (node (node (lf 15503515811) (lf 1867876) (lf 15503515811) (lf 15503515811)) (lf 125907840311491) (lf 123710025179345) (lf 1139548160517701820))) (node (node (node (lf 86321931657363) (lf 3522857) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 14966989007) (lf 128108608659625)) (node (node (lf 981886983952629915) (lf 3277151) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416606359) (lf 14966907031) (lf 130307900350637)) (node (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 139103322218715) (lf 811091)) (node (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 15503843527) (lf 7181475939) (lf 3162371)))) (node (node (node (node (lf 368669) (lf 3260685) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 131957099724906) (lf 102815948431523) (lf 102815948431523)) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 10671562903) (lf 3522875) (lf 10671562903) (lf 10671562903)) (lf 132503030833321) (lf 123159329751244) (lf 13355938164705535475786)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (lf 16711622837) (lf 51133398278171) (lf 7584211047)) (node (node (lf 95119098552483) (lf 128654135607336) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 1826911) (lf 136904835801273))) (node (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (lf 7315234859) (lf 6241787981) (lf 1062977070778040516)) (node (node (lf 119307280507029) (lf 3408201) (lf 119307280507029) (lf 119307280507029)) (lf 1466515) (lf 1728659) (lf 9224435015574619766954)) (node (node (lf 10671579287) (lf 3441009) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051498) (lf 122610245001371) (lf 131407411994831)) (node (node (lf 56628003282983) (lf 116560715481146) (lf 56628003282983) (lf 56628003282983)) (lf 8338874188302428700867) (lf 1008928926708908190) (lf 208915598639164))) (node (node (node (lf 7748434236364146507923) (lf 3391779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 1695823) (lf 128108608413863)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995749) (lf 990910679573217476) (lf 68727060930605)) (node (node (lf 123156108132504) (lf 3539321) (lf 123156108132504) (lf 123156108132504)) (lf 9224218816401005428890) (lf 68725718605901) (lf 141303419363505)) (node (node (lf 31339370061863) (lf 2031736) (lf 31339370061863) (lf 31339370061863)) (lf 125358017388738) (lf 141302345490593) (lf 901182))) (node (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 16040714443) (lf 136905372803301)) (node (node (lf 4093878299) (lf 3408225) (lf 4093878299) (lf 4093878299)) (lf 12819259543) (lf 122060287819926) (lf 132507057823949)) (node (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 121510733455517) (lf 2056419)) (node (node (lf 128105521160357) (lf 138553095848026) (lf 128105521160357) (lf 128105521160357)) (lf 5436383241) (lf 6913024067) (lf 3227907))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 136354475212896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 180325276221448) (lf 15504023779)) (node (node (lf 117110136348821) (lf 3391797) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 1712209) (lf 1080992019110461608)) (node (node (lf 4093878293) (lf 3195235) (lf 4093878293) (lf 4093878293)) (lf 101167016493206) (lf 16711950553) (lf 139104127590573)) (node (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (lf 1135011022429913244) (lf 123709890928797) (lf 1728691))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 129207314768067) (lf 1603336999258325028)) (node (node (lf 1302679) (lf 3277119) (lf 1302679) (lf 1302679)) (lf 3959857203) (lf 5704933443) (lf 131407546245323)) (node (node (lf 4228128799) (lf 3178861) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 12765570287405265141786) (lf 61030076833839)) (node (node (lf 125906229436579) (lf 1474612) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 6510338079) (lf 16980599019))) (node (node (node (lf 5570256915) (lf 3162395) (lf 5570256915) (lf 5570256915)) (lf 7315234853) (lf 14027432139) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 51132995624981) (lf 62129722712141)) (node (node (lf 14966841503) (lf 3391859) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 9224371956933029609626) (lf 1080995317645164718)) (node (node (lf 11342766243) (lf 128655343566906) (lf 11342766243) (lf 11342766243)) (lf 55531042021443) (lf 1585320401457348688) (lf 141304224653501))) (node (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 6375989323) (lf 1071984270166999238)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 14564352151) (lf 110016824868412175078228012)) (node (node (lf 3422855203) (lf 3416479) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 68725987057741) (lf 141303419117745)) (node (node (lf 10920724715757726105608) (lf 126458065109076) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5302181955) (lf 8302034753247350751392) (lf 141304224751841)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 131956697071716) (lf 58827831894059) (lf 58827831894059)) (lf 58829979623499) (lf 15772475619)) (node (node (lf 954862087519248530) (lf 3522869) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695672361) (lf 6510223437) (lf 1925227)) (node (node (lf 10805813403) (lf 3424613) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 123709622493337) (lf 9298240007368015970476)) (node (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 139103053717661) (lf 25233924152))) (node (node (node (lf 647215) (lf 3391763) (lf 647215) (lf 647215)) (lf 1053944579064430763) (lf 1053962173263995074) (lf 128108474425509)) (node (node (lf 10330320810210796666888) (lf 3178821) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840787) (lf 12470404363979179180050) (lf 131407411962027)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 122610379350171) (lf 7449927727)) (node (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 14161584323) (lf 15101321435) (lf 16846250171))) (node (node (node (lf 12013707411) (lf 3440925) (lf 12013707411) (lf 12013707411)) (lf 12684992683) (lf 14027432133) (lf 1612349146651181094)) (node (node (lf 7969822190145161560200) (lf 3178833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 1531274456545771540) (lf 59930565189677)) (node (node (lf 53328528777241) (lf 3252619) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 53332555817045) (lf 1657386792662171728)) (node (node (lf 15503532199) (lf 1736788) (lf 15503532199) (lf 15503532199)) (lf 55531042086981) (lf 1585320401323032608) (lf 1153060609606910140))) (node (node (node (lf 46732801187861) (lf 3408169) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 120409073868947) (lf 3277149) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 14967005383) (lf 132507057873069)) (node (node (lf 6644129827) (lf 3539325) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 9445818464107209818288)) (node (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (lf 13893165251) (lf 9445746396616225063072) (lf 141304157634784)))) (node (node (node (node (lf 145138219417609) (lf 3178765) (lf 145138219417609) (lf 145138219417609)) (node (lf 10994736881380318609451) (lf 131956831289446) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12175328513094859710530) (lf 15772442787)) (node (node (lf 10268893331) (lf 3391803) (lf 10268893331) (lf 10268893331)) (lf 97318524526761) (lf 12396716473473078771788) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (lf 1405189058262794264) (lf 1794139) (lf 62129856929895)) (node (node (lf 10773132750418941878306) (lf 123156577386536) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12819325087) (lf 9298167940976811278492) (lf 141303956185305))) (node (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 6241755211) (lf 130307766132901)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170899) (lf 14295916691) (lf 9224444023324234498218)) (node (node (lf 10805829783) (lf 3342703) (lf 10805829783) (lf 10805829783)) (lf 34638576115755) (lf 138003542139035) (lf 132507192090799)) (node (node (lf 1026919682631073957) (lf 136351522422836) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15235342531) (lf 15101321375) (lf 68726792364093))) (node (node (node (lf 14161207443) (lf 3244321) (lf 14161207443) (lf 14161207443)) (lf 15906250925) (lf 15906480325) (lf 128108608643239)) (node (node (lf 50031738707987) (lf 3195219) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 121510599237829) (lf 62129722662989)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (lf 9224227824150620029098) (lf 51133398294605) (lf 141303419363561)) (node (node (lf 15503581351) (lf 1884262) (lf 15503581351) (lf 15503581351)) (lf 125908377182403) (lf 141302345490649) (lf 1153060608667254972))) (node (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 16040730831) (lf 136905372803303)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 12819308711) (lf 122060287918278) (lf 139104127639757)) (node (node (lf 12013838499) (lf 102264782405656) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 123709890977949) (lf 811059)) (node (node (lf 128104447402121) (lf 128657491050586) (lf 128104447402121) (lf 128104447402121)) (lf 126457663250626) (lf 6778806339) (lf 3187075)))) (node (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 129206375243971) (lf 55531981545509)) (node (node (lf 1253527) (lf 3277117) (lf 1253527) (lf 1253527)) (lf 97318457409704) (lf 131955422773452) (lf 13355938164705535475754)) (node (node (lf 14832345237) (lf 3359083) (lf 14832345237) (lf 14832345237)) (lf 12416524441) (lf 12765570287955625001034) (lf 62129856897103)) (node (node (lf 99517145063587) (lf 131952670539816) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 53332690034767) (lf 140754200363224))) (node (node (node (lf 1812111379) (lf 3408153) (lf 1812111379) (lf 1812111379)) (lf 3288703013) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 119307817394327) (lf 3424585) (lf 119307817394327) (lf 119307817394327)) (lf 12550824099) (lf 14698569923) (lf 9224444022773874507946)) (node (node (lf 12819095707) (lf 3457393) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051482) (lf 120410684874907) (lf 131407411994799)) (node (node (lf 1324083581899038754) (lf 119859250413626) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1613893) (lf 1843297) (lf 141304224768221))) (node (node (node (lf 1220629) (lf 3457315) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 5436465223) (lf 131407143526599)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 990910679573217428) (lf 68726792429645)) (node (node (lf 123156108116120) (lf 3187075) (lf 123156108116120) (lf 123156108116120)) (lf 9224227823600260169882) (lf 68725718605853) (lf 141303419347177)) (node (node (lf 31339370061861) (lf 2064508) (lf 31339370061861) (lf 31339370061861)) (lf 125358554259650) (lf 123709890961617) (lf 770110))) (node (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 14966972615) (lf 132506789388457)) (node (node (lf 6241361947) (lf 3440993) (lf 6241361947) (lf 6241361947)) (lf 12013854871) (lf 122059885166742) (lf 132507057823917)) (node (node (lf 15235080355) (lf 123155503644696) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 139103053766861) (lf 2056403)) (node (node (lf 128104447385737) (lf 125359358771296) (lf 128104447385737) (lf 128104447385737)) (lf 180325276237892) (lf 6913024035) (lf 3260675))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1663051) (lf 15772459235)) (node (node (lf 810733705035423890) (lf 3424565) (lf 810733705035423890) (lf 810733705035423890)) (lf 8781505959783715651750) (lf 6510223439) (lf 1117020816129425576)) (node (node (lf 6241361941) (lf 3309923) (lf 6241361941) (lf 6241361941)) (lf 104465954029718) (lf 15101272217) (lf 9298240007368016167116)) (node (node (lf 29139809902627) (lf 136349643374616) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429847708) (lf 139103322218701) (lf 137454121795762))) (node (node (node (lf 13691617436) (lf 3260687) (lf 13691617436) (lf 13691617436)) (lf 129205167022243) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 5704933395) (lf 130307900334283)) (node (node (lf 6375612447) (lf 3195245) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 122610379350227) (lf 7449960527)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 6644392003) (lf 6376087631) (lf 16980599003))) (node (node (node (lf 82814444134824463330082835) (lf 3195163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7315365933) (lf 13758980293) (lf 61029808365607)) (node (node (lf 7969714099905612644488) (lf 3260747) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 46734814781461) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 3424627) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138001528627387) (lf 9224362949183415074970) (lf 1076488969238724782)) (node (node (lf 127004935774371) (lf 131953878499386) (lf 127004935774371) (lf 127004935774371)) (lf 5704884293) (lf 1585320401457348640) (lf 141304224522429))) (node (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 7449731147) (lf 1071984270166999206)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 14967054535) (lf 132507057873125)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 68725987057693) (lf 9445818464107210014928)) (node (node (lf 10920724719606218145800) (lf 128657088397396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6912794691) (lf 9445746397716005191840) (lf 141304224686305)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 58829979639883) (lf 15504007363)) (node (node (lf 954862087519273109) (lf 3178809) (lf 954862087519273109) (lf 954862087519273109)) (lf 1369121227842879528) (lf 7583965261) (lf 61030211084363)) (node (node (lf 10537361557) (lf 3457381) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 136903762026649) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 1376296) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 9298167940976811344076) (lf 25233924152))) (node (node (node (lf 148439304618014) (lf 3178773) (lf 148439304618014) (lf 148439304618014)) (lf 1053944578930204834) (lf 1679437) (lf 130307497681093)) (node (node (lf 10330428900450345598996) (lf 3195205) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482931) (lf 1745107) (lf 131407411765419)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 121510733439179) (lf 110620845065368920025317422)) (node (node (lf 810742502202319010) (lf 126455917625396) (lf 810742502202319010) (lf 810742502202319010)) (lf 15235326147) (lf 123710025195727) (lf 16846119099))) (node (node (node (lf 14161191059) (lf 3490077) (lf 14161191059) (lf 14161191059)) (lf 15906218155) (lf 14832771277) (lf 1612345298024710182)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 1531270608053633044) (lf 68726792478797)) (node (node (lf 1297054836638056472) (lf 3375481) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105015911276699) (lf 53332555817037) (lf 1657386792662171696)) (node (node (lf 11745419427) (lf 1785946) (lf 11745419427) (lf 11745419427)) (lf 11953940565911115702338) (lf 123710025212113) (lf 1153060609606779068))) (node (node (node (lf 10182836931263069331474) (lf 3424553) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 14027448523) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 3342685) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 14967005335) (lf 139104127639781)) (node (node (lf 87650737709102135901454371) (lf 3383707) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658617006051033448476) (lf 123709890978005) (lf 9445818464106941382832)) (node (node (lf 101716705222823) (lf 123159932829786) (lf 101716705222823) (lf 101716705222823)) (lf 127007486173379) (lf 1859683) (lf 141304157569248)))) (node (node (node (node (lf 1245321) (lf 3195149) (lf 1245321) (lf 1245321)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 113813212455107) (lf 8634112179769926238370)) (node (node (lf 10268893331) (lf 3440955) (lf 10268893331) (lf 10268893331)) (lf 132503030849709) (lf 132506252353743) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (lf 12416622761) (lf 52233044189259) (lf 7584211051)) (node (node (lf 10773348923201055662114) (lf 125355600674856) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105015844126878) (lf 9298154428528259072156) (lf 141303956185273))) (node (node (node (lf 13825851550) (lf 3211543) (lf 13825851550) (lf 13825851550)) (lf 3020251173) (lf 7315497035) (lf 128108474179749)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 1532083) (lf 1794259) (lf 8781713157805590528170)) (node (node (lf 12819112095) (lf 3375473) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 122610245066955) (lf 132507192058063)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 14161633475) (lf 14967070927) (lf 208915598770268))) (node (node (node (lf 12013756563) (lf 3277089) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 15906611405) (lf 131407277777095)) (node (node (lf 10404224882845128286226) (lf 3277139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 119311307415701) (lf 62129722662957)) (node (node (lf 88521290514584) (lf 3473785) (lf 88521290514584) (lf 88521290514584)) (lf 9224227824150620029082) (lf 68725718605909) (lf 132507192074449)) (node (node (lf 1035923583082487970) (lf 1917034) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 125908377247941) (lf 123710025179297) (lf 7449862207))) (node (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 13893198023) (lf 132506789404841)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 12819308695) (lf 122060287918230) (lf 139104127639725)) (node (node (lf 15235063971) (lf 1245208) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 121510733455565) (lf 679987)) (node (node (lf 101716705222821) (lf 131956025983066) (lf 101716705222821) (lf 101716705222821)) (lf 5436399685) (lf 6778806307) (lf 3195139)))) (node (node (node (node (lf 147339658756124) (lf 3326221) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 10671546515) (lf 3309885) (lf 10671546515) (lf 10671546515)) (lf 131953275027628) (lf 131956429430988) (lf 13355938164705535279146)) (node (node (lf 14832607389) (lf 3391851) (lf 14832607389) (lf 14832607389)) (lf 16711622825) (lf 12765570287955625000986) (lf 7584211023)) (node (node (lf 125905424130211) (lf 136350717116456) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 6510338139) (lf 140754200363192))) (node (node (node (lf 3422724115) (lf 3424537) (lf 3422724115) (lf 3422724115)) (lf 4094042157) (lf 6241755205) (lf 1044961022799544484)) (node (node (lf 101715631349909) (lf 3457353) (lf 101715631349909) (lf 101715631349909)) (lf 12550824083) (lf 14698569875) (lf 1941613)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (lf 11584834534455803985946) (lf 9224371956933029675210) (lf 1080995317913796814)) (node (node (lf 1324114368627277863) (lf 123157785346106) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 5704818755) (lf 53332690051153) (lf 139105067180221))) (node (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 6376005711) (lf 131407143526567)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 972894631594852500) (lf 68726792429613)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 53332555767885) (lf 132507057856721)) (node (node (lf 26940786647049) (lf 119860995244116) (lf 26940786647049) (lf 26940786647049)) (lf 1026937276964839618) (lf 141302345474265) (lf 7382745150))) (node (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 16040714439) (lf 136904835899561)) (node (node (lf 2214830101) (lf 3473761) (lf 2214830101) (lf 2214830101)) (lf 12819161239) (lf 15101272277) (lf 139104396091597)) (node (node (lf 12013887651) (lf 125354526933016) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 139103053766813) (lf 2056371)) (node (node (lf 128105521225897) (lf 126458870415456) (lf 128105521225897) (lf 128105521225897)) (lf 1477224662940811272) (lf 7181459523) (lf 3293443))))) (node (node (node (node (node (lf 141841429446674) (lf 3514795) (lf 141841429446674) (lf 141841429446674)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (lf 50032947060803) (lf 15369789635)) (node (node (lf 954848893111279762) (lf 3473717) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 7583965263) (lf 1117024664621465768)) (node (node (lf 6241624093) (lf 3375461) (lf 6241624093) (lf 6241624093)) (lf 104465551376534) (lf 16711884953) (lf 9298240007368016167084)) (node (node (lf 55528088969251) (lf 138548666662936) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022027194524) (lf 139103322218653) (lf 2039929))) (node (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 1053955576194228418) (lf 130307766132963)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 6107586627) (lf 130307900334251)) (node (node (lf 4228112411) (lf 3244397) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 122610379350219) (lf 7449960495)) (node (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 6376087583) (lf 16980598971))) (node (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 14832738507) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 3293515) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 51132995510293) (lf 68726792478821)) (node (node (lf 1318945) (lf 3473779) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 9224371956382669815962) (lf 1974385)) (node (node (lf 11745435815) (lf 136351925076026) (lf 11745435815) (lf 11745435815)) (lf 6778626117) (lf 12986944728738600452128) (lf 139104127525053))) (node (node (node (lf 46731190542357) (lf 3227943) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 6375989319) (lf 1044962122311188646)) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 14967054487) (lf 139104396091627)) (node (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 68725718556749) (lf 9445818464107210014896)) (node (node (lf 10920724719606218129416) (lf 131955623329876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6912860231) (lf 9445746397716005126304) (lf 141303956250849)))) (node (node (node (node (lf 13020446866) (lf 3211529) (lf 13020446866) (lf 13020446866)) (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 58829979607107) (lf 15504007331)) (node (node (lf 1237015) (lf 3227961) (lf 1237015) (lf 1237015)) (lf 1369155862660497452) (lf 62128917192781) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3506533) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 136904298930329) (lf 9298240007367613317292)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 1432179320012783646) (lf 8265136760400524181660) (lf 25233924152))) (node (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 5436448843) (lf 125909316706469)) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550840499) (lf 14698586323) (lf 129207851638955)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 121510733439131) (lf 132507192090855)) (node (node (lf 1026915284316102818) (lf 128654940913716) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13624729795) (lf 123710025195679) (lf 1135045110511911098))) (node (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 15906513101) (lf 1612349146650951718)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 1531274456545656852) (lf 68726792478765)) (node (node (lf 1297089471455674396) (lf 3408249) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 105015911211163) (lf 68725987057755) (lf 1657386792661942320)) (node (node (lf 127005338427555) (lf 1835104) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 141302345490653) (lf 9445872513899808129212))) (node (node (node (lf 10182981046451145187346) (lf 3457321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449600047) (lf 14027448519) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3211615) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416606375) (lf 14161600663) (lf 130307900350669)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 123709890977997) (lf 9445818463007429755056)) (node (node (lf 128104984289447) (lf 125358956118106) (lf 128104984289447) (lf 128104984289447)) (lf 15503777987) (lf 6913040483) (lf 141303889133792)))) (node (node (node (node (lf 1376393) (lf 3244301) (lf 1376393) (lf 1376393)) (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 120410416455883) (lf 1876069)) (node (node (lf 10671562903) (lf 3506491) (lf 10671562903) (lf 10671562903)) (lf 132503030849705) (lf 132506252353741) (lf 61030076801067)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (lf 12416622745) (lf 52233044189211) (lf 62129856929871)) (node (node (lf 10773348927599370608674) (lf 126455112319016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1597507) (lf 9298167940976408625308) (lf 141303956054201))) (node (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (lf 4094009387) (lf 5436448837) (lf 130307497435301)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (lf 1466531) (lf 1728707) (lf 9224444023324234301610)) (node (node (lf 14966595743) (lf 3408241) (lf 14966595743) (lf 14966595743)) (lf 94902964506261946789871642) (lf 138003676356811) (lf 132507192058031)) (node (node (lf 56627600613411) (lf 1523770) (lf 56627600613411) (lf 56627600613411)) (lf 15235375299) (lf 14967070879) (lf 208915598770236))) (node (node (node (lf 14161240211) (lf 3359011) (lf 14161240211) (lf 14161240211)) (lf 15906218149) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740197) (lf 121510330671253) (lf 68727060930637)) (node (node (lf 123156108132508) (lf 3506553) (lf 123156108132508) (lf 123156108132508)) (lf 9224227824150619963546) (lf 51133398294557) (lf 141303419363537)) (node (node (lf 1384489) (lf 1966192) (lf 1384489) (lf 1384489)) (lf 116561924366530) (lf 141302345490641) (lf 901214))) (node (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 14966972619) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 12416508055) (lf 118761350283414) (lf 139104396091621)) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 139103053766869) (lf 203416228479026)) (node (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 5436399625) (lf 7181492323) (lf 3219847)))) (node (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 136355548954736) (lf 102816082649251) (lf 102816082649251)) (lf 120410416439491) (lf 1603340847750594628)) (node (node (lf 10671546515) (lf 3162431) (lf 10671546515) (lf 10671546515)) (lf 131953275027624) (lf 1728595) (lf 13355929156955920744490)) (node (node (lf 8117414157133615939732) (lf 3441003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 12765570287955624935450) (lf 7584210991)) (node (node (lf 99517413499043) (lf 138549740404776) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 53332690034719) (lf 140754200232120))) (node (node (node (lf 5570207763) (lf 3490073) (lf 5570207763) (lf 5570207763)) (lf 7315267629) (lf 7315497029) (lf 1062975421309026468)) (node (node (lf 119307280490633) (lf 3490121) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 1744981) (lf 62129722712165)) (node (node (lf 12819095703) (lf 3506545) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 8191345281055680184474) (lf 1080995317913796782)) (node (node (lf 1324114368627269666) (lf 125356808634426) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 6778560579) (lf 53332690051105) (lf 139105067049149))) (node (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 7449747535) (lf 127008828350631)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 990909030104334484) (lf 110016382146554406048989228)) (node (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 68725987057749) (lf 141303419314385)) (node (node (lf 10920724719606218145828) (lf 123159530176596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125358554316997) (lf 141302345474257) (lf 7382745150))) (node (node (node (lf 117108525703317) (lf 3309873) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 16040845519) (lf 136905372803241)) (node (node (lf 4093911069) (lf 3490145) (lf 4093911069) (lf 4093911069)) (lf 104465954128038) (lf 16711885013) (lf 139104396091565)) (node (node (lf 15235113123) (lf 126454038577176) (lf 15235113123) (lf 15235113123)) (lf 851282596235411612) (lf 123709890928845) (lf 1859795)) (node (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 180324605132808) (lf 7181459491) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2472481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac52a4c1d8fda1e6a60dc31f0191306638985f70c91305e15a835297eb0f845fa4c1180b6304260ac07b05d5304e04d8ad898230eec26e4c0f831e29fa355c6ab06b530362838b5c98170ad41aa4c098d7a187a603cc0310061e22602c06905a1300e24885c2922f254c48b4c0180d22e965d2878e97ff0ab41aa49518012002c30a4803900625425fec35d0f712fee188878e97f30f242644bf78e221da25fac7110c912fce25e80ec97e30c741814bef96f62a025f6c3230f392fae5bd86209027007420888c1102528c63bb8a310f1d2fa63bc8be783a219aa5f2c1d10ccd2f8e3d285710f99242638a87d690031e344a78801121218825f0c5f10c412f7e213854697bb2a4416a4bdb97520f245604bd9978628ce519890a97930c645e44bd789221d2a5eac4910ea12f4e1e3861e97a3157c3da4bcf8fca1f4a5e6c4a3094a28f25e5c05b16d92f2615682e4978f17c436483cb0c3d2f1633987e10f392f0e36387b697831e9429e4bbf8be21afc30f4bbd87120c1a3fac95d0fe9294e24887150e951fde3fb83c314a52926524802c97771a8434d843508212ee603282ce976f1c843254bb5836a192a5d9c1cb060d2ec6409801c975f0e243ec4bad97461ee251aca3512a12eae03484ca97530f2430f47f3861e1e323f8c7f30fe12e9e51a88da974b255c40384ca97472c1c4b24ba18f6a2de65bc8960973f01a41674b9d8792187c51a890a97370f2430f890d09912bc63d484b515e124c6016872d104e23cc49848c192b623021c1c3a9088a0f721c0c383003e0e025ccc16f05ee0ba25cbc4af0a812e563e687cb0b162c2a5c9c1cb04052e46227844b0c712e3e39b81cf0cc92e36534842496d30fc45b4470d88aa00942c3870c971711441eb4b89896e0fbc33184fb0e6e1cd45c3c0a300692e1622883dc9707180c31e4b81861600440594a518afa29425a9c3eb0771220e5a9888295b3140456c4b7f8b322df638887d696f7298c3c44b7990022dde4a7878896eb070c1814b73960a1e2245ec93d11792dc654c866a96df06945b6c2ad05d12dae4aa878896d31cd43314b67836a19aa5b2c1d106052d8e2ec80c896c32aec4a74b5f84aa00925aec3250f3d2d6e305866296b32aec2674b57836a0c0a5aac5070f412d4e4b1886a96a32a1448348a3805a0e3c412892f11452d3e0da864e969b120c2f34b4b835219ec31d4b498c0a1e12589c1a90cf61814372863a9053117458947ff805a1ffc4144b4786c60cea5a2c4910b912d0e3c086b2968303ac2a34b0f896a2c3a46cc8d912c623e259fc77509992cf61d383f296771ea43c24b398b320f8427d4b3786321e82438c6f9004920264048870966b1ca43eb486d92a621b2599c27f07292cc637e86ff02260092585c6fd16152cbe5198884965b28cc46d4b2b8e322ca62f78648964f17bc3264b258bde1c643254b2383961992590c59d163f1c643eb4b1d84fe00d2401c80311f52c6e339879a96330c643cf4b178b422c562e48b1388be1f5a588c96311052c3e2d584f4961b258c4844b0b8dfe0092584c957107f240441f4b078f162c1640189509087256c4214b038fb611ac3ec4b01805a035c410884592ba211257fc41507712bf61c487da95f71c743eb4af986ea0d5257bc71f0fb12bd626c877b0f912bce1ea802490df0ab418c8300900b20144374af18b6a10842a34aef879e1362576c70300492bae3948ae98b421f5a573c5990fad2b961f784fa95c71ee4570c94f15bf258c4b04add89fe1e8256dc4ff0f3d2b6625684f695af1e942a04ad58b3a1f6a54aca9503c52b4e2db84fa95a316643ed4acd895e2b32567c4230a8d2b362b68540911720244454acb8a062a22564c94f0f192b1e3c7894f12c6220c1684ac5855a0c5418148df899a201e40388de9587188c560c4cd121b243449e88dc957f0b4455ec8df1202222255dc96311b12ae619187a0956f0b443118ab594ae221a559c5f715631c843244aaf8e321f62556c64915572a144a64aa994c61e3a553c95112a624e2552c54f0f712a8e1f38648954317bc3114a9f917a24f44aa48679296219a448c3391017202c4484a95952a21ba54ec66f0f3522fe40388be95371bb43d187ca95331c443ec48b5929622d254bc5f70eed2a5640289550f1d2a4e4a6878e95231e3c530ca6111052a3e156831906052a362818a8b8ce62a263f3879a950f0a8c1b182cc950b25b44894a8388a20092540c3c90c4529fe2f7862094fb12843bb4a69888e29a253dc4ad09fe13d253cc63d0c76114c37d802494ef18f431d845307ad29d623e8a6c94e7089435d4a718be21afc34d4a6f8be21b1c34c491b92da246a536c283006929ae2f886a094d311243e44a678f060d242a04a658c121e12531c90914c3258c4a74919927a246251cca39000d297e02d84ca94bb04741aa4a5b86aa050c2a04a5981d6150252bc80512192956305878494a71fd40034a518af60092527c3791475293635986bb04b2292e224802494932084523c01d148b1fdc40a4a438e26192a3f8c7f1000d290630884230d7128fe0358a3d800e00743f8895b102528ee37a86f3004928e601687f512ba208251bc821005928d63da8a3390062592518c94112da2532517c3ad07521ac2516c09b09ed28ae0e586669453197c1834a2781021372512c10d0049) (ReplayFast.packedGroup 6 0x171458b855d1491350e4c6830d1345350610b86b69a7f13741d384f69a7b280c2a789f69a7708944384d39891e12245244d37862200440f34d358e0e0094699c3d50c7d34c613e8281030134be0e7866a9a5b089467a86b29a5733d43584d29806611dc35d8905044d2ede2fb8bb69a4f1c4c34c4d25827a03b2691cc851a431b1c30f4d1f8be2187a64acc9514321b1c5054d1d892200442004d1b88fe16e401781410e86195427b4d198c260ac43c24d178ea61d6c3584d15896218443c24d138c1a198a686c2e705da0ac40d74c958d821b445044c2f895e18141e9842309be1ac448285450dde28925c4c99d138e26cc4ad8a0c95f3137408d84d892db0acc259878492c70284180494180120acc4a0495d985a1ed436889aa92b70d8c368894512a72cbc3db494b804203b24a4c6b1120a1c3a4a3c63f120705c44814945831e2a1a4a0c07b127b0ba41738255035d24be2578423083a149c1ec84d8924b108c1dc49058d62093435d4903849206b2480c18d14fd23ce3068b8891cb1eb461748e38f4e2be2453c2711a190076453801c805b23cc016400791e6001a463c8f3118d206649788188ffb24bc3fe47fb925e1fea462c92f11891fe64a587f8911f252c447485f9296217a41bc94b106d20c64a588309023252c408460192ba1802425c95d109523564ae892491872574461487592ba21d2417c95d105d20ae4ad882a913f256c44f487392b621ca431c95b10c5216e4a9885a91a7258c64a482792c6209a022c963008923464b188e49127258c449485992da2162412c96d104922a64b688e2913322a444c484191522102084c901021105b649e816c8eef25243bb485b928a1dda42cc9410eed215e4a387768c03240c300484d920a1802255c8d50955212e46984aa90572344255416d90b605b2413c85902d9209642b816c82132134084481d90960422022c82b008900b6413802c90332094016401d903a007240bc81700391ff640c801c800f1ff400347fb8ff6001a3fcc7f9000d29ce30987ab14e529f62f88a7c90e31eac4384b518bde2d425efc4bd17bd34461878c00985f12f46174b438f562d0a67dc60519f52e6615b8b9899670adc6594af9855e2be25c7c60f171d299e3be8a66999f09246674a418f52290263fc44518fd343e33e87a09a1b091c14e4d0b856a32d2684c11d0b2e341e01183869a0b2794681c7150fb13406210853c99ff108435c4a9787e219aa4a1c96312862a5a67ec76708e61dba673c4210c161ce43584921927a24824b0c9610f1924763548544910b254c442482192c6247240acceb0e4a00b4410895d102a339c36786cd003933ee37786b1088a18e24b0c961129d33e609e835499ef01740564cf58dd21bac0124cf394761f2a678c21d06a5207e40f802c99df09341144ced8802100c1cc83cc99d71594674c36b0f71339e3db87b506d60da42b1801c99cb168c3ed4ce380ca0dac1674ce1820a0b3a40dc01d11e6206a66fc7710c3d33765b9893899b71af431f4cd98d821eda66bc54f13b924ee49d893d11f93356281879e997b32f43a54cd38bde27823fac7f5000d2916146801d148a21f25a1cb4306a522be4a588ae915b25744564cd18d7e2792667c171036105e60bc817706a533362a787b492c3258c4b087b6999709241a94cc98ef613d2663c59d18693316112835298bb0af462e4cc3896a1e12660c67d0f39309e1ae87b69227309c4894cbf8e9a32f63db8cbb95be24da438c35b06a6043c52647078df621c2382c70500461c1a65cc28d005a207c43d48b192b622c265bc7a90d6532d60e582fe996707441834cb18042007c3844caf895e15dc3e68b97195b14f412c8cab821e32a65348024994f04fc0a18a7a98db259447d856518da1ee25f2c60f17c932962c585890049328e2c2858700493286010802306fd327e0a18394993b124438986c10e95326e17482e50232021a64cc44f09312e6e2f78b9a992f19fc5f64c9592861dda649c19d0c7532462508bf8991f19e43204c8d896a1502645c25106fd322625684ff09b529f61e48a7d0c3e295c4a34c81831e32046074c87827e13ea1dac5410a860ed42134c858bde17c45084c83821e151240fc95b103d320655a82cc98ff0ea42134b518c922d4430f4c7d82322c2a496c95b125931ee15182cc921b1324486862298f31b1c3da464d836a193263bc6d118ed236e4a988da98ef0f2463acba70991313e3a58c4f126d31ce3d68c609217254c485483d92a620f2638c6af0a8d31be3ba84ca98531b445958c290f6922ee4a988ba98db03fc2e24c6b80f60b9a5efc00b009e2f7a634c6af06b5319e15c80ec98cb180c631c2ad0f09318615a878498bf0f242674c4f92c6313a62ec04f06a9316e0c782d098b31b445d041c5838a1992571c35d15c5315e1c482fe98ab1814629c7ab0f0931463378664989f25843da4c4d927a24ea625c59d1211312624883fa988f0abc3c24c458776310e3c48b61099131062ce87d6987f12b42794c3d8c0606a4338863c98771afc5f04c398ce218e2411c82300592ab65568788986f19b431c4c339866300a61ac7210fad30ce401879091ff240447f4c318d821ed2617c00b01d62f7a616c3630f7130ae3c586d1146930a6542895e984f25b449a4c258e861ac2611c0810195308651a878a983f)) (q (ReplayFast.packedGroup 6 0x13163b884c50c4534fe3ed838b071a37446a347cf8d6234fc3e74ab793b60a8c6a5859d0b4616844ee89f7156e27bc6ee8a371046207c41b8dd912f20c2c0348de11baa373c5d5818b11ba238445e888b059e0d845d88011078a122c2014dd580d20c2c2df85610aba2ec41af818b1baa0b526f0c5a3094612943fa818505460c2c03482d11112377e41f8011012202ba6eec38b0fb21c443938d8b13e5375e0c2818b17992ade2ce82a3031e2adc6eb8dcf1bb5375e55b859d0b7e376c0c7830b00d2354441d8b80956f16741518ab71bae376e4bc8dd98a0e357a6ebc18f061601a41688889100e317a55bc771031e16fc26184c11bae25e4283879f06122ada6ebc18f06160b446eac8891ba720fc5c04d4b939a1f5c38887db07160e341518d4b13d212842a58dd11a8e23ec47c88db10b62344264851b07921a545068d8b1435373627b84f507de0fac2dc802f03a9352e3eb87110fb60e2c1c682a3139612842a58dcd1ba2358c283897d1a96362c47d88f91302216c46886950a3537462a584a105460c2c0348bab11ae2384454888b0a3a0cbc1674dcd831e37342838dcf1a9623ec1e488db0991373e1858abe9b9b1e7c1848d63157f01a455f8baa9b97128c25287f09b9315746da4da59806260a6aec9d10cde274a558c4a10a962fe2255c6030cda2da45c88da48073273c01c89a2837b12a43fc4039807206f44c684ab13a20c34151878b129e2ac44ed4d3f880a3722608c623146e10fc5234ab1831e0c3458882cd06ba22d64ea87a3104f1f2c3e6858b14751b26370801d125512ae4e88dc30956276c4ec89d3031e0a8c27f882b16361e7c4eb84910d9222e43ed87d7071a0e2c38e8d630022208c2008403116a0e661cc83e88d930c2427f84ad1622304416885ed00b6322426e858907b20e9c69f8c3f1a360bdc33544ab93b627642f78643031e0a8c25684ff0f3e0c24608886b0fb61f5c59a8d8f071a0e2c38c8d6313aa00443d186e7103e079c3e4887b194a08c414741bd807212ac4ca89910b3a06f44ce84ff186a265c58d8d5c837b331c62087890d921c9c43381bd129e17c415188d31b8212a43fc8189041a209a364c59d18821c9c3928823071a1f6a255c03913b60a8c25684ab0d9216642ce89ef13ee17c40c784ff09e61e7c1f083091822245449b8ab113e22c6c4fa86bf14a520ae27f879a8d9312ac48487d70e42276427f89d71636274a255c2a3097e0c34255859d13de17c40c7878b129e2c3458888d30c42188c16682d1007e1b24365839d06c220ac5d844ab861a0a8c25f878b129e25345868b110fb61f5c1c6838b0e4a372c4f785f1031e206442c862305a200fc1df84aa9b970c343c5894f1622234458689d1061a0a8c2f8818f0c420b3435e868d06ba0cbc3e98dc98a92147a608cb0d1622188c60882d0807300e44e74dc7895a14046e2c09b09e900e601c8dc38b3a27326e0c5fd1b7f129c4694dbd829a172a0b6c919054617dc46984a9094e36ec325872310461fe4106818502d936ee0dc81b7147136e60a4881f1155366628084d88073273c6cc89db0072268a6d9c54d1b6900e66d980389b6f026c0424db58916170a6d9c7d70e4236c66c989d49b5f28546b38996807300e43eb89d90e22274c30186630cca0f841f88b911b4a275c24881d10f12255445e83fb1b5b0eec6d5c63d0c72095c0d64da98e2a275a6d2c6f70ec92e465c88498807300e44e9866d13ae12b415189d90f12253c5888da11a8636426d0c549180d36466c884da9b1b24244eb4c4b81360c0201cc501097e36846d2866d1b1a00e4625899a80730a8c30b84bf0fb61f5c4ec8909071a0e2c392830d0f12260c51b881f129e25544ab8011115a2c4445e883f11fe368c24580390b8a052c5238da786be062c1664039905e15442e08a470162062c01c4da58c2e28544f8899712fe1a1c18687891882004437b895512ae1c443938725100a22f447f87db071a28dc01688ad10d2368c241876b050e079c0f2815f037d368e2e1854d19d9368630b84bf13a619b44eb8d93143627cc4cc8d9513021e246208c070022255438e854d117a10042018ced07320fa445888aa9b3336644e68d9f8b3a273a6c9c7a30dda364c6cecca50f91366e25484a701a228e26ccc4ff1b2f1e6c33786791b1d36562488a189b271c0c30287a30f960954125863f0d661ae41e984791719364626c805b0c620b3c1ae87d29b1f35fc3eb4d8d921227d26c5c6050f461bb435887c90f9629a46c4c11d0b1d361e5008b1f13f93616034854b0995360e5108b1f142d360633c863a9aff274c6bec71913ad35ee301866f0cc535e625883d3077135de4698b769aeb180c31c4d7388de12626b8c2890e9d35be3108a370d92291a6b6c38d1ad70e2c5244d698f020c026b3c30d0f193596339879c9ac71e7c18f89749ac314346afc31f0f3d3576484899a9ab720c440b4039854615442a68bb106be0b4c63d8039061601ba6acc99113ee063c186878d1aa2253a6abc2a311a5355618f879c9aa705343fe8854918b053420988c510a935461518abb1622234c1688c7b0be617d4035806306be1fc45d88d4f8aba35361e584c89a8b17cc6a24d4b92f6351c4bc4d49909e05326a3c4a10a96170c2e28829103221540a680f501fa147426588db11cd35162fa8a38962f) (q (ReplayFast.packedGroup 6 0x1f642d185a10716380640f8823146e2ec46f083c11c1a1fe26a8cdcf0f4a144c4c68e010b32168c2d089d90f1a253c70a87d51aa2382470b4d5196222c34151818f1a96354270bc78d129e2c441d1889305461f2c3e4835d0a920cec19c8e0d160138563c6894f1622369c1d1895711fe2aec15187d90716207c4118a37109e2ec46f083c11c1a1fe40c282d100d2384e0a68d3e9c1b12940318ba48783128c1e084c89c031e9415187db071a0e2c4ec878d129e255c5868b1111fe0e8c6d38b171c2205340348e0d1c020b3a708c84f10a2207c6f08e0f9052170a706c06905a206147064dcf931a373c702c30b1c09373e4c68dcf1c221e941518e0f0b321f547098e17112a38543e6835d067603346464e158afa3862709c32b0f4a1c4415187cb0f920d74650857d18f60dfc44082510496202c19d80cd1c3a384c70a89d09c3b1c444eb87150e3227544e9860b196d38563b3876b0ce6126423685470d6e127c64288589c1f26347088e151c3215f470e8e0f13a138763d287cd06ba31ec4438a570d7a386e1e486249c332c2c51d8da89c2f1e94485888518f638061ae8e010f99385638887a506561f2c3e4835d0a9215f463d837f111208c412888ff0fb60e341c58e050b8a170c0a584831a721dac4eb4e11831606140c787a51c22166470a8e099c121c0c5288e069c1312d4656857d1616382270ac18f03061c443d2832b0f961f242be837f04a227446be8e130c76275c301871913a5384e33c87669c230a8c4e88d7d0f3a0c7c4ba8e0d1c1f1bb437b8d8d9b1a2752706c7cb0f920d742a48e0c9afb27446ae86791af9383603482cf1112201c47f8bab099e17142e18dcb029610dc5d84e099476377e5058715141136a66d489d49b9f26343eb85990b4616847048dce98bf01a462f4dcf8fb20e2c1518819096a381441c8cad00d215241688dcf111212946ef4e0b802202ba704c7d70b42168c2cc898d031e06140c587d907161e9415189d1104628dc25a8de1195a294438187cb06ba381403482cf1112201c5d584a3094a1fe2703c4b5195938164ba8e038a0e358a700c6bd0afa294451d870313aa27442f8818f0c4137fe25185fd10b537ee62688dc956f28ec247c613043632da1d1c2a306c201ac167404593d6267c511848f0b42168c2cc830d0f16253c5888dd512aa201415183a30089212e16780f706750e8e4cf8a23061a27ac55b8b1105a21c444f584af0a26371c4c3805d074628743d486050f0a0adc15c8dfb001e285c21187190d621b9451043a393d61c9c1d18a37000a17fc42588d2956f267c511830d03060614257899f1bfe0e8e6e389870e421c54393881f005a21ec434828f037e00440f24045933e288c4f5830d0f16253c5888dd512ae23fc4aa8919100a2084449851305461f641c58a37103e00b46e3887b10d2261c02282cd059e061402e80651bf21fd452384090bfa234c34c83a308821b0c21d8649051e172c0df80a703c901164f58dc7130e1f641c58a370712267c5118b111baa208418684af0546144c1b0832f065a291c02282d100ba2adc50e87a90c0a1e1415b82b9001e0e5c2118d790fea212c1f788d30bf6285a55bcc110bfa2ada022c4af0546060c16580451bff28743d486050f0a0adc15c800f07a6108c6bc863d0c7e0fbc3728686808b208460887710bfa17dc55b8a17006e011404784fb196637f61f7800e98231a6c21a86a0891f16842d18599133e288c257830d0f16253c5888dd512aa20145868a0f031e379c1b0848f0e2235bc6088a1d142e1ea430587851bf7371c15b82b9130e003c00883ef16cf2d9c0f1448f92aa201462687d9071628dc40f8a4710f6371c247828f1a6e261a6fcc84510ea084419f803b01ad37de43a8a369bdb180c3728dec9be31c4448487211be2288450b80790c0619b4332863d03a20f4c0074df58c0a1bc431f4df38022100a6f8c9090e42288450b87071bdf180c6f6c66d0c7537ae1f7866a891f1b4c247874a9823063c2f78c0f0e5630426b7c5f10e4e35ba6f4c30d13b1378e4c6832b1bc5379e0c78a9118f537964848a1e9bc71e942bb87cd0f92096435e84af13b20dfc656810f0232151426f8477077631fc3c686ed129e27445868ddd831e1892657c03913b632bc4e54b0184d22c026e0c30906161e7c2838976995b1e943e687c9195a1502657c32b19071e942bb87cd0f9209642578caf19061bb43808025021e04642a284df1b7b11dc63f4c838f4a15dc3e687c904b212bc6578c8302320094534854500923492641c259095e15dc3d284df08a60f6401283a9190500e601c89a29ad7169c2d28dc1156f17fc3fa8ab7146d0346250878d129e2aec46884c90a3a146c3ed87d701a210c42328d6a9b17154c6a64d598e5e198a01cc039139d2ef65de87d8956f0e2c39387d889570e9c27d40398072263455b830d095616742d185a113ba27e46ac89ef0f1a253c4ab8abb162223fc6ee8a371046207c4278d8b1baa37845d584c9099601ac52384371b7937862b0855d148d37561868da78546369a6c5c9dd061a0a8c25184a50ff206141688c7b00d601a4261835f029a291c69fc48b0b9512ae4c6830d13961e344ab88ff0fae34fc6ac89ef13f21c446c589f312121c844fa84ab13e13566186878d129e2c4458687870546063c6ac8d4b85a2) (ReplayFast.packedGroup 6 0x259c4af89691242202c47f84090fae0ff47318bb1067e21cc617881e87fb1f5c1c5838d05460d8c2b18e0f0b8a170c0168a37014e34e4434887f07fa37e2204c38b071a0a8c1b185a10faa208c51b87f9148e37e420486cd0bfa1a6258ac3630546221467189451b4e0e2c1c68c2d0f6e158c5d8881b103e24a42d087d7102a1c7436f4897910a0d8c15182cf0a26225c4b488ff162a159407e85c50b3239bc72dc4ff1ac52c5644b896911fe22146d3838b071a2c5469fc5a11c1e20a42b18d530b912c564428da7103228dc42a8a47029a158c69f489786c6221463d818505460b3c6d3838b071a30b467587b70ac6398c5d88a470ffa21cc4288833029a01bc01f881f10b6168472c833f112e23fc58a4e598d2608420b4c513112a259472f88871102222452b8805107e05a472c45bf80b632220b4cc2d0ac60d8c3db8ceb0a2616fc3eb83630f6e1af461685630a9233ac1c5838d0a2620543228b350e3a396c25787d7071605a436e88639afa20aa0b4cbb11036218c43f8929051e1b7c0c784ff09b20eec0ef81690c45396e4f287a91cb519161c5838d103228dc42486449cb71c4422c8b350e3a278c4f3860b0ce61d943588cf7888612622dfc38b071a0a8c2d085bf103228dc4248839148e08e419f80d7008233da72cc5131cbe221c402888112ca30b42b1854906c61edc675889507160e3472d8e731cb21f5c322cc2d0ac60d8c3db8ceb07160e341518a47102a062c11c86dd047e0cfc06b80430002000c42c86010c8a077a739c38b071a0a8c1b185990b4228dc7378a4704721b3c19f80cd172e1ea44ea4e6f9aa225da72fc9651cd90f8e1f18daf92ca2c1472f4c2f8e4a084234bc819146e20cc6fc806f007e00ec42d8697067d0ff6390828f037e07921f1cc2d19d615242b18c2f110a22ec58282a31b4e0d8c167805b148e0e2c1c6878d13d212bc51b84db09be0eec2428daf00ba004473583e307f936be4f48501130930be2898e6d111625644438805112a0d8c3db8c2d0ac61524675838b071a1e344f484af1cde1f5c388881514361ea46d786dd141a18146178e718f0a399615b82b9001d36be3eb8711112a1af41c5838d0a260a8c5238a37166a36bc3058cb7040e399419f4e6f87160e3415183630b32168451b8a4704721b3c19f8a1b019a1ea45cb4e6d912a30b42b18ceb07160e34151836318f6369c7318185148e206c19f8a3710f2168410888150fad39a61c5838d1cd139ae63d8da7030a28f2734c78d129e2c446d38a47146e168472c4e6787a613620b4c169037d3996523881b0ffa219443e8a371252212459a871d01ae0a3c36f8001031e06fc0ef4e638546369c16787fd0076398642480d69cbf1e344ec4e5991f6214472c8a369cbb2a446ea4e5b91f621244218819109e168472cc829029a1722728c1230b8902ae01c80ab1ca2273a72bc2a312ca257c442885b10160cec19c816b0d2e084400c818b01ae395603182d29ca72c0c724c2a306c6206440f88491c9230b43db85670ad22ec4448cda7047222444404e49854625944af88851016392419d4e518abe30b44af87db0b42168c3ec83630546202c19c82690676259444288db0a26223440c8a371092035c03582d3099605847164e4f80d60b4a722c1851c89392615183a3059e018c06b4e0585a6132c701c1851c5922362528063099502ae01c8e49139e0e2c1c6851306c6157c616896512be25a446d883d110a202c47f8e051c061e1c1518e0f103e28dc411888d108a20dc189806917560b4c26784a51c5a02440b0833f01ae052c2e583f90155380e15182cf00d2380c4b74e059c0a391a724ce49132626742af8b79185939261c5838d0a263924501830d0f1a393618682a306c6253c4a68adf1622224c61687b71baa31ec1d182cf0882061403184c31762205c3fc8859108621cc2fe80d71c97084419f4e499bd2391e2af8c2d12d223fc4b2888511b60e2c1c682a306c631ec1d18da7059e06140318e458782383e2d08e0e8783207c1e08a36807300e44d14e438be226ba720c9af0e2a26c271fc9b11a0626ba71eccfd093138ee3d287cd0f961c0c5284e398bde2a0271bc81f146e378471b8e2d174938de033805f07832ec41e087f48fef38d442c862305521fda71ac5f50be61fd201cc039139d38ce4fe872113fd23d63ff88f50b5138c6500871513fd00e601c89da9c5f37845d58e2d894612943fa404180820242715c889107e201c44388bd14ae01a400883c91c422e042e084029c53181431d4e0994422abc50b4dcf82ee089a6a8c4b50a0e3712657c78d129e2c446d383a312ae23fc0c28e171c120e341c587d5162d00e665780391b9e35447148d43133938a66a88dcf1bd1389e25a8e1109f638962da80349c230fc401a4b179c22053458b4e2385461e344a78b1105a201a46d383a312ae23fc4aa88050fb21f6c2d185a11c3e207c51b884f176237847094e21879213243b88a809c3f098c13681de9c3b09a4524484d91a613341cf884c9c031e344a78abb1c01385e3c687db0b42168c3ec894f16220e8c4498abb030a0a8c70b88931576062c0c2818f054615746f08dd7103628dc46987270e5609a4426839f06720b2c2664e179c1a385c25184c9073e234a70bc7fb0ff2212441180d704d20d02704c78d129e2c441d18abb0fae)))) (q (q (ReplayFast.packedGroup 6 0xe2c1c682a306c233846a482ce808b27642ce8041097e351402289f89a8b26346a2830f0f1a253c4aa88bd0b3a01046d78e0b0fb238744e64399802210041cc84029c3b0c3c58886011126166415187a50aee2e5c06683410b3215dc25787a5172e09a42d085a30b3228dc6eb8a469c1736bc187878d129e2c444aa88bd0b3a273418786011c15385e3a387ee9c1716642bb87a5172e12bc2d08d6d1baf0294008848b0802100c1f083bb09f6137c050810d0109351e51d87d09a8b2c040204ce18546338258bc18f1add2c062cc884d9b8e25d2020c041139d20ee15182cf06760ce4031812916010e7e1c5838d11e901060208dc3131a35144e587db1ba220ec4fb85610aba2132061c8c30942351c47d88f911b6216c46884c90a360e7c218841280830104061898d162e375c4e54e038dda1f426ebc5610aba2764426c06906161f6c1c5838d0fae0a8c3f98daf129e2aec58882d1031e061470e881b166a1c946eb884c962f2c5c4e54ce186c2338258bc56113b21f6c1c5838d1b5e2c5a061c0c3131932be582881d9a861e32061c81d1396144c06189d8903b20744e54bb990ea084240ec9d90b42144c6d78de1162a32ba061c5a10b4638741c5881c8083030c020898d139620ee3ed838b071a20ec4ec4845830a0b4241dc7f31c3a255c47f8e0e808301044c648378dda18fa020c041139518061518361177101062898041103a2762001c875108a0a8c0c78185042238b4717834111ae035c42c80030c012076034830b05461fcc4a78b111c2e0b42020c069061616841518b150082236c4428bab1c060b42020c5a10b460e2c411883700d20c2c41d836102960e8c40e8889008220fc056483b8b32168c1c588fb00d20c2c711883b096a01a418580a51c6e023c7054e378a2213d2711c2a315762c444468da71c8a0b4270ec06906160a8c3f98daf129e2aec58882d1030a38da061c98d018635164e58d4513b1385625a809b06020c1465982b903a6003c71383ef15a5384e19f8207196d35163ed838b071a36bc6b88b179ace255c47f8b168187272c0618d449bb712d46e24d458a262764657c30d195e388a061cddb018635126edcb051ace2762061cd71018626126b8c30d0f1a29841d140c380d60d841c48599002e35c425a809b09f603cc180877d056e0ae404580c3028e207406685471b9b0ebc0074d4591f635144ec8daf861a39726b8c3090faa16842d18e1513b135161c585a10b462c5440f8a47109e384a69fc3650f6e08e419c4cd78e3e35c258ac38d071628da548c82908d210022e3c6dd120100e601c89a2880f1f6c1c5838d0f721ed42e18e0f06ca10ec52443fd92ca257c454851d0a36034c19a84651a8a216a055c4070a3500e64c683fd01560c341858039139e2b546ed89f68073273c1fe830b061a02ac01c85c71cb637a41fe48c5895a026c1828301056e0ae46e6800e8b8f171c4318c2d12ca257c4b488a911fe376c2ce87d71396167446d838d0546128442d851b0a3a119434a83a5019e13242e285c3086e2312431c55f19ad171e1c5838d054627a44fb8d3d09421674616896512be25a442d88a911fe146c28e87d708ca1a541d280cf0ffe206446488550826053421785c687fb26341fe89ce9097253c449833b0a2e1f6a1fec0ab00720ff456a8b150f1a27dc56a884b1bb239dc4bc43fd87fa222c4b58c2d0a9e27321fecd3f152225141fe859d10c61f5a6a4ce0f0b8a207c07e8d4887fb397c6b083fd12f12a46548854f1b5e30b26e0c4ad09b936d62ce8e0f0b8628dc52387f5085e129c28d4a9193ee2e8c5488b071cd934fe15183631a7e2b544ee855f185a257c40583390fb21f6c58182690b46392269fce47139530be0958123016123b60938e62815702ac4e7489185460d8c61687b70882224444180fb020a0cec16788851129220e2b587fd11d516f60c58da7047e220c0f343e395220b3a0b4c4410ad623b472e801c815702ac289803902d230bc4c784af0b7a1f6c18483e315b626721f1c30f07c625ba2dec7db10960a8c1b185a30b4216f44b2895f110a202c167833b06721f6401d8b008b7b16842d1859910960a8c1b18c2d0f6e15242b185bd1a7e1e344ce84ff1912136461f805b07760f841678887117a0fea69fc2a3129e2c444498c7b06721f641218e1c985f30bc69f830d06161f6c72d83e3130934fe69f884b85460d8c4254d3f8a260a8c1b18d3f12ca257c442880b059e0cec3ed803b0b46035c42388311ce601ba69fcdb50fb530be6178dc11a7d212e675896512be2214405884a9a7f144c1518d3f1cea39de73987da9ceb33ac5978ce29ce716842d182a306c636d44b2895f110a202c167833b06721f6402e8b009b6b16842d18363185a1edc2b18891148e206c51b89290fb20a8c1b1872704d21c7c19c86df112a22144a24891854622426adcd5b00dd34fe5688e6e985f144c4f4830d0f1a2c561518363129e2b7c5888893185a33ac19d87db0ac6168c731416982d2263244bc5631b691026280840882d302ac01c8169112e2c541858e5a962b37040b44ad9948e34fc51b469790321a5c419800100dd225e01c80ab1bd205a2204c09b06022b6415b82b909b20e9c00743e38b32371a0b4c3e30a2605a444b83fd86c60a8c44282cf00ba338c63d81851b4e21b41c5838d162a) (q (ReplayFast.packedGroup 6 0x4946e84ea59052119c2004ea38faa35b4246874b087e37ca750cb11061a39ee3008e7a9d3f193c4e94e9d8ce61e8274dc5651d330d9c3dc4e1d856e3872457c3cd115e205a74bc3651d2b1b643db426d84c609b40f24e9183ca078c11d828e9ceb1b3c3db4b4f87c22d3a739c5fb036e192a737c4d91cb30ea472bc44507b1395600189a29c4712842644e15819a0cfa702c05b09bd37464568a369b6b140426d4da384c207925dcc4af0aee136a57dc7a31c05000e00189ce956f05ac72c48b98ace15a460d8d6c81fb063c72a8e348083206c43c8363054603f201cca370e2a2ee2001c98d0006010401c8ab715aa0d8c3ed85a30b4222e42af8c2d0fb20a8c4af880b067209a419d8965110a00b440c8a3710f2212472b84a51c5a035c0c28e4e91732bec3ed859915aa22e26a4c3d70c7d2bee57d87da965f2cbc6164afb86160a8c73a8ad51ce52ade1b182a3071a0e2c4e5855f185a25944b488db110a23fc47689751c1e2c547028d490b3216746a889cc91db0c2c5cf48b99cde27722decafb1ad903f654388ed117100e600187b1008200e43f680fd0b3216744e684af09fe371c61f8a7b12ea2adc050830b0a9215e4616808512ca137444283a7128a2a1c00789d103061824177c67914f103f607e87db06c60a8c1c6838b12ea143418f87a10cf219cc4e889d3031e17bc59a881f0b7a2594485888510b6188c16983bb00b6127c26e40fd8fb60a8c1858e7506c60e341c582ef139a153c07e8c2c85df0c2c17787d705460c2c73a8add06c60a8c3398d7d13a6320436e87290db635b2177c4af06c60a8c3cb879505de0b3c543894500b6060c4e884db0af229e430186051a73274c322cc3513a90bbe3eb87110a260e2c1c688871102222c402880b12d6205432289d5166a1ea417789d298370a2c36c874c956f3a4453d40fd92ca257c4b48885115223fc1678a871b4e01740c28db481eb006415180fd01ea0b4c45cc33f030a08422dec363185a33ac3db85630dba2ec2022c66f0f41000e4c680410072011400189da8187124438c874a80071f8400189d7139627342a5859d05461f6c3eb8909071a0e2c6e8871d018628da001c0030b7922de04d8507183516f64eb85bd0b3235444ba45bd8fb61f5c1c4871912ea274c18f8e148007275c18585130b7a1f6c3ec8b030b461c7c38a87190006221445d8da70c02272c40f8bb11a722ada001c89513961ffc51b8011092222dc0018887117a37cc20083bd07d1000e034830b05460e8c6d3800305a116f61c6838b139612442de85a10faa2c546d1849100d20c2c47d89390e9e0a2c6f085cb0296388c52388b9156d16f6248801106161f5c38e8b150b7a368e44288bb115a2ade1e28df28b7b124447d89391806378414585bd0ea1011655b804513b522b618586011b4e291a022c041115a27344ba859d0fb60e2418f8044915b00e402088ad16cf370c3ed48ad86161f8425f838d071627344eb859d12121f5c4ea87110e3a1c6458a89d3115a182c0088e950922221c4448805117a23fc2008da307c2063c5b34e9580221c644e987110b3a0c2c3008da7148e34e46d988fb117637cc20083c707c235f433142ef8c161e5433282ef03a21e1468a8e8d8966003a55bcab713b52c0602888c4956f2c043ec804106561c4425785770f4a1f6c2cc84ff0a7a2e5c26d84d9088a0ea4705807f00ea28940768031001e2adc63f4b01808200e41c48e9516023a344ed87d70fc2275c18f87191c2a274a74ac0a51d1a16644ed85771d2713fc53d8c3f1d23028427f84af191213647058085074e2e5c29f80210f523a3e23a84269d1b3a342bb89da9d1b1f5c25789db0fc21e944eb89090e3227544e9860b0f0a0ae415b800f084615147058c889a8b351429e4e8b8dca18e2020c03900821ec43f54e898c7e3a1e48186b89d0b12f415c87849d0719b430186f70c75316e02d8c5a9d0311ec2dc40418082273a361c48d0d861d2a73fc2b71cfb184c3c24e7b829e00445c08e79816201740484e778e7239b639d80349cd30adc5324e5f8a3a10cc29140418082276272dc4130a45010601c80410fd5391600883fe9c2f04f402c4b178e4a2c5a6f8c05b05a2060c0c78df1141d375e7058544808301044c64d45827a1512462c2b7001d010601c8e170081011628088c4808300e402080451bae396c72289cd061a1f6c1c5838d1ace253c4ab8b05162223fc6a28e690a9a39762e28e0f029a206442a4e45895e1f6c186838b071a359c4a78957160a2c4447f8d451cd2391440c8855029a172421c85c49c8b1f5c22c85b71c89396e18687db07161fcc6d7894f12aa255c58888d1117a23fc3008e171cb6273472e8b15148e15342e1842f0a36147c1978d9b030a31ea72ec7d7152300445484e5b895e1f6c3f9895711fe0c344a78b110c02255445e8daf0fae16dc2da8e45162a291c2458df3087a170a722c7a50e222cd43928e4513a6275430586e70f0a1ac4723c2b9056e108c0074e459432284c305878505720adc00783ef006a38be0e9866a9baf01140208dd7109a0c343ed87d70fe636bc4a7895512ae2c4445e88ff0c0227340088a911b6635b270ec1cd05fd375e25787a50aee2e5c42687db0fe60c344a78b110c02255445e8daf1bae1f5a705c10d009202126ebc0111bae2a446b64d458fb6) (ReplayFast.packedGroup 6 0xe607b8363054603f401c80f703b6220408441db985a15546c8410981ee30b42b48e9712b6159c3fe88f106c61edc35e855501fa0a8c2dd8a87059e060c26185a902520cec44a885b0bda1f644e88d7d0c7503f6014802b0b4a394a07bc363054616ec58180f7007325944af888510162a1c6d3833906763ab43ec8185025200e207bcd97112103d6281806113ae03dc0ee8965121603d436883c91bb903d61b181dd12ca22144af880b12ce31344b481e1071616ec0ed86d70db21b0407e839f0b4a2c546b6887500d603d40678108873f078418585991bb625d207ec5990a92155407e41db86c6221446d87d50e9620a458a88b9073e12841e08cbf1836076c7278a46878310dc26441dd86c61edc36881dc83c31f541c583630546256c0ee896512ce257c4428c4d10160e8c54382cf1b4e061403181e107821d2c36b86c11ada169402043c191b60e2c1c68829078107861518363110a0b3c0318da7074615542b380411bfe39aa0eec59906c630b43db85490aaa1b0407ec9d113aa27343d48605096a1e14723853c81ef018407b830b0b3221344e540f780c21f541c5838d13ae16641b182a30b76272c07b8965110a2a1c167805b1d7a27342d28b15103e20644278839109a22b467186d7029e03f441e8e7881fb077465f40f7939616641b185bb185a1edc74b85490dae03dc0798c8914f6011c6e3808481ef220c2d28d6c815722545c440618a061f6c4eb874900c21f5c38e82a306c62594442890b07160e3451b85bd031e1b4407e862080c31f5c38e8719121202ac185838b071a0d8c07b86d112ca242c0c786210be61dc46ee888505460b4c4af88a91016259c6268a3700c220bc46183fd10ae10f472d40619216063c31085f51bba221415182d310da28dc4118e3510ce01840df869705161d441fc81e08e930d8c3db86d10b7b02ac58f80f7861235743d040ab87160e341b182a30b7a25944af8885101622a454382cf1b4e1f5c48481850e3a28dc43a8211067e03dc01d8a471bf21fd42ac8d9b015516f61b187b70d821b5c6168e970b7a0e2c1c682a319c203ec4438881100a202c19f87d70e3a1d244448df7042122260c2816703bd212e0808e55109622226cbc5a70b4a30b474b85590ab6291c7014d9186c60a8c405833b1d5a2c0c0948e4898b71b443a5484b98b627641b182a3061a1e2c4a78adf1622224c61687b71d2e0b347568ce10dae1b040c28d910676212c0948e629b23338415183631762010443985171c95316e1b182a30b76287c1868de71ace36bc4a78adf1622224c61687b719c2110440d89290dbe25ac5c4c3390d1e1f624b5c94f15be30b41b187b708822c441868ce1071a0e2c6b685a51c9a05a2444c1011bd2275c44489d90fb61f5c38e8da706c61e2c4a78adf185a1edc67086d71ad925662ac855b1ad9226644c896a91130d8c151832b1102222c405896b12b21f6c3eb8909185a1edc74b878b0e221c7450d86bd0dae2e243028d6d0ab603ec70989f690af034c067806e820304044c64807900e1dda300c7e30b0213842f585e508e2112c24d41018c0239546cb89db0a06275c3f1832b0b323b1447688571d5a222441f88070b7627342d285a7103221546af8d6318b6272c2508069170204042654c5b8fc616047538a7b0bca011c089808491db0c2c6b14857939a16942d388ed18b6272c250885713a1316e15189d118b63a9a476c5a70b4a1f8c2dd8d9113962a744e98d630e320a8c476835d153637ec4ea4d9185461f8c6c8882a9d8b15c43d285e50f921f3408a8ec384b20dfa760cc8909ba15fc75fc3a707b13af6257856d09b50406080814e9bf73ab46fd4ebb8e421f626cbc6011caa276c28187e31ac6275c6cb89d105460cac185818f0fc61f5c48480111d76272c03483c905a2221c52b88051bba1d240f34ebb93aa1e8c2c088b50f92328470c8eb9822a3ade2f285eb08e2126a6cbc7e31b2d36462c084ad1b2130ee0c78c3a9d6b2af42664eb38fae242438c8a108c0318044c64e9f8b6616c401a46019caa18044ed485790ae380e51b8b1515ed215e0c782a31b4e0e8c1688a4700c6380c71a8a5710ad37ee51b8da7074622b474f8dfb0d853ac6626874a9d5f02840424ead87162bda576c70115d93aae1e48bbe9d53044c2f54ea78b023a9625684da9c0f15c47034cf38f4633ca6e8c5811ba13a8e0f381e304be0a3a750c01d119d393e15183611c9d380e1e586d31bb937463e6877b09b518066f48e0313ae18044ec85990b761e2c4a7895515762c4448c8da71ba22c0c3ec89750e3e14146e389cb07463a7c2d38ddb9bb6273274fc819146e23c42d484a1148e0f142a984c89ba316641c487d512ea141404d8dc509f21e0c25c84b707c20c1c00781b503a23a7a300c9d71bd227642dd878b129e25544ab8b11189a22f441f8da70c023a8458187d90e3e374475389ca9d4300447528ea29c0737a42dd832b13ae276475089750fb61f5c48483890e221c644ea89d31c06141404d83ef1966399400783070972074c27a85b31c21380e30587a30cd6198c0e981d10d121bb43598903044e18fc011824b145e380c2c083d69d431e2c4a78957107e1f6c3eb838d07161c7440c883910aa3a82753c0691702049440c8855029d3746008859909fa12b461f84f507c2023c20080b1091a))) (q (ReplayFast.packedGroup 6 0x2f825afc6f10dde0092598c325163702041734b1786f60df40124a838f961f241bd837d15052c1e3e587c90c7604745af4af386ee0de4652802508a61f2255ecc830aee1f343e4837706f22a46229802494c30e241aa4a43894236124b5c0e30a89256e4b287b6926704441ac492f86aa092c1ad49138e962a9c3c5426584ca059c10748f197fe0d6413d8cee917306a431d48b5961a24da442c90b110a22b631088918ee60b32444c7a9095e3af42b68e0b0a8224bc2a246018b021f243e682590c02009422788878bc217ac09b81548c03045408c860090db06a4432c6f10dde0b9417481190049216e3ec8857836a315a42ac60b1ab121461b4884f8dba1eda41ec5f5054a234a1fac6d10bde1c643ec87d7025e20f41fa864916a230a448a8917087a2c3456f893914fe1edc3a5810704822ec4414881e909b0c6417f43f58e321f5c1fa87190bde1b4449c893712162b7c53f861f0f6a1edc3ec8241078e041c41e884b948e1d22422c4fd09b10fd638c85ef0da21d2c3a6848d07ea187c52b89670fb21ed43db883d0e92041c11e8a46907b1c64368826b04c22c94489874c90730d8c2aa8835859e2af426547f78c1a1f3e307800e8e93119c34bc12f146d16f60e5831d04010ff626d84dd023a2bca197c5f7148505a6319863508ad03462d28b34808305a44ec80d1061a0d8c1c5838d05461e3c4a78daf1ae22b7c5888893185a1edc16785550ace130c4698e6300821a4c19f41db8e5e19920b4c0d106c6042472a85bb1bd227646f389d10f1e253c56f8b11185a1edc5438da719c205a44ac86bd030625ac59a83fc82db13dc23d8b3c829f11f459e40d18212395404889db029e034428181db06ba1f9c1518b1b1396274c6b1879b061619e44e8818f190231ec35e88870f92295c3bd8aa107761362068c0d1029f140c3f382a31636274c6b1879b061601a433c89d1031e0f241688ab51541034628187e71396053c2c087d316161e6c08980ad8eba17aa048c1090546395404880d106ba02b4511830d09fa27ac07e8505130d02b605689d882cb0f5461b40ad861a0a8c1ae8d67129e2c4416780ad00d214144ba40ad86ba0c346f380ad03b60d7418682a31ace253c58882cd030625543f2838d0dee37bc3e487a50f4605940b6850b12e905b64f189dd13ca1c840b681e18b4a1f5a0edc5811395059637b8def117a1de43d2863f0776272c6d889d3139a05b400883e707fd03464ed89d903c236bc6b8830d0546359c4a787e502ca15242b885871c1a273425080d119e6234c6b589d482cb1d1c1c58daf03b61f940b287d283c31f944e58b950b021dec3e986bd0dee0c346b3894f16222c3415180ad031e18944e582d107763812056c4fd13c102460848e550122276405689db061a0d746f389d10fca0a8c186835d06561bdc0f08571023a1efc4e6837f0942092c12a878b129e16f446989d50bda37d435c86b308f20ea45c641e18dee1f94151830d06ba1f243d287a3139a2754250832e815b0c340568de713b627443f282a3061a1bdc3e983c109420782197c32f0b7b2c4446982cd0bee060c1fecdef13a507863f286f70f961de43e985490f16253c58882cd0306311431f40ad93b61d1c1c5835f015a076e18682a3031e1e2c4a78955129a2c34588880505a2018c26287f711a6219443e85f50bde0782056c1db13a202b4197c94f1acd02b63f286f70fa6152454d832f06be0d8446883c10942169429080ad13a90f062b889cc83b7359c3f2832f06be0d844a788d10fae076c2a48571139a0e7e250851c83b71f343e987a50f461bdc4f78a0909421c9472f8d6c812327640848e550122272c18682a3073e379c0ed878b0b320c341c5838d054616ec4a78957162220fc167805b1d7a27e42d28819107221546e38e7b130d076e18681da873f0d742cc89db0fca16040a785e516621f4a048c1091caa02444e5830d1bce04241518e5513b6076e3f2858103b61dec26d81dd80b60f8a0edc7c902cb1bdc4e8414f8fca3742048c30d160e0242056c40b1ad902466b3835d0122272c3eb88e7065e0d7c1b0830d0546253c588814f015a2c546b6882f1cbe12a4253806f108a1fd2056c7250159053e4a78b11161a0d744e587d706be0d84186838d054605940a78b1703b616f46f8414f86ba0e7c056c1dd13b502466b387d7123e239c196832f06be0d841c5838d0e8e0a8c4a7894d12ae2c4441f80ad01222c546b687ff1266397c3b884a9094e1fd40c288251b761cb4205869f0882147a048c7d70e22239c197835d071a1ca439284650a46147c24f84a9094e1524048805b09b627ac4f189e50fca1e8c373860b0f9d02461b0830d054616ec16881850fea0242056c7d706c20d741c5838d0b760e7c056881910aa053c1e083fc8b7b1f943e98de30dee27ba1fecdd312ad0f0602d81da873f27ac4ee87e50b56381a0f0c1bf051e077a0eec7e5116902b64aa88bd1521024641a88510122053c05641db82ca3af426d89f90ef605ae3f287cc82cb16042b689f8821300e44c64101995e259207ec0690fe6298416740f782c208d410840f596f21eda030c165032900e60808e55109601844eb80f50a0600e4184836305463ab43ec8b0301ee063c36887b712ca257c4858885101618841698339067605ac2f98129007628e207bcd7d0f41) (q (ReplayFast.packedGroup 6 0x3fae35e86b119293e4609f8a749e930a0401a4d59814613d2691c0cd06b5024615f809080830afc020403983ae00e25c4c30b1ab120e6250883880070afc00144158c2210524b1c68b1a451cfe3658b888e7b0ae44b145918e7a00cc39f458d8b1a00842c8448586d61212020c1d700812e762f78b9c90730a8c41c4109857e042220ac4151e91226e151889a9b230c346c84f438be23d0a0b2c6f902c9102625684089a5311fc6944bd38e6e2f4a697c60f1a5d3d163d38f449e7b184c79e4ce78f52339a55bc239156d35e63038d789b9f09e46e74f4f88ea3e42316c62d1e9d37460be8dd09dff05c477f4fe9835a18fa7f3c7a519853f9600481a319353f8e1d584ad07ad3f8615d87849fbf3a6c6b64fdd8f7217141228fdb9d9e03fa7ecc59d0a9e170a7c6caf71f1931ce25a8c729faf141c19287a09fab0ab404d831706053f4e00480849fa30ab464d8b3f00123d027e7c31905c93f360bc82fe9f97157c610495386c6254a7e4c59915f93f1e0408fc586420ba27e1c31505c93f0628080849f7f0d8c3db4fbd864e1e827ddc241047a077a7a9c5ef1ea53ee60b881ae9f6f0dd43e84fb580b60bb27d9c2250d65337e55d8b0d19bd3ec60e182fe9f5f002404548ad961a2c444564f6f8be23dba7d6c4ad09bd2296452838e9f571cac3ec826b1f45213e1b2884e95c72b8c3c44fa989c2136c25883d89f4f002c0424cdf99be13227d2c4410876172a7d1c5ef0c953e860d981809f3f0ab44264f9d8f4e31827cdc6c70be22f0c3108f9986ba060c1724f9782de06ba7cac6d517613e4e102820302de06c27c8c3af07e53e3e37387c89f1b1c7c3a74f8b8ab615645234f898e8632da7c3c00901d9309e35e8c269f0b0c244b04f838ad21ee27c0c567078a13227bfc6390c7e07e43434f7d87122a627bdc06905a93de636c87b7047a1d327bbc4bd01d61eb42a04f7583460baa596cb2d1cc5117622e846b0e953dce211853c945719c45154f7187561e127b7c6bf17d52cfe1748047193503f618780fd00d22cfa0a4c1490b893db61d983f29ed70aac4694f69860e07c41804f678f12298c3114f6581d60d627b1c6c70c412aae555878c9ec31b6c3da4a358abe28d263ac6c118e93d7e2aa87b49ebb011c27b4f5b8abe30c27acc3ad07b93d5e07585449eab32742af893715be30c245ac49107921d2c45a861e9ea7157c5ce4f51875a0f627a7c3ad1e153d362588e669e97020426d4f498dde0f44358847d07713d1e33f831d0f393d161ba82af06a53d0e35f86989caf28bc72b4f4186063b241804f3f8016021a79ec7ab044a1ae2799c2e905ca04647994f3b855e3ce61728f3786e20dcc0124f358562182417482e50c7618f408c84531e6709640124af784c22bda798c67715713cbe3da87b90dae0d9c5d84f2b895a3caa796c6090c7d3cae27f84d89e53115408e8024837b129c0de4f27855e2c6a792c53d0a7e1eb4098810b01d93c8e78f87a70b0e328c5858f2186ee1f2a78fc7a70f9a1f241bc8b0a9e3b1e8c51d837d0f993c6e3e687d30ef61df426f863705d52f4e33a81c98392199244fc6db17a512161b18369071e227c5d840ff912e170c2e2848501fe292278cc56d17193c5e00e892b0dbd3c563c58a63177d3c4e03d808301dd306e2578c1b172d022602680889e2304640424f0f8e2626ba786c11d02220d5a758ceb112a93c2e22983d89e130f6426f4f07888a10926e8c24b1ba13c16128829c9e07043c0764f018fca1f2277fc249044d3bf61e48c429df71df41734ef9822203ba34bc45d0d2d3bde17382eb064606ba77ac18d030e28f2779c189054a0b425b0cb6109993ba60348ee89de3028c1804b2f8cfe2a22543cb2f150d36be3d5860b0e7636ba777c58117193bb60088df31cf60ffa775c67516453ba61e48ac119c53b9e2db84f49c8b0f247224ed580223b52772c5a70fb53b8e051830680cb0dac03282d49dc315546214edf88de0fca671c18f19c61dcc5404edd87123aea76dc3bf0be6188a76cc4ad0f093b5e0478b569dab0f941ff4a978e722a5a2dec6770b793b360e58cb51d9a07fa769c53d1da311fc3584ecf824604943ed4ecd84ea0a72765c09b0a0a2c3a764c27f03a93b1e14081d49d8b07541834ea785fe0c1c04d83289d2b15243da48378c0a20da73dc45b092532be1e48caf175139e61ba82ea9cd715543dc4e63894215542654e5f89221d3a6e0c5011b81396e111835a9ca7217c0ca4e4f84461aea726c7a314a9392e11483589c931e9c3e84e478cee1e826acc0691ab138ae7168a369c271c9440f4e0d8db63774703c43d0f69381613c82289c070da474a4dff8c0a18fa262c2cb098937ee25784de9bf316743ed851d071203341aa4df58ace1ed241dc83b110537a61cd8410913712846f4436d8ffa226c1b64df187e613ea6f4c069107133961c68ce49bcf0c3c07e4de38942132a6edc71d15d1374e0c48e2c9ba30d1c1134db186c625826d7c2230d65131e26382d09b2f0c340c785f1100136460c788009afb050c09e835690bb372c42e81929ae30c7c3d04d6b8be617d43f84d59831e38ac1684ce3831e0f2454082d10ee23ad265fc3270f3d32be3b884cc9903179c3c985e292a7254c1674c458dce1ac2614c3cb078628f260dc4770a892f8609b8156971b13f47524b898322) (ReplayFast.packedGroup 6 0x18d40108445228e452e0a1813b0a7f14fc3bd8542a28f00d458e914704f645263be8180a28f002401a8b1d01da09ec2a287830301451608680eca24b00c4892914380660e528a0ce55139144fe72a89c11d76270a82fc2b7006600c40048ce703a21e140c0905f0456007c076853f08ea11e45f3513d941e44f45104b4785462d1a89ecbbf143944ee25a84f296c32d843c4408b818e0324089808aa27317dc3255127856e00341eb907b224d44de0068009096a14fc076802107ad449e0c080230455446e88d89e0a24b1eb415d9127095e299489251359f9214f2899cc850c46258c4d7818f133144967e491270f5a4492898ca1b1d762852897ca090e42281a893cfc9224d44b650d8c35142944ae1919084a24b12bc00691250a7944a63078784990b321450485f7140d449e3d6800d096a14f420b83d6a24b105c1ec5123801a0f6a890c7ef0f91447e1fa89fca23b070c0c0511b8abe27ea88cc2e505d60c8404351179442242450e51158f6a272c2af89cea2270de4012511188960f5a887c43911054436012841d1a55408679b9020a21704fc09c835aa21315e464446b7942e15544f846b58d6e1de435a4d2d8f5634b2555caab1f453dce3d484bb1ee5296625e8a58a20f1dfc30184f709ea04b623d8f6c816304b4058472383721c8c3255105889611442f551038da22faa7fbca81111a133c7fb84c8a2030dec37f87ca9cf30abc73c50ff895e306c63f854483bb077426f50fd8aee12bc71d87c90dda2bb408781191836151463f84de848f1dac3b28271048e19ec14d50fb8cf6416287cc2ab10b143de3c082e898eb155463a50f58972027c27d50f38c0619c40ce8a76a1e312b42808f4aa1df14046e0808109b611446528b17034a0bb2876c80f002537060408dc0a1d719ac33486030d1143a630186710cc9439e0498328a1cb04f415a835b19f2092c1144d1d933e261c5108d1d1409438e15c803503a640c244cc3631f7e226419d50e186b6437e13c8306a1bb0d8c66c50db838e0c1a86cc4dd15f2021286bc1c7060943562e985cf09b1434e82384db19360212677c17f19dd43462788306907301a44db883913b5433e1f890cd87220e4c01a4a2b8c0628aa865c60f218219aa864c0a10fed431e13a876aa18b11fc0a18a6ca187028425c84faa1831cd439b8034a17f217c40b50bd8e0e1da285dc423208142e61568315196942de08a8154a16b0ab418a909aa167074c858ce1109f539ee1ff8e7b080542be1ae82eca15b080c100824f053942ae15683151fe142a6854811b208e021a854cc9b010e429e01283d509b1326e0108113193542961c28021022a047464dc49b0bc52c2664d8087003e06ba057c31100221e4458480ae952b0c440088a94a147142c82384daa143068c1744f3383563ccc31f50338b5e40ca84fc733052e1da284ec6b70d6205fc1134e138e4e384a84dc1cb060542662aa8520a12f1d843ad825a9523322479581191521424e8498540a12b12bc5cb90938a7a038c848c41d0049423e27f8c3e99e31eac1bb8cf0a11b0c743d0508b862a0ab479950898f961f242c48b16a10f1e9c3c24a3d86820cf415482ab06ce0d9451e508583360b927c5c7cd0f921bf458b4959929e2b7c7568f8b12b2078638e81e092b30e3474b8959103e3cba7c5cead129e2b7c74b87db1606169c40f8a371f163cba110c2210069420e1c48ad4a1031e0c0cf837b05d541ee0e881c30d0d34ce83d837b06fa34ca83dc7830ef60bac83d84d115da1f4283fc75f0bc941f61ac813b01dd41ee3c1808305d541e61bc907786ee009283ac7cd0f920de45764d338efe00945768d329e471f94791507384320d4a838c7310e6600d2837c24506d93be61ac835302763be253fc19114fe0914166506d8f461b9c35b506b8af215d401250698102045408b8b1b0f06136a7b1c5f11ec5419e00a81fea0cb0c6c6255063962e1f2c830c25705d5417e23d847f17d141763d486b0973b1b1c5ce505b8efe114c22a84dea0b306a445c863d20af114c79950558bca17a4226849aa0a70954828c11d0709413e12c825705d933ee3d18cfaa09b219c411504b8abe31e2824ca3b0d653e4618186671f2219926dcc1111ff533e60a18cf899db33b46dc85c8a08f15fc2c18024a08b0ae40048a8f0632011c49e50438aea1512820c6b90d6209f4113503f8d621adc309903d84f6089a81dc57b0afa40e658b8cf29e3b3c743e4503782360b9a81ac475075e1092819c41d004a15cc06e8540a0630284183502f833a34c2816c49b0bcd40ae2a584a11df93fee09c8ffaa05317bc5d4502782260552812c66d0cc9408e1e483fa91d717c45e186c718f21c9c310889f020e09043fe8a4711d628dc2d185a70ad540860718358a03f09d43b44295852a1daa80ec1b51f45406e2f88a30a033027c0075017827e016280ac46d19ed404e24d85e0a02339544d0500f87ea26c2806c2470535402e28184f2a0130f245a8500783a61992802c721135d400e45487db0fae146c1378465126134862f88d20a003111c2134fff937e063c4c54ffd803e165a7fdc04f01d931261e48c489ff317bc30f4f0f93623c3c4d6486390c6277c2aa89ec9fef128c0c48a3e9feb0e0c2a3853d022211442cb4ff3813213d27f8c1c705fd3fbe08c83869fdb0c741ad817703a9))))) (q (q (q (ReplayFast.packedGroup 6 0x473c34787b48a670ac4159800e869b340431a833d0a66002c00684bb07520e9c1e9834d0a8e1e948e18b710cde19f48e3918b09e5471e18c8d511fa1465e8e389e496e318d45b891970d0d473e61689b1186226ba8cbc59109e613ec09f919705ea0bf404d85db002a12040ff827500692dc63148b70a39b2c743354b7187122dc28e5d19709f5472617582e5062e021a8e1c53309760ea419e800b069a151c3d2877d1a020f4c1d3863508a219ec3368389238612ec27985db0bba431c27d813f0729471e75d89e2a387165c89f91c18236047417545339a020cf42a491c10ada134c2bb91c70a6646cc704c67d0cde39544e189c9137a27044e291c3186114ce2bb856d09ae18d42a483890a661a1c8ce8e092389467618a8b6c8a6719c42b684d70c6a0e248ce906b095e31941568b6d0a660bac17982f500b2092c8a4800ea38f0cf48e08d010c6a19ec33686790ada135c1c49131227e15dc2a482ad22470bac1ae9122a36b0fcc018846f2369471650d8a231406285450f90dd238732ec64e51c197160cf28ccc181001d3c3e4dc8109134938267048789129e1f6456f8f0f185a46628dfc31716d946f63d48e7f237533fe3d4821b006a184c67f51bb827e04ec00782b900b146e61b189a29a033f2468051b79d7e43047a8866aa36b0e543f590c78506431a8d9c7ed1631340619e84511d7e3404269913aa3630cf48d7c45107b1469e5bd8d1ea2471e244a78adf0f72276a72bc34d0a8d340619e845107bd0d36088813b01d90cf61c4833d1a02448c72b8ad1095e1ea45cb834d18a9395e7e4833d1a02466c72b515d9e6e0baa891cfc9224612bc19e87a92351448e680833d0f52448c1c1914b1eae395c8ae91a708fe00d28d3c7a920ba1ad43bf834f0a8945761418a2f001d395e3d4853d0a7e1dfc1a786b89a03395c8d3912322ba0cf43148fc90f52453c1c48b971a0203b400f903d235b2a6465b51a7867a1ea472b8629229e448c8d38d29828634a401a51a7867a1ea472b862922463dcc7ac4d018f5212f46808034a34b04ec8d1c00f097a15027acd19b23460f5a72bd1a722460cf47ac915d0f5246ac8d2800b006a11fc72b51a5a2460cf47ac915d095e1ea472c854501da008400f8f512081395e72b91a507b146ae25791a99cb214f28d3c33d0f520a0c72b88989eb31ea41c1914b113200d48b0853d1a5211fc7ac91a5804640fa8d1c023208122661418d41207d0cf644c919f067945ae3d68a5922d614f28d0c03508ee3d5a8cfc62918e53d5e3d684bd1ead3d7664484ff1eb943764e38a1b1446287c86e89b2a33b39544e18d03138930561598c1481573aec4e082a306c602ac7df519b888a0ea41eb517f89ea45fc89d519993821c644e25197813602840078511074e44ea8cacffb0a7d2dc627d82fd16e1464e03d80790702096c012518f939204244da433d9f920cf203bc07700b134761568b3f06050cf68c98395006631fc891916104ea09ec13f8283113218d41c4853d0a7e1df43d280cd22c6463c26d83d307aa3224007804f01c20c0c012830904b60d741c08ac5062e3c6427d917107c227643c88955117a34744b0833d0d1f270c36089c4867b1e444b0894f11260cf43ec868f13a9464e0188c7f2295463e3be889922460e54019827f18fe14fc8b1918f0016013c181877d0c6a13ec27a879907ae0fcc892867105d60ca476591919caa26da8c7c39504fe0a0c314800f074e19ac8c6c38922b1462e2819189a282462408489b9138627044e28f55137946264d889ad135226bc7aa89a4a2b3275489acebb13a522668ac84af11321eb489190ff01d645ac89a51878fd61dac340516b8752003a44cd159095e0e2444c87a51cb245aa7ffcfff1341461627e9180a2f712bc8bd853ea00b40144d651838e421f7a8c0c4f5187e00d48bfc0a107d6003a8bec31d0f3d45ee8b184daa2eb275439089d2913345648ae83951f9222622e8c5d10ba61daa8aec03122b922668ac84af224600cc017828304fe31fc29e853f0ef21df48ba88989e2b32546d889b113563c544d74899a2c60e2464480cd07761a04344866b074e003c0278303216a0c244ed8c9522de45e452b89d10c3e347c3b98899135d45e64aa91778f1227626cbce55138626fc4e489c7131626843638d96a2eb4564257802f22c6136c13a8283006613f48b85173943a1c8450b5171a2d21dac3c987eaa2df270c4df89c71e2a27128b6c32105cd45a62258498a2b345641c48ad10f5a0e0c8b4853ca2d72b4429e516989760f6a8acd1590276252a8acc38322b1459e78187d0a2cb043c7fd5163809245128b0c4bb22bf12f4007515b992a1eda4a5c3db07be002c4a5514788960f7a892c02100460e12891d1252246457401a915b0f5a451c8ad912522461eb4257915ea2b74494891915d006a09ec1418b1d095e456c3048635196e45248afcc7f226945760a1813b172e14fc3d48c7ea2b7456c30987a9229d45263bc9148a2b7449463f802f001a00241ec802101da45667e4853ea2a732548a98a0ea2af1edc4df83631355451e309914ea247449400691472246182431a9157006a03a40a1853f18fe10741eb5157857609fc8aac21f0301454e50e86bf1441454675d8a08a28f44948a3514f850609ec359514d933a271c01c89b2a28f00341ed83d70c12) (ReplayFast.packedGroup 6 0x2b4e25a8ad2853f27244de855f1371027605a803118fe08bc113833d1eb212bc6a291f9013908be0a091ee813b089c19e80b51eb21a1c0188c7f095e35141ea802f0e8218d4314829f0efa027432c8ee2813b1df4257802f17ce2fa411780e7013a464c02c51ef827214fa893c5af23de14fa7acc03118fe00bc31a8629224e003c07385b70a7d02d61138629016a1d56257817d8f5239c20acc7a90b5e2e5c90b81310ea61d542f340b5844e02d43d48629067a466c7ac86b10d7205dc398822102fa48540ac8306a3df04c42f34ed38f523b4a8d5c07f21453b4e2108ed29f1308848cc40b5816a17563d482270c520cf483d8ce70f52466c7ac92310d720adc659921502b305042a140b5816a3e2411386350c520cf4343922d095e0f542ea84d5235647ec0ac8ed18f5210847684159806a14040ac91eea3f700c40178e65026e050409e874300b2047c90451aba45a12bc3d4853d1e9e430c46287848bab12bc3d484db241e10847a785d5172e13dc8fd82f1242517568d59162816b1fa43d482270c520cf405a85d520f712bc73845d599ce1ea41eb8f592462112c65985af0266179a05ac7e91f121ea411386350c520cf4343922d095e0f54914923f093602d426a850b20f6175401a91ef8f5248ac29c811f004a085c149825aa0f71fa45cb85e7021647ba05ac4db0bd6409c05e8075016a0c1483d800e9f870ab47e1524596fa32da921cce1110545962d584fd22c948b63d4919b07ae3d6435886b924560084004922d00621d0a920c10f18cd459625a854122ca13e291fd2290f5216bc8d58540a4531ea421085ad0a79466665b8f4923313e263d48227224a0e047c48c65095e0f5a7c4c381055a44943d482270c6a18a41eb8687095e4674907811900f610841c2824b24523e2291ec339024e035a91dc035246e003a11fc74f047e1d2a91cc33f0676099c10852378f060734183523581c2003a919c06916c148c68cd9203a45600d2113d203044d47fe85f81929f0b2d840828c429a5f00d4697800e87071e147b486132431089e113868107063e148f491a924620f6c2e9c7a523fe174c3e452319f0a47a43d2822722413e169018f84a45f157c4fe522d8f5203b4110847f0a85487e4f0921f13d548ae358827d0d713e167c2822707061a02914c217001e47de0e08180a3eb06640c051ab805e1d0c90b5157805e1d0a821c9c5185a26c25c2c0e7001d0f763688fbe87071ea4673860b070639641ec91ed20ba410c39d813d00690e0e3058ce70f522e141ee838300461ae46a2822120813e169018f84a27b454c3c4894f161a2b7c89e861f22ad3e16113833d23ee46bc1ed8f85235643fc09e83d90d0200847fd8c6723e9489e0d282e4a44b16ac61f51ef8fd2179c09881549f0b1a043be9153077632d48f783090b3245bc7c29116a4470fd44eb4f85996a42e48dc8f8513b1488617381f905d5487e4f383f513c548368fc877d062a0bfc0f581c3001e011c8ce511f93f6447c50051f7844e1a22865c77d0ef2067c0c0824b05d52fa65f4800e844f0cf486587a9044e47a490f920d239e008422291ed0a8a483c6a287d11a4a013c63391f71941487e3d4877f095e3e3c1c18d16844f480c113521d86c60cfa90dc4f72433011c00745d18c26088465b4227a35e432c3d4920d239e0084011844507b647b42a2920f1a8a349400490710d6a089c26d8033052e17448b8521781ba039c904d2090049485609c80e7060e05dc00750e7860e0bfc873800ea41b4834865407980f2003a909c4f70f0a0284908c613001d483e29e91fd0a89483672c86850e5e182c82e520b9b9e0c1a904c48f001d481e8b182eaa40b3fec18350cba196480e25783daa4030bfc00781cd006947fe3d290ff177247f609e9162a197432c8f491a90f4a0cf472c83d90a8a00843e88d251ff63284024805523ef47d43428315233a07ac18251f58f0a194c18351a98f4a46a2865d1f50b5647d419e90cb23ed47ee2da85b70e7a00d470e800ea3ef39641ec83db0042410c6928ffb027a01548fb85b521b600d28fbc685060e194c4b68d96a19747d419e83d907b6008486586750efa47e483284e723ed47e63be8f68a3ef14a426d85b50b6e0fcc27b80a1006a42ac04250cb8d0a16d42db90e3001e074465984f1219547d68f691af067a47ba8f9c53f0bc604c48bd51f189fa2c3a8f7c77d1cb20f6429f802108963fec183830103e21a1465986590cae074c007848101ce00d28f6ce5907b2114429e51eb831e26d28f4c5771709479e2b68b84a2f3295c8bc51e593a231e44ea51e38fb247868f087190e2a28428f0ca130e4228628efce25211d477633c83d8a3b709ec13a825a9caf275436089d69c970e4415a8e4a867b0cf472b91d98f5a12ec8ebc3ad18c147564cc91d39be626028e8c21d0d71473e33d83d8a3871e148dec2bd23630aec007515d8c521e1272bc33d233e46c2694c2af22b934063d6914f043a32dc35c84210e8533fe09f8034869b29441bb8e3a867b0cf46808629069a1ea48a78cff0f5200346948e5699ff0cf467f84af171533fe1a687a91a0218a48a78cff028638928c5c52720ba11fc3a1518189a62e2a67fc34d1a0218a419e8b8b09ae134c83587a9229e46f467f91809caf12ec3d4800b0846395a5b8c57300490d367e4834c8d1f)) (q (ReplayFast.packedGroup 6 0x7f40cd800e83fb1a142cc82e903fa2df48c3524b86962df435a5241a3d213f469a522f93a21b1c4ea522d8c6a48061ea8d289a6b02743d691e9095e136c03d8d3523e71fdc6304d35a3d212bc26d807b001e02743d691e9095e0cf47a584db010601ec69a9201088a14f400a86851a8a48bc2da91f2a4030abc9164d35a45e0abc3d686290c6a0f5469a8f37240148be3d68681055e0f54916cf37004a48061a98219001d47ce157819b006a087c0e0829706a60b7c0ff51f185d6030417251e9a2460f6a8f3c55f13c92f665ec8962a35b09cc3b551959f5629228c0c0e90b5e14fa8aac86f063208bc9005123a33e0272865d15500693e5e5be905c9c1300d410f81cd0301343679e800e909b41749158742813b14dc42687a523d21f4404e8ca107b1027604e884d0f4a14dc8f487c90f261f4458b84451c1212bc9078bb8909b14dc04e833d1c12432c6868677232239641ec802108a2089c0118677109a13543cc8f96909b089c25784db00f6448c2db85b5001e00d40e7884c9ebb294c5044db79a062872686c09d1c1214dc19e918123ba396401084511a1a13fc25784db224616d41f984f71eba36da686d1dd0cfe34327cbcf9705d13436228802300423964892919509aa1e646865195844e2c643ca82e51f2f3e5c4265181a196027470485370fda13fc8be8682844f1df4113517187ea26fa89bc77d226d459608489aaa26f44dc89fc1d305fd432e04e8e090a1214dc8f38e5907b2112c865507ba4323d02704c53707b523167cb912505c914de04e86290a6e1e9470484af0aee43f43c2879309b6012c4624e098a6e1e9404e866f0cf218d4314833d1a922e2c8cd8021004648b43e8837f10de3fec32a853e8a6f027433c862920f614dc8c0913f0ada19e42a484af1ce21ea4704513f8ada46ca865c5ab23e5417e257920f21fe31fc3aac03122c514de04e86290cfa41ec29b875520be4642759ceb31441417e8f880a320bd14de83d809d0cde19e431a8629067a14da612c7a924563b4c6124537895e21bc156831916da1e1426a87a916321fb429b822f20bd14de29b8f4f187d41ee04e866f0cf218d4314833d1a922e2c8cd8021245a41ec3bd877d219619e433e866f22ca1e6489f51658cf219f433791230b56462289fc3011ff614fc2cc9209186a274a89bc795063e221a865d07b0efa18d48655123a32a13d2865d1251f9d41ee8cd8b8b0c5200841138cc29a630ab418c8b6d0f0a05d449e4d179442157c5004cc9a45e285a633c2eb05ca0c9404342278f0615146a28c66813b02741138577171519562cc923e844f27641138d31013a2e2c26b91810c6a18a419e866d0ce2152468b906b095e14cc175878504a2092c2948cc909e6196432a83f1050a432c007809f006934c604e82270c6a34c433d8b8b09ae27642b6854920f639543c489c9129e2b7c59c507b8a9214cc8914d3193b202742a482270c6a2e2c34384d71a61359e5bc87b89a6346743c4894f15be2ce44ed4d179a861e2c4a78adf231e2ce63dc85d3a37226da05ace570f690276113809d0f4a1f2405a866d0fde089c04e87a50c5241ec68b40b593b202d4113809d0f4a1f243e885d31a6212bc1ea90ff162e043c7fd87ef0cf6350c72a878b138627044aa872112321f5c59c8ab29a6318a48cd87a5096a15146a292411fcd174e05a809d0f4a1f2428985bb0fca345c25785d30a7a31fc8f0878912aa24643eb89d52496274a68bd19b0bab12d42d5853c816b1754113809d0c5202d433d922d095e1e943e487d10fde3b4c1f991648457081c8d640b58f4a1f243e886350c520cf434387531a2e32dc222919b04962c5c2578d351b9e043c08c8ad7177214042738329060902761138d310cda19ec04e80b50c6a0cf489b905f0456395489f89c71386262c4de89c113421c842fb8d670fae255409785a112321c8c451422b93b202d41138d310cda19ec19e8635013a44dc82f87890cda255448c89d513a612d43148c630c6a0ab43908ab3176e1f5c1f081b50b3244ec86184d5001e432c0c0822b04fa00cc1389170a26f12d41eb91370b3216ac2da83f324a6495672a89c3186a2702929c021055a494418b8511224a13dc05091c8a4a30ab46258fd0a26f0f5c010919b096a44dc29f8ffb18ce13ec18383f300660752927c72115662edc3eb924d84d6119c09788f4816f0bfc05b8306a49711645db8ebb025e492613588f4a48f142c7a55131938e26748988041136548362cc8d38a38b13d48bdc47b07e52a7e3c48a9f1be5417e2d584fd22f631fc23a8c3ea09b27047df89ac9eb31b043a64d31813a02d41138629067a34c482f868703ae12d43f48f5901360284007815d056e1e1490691e1248e47143c487d712aa24643ec89d513a604bc5db8ab304d606ec233904ca48f3c642d584fd23ab409c2f2505fa3360f5c010868723c247547acce651ed134c625a86350c520cf47ac80a1001e0adc82f8c7f006a34c469784f109d245ec89b4f599eb2389a91fd1e10fad48c64e18bb7138147567fd91d4a42b271408489b0a413270c08489aea3f7166429f51ef809e003a8eacae70a7d464e4aa8c4d117a47548c987150e961b044ed5193933637cc4c150eb83a62df48754f599966074c00782b9060d2fa672a89bc813b02d4113803118fe08bc04e866d07e6) (q (ReplayFast.packedGroup 6 0x7f42948b7f145d252e0fe833d013a11441eb852b0a5241ac22cc22f248224ba117c2bb04320d6a0fec33d03fa002c00684bb07520e9c1d6845907b63b4c692853d0a7e45ac3be8ec51e06402c1179179129508be1d4800b0c6a44dc8d6822f10dd3b161d484bb0a7a1df4006916b0a7e19e433f86731e063b144a54f03874e423a769c7a50fa215146a2878506923c0a692ced31a4a16640fe83a9075a0f6c22c800d00160cf48b39123228e0f7c01082271e2a008c01081af224a319c8c84f89a2a63e2451051478c6a19bc33e91370632494289bc66f0cfa4622891d16721d616641d484bb2246451c01783df129600842a282271e2a1a0c01091370f3244fa8b3d0eb0b320eb41d383d31e2a1a0c89ec1d316fb2df433550eb8b6a16dc01a502d8b6e477a7c4ca1d13d6283c8e78a049e4b479c4ff4d979b2e347c4d74f158cee48fa6cbcd1f1bba2662692c45903fa0ea41d683db0ce648321edc7a907b52d363d4922a88b307f419e8d251b2e0ea425d853d0f4a1df40068f7322d60eec22c86810d1242e465a89d1061245bc4ec913d1e2a17c450e4459a2ce0ea429f84bb0a7a00348b584590d1245a48754459875212ec29e800d1ee645ac29f800b1e4a0e9c1e8845922f219c43d286350efa0eec8d684f30a0a45343c487e9169a464a22cc53d0f4a3c9428985bb0fd240b422c89d923c21e244aa8919247e1f644ea89d3025e49245db4d9783fa34947c483a9097614f43d2877d001a3dcc8b5853f00160e9c8b391cb0cea45e4076801f035e46b46cb51cb8a7a1e941dd89d923961e228eec77d062a0b9a8e5c94f161a27444ea896313b5459e1e99166a35b3c0c9035167874e12ec00691ca9f1334940fe83a909763e2400683a722ce45e61178ad2a0ff41fc2f15169845e47e28b3c53f22d643ae8b18f1912953e260fe83a90976349429e877d001a3dcc8b5853f00160e9c19e86350cda19ec27d84f3045e1414781916305d60ca417f81b513aa274c5db891912aa20744ec4ec5805e08bc7624d2583fa0ea425d800b1da634943d285451a8a459a692c1fd1a4a1ea48b48f890f5216641d3923f0ce216d42db90eb006945a669287a923b20eec4e889db13aa17c436391790c3d34960fe83a91da60eb41ed91dd1a4a3e261dd859922a637943c4894f161a275468f89d09a4b07f476984bb075235141d683db0a8a002c692801f074e483433a92030fd63e24019873722d246b433552038b5a47a601a87371c5d477625d859923b248343388c65242a242490451d98cda48328e7c5f10e2a22d283bc7d1079e41da6f2cde5143546660e38284a2ab1ecc2674f89806a0a6c5334ed3a3b207f2533c47108fe1daa1edc4bb1a8a3b4c90141fd896a02743d681fd22aa47b20fecf8914ce0f6c25a809d0f5a16646de8f570a8a0d240fe87c90fc2003c894923e83fb02743d684b51f12299c6de854506924964894859903fa48fa891c59920e719bc91f41fd94ce02740fe84b507b63e243d68dbd0a8a038c68391dc9f2f02146444f8994ce12d404e87ad067a3e248b5925d057641ca7c4c7ad1b7a495c15d835302fe3182533c4b5013a1eb47cb912314b214f42a0909314ce03a412a8421001e184c7c45123867a027493292571cb20cf404e9265096a490462a4f97867a02743d68cc52246396492b43db87b612d404e833d233249947cb91cf24213e5e19e809d07b646649328f97239f31a492b4f9787b612d476991e91f2e0cf404e919924ca49127cbc09d07b646642cc84b50f5a498c7cb91cf088a492c2a252658f5a3cf429c8cca98d31e043d6853918d1498e1ed809d0f5a0cf46628f97239e111492b525f8f020c1a92dcb7d2219331615d8cc49f2f47a47cb8684a423484422291b18f5a484429c8ccb24820d6c10e8223004a046400791b1234149163d6884d0a7249041aa4f978c5246641ed809d067a49142cc87ad1f2e14e460552458c5246641ed84b5013a166462a8347248948463d6854506961ae2665c2bb199546c60a08058a3330f6c25a809d0f5a0cf452c853d0a82424c210821d233246c41a95199843a03a43d68a5914ce095490891989c4b0a6c3b543dba4c6496c92f84b5013a1eb419e92651b7a15146a2926924ce0f6c3e88af306961d4c3b08e2524d707041425269896a02743d692651b7a351492d82bb067a49a41a9821f1c4949a69319267239e008c0fe809d0f5a12d49328dbd0a8a038c1c35267a4be47a43425265813a497c25a87ad23d9498e8f4925f0d0149860e182ff03f206025ecca1b14462f64506525f896a02743d686291fc2496a704c2bb1c1149763d6853d0a8211140718024a4b712d404e916b24b336f492bcf57001d494e15e8784a3d312d48f4809d0f5a182c6305241857a003a8f4c4b5013a1eb48f490ff01d6003c916c60f1fc147ae15d860f2196073c01a51558c523182409d1eb133d17f64a7895515be20846268cd918621b04083874d0d361a7411e85fd1025345e68b89e69a6b208434d4ccb844a0d6a0fec09d0f5a0cf415791e903fa114426b906b1e6e332c69441fda3d207f427f91e9095e136c03d809d0f5a07f469a82af067a39648f685b522a934d6157915c83fb02743d68fb723d212bc69a84d5245a39641ec91ed1eae112c92081fd001e1eb415791878c1e330a0fec2af0d0a) (ReplayFast.packedGroup 6 0x284402080aa8203040459c4e51a12614fc3c186a906b1343625d926122bd34066268c9c88b30e248f1434d8166189c6394169a0d62e5a059c09d016605a4302863f0a760d34573837308b2294457d8379004a10747ab8d0c88b3181412a8d0108b22bea573c6050cf61d4c4818cb6869b0d343e4453986ee29420b4c1690a7247840598ae7224229441bb8baf0f020d54075853695cf05a429c80b30ae24784573853682d302cc04e863f0a724784728819d034e29443e491210fa20de40128169001e2b9e5738a5882d312ec25584190bae05a2728c5390d0d38162cc8c348a7331cc05985391f6e39442cc852b15fa238a29ccc730c5618243038781016619ec04e8e510b6a3b443e487d10ebe0de41bb802508ae14e4866835b1c0a439a768ca510a560ddc4978cf923b600d2728c6090c0e1dfc0078dff81d6151c7a790c2909b0af47b2453b9f6e06ac5284535856a0d621b9c4bb20b902ce1b98605016614ec7e48ed1109a108c29c85350a4e107466591b1248914ee1b98605016637fc25d84bd1a1a108429d9161044a332c65b914f0e8537fe04e80b306e637fc302905d1ca2343488b841d084208940d08cb7212600943a1914f1e19394615e80eb16fe29642a38d01229e107421080251ca200d288bc09d001e417621183b920ba11f44264655a0d6137a1b9c0b306e619543c0877f23c214dc5d78b7ea0e73b2c4ba4373856a0dca7eec00f097612ae2a0853d01c61064012437389560dcc0ce91610f092d4e01a800f083e2d4a34ec6c118621a7473ac549080a14f25bfc0eb14b224bc1aa854720d62dc408e8ad1888e165a255c0b30d0d0dce04e863e816712ac05986050cf602745bf863f035616643028ad10712496c071837317fd2dfe302894716fe32da728c13f02360162676c733044632da5b8c56f16e112ae25a84aa8b833d3c27d425d88421cc482e417986d239d2059c1790b3219ec04e85ab0b6a16dc12e82af1ca244b46e084bf0b5612d42cc86170f12253c4aa8957160a2b7c45e883f11fe1f5c3ed826f1fba1c943908a17132e27f44bf8c6d112e0c440088fdb185e33b426f8a4900b61b3c05985c10f693f762d58599096a28744ff8fdb09be01ec29b87849ca3027433d81790b3216ac2da85b704ba0afc195912d0f12253c4ab8b0515be23fc3eb8fdd0e42285c4f189fd18da33245e88dc9170341bc3dc425da25a394425a8b81142e265c50889ad13fa00d4186825d0f1e1f5c4a7895715be23fc40a87db1fb604ac26c84df0a02016c057897e9703394430b84bf096a1e244a7895512ae2c1456f88bd107e23fc3eb87db166a09bc8028721143a26644ff8c6d112e3f6c26c84df0a02016c4c080af00222e040958ced146e170452383690f713f6e3ed87d704de152483587b90b8a08c47ed4e51a25a1e244a7895715be23fc3eb87db04de40147ee8721142e278c4fe8815199239427eec7db0fae09bc50e89e513fe157c7ee8bd0a05b1cac40f417982f212bc255cc730c0e18242558ffda18614da7aec92f20d53c5640f887b051d21162b68844904b24645db4185830a0a940db88249da7107c01a421580463ff20bcc215096a05e429e8f4f09f613cc04d851082f312d410a867b02f20abc3c286070c1218ac8e0859700463b4c753c0eb001d05e63f5918d056a34241aa83530222165c011844d048e09f411481791d4d3b4e2a384471e6e34965ff835904f608a24a5d24f1d75085610a8a5912952d067a7854701d6252a10ac9db0ade15cc01284b5042a3cdc15781ab0f0a0bac3038609243213ec255cf4f07d72d0400742158cf615bc2b980250a9234947a789d5042a0e2489a4215842a0f8425589650f720d7460b4215896a151c0758219042a003c1f5822e8957245c582881d0955349625a84fb0142252e63985378c0e182400744ab942a2acc50d422f897607f601a80e90a8d027604e81fd08a20f7c0fe84ab233e14dc11784bb074e15f41d487a51a4a151a255c4ab03fa114404e894b233e14dc1d383a9097618d4117900b09e6165c3cc811b0222047417685470f5244da6f2cb17239112ae0fe919f0a6e0ea46f2857d097608bc3d285471ff612aa6f2cde50efa02748cf85370c6a08bc0fe800b074e12ec2798f031da6276a781c965160a45da769c54916722ff48e082eb23e2021a6f2d19f0a6e0ea425d822f03fa0e9c2a381111a4b3fec27d4ba18f5a1e0c297892e8a6312444ef44598f5a47442988458813b07f4269822f08a2027475f913a813b18a41e98c7301392a1e33783de929719e41ef422f845e16d44a58ba103fa149c294859908a20f7c314866f109a41ca117c1fd12962e842938451045e3afc7a8902d169a3792292cf5d13f50cf64cd8a21141627144d88983031e0c2c543422f83fa41ac29585290a4a0cf48ae83d3013a08bc9204ba1929607f4293859908a219e43398ebf1ea20f7c2db91df169a34e24a5cd25129643ac5d083ad074e379632a859922792f6613e82790cd52e860fe845117420f7c69291d8974334944a581fd0a920f4c2bb8ba11da607f42bb84d312960f4c69283ad074e14a429284510a9216dc63183bb09ee1e1417d91b717b21e244a78adf23ca276a5ecc9b31446271c1b18bd8974316648a9911717423792769c33d03fa3b16294852b20d60ad44974d259296)))) (q (q (ReplayFast.packedGroup 6 0x3e0e02482ea9eff26f4799cd6d1d3315a474c4e1f86aa0d4c0718f3284c3387c3ec826104d6077a7b5c6e9013a3c62492c61112493d960dc872b1f453d86220861e9e6708740124f198dd210742b784569c0f2b7c58686db1c0e3fe2781c5ef12aa24647d587d5025e192423388f49ceb1ea452890929bab1ea42b88dbb8fca3e3a6d3c41d08ad34361b58f82993b158c7b04c099d9e17225c0c3bb181202725b5c2491f712b9e5e8855f18da101c5c043cb87961b6c30f4a6588c637a2452c94f12aa2c3456f89191ec6258c63c8bc315663eac75d8241087a041c425485b961a2b7c7cd41318262042c0aa481d9566119c5db878b129e2c34588873f178e3aec097826b109600b41d188a48d430994350469d831e3d8a32ac82115be31e473a8a6e86e71c843be8965122e216c89c409181222762055c0231e65024604887a50f5a1de44a580ab06e61a1c0d4863f090f422c8928fc286e702ac0488779129619ec243863f0df61c1c32a8372890f06ac0d187ad0f521df41b9906b0caa37ec01282e11e823fec90c841923f634e21b9c7a922ea1ea41b9898d13a627544e585f70f12253c4aa89190e4639cc55987d91a720f943a48e2d1ed61fd21b9c7ad136d02ae04887a50f5a1ea43be8779015619ec24383730d7a3c0c4d18fbf13b50dce33d894b0c7e3dfc0f5845905fd02ae04887a50f5a1ea405589da869b01ec6fd40b394ca2b9a048c94b01221a7437686050c7e02cc1b9834d103a06740d381f92082294420e8afb004a043c5b587110d6640f439e800e96d71f5c2cc91a295cf06ac5288afa94cb0954376860503462c5c20e90408d3b1a744ec4895943227fc6ca874a8d3b207405991e101222dcc48f8d3923c61a742cc838913a6275435e862715da17dc34c869b0afa1014103853d0f06343234ec81d0166478c4ea89d30bee0e2469c91e10122252c44a87ef0f9229440d3869d0c7d225628985bb16d604bc48c86490c960f9c924481d8d0e02ce048894b0dee02cc40e88950c0a18fc0d581a314a2410457d841d162d2256048881d193a19ec69c8599055a12d476888951b76299418b8f4f1eda14f48bf85770a2120760488c9d0dee02cc33d894b15ce39544e389c11342262c4e189bd1a86207439085f7129e25544a687d7162224642cc85a30b422acc7398723146e0f841f290c30a6e1fd431f82a70306216401f82d095cf1bdc302863f15ce1f2471d825514a1327637b85711e01289e2b485671761024604889d883ef151c0888b5e812307dc15680911296289c18a8c9d10db06a4302886d0c7d32768f183890d3a2252049c093001d2d4e156863f05d2181c304907a944f024434348658c6621924cbc4af144d251e22e84671272245c55941f7812207dc4a58605096a1e14732842320ba2d7c246853d0222151a246c5991b1d04064a78adf160a0d8c7df86bd020107de1a680910b221a1c24381f703ae478424689b514420c3c4c38ecb140a12443c48955189a08fc3a78ead19ca376c65c448d869a02442438789096a47844a787d915be208491f8599091917f61f38ab2891b395c24641f7a3c21f641c4869d03ee1af42fe469d8f0214dc0508f688bfb12d43c587d9071a0e2c4aa8c4d129e208456f87d70b32144c2468a211226117424888f4891b3efc3db89b1135e0cb434e41f7896a1e1415c82b7129618fc7bf81a703d607dc1168305050a028c5a94487a3c2144c4e489c1138a270c4d08487061e25cc76589bd0f122a9c64e44878d821e2c3eb89130fb212442468487025e17f413388f490770acc3c24091812220ec3028895896a318a32ac4af01061952115c0e10a8102461a6883b0dca19ec4a5809104550f8e3ff88cf1ba908ae4d989c7133a181402089470fb1040644a822b067102461a6883b0dca181412e867b12960242058c36305460ce2048c5130202285c4e4899f136a4504048830d0b761e2c7658957130e20fc00887d90fb62c0c39588f51d9e02c2080c5130202265c4d689c106c60a8c1868e550f1616ec765894f12fe2b7c5888de7185a3efc6d384412485040625a86050a26040472a85bb0b563b2c1f18f650e221ac42118f4f218613ec05185d1001d0f8e4c4896f06c60a8c18783e31bce016c78c898e9ecb3d943ec4fc9861a0c444b84f6587160e340208971062200443c887d712aa23d445e8f64820318144a389a113160c343c58955117a20143eb87d90b323f244de90e712e6371c14f8100a1cf1684097830d0f16255440280111b46228a7e4c12f0a2616ec76589730022368c47a8f6590520f9c2004da38372368a4a3c711128e32da6eac3ff080210dc249483b907637544ec4c1186ca0d9c1968c111ad937563c48dd513a53b4615684b518c6181c304862b20f643da6eac955123227543908ab30fae0f842cc8dbb896a3ff4631494b8c62027241dc34d0cf6144c4a58a17144628744cf89b522820c342dd883b0f15252e89880ab8a2602ac4d089af135a39542dd87891077255448c894a81571e24289894f12aa2c1456f8b11112624640558e55185a3efc2dd84411da220ec4a5899890770d8c0208dd5061a1f643ed8b0319c220ea055c9551232253c56f8b051382262c4e192310e4202ac55987d707c2119c1f28599025e36ec25a82a709f6250c047809b007e02bc4b94ed1932e) (q (ReplayFast.packedGroup 6 0x5a429e810d1cb237ea085c0f30f5216641ef80e70f12253c5868adf021613140acc7b51f7e0a7a085c789129e2c344aa891915be05645fa87b70f6a0d9408089fd2052277a080c5a10b46157c2b1919513c5039e5b885e702163232070c0e101222742070c0e7013a07f434585992242075c3a3810101c2285c4f589c90bde2fbc3c4894f129a2c34262824302b20afc1518189124e21646e5844112461b820acc9eb142e17bc5f78789129e2c34262824312aa24644498abb0792272434587470a26056450285a10b4607e46a78f850d9107e63ba84a510ba057c0b08fa30faa1cac1a08339103203e4730415993d6285c2f78bef04861a2c3a385130b763c647c18025088203cc36441018f5212bc83581690a7a10745128dfa81c31e240fe80e7203a1ea42cc912103ae253c4aa8adf123207e4115825b0a920a7c07089551232253c56f800f0c26056409081010b423a6c2af856313c626947d5881f17fb21445d84101929e144c4fe903305463c0c080425b8f721ed41228bfc8457407404e87a90b323c645b8802504561ea42cc9093001d07e607381fd0f521664890825b03f23944070c4bd0a8214f407090909ca30afc4a7901d0b32075c8198e510abe272a728c94f15be40743d487b906ba003c728909382b2037464641598c2609740ac5033961a27f44ef800f0bde381c1e4815d17522a0436e819310ba21847becf8510352fd64a78adf137226f414f89c11ea62fd43dc41f9a24207f4073894f15be40742cc85491efa1ee4159835d20661074012811b03f24702819c2b3097a1ea42a38049244107e60fc82e69f6b060c7da501d8f52003430890ba9efb253c56f85490f7244841ae800f03360ac48e08e518562066c88c4bf58db6253c55d89b9159b0f24267848f820641ba12dc09d0f52166478c8b71004a096c115c4bd0455096e2cc8b711ee61ea425a85d5245240cc0078159806a1ccc2e840e78122274400f809d03fa1664048912101ce12bc0ac825b142e17bc3c4895512321ab4247800f01420ae427d91b51ed1123e309821b091e1c443ec83891cca4982356c7a90c22108c1dc8bf51a55096e2cc81fd01ce02743d49121159a2e5c12d9095009237ea12dc4af0f5214f414c80232226069438886ad1bf637043c4825b05be00544aa81ff1232424a566c0910b3207f40738159046244842a48acd0f12253c4aa8adf12322ff63dc87b50db639442d085a317fa30b41b39195135939464de8c2d13512ff64d0901d13812b363c4894f15be06942a48bfd1f85056625780230f5215b45668f7302b2458c78440e7803e07f43d4859901ce085425a85410a7a3fec2e043819b96248a073ce5103fa44847be8299003e1ea42cc913d097a15049148ffb01ce015401a82170702096c0f581f9060544f62cc90959ee60a641c08199801e066410d825a9efb1e244aa89190b323dcc7be800f0c26086c158848f23ea1c44849c1b51f46274a7bec1a50f5212f42a080492339394611881fd0d1644840eb87470a9239444938b791ef9249e50b89eb136a17bc1e48bef0f12310c0c4894f12aa129425187f91b962aec66f88bd124e203426786e100d2451a810c01308053df62a48b389ca32de4289912103ae07f411885bb057e3e0c0d2829917fa394412d8611042e09747be4f83942e27ac4e485ef07922fbc3c48c43129e25543ba8893123221740af81611f461f54235872b068204a447a4e51834a16ec14c87a90b32144c5fe825b0436085c00784bd1ca2151c2108f7d806a04844e9878912aa24647d588f51e062c0a728c2b31f0507f62cc809103fa1af43758cf51efa038c3c4894f161a2b7c5bf84c5141d2dfe35e87a90f6a1edc2a4835d1ca1131650b902913d507f604889d1224207f426285991efa08748af85991efa0a6401184af19da1ea400780eb057a2dfc2a384210fd612643b5839320e1407667591949efb1ea484a44c5895e166467687a90ada2b349148a5901d2457400741fda24216647be8789129e2c3455d8adf12aa246426287a903fa45a280bc7d907d70e241ad41fd8b3233b43d481fd044a088c25a901707d6165a80bc11b01c61ea42a38421001e1cc615e8b7f202e00d20fec5990f5240742cb841d0d6a1ae439887330efe07f280ec7a901c6047429a4ced8f521844211825d19da08ba1f5c41d07d533261579021004913163d48215226e3dcc52c901d13c6285c66489ad079213243dc84c5099d407610e800f0c260aec24791f50e2240727bec09d0f5216648908f19228a44f45b880251ee6296484980e3001e1dfc7be513d93c6285c1e487a9043a0a645209167043a1e244a78abb0a9213243b8913ca28b1ea42cc9121228a2dc48b4c4b521253df61128ccb1efa1aca8a2c5ef0f52166410e8299148245148b3ca59001e457e3098199057644728aec61319da00d28a2c21d0a9245144ed514f8f521dfc29691d0a28f004c21d8402a28b272c89ecae304b6060c5f74f19892e3c6289bc371053208740d2825aa26b12d43d480eb057a2dfc578835b226316dc11180349a77184c15d8d3aa25b0af45bf51239f4606d417f512181221a1284ad06b2129445e2a4906b0f7208741ae8b429c3f0abc79b8e1ea2271ea45cb8f73069a37ec90b9144a1cf39544df503d9c3e33c48894fb9962e1f4270fc7a91c3d) (ReplayFast.packedGroup 6 0x17bc5c084c508d212bc3d482ad1bf634541c144c593b63f6c4e7422b82021ea4048822a88d32cd44d186a1136d08ae2b685d51cb208aa22fc10101c2117c50b85ef0f12253c4aa8b0d12322e0423487d70fb61c441c48d3b098911a625787a908461ab407185790a89117e08084af01c2024489087d70fb61c441c48789129e2b7c234845f0fb60e2489a87d70e222b7c2348d3b04b60e2400782b51ed2139c7b94469a0d61bac88b445f8f52027472c896b19e90e063088cc2820304044ec42c7838e00d2080c68b01c2024489081d70e8e0b1c22f881d0202283c4f089bf13560d8c15187891bce253c4be8adf185a3b2c88d41018d16117c2f7846913d604044e489b517de090c15187890312249c4a7844111a60e0437044698d162cd423489b9134a1e24350c2a306c6253c56f8b111126381c616884f0fb62c546b68875020a03ec1698189247111a62f78b3507922fbc3c4894f129a2c3455d8adf1c0e2ea43ed86dd0d423ccc4d0445f940e278c50b89ad0f12253c4aa8b0d15762b7c45e88511a1a1f5c3ed826f108a2ec4496872d08d2117c8114845913e1dc47c0481d8f5220745078789129e2b7c3eb87db0e220e2469d9135001e184421189051a561ac435d80e3044643ac5bf481d8d16075c3a385ef103a27ac08089b507922fbc0c88189124e110437089231252372c7be481d8f12253c4a689cb161a381c56f8abb0bde0f245f78ba90486268c350cd0d03122ec46e588590cab0b1426642c793b602444e889d3058e0afc0708b350caa1e244a78957160a2b7c70388ff0fb61a844ef89b90f67213c7ef46a18fb6381c56f8b0d0bde2ea436e8ae71efd195616380e10caa1a8401280f3166a1f6c4e585ef0f12253c5868e0717521b746b689b68d4308c459a87db136e272c3c4894f15be381c7994655892e3daa163d121058e03843d487d70fb61c441c48d3b1c3e00848868611098b44d400740e181c22762247c3c9161a2aec7fb42cb899e13240358bcc858f1bac89b41998b42168c74d8fdf176240b43ec40e7909a0662070c0912242075c28980e1190a039c503912f058e2822073c0e10122321489081d70a26039c50b8a1d22e60b1e3c4810b929e25544108919176e2acc75d826b08ce1d241f2812f1046230c4338bbb02ce06ea073c0e701c20244890810b0f11096e25784d883fb0dc40d282af05c9042e642894f161a2e0456f81fd0216275436388a52099042e4a78adf161a042c7b18bc30306096a085c94f15be270c427810a84b70d747e1410b92aa24644a78adf1422270c7038fab0456042c2d085a31d362922115c4af108907f64a787ad13aa2b7c58684af097e166432a872511d5064e0d28fc281cf03840488c850a26039c503912f1412283c4f08789129e255456f882112322edc5598ebb04d6119c1f2812f0e9223d443a88c30abe2f443dc86cf0d9a304420886a082032dec26240e78122038464291210a2604040738789129e25540c98b0d1232285c50e89eb139213145db8ab31d762fbc1e48bc70d9608aa0c9cc8503ae1d1c4a789551ca22c3455d8adf117a064c642894f161a39441e5895512322b7c15f81fd17ea042c2d085a31d36412c5e88a110dba46520fec5bb129e2c347288c8517de2ea412187b281cf03840488c852242075c3a38789129e25540738b0d1232285c50e89eb098a2edc5598ebb17de0f245e386cb1a9d039e4a78955161a2aec56f88bd1ca2039c0c9c1fd0326157c4d78ba910a20b2a073c94f161a39441e58adf15760cac15f80e70216157c5e887b90792123c8aa410b93fa22944ff40e7857e253c19580e70ad2042a0c9c6c71751042e4a78b0d07961eb42cc8b7114b22fbc5d48243102e217c0c9815d1fb9040664287470462042c0808a17143a27ac4e48bef07921e244a78955161a24645e38bb715663aec115c26b02be119c4258c8d162904061188c850a26096c3c4894f12aa24640808acd13fa08ac4ff41018f12255448c894f15be08c415f8bf50f6628d474d810084b708c464281d70e8e144c2dd8e610f12253c4aa825b161a2aec56f81fd117a246416586211f7e1edc16389c3137220744e04e618b7608c428987890f670afc64281d7129e28d43d98e5193c622944f247b3929e2c345d48569129e2c341e589551232224c36387b31422270c5d888171e063eac540887310be03dc0c982a9067128d656f91e4821708c46428599021616ec10a8789129e25545868919146a2b3450b8a1d13d62edc5598ebb178e2a041e48d4f84d6057c4258749191b38b47c24acd83fa15940804a358f5a296400f82af06e2069488c410b8a26042c50b8a1d0f12255448c885d976e2acc9268eba821708c464281d70a26042c3c4894f12aa2c3455d8adf03fa22f412d82cb0f6e188430f8107058210f446984c111050b2e36386db0f6627941e4856901fa291c40788cd002639ea12dc9ad135e08ae7818eba83fb2c3455d8adf18f21ee44f289af15020f2416584ce82171eb4195801f0b320abc1b881a50216253c073854914b24462085c0230f160c2479d40e7857e2aec56f8c790f6a1ee44f286db159903862cc80910f52038435e875b0eba1bac67a810b0456283c4f080e70f1228d44fd410b81c21ba467a86eb0eba1d6c35e81fd0f521664048912103ae042c115c4af20d6))) (q (ReplayFast.packedGroup 6 0xf94542891b117e259c2798bb714de1a6c5e8850702ce264c4de842f12f51d760488e51095e15b428485e109b21d7404e4e5193a6024433c867f0a0612d48058b1907c2272c4ed8c851cc239444e84e61920e2a148ba86489ca30f24899442f9be6175421788cb0925387e0488dfb8a0612d45878dd589e63d3c6dc49298e0224a26dcc53d1b72151a49ac74d123624d26e9c703034218fa6e4c9cb134630144ba4dbb88f2109a6a7c7d115da18cc6a74da795da1f4431f825506fd353e08682ea9a9706a48ce441f8062002c20f80ed0a8d34ae12a810f0049349e20e86b099db10f47b04cc994a2064e3e28192998711f423c83b9001d2f7e0278bdf0a8e111c2a04c8d9ee608540fb4a41849229020fbc4231ee607dc80e4c7d8bee349a064c135027e0322638c9d10f6a1b444eb4347804211541a34c11897a44b25fac10f07092fce223854689570dc4255425d99ea09725c0c30d128914ae2958f5c96ff3c9450e4b7ba3721eda5acc77f01d631c442649258976249259ac6d317623bcc1688dcb0c3a1332593c6d305952b9e2bb84af0f4a1f343e48375162e114c2248ad1a41e37ea34bc7f50d2d2b3651d857d0f4a296652787cc946b136c12d8e0b21fd25ae10e884c925315ec3e4492784aa09440ff4923883a41e248ec0e3123a3322475c4b5055a37147ea8c4b0b6a16dc58e48a58f4a40ec78e487580b642ba417d04f20d5207639e822b001d029e11281808123029c04886809033184c0c047618226045417346c993ce0fd44f546ad98fa1f22350c03f00dd17566e590f90fe113161f08b26895708640cf9096891f151c08d8ad089170aec1ac446b84e21daa234c27b06a9117e1518858868f14f45f9854284cb1e942bb8b951f1e1f245858c7d021e43fc6fd41f987c213da085ccf50e663502080cb0d1622352c46940e78012021a070c7f300d22d644a740a793b2039c906809113a2274c0738091224232140eb80a70a261e24390810b1869029e07382650122448407080a70f4a04042578b97235214f46fd8f4f021a458c7fd8ad2820332140eb89e517de1e244a78b0d1752090c69c86bd13ca1ec43a38513068e27fc0fc8100868f1e94780426593a603843d280912242039c0538a5904ca0d1c2578b970a7a32b4074875b0ea61d843e8837720f20d2c1a184ab082e003c9358034868f30d464287a50f621d1c4f28bef0f12253c4ab8b0d11fe2ea435e82431f6e26bc79189ff1b921b8424789290ac2206a132c0e10f4a024489080e7014e29646428265095e2e5c29e8cad01c639643ad84d91bf63edc7e0426583ae1d1c2898f230f120d1c4a78b0d0f6227fc4f28bef1752090c22f81f98ac2157436440a7990a075c28985490af629442b8857704621e2413289d1129e1ec40eb87470a2607e40808c350fb62cd44ff89e51386029c58a41f995762c3450889e3178e0f245f7848f099e060c4d6805b233904062348955123222f44a783c917de310c1a38775112627fc4e181010b42168c15f81f884cb1e244aa8919129e2084642832b08d6281c8978a0913f61f6489c8649186a168413583e50e9221d44618265177511ae4ab88ff129e2aec245845f186a27fc4f28dc907922fbc24784cf030611ac4d7448b95762c3450889e3178e0f245f7848f099e060c4d6846b80b634a222fc45f08d30d1c4f2445f92aa253c45e8abb07922fbc2678c430306016c3ba8e7902020d1e390810a82032aec1e484cf13fe26bc24780690baa122c407902081cf276408080e122420244073834713a10e0e3d28a510a4e14ac234434793a611ac373809d0f4a17bc1a384af0fa21f246fd875f0ea604643c4895512321ab46d3802504961acc3c087db07120e0a1a3c34708d61b9c04e87a50d4213144e587a50dce3ee4345845e8d4311ac3d28dba868f11ac373809d0f4a1f5c3ed871107120d1c81e84c5883a115c3af87c8868f1e943c08cb7068e1f42235c6e70f4a29442bb85270a5611a435089d288d30ddc10e91d10f020d62073c10101c2448404889d113a613146ea8469096a039a162c2c516c1039e07386e70d161e9429e841d1f72272c22fc7890fb62cd42f7894f0f621d1c4db8b15105e235422f89a908d60f242ea40e7896a039a234c9d308d21a862b88a510462152434587b10e8e1f6c59a89b7162a273c4e580a7905e23540534101820227622eacb0d11a6374c31141018122038408089d0898b1b9c04e87a5095e15dc5cb853d0fa23dcc3e48dfb083a1d4c512921706ee458a080c6e7013a0402235c9bd054626a2234ca510dce453c07341018b321b9c3d284b5020215dc5cb853d09b237ec20e85011f72382a080c9d30b3217bc3c489551232253c5868513020211a43ec86491f4604bc13589cb08ce23d41e48bef1752057c1218a371c5a378462144698f1217bc4a78b0d0d161ec43a3846b0e56273c2d189cb17de2ea412188190ffe28dc6f088331256029a22fc789129e2c342f78bef1752090c6f080a78bde1e244aa894f161a255c47f88bd15760f245f78ba91886133c37084a51c5a006c2458fa50312100c053806c81cf1b9c3d28ced1cea0ddc14c821d01cd040625a85710fca32b2070c0e11a7204044ec422b856e3ec2080c09113a208ac22f80e1020244843c4895711fe253c56f8b0d0fb60e2434589d313b6) (q (ReplayFast.packedGroup 6 0x10bc25a8951195924863f087a51c761bdc49087c90c0e294412a8251191e44443b749518f4a15ec2be8a5116161f2c12889299c7a1dba490c7a512521bdc5834199885e066428187a1063210bc0cc85030f421e6c3f3831d16a106660cc831913b6254421784b50a2624843d48605191a1e1453b8fc302e6003a7c4c9db124324844e54f19896a3e920ccc9db139e26dc4e9842f12a21e84283879d1f821fb47c489cb096a0ab46958f19033227527e1c4b500aa01445788df09f832544217879d0a26272c3f68f8313b624864e989cf0abe2ce44b3895f12d2248447f8e0f1a7227542d185f70e42268c4db87d908be0e2c2518a371f7b230c716820d17753ed60d48fc29f4b1ea43028c629e6b068c79a4f839f063e927d8c7e71ef935c62878d709f4b1ea430286e50c7218ec8cd8e869f131ea430286e50c7218ec8cd81ab034641027c1c7a90c0a1b9431c863b2336069c0ce90409eff068c53b4f6ba3363bfe9158eff0d713c6678c85409d97181c31c495192a2140c7b5842f1d961e827bec3190f393dae4a887e7085e140c3cd4f5382660552774c30b1dd13c662a38215088e414481b85969d97274c18c831d1d952fd688f8a0492a33d4c4e789db12a210bc4e587a10abe141c78c495193a625445fa87a91ec3276c4e889cb0abe2e744ea4d2b821a0b9c17491251a552fd621787a10a0e12d415685410f0a043487b82e71a6206945fa410d809204340434f0386323c0a7aec5071f79254621789510f423d4e18c8de492a3141c2a489511e33274462f89a292a3254410a90510f2e141c7814a5f94be0b9a781c2ad05ce046c043800b2186028439e83f3151e09fc01883949bcb26dc18e8e5498bf272c4ed8b3912ca236c5cbcc5f12e9254621785490f3a1e6c2838319063a379478c47c788aa11343b7475d9caa26e2217c091085e1e943ae84af190615dc3c984db172e1364086809d1476417a3ccc9ab0d7e26ba2a1c10f022a0ed42a1846d0bcd1d7621787a50122254433e894b096a1d743cc87931c7632b452887c704aa3cb431f87810c0e3b460078b5381423d024b1c67d12961e9418c8963097a12ec00782ad03463f948508b5300fa2bb26fdc5e70842126a4a8c091085e1e946fd80911da20c747818951085e1e9425a8d510eba1e4c656854914a227444e989cb139e005438c85ef079222d435e87cb124e06d459289151576133c4d18f3380d225d278cce5513813c0e0488ed10cfe275a768c9d30122354425a8951085e1e943418dfb0fc232b42a48de5a1ce17bc72a90111372262c7ff89bd12e60f245c4877512190d1e3d287e30ae22f8c3e48b170892113c893834692a33b441568091085e1e9425a875d1fce1e4c4528cad12a215ec2be8a51034a3792315c257209e18ac1724ed1812210bc3418e1f8f4a1f848808a511f15258e33e83190c4e318a315c04b010d10be4e9862b0122258c33e842f16a326dc4e2c1091345258e04889c514f613fc257862b085e258c3d48705013a13740238d5121b1271670f80910c5610bc4e28c8522a612d480583e116a2283c4f58e9520112d465a88b7b12ca242c4e883f50c3e0f244f34e1f885e1b244e2c7a9138a387a364c6c91a2e3e241fa911a9c3f3dcc7328d019ee612d429e87851e9e184c861800e938b27142a48e1f1a013b2e90a918f16a20fd48b24d01885e1b268a98f890f6a1b244b38a0b13f634045044e958e3228826eac719141503b62a3890500aa03b45b7c03122ad27160488dd5085e0c746fd82150e1e12d480e881d1ce2184c00790c31e9e3db423e903e8e1f1154387462b938a024418c82ad16de252c33e8627015641ac79546278c56189c5a94b6f812227142178b6f0e0a02747288e61895e15b428484d89ca313fc8d94b6f855a0c6425787a91a321d6c68a91ed001e0d3403d8b6f20d527164ed80911ca219f42178319055a35448e38fe503563d0405089c51aa20ab418c84b50a0645fc85290a905cd0dce1b98c30938b10bc0488e510cfa398418c8ed1138a27544e78f55139527164e28a1913ce28040ccc3730331110e2368443093539860488e611ca139d61588fe49cc318143d4894b06320ab46318865097a12ec31f81a3001d39462178091096a39845108a0f13d61c646ea8e5122a640241f0900b1f1139864e8842f24451b261fa86c91ea62802728c091096a1ea468c82ad0f0a184400790c301423d3c1f98a8f0a8e00c40f591632339375621786829797060c5e54b51a2e227124b1c4ff0eb910be048842f0f5237ec4b14ac38a1e357a150c3c914ae0a8442c890711ae2a047da84cc94af0f2417382e500b6060c5614963812219e4217867f232212d43d4875a8ebb12d46ea84f48eb70c6468c82ad1a621e147a08611243110be4e989db0eba1d6c04e80910fce1e4c33c842f095e13642a4908f07c247944b28917156627523aec9d312c61d74048867f16a2295c4e44b51812219e433f875d12c6394427f908f07c22d444e18b191ca92d46363872115662d4448a83bb15be3a547954e51937e295e72a8a3389fe2c624b1c75d012219e44b18a0713fa28444f18a170d8e0f248258a331a3d258e3ae89db085f024433c89cb190a19fc3a384b513a210bc4ea419997a21b345e886cf033230d2217c3c90d8e1c844b19009120e243c52b83e107ce) (ReplayFast.packedGroup 6 0x157c5ce89d10c0e18240078d011bfd2d663f085391e3e15f45854acd845a2b343d682b5070212d460b8b591a0316dc2da82b5006a424c0074b598f5a0ad41c08c73096a305c6808d0916b2003a566c7e1159939f63dc87b716fe1b1c88d4ccb93aa412c4e84b97972e274260bc2bb1cf9123e4e989cf045a42442478f61158b1f847a3448f845a24843d684b5056a0c746398bdf0c0e182400780eb01421cf402c8393219a332c2da848e8a7714ec54748eb91d6026c18f862901151b26562853b963a21ba163c4e7058e0c0c1828781056e0ae41ca827b050640b4007422d845a1234059422d982e14ec11682b50d92141c29d87ed182e12d463986070c12003c07580a100b23fc47a083192132046c0464ff1863a33027aac54720021502364cc170a763fc4116d21f190a3d5436491e104593fc663986070c12441c656c0a1001d14ee60b853b23c232144e889cb195a275a71dc53d090215ec24e4bdf856a0e447f8484d93ae32b44e847998f3226c229dcbdf212a182430387810a76305c283800f213215ec2be8a51171641e45768e3b109a1e4c1248640a13303ac25a8f771eae16d4273842700b200840464bdfa12a182430387810a76305c3d6800f01d62f7c2da85b7006a424e07587ad096a425c050839100b20d5408c808ca0bf0c746874bdf896a13cc27a8bdf08ea151a60bc7ad096a305c1578d190702247482f4c17a1261ec460b86110c26417e007913501d62bc48664c17a126417c3d684b5182e3f8484c50a184ee080a84cc7ad096a3096929800e982f1ec43d684b5084630948148f730a8a43ac07182230d760a0c60b8259070d2dd604d8b74a127424c4ed5097856a354418f8c4b0b6a4332849d095159a1eb43c0909701d6424c578835922622d6284bc6130c22003a84ac4b51f392b365668538a1271f1483c841d1ead42463d682b518e60c741c08613001e1cf407580a107262bc483bcb1d0605418e28384b51aa2026c63985b51eda13da82fc60518e5201e4038baaa0bb1084828d1610a89413e5c8876e9eab282c50389fb141e3d545044d0585c60d624b5cd0513cd1f768f087dc923b0dd448e896b001d2476528842f0de62472612c4bb0846309482e922b23163fd2826c021003e1c2a824c605055e068c053503f803e06ac53c503d8cfa0c8c82c4963855e3cdc79d82e7035601f4012453ba07a0dd415787ad0632258c79a82e50a762bb4071852aa07b1eb430286ed0a7640ee31f809d0c7540de8b08c60a06724bc11450318cf23a2a2b0c5610297052c2e245398f5a1f2429c87caa01f26b44d5900f136940be211822ea05b108c35d5029842a1c3a7f6c2b506023fb418350218fb61f5c1c487111a75402633e88b89fef488c4e84e8b8c0a3a2a7f2cfa50eb53f7e18d90d69fbb1ea42b887e30dda1f227c1c6791f053cbe3b68c990ecd1c4e38989e4924319e4490406b80d6132a40ac72710292d4e74b8f2e923b1ea448e47318f5a1cc2300c7e30c0118a60048b528c4f18a43134fdb8b76000a783c1431e0d3f0e3d68c109c3f0c8470f4fc1894242626f4c7471bd10f6e21183da952306645484f1d8f463c726c9c2b9206117062e08d929f6f1f948808ca31f152cd636a8b349adf1c946b7491d923a0092398c0eb0e611806284860096a70ae45a946278c06189a7c7c7a720ed34961578d249e5312b48c24f07805e439264dc11b193523c601190628a570abc4784039857e00e2294c5290a5508be3d6822e9e07135c82f4e3d82864692714c2bb2195389e00690f28e4717dc3914e1f895a43ba4a9c2a312a52af63d28abc9bf7074c71348eb862e23aa085c01f021525ae3d5896a9bd3190c8f043db8c220f6a6f2c7ab23a106162fd81849ba70a8c90e4d2d89fa4892665d1a11eed3326158912a952309645484cc58f463e3a5f3c60f17cd3236304902e95e71e8c8244ad78f4e2bca532c1d31c2128463098d2c92a318246e9425b8aee096a218c43114c921363d6884c926b1eac66248b58f56332a2e0c7a521f914de15890a0885f1e9c7db43b5886237a20b2c60302c90d1e1d48f068333096479440ed8dda38a205cc03b247102ce2178199017203b405988a5096a1e94156875b19923402076c9b713a60ed40cc80b9085e0d1c3d289d7050e274472a89cb063a273c2f78719116a1af40768aaf07122072076c4b50f4a18447b98423203a3f9c2be80ec868f1e943f18571068e2f8c3e48ca11476043c08a8dfb0a7d0a1e30286ed0c723dac31d40b38f4a181437680b30c7508b64fe8a1312a2284205cc0b903320ed42c887a51bca12d456b853d080a17047fd804f0146007c08785370fa23f9c35e82b705f20bec732822d1da60a1414389d723c2274c4ea893518f9150e2248708817306642a1842f191a387c19287c514a2332415687a105ca0b9c0cf80b91e81387e646854303321f147814c8d9bca150c0cc87c114a21f8c2178c8d034e46426f2c1990a861f8c4e883b523c2275c64289cb195b273c4a889d4991b323431d4543833210bc2a18f7d1bca1e722a1c7a50ae20d1c5f187c904b232842a1837e991b19043038b8a96a3282c4d889831712266a4a8c6bf11690ed60cc87a5085e1f841da8f8f0ae225421dac1991c3e1f843d28b510ae22f8c3e48ca11616045408785e7092a0ed25a8c1990fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d72899c4550b1d44c63be8779196a072c7c84c79861e0a9c02e82d085832c347b181890e7e2b7c2f88c79178633b4160836b11a6205c0de8882889f1f2422785eaa25b11cc23f85e8a0d3020c192850d20d2032a13bd04f006609dc5c88764a09f33f4827512b855e0b9c79d808304ae0092820c5011459271e4e38953136540763028b5f0c7e06ac0d19041088e0092781c7a51e052906520901ca24f180c3c251218b6a1394831511f835618ea45cc671117144664c6831112e937d636b8df4a22f19dc5f64c67a382319a889c9eb13ce14c46274f5581d23d52886c6fb0ed13a5e387901c96a7035c0b0833e944f3a5c5138b52a20317c46bb50fd81ae0cfa87cc60f127943ce0d4832105c9412e156904aa1d3072c874504b812e412a877c6c505161d32872c05b1cf1438e1e48b60a1af0f1452450cb93be0f244fd50258c064092861ceab13a13d6e7ad89d4a17729e40d38024a15f182c33b81c8a1530c2486b8d42a14b157c59c445f936e117c4d14c3b93fe27ec4d48c3b132514c629889e69d871f3476187c8a13342642a350a1852e4662830c19920c1012e025800ea13311d41d78f549e5b068c7964437887a10dc2e15097943a17c4507509599421f42849cb910ed1412e18b830097ef120c5fb50378c12068431d503395da00943e882550c75298e3c48a631ff13b0e6588ec295af2b5c3e65029941e26d46c8899ea003180c7fb8c7f0c7241345254eb18d7e3ac43c44c258c060f4c6808c249feb12643b44fe1943628343638a229b7336e42138f5500423fea7e1c3af1a253c3630687849da70adc894499782ae044c08b84da852700d47a490a0842f085c1498284905f14342578f4b01020c94417850d064a265c04e87a09c77396435a8e590c5a1aea6e6c62d01392af655e825a95cf12bc2bb8ae70f9a2af478884de83931cec0e44db794ee36ac0d6802307ad341e0e5831d1f2232d2661c7e30f3531ce7fb83af205925ae059896b01392c26584893c98bf1cec35d4c118ec2055a117c7ad016608bc639860d0c1e182c60880e902860af2608c0b318e608bc2da87f7006a0e448714bbd94d23d5a15ec02f001e0af42ee4b8f971e00d2543c47b08fe198a4b5c453150d23963da86d113a11776819835a869f09dc139866484fb09e413e8664845f02cc1178a8d069d14e6334871117790d3e059834f0c16183c306877f0a7223940074539845e14e4059834f0c16180c307860d0efe1eb400780eb18223ddc2a383890a9211e423a85dd0cee194c822896b0fb1177633482f30f3a17743d04c5d9416260c774899a988f0fc4805496b9bbe25ac8a98db70f6a25944858bf38792365a5d0c21d0dd61aca1a7c4b5069e2e82472c7ad01d623947bb45978042341a117c5970f5a08bc3bf80b30c1e183400780eb0a8e11d4861434f85761eb489480b2845f42545d08597045e02cc0e883df1fca19dc33784b505761eb4623853d0a8e08541a78fa097431eb481b48e597e623925acd02d163a29d4332473188d21cc22cbd0cd045d0fb61418740877312ec007422f8f5a02cc1dc867316b23f0c25a87f716d248b45ac8fc3016619cc3d68ba1001e12ec62e83ed075e08bc2a3873701c619942cb827308aa11343b44c5d8f5a14f42a080e91b9a40b25d0cfc30f5a317c67a800f01c6458456743ed96b2085405986730f5a199c331800f0e6e3d2425d822901d2311c684835687bf11e423a8be687731eb40599001096a0fb41ef8fc320523fd43fb8ba119ce0ee25d0c0b3096a0f7c7e187f720021eb47fa83ed2052317c1dccfe1042a003c6fe83b9088e165c7868bd904510f7e05983ed096a40043d6857b20f22e841f884fb18ba1fdc1ef4ba18af64254305904a87db1eb425a8f7723e50f7e059803300621eb42bd8a5107be2e843c282bb057a46f466183ed1da638ea62fcc5f212336bc01a50638cce198c1408740a09723943fb4b5196a22802821c9e70e2a2792817c9cb109b27444ea85f1109940b63338f490cc54006059860318e53fde23c84750cc53f96332847d0ccd2d0618e8bde8167042c2d580b316821eb42d584b520163d3c2a387e70a0631cc8318f6d026212542f44b41821616ac059853916823e0e4e88f8313b52d0625a87ad0b562d048054e399c72261a7c4c5f70d3536de6db8a209f07488c4e94f618fce3d1a525cd05149618e2727cda3090938e64bf898307ea25f26ffcff713a5341631e82570c71317e5f480e91f8622d40074be9805e00c4817495d864e343a29cc7ad0fc615c45f1853906f241e42278a690bce17848c0850f02a924864ae904291d701a4169475d85021aea247c4550e150b1e04d831f20ee312a116ca171c72283a085c10b091e02cc2cc8d39045a123c05985b50b6e0b1c364c4b50f523f92163c67f1572139c364410b8216123c90680b28217248424780b30b6e16d4116810b058e123c8a0801711d627445f490110eba157c62f42c78f5216dc2da867f063a0b1c3d0410b8f521f846628a510a4e042c01a4921891e08b428989211f063e22475c50711d534063048fe088d311a41ac4b9d8f5a184421190eb0e66393a566c76f0eca09dc14d448f891e2b3425a87ad055e1e1484b83190c523f440ba800f0c0e34c45b5810d1a092b36566822d16b231cc4e587ad096a274c4e789db13aa) (ReplayFast.packedGroup 6 0x94295804911e1424e00f811b1ded3c9e1ba87a70f961f3422a908d055e3be41268ca5004a319c08d81711ded07ee15783750f4e0c9479382e505ce08bc03e80731c32092401281fb0f9611543e6507d9c8e01145b541fb855e0dd419282e50fc607ea70cc2af06ea1e9c83e41fb9fae30440fd80169a431f844eb87e3139e348485e89cd0b3a424c2a4842f19923864010801f1962020c6949021035d38663f189cf0b3a38643eb4941855e0dd43d382e505ce25045b5808320fb41f47a24cc9855e0dd43d383231992489c173912b00f6020c379852b01de00bc09d82291e8942f63f189cf0fc2275c6908577085e0abc7f3862d1e55424e3d383750fc6273c3f089d70b3a42f48498c02a17b1f8c4e7859d0f4e1f84157849f0f0a275c48487d713aa182c6bf4d2193a208bc4e58d211399424e15788f911a237e2648c54b11b3300c46c8c90a11b0abc1ba87a70f961f3454d8aed0e0604448e081a31a4941de3688ccca07b3f5c6088fd503e6005a7bdc61304421aca668ccd113c13a262b388e98d9a1ed221bc43709910f8e00883e2853b1bb43028e8884a7094c14e4521a07a455221ac521086a1ed22b5c8e908822ec42b582431ef5349e3d186f31a4d41062a584a1157d40f652791689f8316046624f118b02136a579c01f043a2bca75ecebd0f3d20ee191883a9d7b1e8433f87ec86af0d5c3be8350999f333c45381fe9d3b0ab482c48b389e2050481646c58a96128460691170c8634844be8995092216740088c0311f623e447e88db117623446268df30802146c1e283bd08c20fa445988c30826294c3628a471a57019c2654d218a9612841e484c9157623e417d4c11864a0ab445b8c4b026a304265ac677055a42d48648d06991b1dd418782ce978b28ac1f781cb0ce2180c7f290e91b26003c15b8cb3191a2e1a495c5e10bd2223608b81548dbf16047778f110fa51a460cc811d0c2218fc31d845107520274012859504961e8c35c406d89620f4c26f81990c7d00f656f8abb094239ac3da84c9048a040c21f8bb10ffa0074419892b15761284264843f11a20f241de86df111a01b401e803b11a61a447e0488d9576132421f888d229e1fc24a5c94b1cc1256e256850d20d220bc6e08f4b08a2164a442c88512b52e662848ebc9723007c2c948c5863220ee5c88b99139e370c5e289db107623146958077139647944b2890b13a227541e48d20907712d4339883a93f316744fc4b999a56272c5c889cf118a2f144ed82bf17322aec46d88f9080f259463685c30f6a1ee421d8245080e0db25ccc67300ee23146958b99079227425cccfd7099e016c3ed8389055a21bc65a8f9f0e7a2e645844d2b89fe3a72462c673166e13fc3398b370a0e2e4418c8bc522ba0ab43398b37118a139c2db8dfb060523163398b910a922cdc18c82ad178a45741178d2b096a3ec403b85410a7e1de43d48ff7207a0c0c0e88b09001644d401188c4a07b0ab418c80770ce6011c5c781d1027e3e7a023c93d008e2c227d8d1312136139c2a0483b90aa0fbc30587a91a3220ec0074d7b93be432c2644b918ce63ec239bc9ef13f21b1c4f942b39cc613340adc3c9141d036624b8acc80ef01dc33983191e6901de03b80d907de35ea06cd07700ed027e4ed8555139501de3398603001e2da406c807714ca40b203bc4b90ce6180c5b482b3207a40fc017809f0536410470b8077172242f206cc6730c06003c25c86650cce1c4439b8e11013e385c03b8707175e056a03bc2b301b201da70bc5b30a0613d20adc6030ce618e45b48fd7056640f481f8b91159a1f840ad8e171d39056e04f82b309fe1e5c27283d70042056c0a280e51a55410604f8661208243d283bc6730e6e1cd401a88f3014641060a1886e9fdf46bc26e4e178a66180c6f78b6903460b840078e17006a1cdc1a790929c2f12e404f8e1709e93e5e33f8ab8994f0c7c6e384090136410415b847b194e41da6ebc92f1fde0d525f0c7a70b022b5a042c4ff010a423217dc59d180502168b887e309fe12b43ca8677010a026c6e3904102da11ec57c825b17c216e445b8ca703e60c120c9c5491e55021633b917109fe02147958f9503263292042d1710f2a021415682fb194a1f1491342fb89fe12b48b8867d0f2a19dc0b680a101460bec27982ad0fc632240418dd7162e489c0124dd788a60f3c04e842f001e16e41158033193d0bee75f83a7167a003c2c48453006608ac2178394810b19dc0b6867d014202148478ebf004216247cb4085895a13fc33e8e591bae19dc0b680a322e21e543f1916f0b32346c2dc8033010a136c2c487bb0f820f645178d38810b028400a80850042007c1ec8f51053a00340d881ff05f61e148bbc7a31a71375e5dc85770f4a375a0b6c4ff095a05b28b8c4ff22f905b60b68a7aa2df19fc8b5c7e110553e5625684dd21b2011c0058a7b22f613da369c6d31f2945a63e686f51945459e4488a80a2cb026c045515f8c721e4c3e943e787ca0f9c51c414b8aa2052a8aec86313f228142a589eaa2ab1e9c8aa51578f4e1f8c8aac7cb0f920ddc651514f907a0a9436f85ff11a542260cc9088a28319dc3ce40cb855a0c7c040850d1f8e1e840f581fb05fe450406551478c16451633b8d06a28303246084bcb9796133289ec3d709aa2e3289bc3af226b3fdc213475d9b9e)) (q (ReplayFast.packedGroup 6 0x14248be879d03ea06b4566800d2221118e37b86790fc2118c565904e88c71bdc33c87e10ede1de43cd87c90bb61f1c4944281850209cc3b34277a09e09dc31d443188c6083c43c88c7005a169c218501385060c1a63ad1051d7d266e4cd8995131e26444cf8999079231d208bd0550042045c8094b3b896a2cea5a2c3d30c7d200e3c488031689460635e80f4a2df0f244bb4bcf8b022f3a6a3c7a31a8d44ce3e691330f951bce37991428bb31e843ce85030fd903262838c0d064a19f433782ad116e026c7ea8cf310ca3d040bb8c1101922c742ec909309e92d263d18b489eff00343048f7e950745bc1be8aed150618fa8bfc7a3050d36263e48d890f9509de13b829b849e0a6a8becc4f0dee1f8433c903f22e245e68278277053530de3018c36a2df1f2c3e68aed0c66470203ec07d22dd45c63f28ca3159a1f4c24b8b16a2df0c5c173508da11a1e8c3768f1d15362a0c08e901ca23f1c0c88f5169864a143c02251558b3a48fa8a7c9e30166277466389de9f9f37cc45e88fd1f9d360630286e51b01450e3d186050dda2a6c3e4811d004a09543488d48a1eb18143d186b91dfe240c83c808715f5436633b8f5c8de71e8c37987c914d2114414e43478c0a18e431d8eff12060d1c23c86b2984b24d408788b4966b30946d5461d8fc62b0a16acff1224d03f63f9894f16222aec034830f0daa0b545b080fd0eea2cd216ac069061e3bcc30e8c7905aa041c61450cb8fc61f22864c13502660c1a853c2af06b1424e3bd877f210f1acc23c86b8a1031acc35d84490849416611789df13da415e2508ee89fe312e425b800e9f471dfc79b82df09b6114426e4e5b8f560e4472d4f1fa0f21f842c48f1e9b0f0fc4543908e998300c48a14857963e275a043c9cf045e163404387e1139a275c11785490b1a021c3f087c110ae370c3e287a7094224ec6018fa3099223e433e83bb11a218e4320851d0f02181430481a7019a392c1aa48d994262364503485793be08bc4ee858d010e16743f089e70fae410c38c82b5228e278a043c22f0b1a2b1418e8d87045e021c42b8cc11f4727444e68c9113ad361e42b831d2282361a6bdcbab12772aec47c8c02810f021c18e9140810f08bc42b858d010e0c743cf8afd056a08ac180873d09c6003c3088f9c810f278c42b8549010e279c4ef8ff10a6233443a5893b0b85215e117885713be16744ee4857845e2734250859d045e15247a382b5063a3fc450091411d9635ec4fe88d70e322a143ec88571f453fce2bc80b29ccf142479384db1cce01e27bbcf731eee003a7e7c9df13ba14c47ec4b2d965a3d7a5c1c6031706415c31d4acf89762b3a245c7ab044a122a395c72b07161f626dfccb7206a1ad2149c5f91b7d0a16856802f0525073e01a81cf04421cec1424fa98c1a0fbc1a8c4f30b623dc210cc02304323cdc1a84f7189ee22cc2794f27a08e429a789c0830b06136a77cc257035d3bde543902c9cf319c473c4ecb93f616744f74c879bfa19ac6438b1c9d5319947f28740990f050c6434e798c06416270cc7a9241d356e3d480dd0a892cd60838b349a4b072c33a81da99cf143c545490593d215544fb470f9d3e13ea12ecaf108421ea42da84b50a7a044439c860b19ce241412e8a3b0e1d076e30581da9a431dec7f94cf3862e312a664c083004902563bc8b690ef630fc27a809501322e3c6fe40ff84de03fa661c77b07e62cf400590d898cf3aa444347618efa1d840aa488d911a1782627c6f7169530560c480011de60b340818d5a83fb0c540fe8ca5085d2c1e6e786ba949b43a45e281cb145629d409f8a4d06052b4633e8a2b0c06341c526c2b9056e37f2512d06b15a125062c087cc84df1f5c13787da923b12442a78c4e91e31e9c8aa8aed0b0e0de43e647138c0a1bb43d187c90c7213462288b068967140c661434d8f461f342c38cf284b71ad4526876b076e125421240878e26279a026cca509a24202024c8f11a4207ec043800911e21f8c15783750f4e096c024834d15f61bb43028785001601341738795171618e2024c375055e021c02488a6869b0abc1ba87a706b2349400f8023049a163c217425b810e23c41578375096601ec60a82e703561e5c65284da83f7021c0058009045e12bc85e8f771eae0d3448e8dbc810f23c43f081fb055e0dd43d38c67085e096c4a0831905ce021c0868cb106b21a9c112800f096e31824a0c94118ce10bc38186ed06ea096c47881fb0f4e0434692800d0c1239d40d1879514ed25061ba82af114f0c64173425b98ce10bc478837504b62bb43808083225639e43cb863709c1096e70c8c67085e289445388f1085e1f84765870908a6096c66489410f2a2cda765ca3b0de6020c7d448a791e21f8445381fb055e0dd43cb879305ca44ac00a817116d61bcc1148279040528964788e1918ce10bc1ba87a71e8a289489584531e552896157835902761e5c51284b1095e3c4c78584e0944b136426d845314493866633842f11e20abc1ba8023003e0934381912b1c321e5c257825b1ea2421a633c8f103f60abc1ba87a70f8242f477c8c67194a09247e74c6798ce05c4124800f1d96046c84982e70c0e1e547b886389d97003c043802505ce3bdc22887951d9523c61ba87a70f9a23c479390bd8aee08ba478c3750f4e1f2c3e68455211a0abc004909319e6) (q (ReplayFast.packedGroup 6 0x2bb43808585139e0284101814f0cde1dfc3c18ff1095a0d1c14386bd0e062bb4380858503ea152425a89d301b613bc72a82f10f2a138c787854b13750bc605091e10d7a1e7c18087c307120bc475d889481b7028414387010e062bb42c2849d096a12dc0a7842b0c661af433785910efe1e0c7f884ad068e080c30087950f86274c4e78e5523c20bc47f887830efe22544db80db1c12381424042f19272236c8f183891f9a0bc2300c2870e062bb438085850d7a19bc0a780a10c0215240fac9d3139e275c25687830efe37a4248874b126e24fc56f88ff03ea300a300c79f050e1c0c57687010b0a18cc35e877f0f063fc425683470cde053c10180a109c6274c90a90110c8a166427c82f70302081c3008109137918066f484910e9624dc4108f8913a9161605087e319463ae43e642878efe12b425b82870fc6432c3e58585194609546a443479cea068c3ca8a82853b16746bd4287896a19bc050827784ee274a0a7c20301421e8c30286ed050a19bc14380b3068e1bcc3c987e3029e18047f884b709720a748cd88371206424c35984250e860084223802f050603bc45a8da6853b12dc7f886ed0f460a7479e8fe31716328457d414f8dda18143d18f4f053a053c358460189e613dc0a08d1b0b7211dc3584347850e0a1430287a3211a1e5473a82d79fe2318a143c2850cde1e8c27f84ad16920a1c7958f9515f2012480e42878cde0f4c580816c850b1bb43d18203096603b4142828709fe12b43d08b4905ae05cc02591bd17720d1a143c6050dda18e407687a3050e466c0248e86850b1814376863901da1e8c1e983d107520a1c02490f48407021433e84b30406181c142870d0dda03b431c83d1075243d2142c085050a19f42598601229e2792300c67d1eba021425982850166080c303870d0c021ddc4d187e10dbe25e23f0ca4313991dde33e84b3139d180633e84b3139e021414280b30c022732386c67d06463a72101c31d0406070c007873d07123fc415c8b4901420a148f142038cfa3d74050831d002a080c85682751c3a364c00746df810a028405984a11486118c59089828c0302842a5859d1276275a271c7a720e9118e4bf89f113fa36144d640db81b633e41aa813f09f10a1651581cb0cfa0fc43018c511eba0054050831d05090bc64dd89b912e6290c4d04277939a273c59089d683eb273c4e5859d139a3f9c59d8f5b13b505d64ed89cb214a273a056c601014305d43f080a1163213fc4e540a188c61f846ec817504ee19cc33f81f5139613fc256879f1f2a05b405080a305e225bc3d189c1211e02b42cc925488c705d423189ca84cb0a8c3bb417584ca273425f870d13860f2402486df04ee19cc33f81f50fc227cc18c8b19055a3f44314850303062c240ba816f151e3e7c05184e3072a1e143d18c8514ae243431187bd0a96243c863897b132622fc2418df293e71f84606870c938707d44e8470d83ea274413b867f131a1b7c25f87e11bb21f1a36fc2770ce609944e18abf03ea19fc24f87e11bb21b7c3868319055a3f443148b0902ea05bc3c28f9f0f460e244e584a11d7627ca36fc26513861f846ec86df04ee07d453e867f13ba1dd43b8830b031e2b145408ab518092b164e189ca957f27c425089e294fb27bc25089e093bb2644250898e8dbf25dc2508978815b160477786df204e02b24e1c4ff093e1f840fa82770cfe19cc6b08b191f2a118c3cf816d05e225bc4e084f30b3245da4e0ccc31d7e00cc23e846f00461bf4712496f972a1e146508f5084cb09dc33987e104ca02ca356cb950b021ab478844638fc21e9c78f8b9484ef1f843cd84ff0fc21e7418f87e10f3a0c643f082770f36140c3d187a70f4a07d47a384630eea1c3440389ef13da26444bc8b8913b9201e25089ca88c7274423189cb12de27b44c889a712f2201c5c4496f92de264c4bd8ee9135125be4c6854b079224340c789a28e1b269c25089a488c7176c2f88003138509de8b587e10f362b1413b8b0b08c61f340878f8b0dfa1b9c0fa8d550a061c323e3c97513463ba44e5470d93a2263438689cd021612d42a2854108ee109c2db876f8c1a31ca386c9751346415c4e5405980b2003a2edce431355118e3f0879d063a1dbc13b86e703ea118c3f0879d06121bfc6528b0b0222294438681990a921af46aa87c70eea176a3e3c7c7056a0d541c489d112de26a44c9905912f525be4e0859d12dd27064f88b9b13b925be4b789e3230627924b7cb9b13a5231e4ba8ee913191f1e8738e5513822e6c4dc476f88c61f843ce82771616044437f8ca503ea1b9c38681991aaa1dbc3e3877521ce26344d18807854626e477489728f8f09dc3f0879d1aaa118c18486ff194a29440fa86e70a921af42ed476f856a0d541c983591c960bcc860817f0cc9176e4e8898d0bb61dbc4d145db8ee217c42ed89e48edf063c3108911111637222edc5db135e29f44d345db8bb626644b785f1100d176e0c78abf12f229f44c044638fc23df213bc7e10f921f2c08e879b04ee0094128876f0bb624a213bc7e1023a008c2c28589089a2b340438c9706fd07d63f086790dee118c13b87790f3a1f243e5811d04a20094228844d191e07d456642778cf21f8413b879a89a313443e442778f8e118c33c86f70c761f843ce81f504ed1f1e23186790dee18ec12786390fc2) (ReplayFast.packedGroup 6 0x38c3d482b51cb600d467c8393023a0d6c3548d5b1eae0ee220ac8b5044a431435d8477219903ae5af80e301d622d4245811d0a7e108486640eb8f522d7c0718acf237a1bc43768f7701d6003c0cc811b097a1cc2075cf770f5a45842108547022203ac0128415001d17a63b887b50982187a2dec781060605ec7a0408b81360c7c00b86291822022a2cac2af18a5164603f857909b5163604091be8b0f1eac63045718f4e209c1bb8a4f1b3900a601380290e590a16142804685730c7c04d82b90f062d947f842b9863e141c6e28a2d07e215c40a182b90f020b1a2b8c73d0ae10ae62838a2d07e237140a182c714ea0adc15c8c868b0b2d647f28a8705fa42ca2b8cdfd09e232ca2a1c14316b11206283895d0166089c240825d215e00d2287c4810d0513ae27f8f96890312040b980470e0a143c04e80471cc22fd48a984eb1e5615243da896512ce245c626915323c222545eb8a13097730d425d8ab28a1f0c7428744eb808e2fd48a984ea8a1f011c0b984ed02e614243d044ed8fda20aa275ca0f008e3acc0238a21142e45cc2cc908f07c22cac48b893917ad12ee2cc83e1211d12e63c08c6b0fed12060b984ff08e511268608668836319dc18e81b0883f1eb47aa429d8a1a0c9c7234227896a141c04c8ee682e705cc86c80b282e702cc0b984b503f719dc18e91311da600540d8c5bd1726093c0d8417381663cc42818047016620ec33b87ed17d9013e18c82ad1da62c243c286532089011e02780470af615f452880a103f602cc11787a50cde180c3818639206e45843c28173150e418c1d38b8a82e745840b983a7083e418a0b9d161226a003c02a8546809f02840fd80470ae236a48174047814207ec059822f0f4a011c02787e30a1e2a745ae8ec2809f07ec023831f01661e9425a850721b2026c516903d16aa005c04586511d09011e3d281fb016605cc14e8227001614cc25e800b001208bc18c8449008e013c33b8fb1157111264378a8f1c7a2cca113c2270fc605cc25e81fb016608bc3d284490a8a351402a804f1bf62fc48c84473863a391a224c2270fc607ec1178173001602cc3d284491b76109c23a91910cee072c33444498892425214ec17303f602cc3d2829c844f05cc0fd80b30f4a089c14ec6031d09089e05081fb016605cc11787a51d86445c25e87c90f9a09642a1920f1a6105ce0fd80b3053a089c239800d0fee19bc7f3817314ed11ce33787f70f4a003c8b08d450a7a0fbc77b422781420a743d2822719621f4408784b50a89089e14e81fb016608bc3d2822708e6003c25d8f0c88e707ec059829d045e089c3078fe6853b02840fd80b308e60a7420c800f0c1e1e9424087d1045e32842998fe688e71e9424081fb016619dc86584731f7210640078533230d120605081fb01661e94224829d0cee19bc3848cb104b21f343f187950c5611ce0fd82f1845e464214ec29d1f861f3c89a42ef87de344a14ec4790e8236ec01787f718e507ee2bb81fb1e5508b608c825505c60dfa0fdc1fb0aee3c0c64441fb83f608b43d28577095e143426c8bb900ea329c8eb800e845b13fc2bb84af0f4a28d20e0d0bd045e2af43e6850d20f22ef4573414789c632943818f20823f1f8c478408981123fc43c1831f023e2dd400b411f8a0e12b425c831f22c9036e14490d71be502264d184ad0112036c25a849f139625d44e689d7022f152c14e40db81b6273a044c0db095a02247f884b50f061dec24f877f139e272c05089db1b8602844d1915d139a0a1c050858d22ba235c55d88db115223e44b2851b0a3a171459c91150f72101406681470d7a0d7479e811f06b2332c0b882ee81b7140c25684b5097212dc08b84ed0b6616c406d84b30f420c7411640db822e16c42d9803509da3fc43c180db03822fc206dc1170b6216cc27684ad096a12e425b844d01b6028491d90cd03e9036e08b85b10b66140c3bd84730d06036c1784473822e16c42d984ed09d612e425b8ff11a5e431465942f189da12b425a84b9096e08b624090cd2475045e28184ad096a3fc424f877f045a190c0e883470b0a19cc33781170712161c86683f1152e0bc43f1899b1c7e272c4ba8ee91ab9045e3398ff103a2140c3c18cb305fe13bc051879517ce045c89684731119161e3398ff103a2140c3c18cc10b0e1e5418184ef014629b45f34587822e04d482a4585845a3fc40e8877f17ca19942778711175e32ca1a3c7830efe4512116c503002a12b47f88783093e1dfc1a387e70fc6161418e81c320be333c0c0921f201e060c71c80691bfe056c560822c8b0b25d422689db095a272c25a84ad1346127c03489d7139a274c4c68d7f013e004426588dd11c2236c402884112ca1f646fa8e6b185e393a240c1f5089b25d44d1830b131910ae4b8810912e50d1e28184b70f3e0c741a382f109f2028c2158117014212b4281879f063a1e6c25b834709f2028c178842b022e19e418484b51fe21dfc226801f036638240fa444d82aa41fc2f484970b29045e82a811702a910ae281879f061212b425a87830ef611342f28131216e1f34215444d8a061e7c184879b095a12d43c1877b090205542f48495089a1a0c06d85948903161c088811d08570d540fa434787e611bc018892a85e313e417a879e850f272c5d5897483eb272c4ba89a31072273206dc2870e06)))) (q (q (ReplayFast.packedGroup 6 0x161c3d58daf00f63cf411283df219a00d48858cb2957f064c55cc9150975064e5868adf0c3e1ed41dd8192807b155401e4a8b8b663562544c4511ea129f618b8b1a9097008424b8451110d1d6627f831f06323e5239bc6cf186a3aec4258ab28cbf156c674465d89420f24770465b97ce32b417e860d0cd514e60e9925f1c5d002e64a86bd0f02183c306800b0ed2430432d865d203214e2005c7b1192a1f9c7f087590c1a183c3c0877f0ef2325435e87b1195a2a2432f8303060e0c2453e85b3027646ec27a909900b613f439b800b094215545d24a898cd2074c3874a8381ca0d5a53ed0c1203e00d2363c77d1dc504e63b38cfd0e89002e4f286c713c1002600581390011002e8f78139001529b627e83f109e5293e5d886d303221892526c7e51f8129061e487711ece2ea40c781910312372c4068bb1088210ec267840300d2004a51acadf1a1928963c48ae11a1928862828a2c943f1ca455144c78c36131a0fdccb503f5284e1c48bc493e703ac0be8a410c75247633b8d071ae20adc156891c853b1424545417d8c1605f20abc3bb0805025e18c82ad053a14346b080810b1a2cc400b80c704aa41a46118097004a055c3f19124833f398482387af033e086c8a449ed855a271e76987850c1a003a4e1ca65060d270668c800e83cb0a2c0f249bb8cde45fa4d3c31919a9022e283808a933719e45444991995a05b24bfce9d1a963cd44bdc607001d209e41390891e3925e618e8ebc92df3bfc81d496d8a1a1e82417c82f0165126e24d803108e2475249fce65169124ee2ce8d8e923b00540d8490d83121f3c41e48e18f523daa131c49117ae1d4422e8263103d22fe3058895896a05f2446c53305d51b5636a818d1c3521067f88fd50e82071c74f483b9a66068c03d45698ad220e60338ba4900f381c8ca47f78b3213c45be47e18b463b3c2e241498b46052201ecabb007a398a3e7c7710eea04023cdc60d0c1e48623c3c6511ed91dde3608715123911be24d846f0b6230fa28acc7d0a2a1ed23a5c3e10e87166461f47418a0a371239ec1d10e6301ec3c2408b8572022a396ce6524251c3e7f8870e8e1b01ec73347098f0e0102287c50f01211c1615b8b74857b039415e47039fe2486a2c8c2b10b21086615d821880fb0ab403e44b7896e3ea2379c2b51cb51bc61568cf281df3f74023407b89623a32007c07b001d037e06f800e81cb0394007407180e2003a03ac075001d01ce039800e80ab0154007405780ae003a028c051001d014e029800e806f00dc007400b801603ba004c00901dd18ae04f89cc8aa712842a983c51885044e2c18b8d02263ada1dcccdd17ad0a7e4fc8d8282a7030c27f905e81871b945af80c3053e07dc37884ad0c561bcc00485090b0612b45c68153194e423c869811308de0ee2379c6e5091919162568c60853f1b943768b5f01861fb414f4153895a13fc57c86310f41030e37681f716be1b9430280c3142e3a548c787ab18c21f641c48c251fe1030e0fb89a313961b9400b86ed01d607dc5af86bd0c0a030c32289cd1ebe259c62681530212275c379898b0f56022463046f38e321bca0a9c97f02a622da379c74d0512274c06881090fb21f5c09788a28c8b1af407581f70c0a01a45968991061602242c38644818745743da896512ce236c62686f300d2398c06189f48de745743da896911fe1aa436f40c393e2030c4f646df92f6089c6d246a98a0e1fb46af4653900e2732322c9a712a626ea315c5831ccd16460d18180897b25b468a800e8773178c3cb85e6853f13fc256882b0c622be20fbc2ad03ed089e4bd859d12f107de37686e5063221940acc3190bb103ae78c80eb0de218140ac84af039f12f40be415982b2276437686e501d607dc8c786050d7a1bb407583b9039e164433781f70f5218ac14f89b9134225cc3da806912ca236c5d584cf093e089a315c3b903ee3952113ced31b5907de07585910c0a1bc433786450f5242bc01a84b5167616dc0fb8e64839f18ac0ac86e501d64534315859101d61ea437886050cde089c3228b59006a09f41a78c5f039e108c6db46458f52108439c8b071fc918ae315859082b31bb41dc86bd02b226d44d489a516f22f420acc6ed02b2276a315c31b1499056637683b90d7a03ac5bc81588b231bb4075859113b61af42e980f48b231b941dc80eb0f521bc43028591143e042c25784bd1cd23a14007459196be18ac2c880b313b1164625785010b2118ae31586ed0dca03ac3d486f10d7a02cc4f48a23142a45344d98985096a1c6403487d70fb2271c2cc8389061207dc40e462b8de241ac31589d921d63a4a315c6f101d612f45af803313b20fcc25787a909fe442473f921a8c53350c2e989608c0306748fb43b98f520ee425a8e7e897b12bc3d4842307a628921dcc6f116e20ee400785ab1ee50ee63d486051d0903ae07584bd045d03ae07583b916be038c3788b710c52166430046298f5218a482843b98dca03ac2cc86bd077212f43158a1f140627a45e8855f12d223fc601462b81d616643ed8b5f01c61ea41c4862b06ba302a315d181077118a645a90c514e518063d484230d5246f457e835a897b2d7c07187a90de212f21dcc6ed0dca03ac5af8605144228141dc8a22897b12bc8358545084610568de8c548773166407187a9082a0ee46d0905c8773) (q (ReplayFast.packedGroup 6 0xb1a1fac3f50da21adc3da46df97ea3b2c36f859d13f20fd44f846df93ea167450046978f56470a331c4b109b6136403f8a3b1f1d1966040806c829339ac0a48e628c6b125c31a45438f56161c15a8d1500f608942ec90930a8518d62bf88868bb31acc35c84790849150e2cb83528a632af40594353a19a0d4a290c3231a1d123e00782e688c312b427f8c891512137222cc06917b510ae3f68a9c87ff1834307800e879b0c7c4b640bd8a121f8c3cf85810f4e2f844a080ad09c202f483c4399961a2aec5e58622870327342a789da844f27b469842159e5612bc0be87a91cfe26420abc7a9056a0e0425787a90b0e39fc7bb8ea70de6151460d80351c7a31a2085c7a30fc6148207fc04f0a0e02cc3018047045e2b4422c810b01fe25944b388bb189a089c0ab83992429042e02780f909fe03fc4b38c4d12ca22ec281810b08b21ec428389d7042a19bc30191210216180c337822f05d24004682904d091e0e6429f8dab1ff632cc8a58f868733150c08542158f6248bc29282150792410c889433d8792347a174c66f1ae9089e1dd89d7042b294c4cc8d9523a5055e3d886bd0d82454c4cc8d95130219bc00881570c7103fe3d880b509fe08bc25a85030216182c10a40f9939a116402784ff0a06141c07f80f9044e45bc4c18977180625f447d88f90eee236c56f89811cc61ee4302805b06ba07cc0448587085503e64eb84ff0a0e140c027845901fe12442ce8fd911f623e446d88bb15be23443dc87b5186241dc12286d701f2129c4ee84a10fae0f3438c871d115622c41cc40f986ba147428d80f9073622bc2488a431cc6016c0f98989003a0044464840108c2104a0a4c05b05d103fe07f89770a623f3c4c740ff8942132455d88db11f2259436f87b90f6a09140a4859d01fd085628184ff02160cf41ff817d042a27cc74b4543863214ee33785d888b3140c4e7404f8a06013c4e7433d896a13fc281810b07fe0cf439d90eb1ee605f21ffc4b509fe140c08583fd92d605f41f78924867b1ea430584b50cca0bbc33181d109ca29945c2854085c3182c1568b3a809f157c3d8850309fe218c25a810b0a0e07ec17082ad118a0c644f3833d22361b441fe804f0f523c9442d893714a50ff608588c50fda3df219ec55f09fe141c2818863021612d446289e70a6215243d886031f4a19bc8908f252002410c360853f197a0434174c35d03e50b86178886285bb1cbc35941fb95a207ea163c2c708d215042a2847700690b1e0748a5a84bf1c547a142199c16375a036c06d03560ff426e82e707a614ca036c2e900da0bb205cc06f000202e20f9c2ad114d01b63c0806d0a65023e04780af994a0dec0f9408f9076023c576808306fa137c31b83d31119023e41d821900b602044ba808f09b207e431f818303520b8417182dd131a457c4ec80af1dae2a520fcc60912f5023e10c808112ea020c02d883b07760f541e984d51f722c5c01285330ef21f4c0d5911f05ca0c243ca89d90f220c544aa898d117a004405783ff011e07e210cc83b09b6137c1dd83d507a63ee458b85330ef23bec3d187d305d60c243cb81830352068c31a89d9131a00dc3c78a7d12aa25d440288bd002237cc54a8d3707fe06d412f83e10cce274c69c91591daa06dc34b41f38b16329457681ab03e60bac3c08b450a6507ce65281ab0b162bb426b863f12a225ea0cfc0230e023fa20b6c7ad06b5002e25680c90a06067c10c800b0b9e15fc2c18a7b211e3abc75f84dc8017067c06485031e562e340f983a707b200847e9921902da11cc79581f3074e2e34064819f07b200847e9921902da12b470b8e110432012c2258f0b1cb2268c2268a7b095a385c5c6805b0b621f8c5328303060e1e541c88a7504f6150c4ed89b70d6a002c4a941f38192067c5c68f2b04321f8c256850320160c9c2d885b30042046401a8f5103e63dc47c141f383e619dc7c141f39c16016c22686831c5e2f6439d83ed06ae276c8a981f3136d08662568219201616cc28184f710561e7c0cf80c9063a0bdc34182c70afe160c19384dd1ea21fda193cfa71fa61c0a163c0c90a063cac5c690270bd6441423742198a061e7c184882b033e12b4064821900b60c745458683204e0fc41f7865920aa00d473284f1060e0e444db82c718ea3caa163c5490b02276c4e8833d0da207ca10cc4ad0a063b020f9c9531345067e2818b190a0612b478980c9002a067c80584f70b6216cc2e790d5006a2e3418c82ad166e07cc34181d3227e1e6c227866a83e7071c855827503fe06940cd8025079e32b20cfc503166e1f8c28184ad1e26032400a879503e6435426e8e6109b229ec823800915160b1c3418a6d0ca20fbc32c89ed006a08640078391033d0b1e1569227124e071c0e18f288433411c3f184ad07de1964299800f0f0a08640cf41f381923afc2bf844b03e616c42d984f10a7507ce28184ad1e2629ec7a98c80819307cc28182c712ba005c8b48fd7013621bc0648458858f0ae40f983251fae1a0c382884083e735c45668677064e140c65f80891516026c5108741158a3d3c2cc85b103e61e1c01a82c7060a1df41c48a7504f61aec3ee4acd9ae22b3415c8682959b35c4281895d002e0224561879501362b165b184f491bf156c40b444f850633fa05ec0bd089d09962f783c911be0992560c60b056a) (ReplayFast.packedGroup 6 0x1c121889305461ff42df884911a602c41c680cd004e00045a940b195be0d8c3dc8007112602c45a381610a32009a021ca650cc9009e0038adf1f7e090c1b187b90882206c43c881710be1ff44248893054606545e192390086035c013812701ed01060eb8e54807f3384151800715be0d8c3dc8fbf088216fc46982430b762c4416784c3019a220a01cc00715be3efc12183630f72110401c889316220a8c5c08709061a2d1c1678ce11e2e0104261803e819b001c56f8fbf04860d8c3dc8441123a237a030d1ef09f500fe28c8882800f2c44151836305a631ec01c889315be3efc3dc8441020a001c30b803f00c21ff478b8849106601bc18788d30d260ce419f81270076218406b404195be3efc0ba88930546234c02086930161018658882a306c60b4c56f87b9020a3efc63d8175112608e469f833f024e00ec030855511d6035c423888f039e2c44151836315be1ee44498fbf1a7e018447586cf0d7a31ec15f8d4312ea12fc3d880cd20e618aa066c55f097e0e242a487b122ba27fc1ed8e6520c9018658882a306c60b4c4498adf1f7e08e419f80cd007e001c35e821500b631ec18482bf00de0c3c4698d430bda272c33d80610c7618e40ce83d31cca01640498974839f0104189406f82ea276201fc00716220a8c1b182d315be1ee40828fbf18f605d4449832b093e130c01f85f904621b3c11c8d3f067e049c28c80d7108e20c4037830f143627a44fb8605039d17e601f84c3020a11043fe88330bf102e66568058800f2c44151836305a62b7c3dc810518f605d400384c3007e02e42fcc06f061e276205ccadf06c61ee47df844111260a8c416883310861ff411c8d3f067e0e3428c80d6800f2c44151836305a62b7c3dc81051f7e110463d817511a6001c187805d141a35ac5fe40078546234c56f8fbf245e1a2c588836305a61ee40828441042a31ec01c817511260afc05c8a0d1e2e08e469f8d431a4a0cfc503803b0bf617e43fd8007109220cc43c896d10c339ac03740b995be0d8c3dc81051f7e110444982a310a220f43fe881b109220cc43c80b92472155447042158072275a030c77f0f0601ec0ce8215223900e60ba889316222b7c1b182a31f7e1ee466c8e03088221cc25f88770a26156c01c8c7b05a6016c3fe881b106621e405c830f12d634f201cc87711262b7c1b1874719b2380c3dc8fbf0882156c40d887912f6146443082a311a600e4030487790e612fc56f83630f723efc2208e0316220afc44a887703ae0c3472a8ce10b76220a43bc89513362b7c7df86d106c61ee47018cd9112621da44ac32b057e1ec456f81750e8e3efc35e86d106c61ee42a489f721ba28341ed8605112921ce56f817513da1d1c4f48a2710e6210c686890506c61ee47df889316220a8c01c89dd13060b4a4f6c90515be1d1c7df86d11c060d8c66c87b91126266c01c887793ba03ec6e9897b02c2394c43b49dd95be3efc36883630f7211047018cd911260a8c3fe881b0b7e2124430887911a606544bd804302c248f2470cadf1a1a0d8c3dc8fbf11260a8c261806311a6035c09388e093372b7c1b187b91f7e11047018cd911262c441518c7b05a60c3c08287fd1036212441988790172260e261806311a623844b6c38b071a2adc87e48e181622d1c4708ab6920b2b7c1b181750e8e1ee47df84411c0633644498b110546144c735855b120a1ff440d8817106621e401c891d18f60b4c18780b8923b2b7c1b187b90ab63efc2208893054624744b640f781ee02c24bdc36305460cec6e9826701ed25b62df88d292d715245c6890492a31414690491d8a3206f40b08dd28b7f090c85f8060842b081c0bb8c57067105d62df8175042a142456f89d71f7e1b444e8905f021123b633e89c48b7f05d410a85bf07ba27422dfc21502ea1f9c2848b111ec22634476894487bb14244cd4215939e08540ba889315be0d8c3d882a319d63efc3dc86bd088215241ee86170cf216fc0c182430c76323c6c0881b0ef2218400181d7032a0e040b08e1521fd16fe10a83dd06c605d45888c7b0cf20c2456e43dd93a22b7c1b18aa5139a2b7c7df922f06c61ee42a4817516220a8c1ee85bf05a50f763d48adf1f7e1af41b187b90a920f6c0ba84af10a21a2c2208ceb154a224c151818910361ff443c8849247239fc01b80d7004e0e3410880b0842b2b7c10a83dd13ad238601380d6842b1ec40ba821511c227ea10ac21502ea1ec4470c0030cfa13b210acadf06c61ee455285491f7e1af40ba89ef22b60f6c10a42e98f520ba47b5903a82eb24740598b1115be0d8c3d882a3057e0cac0ba89cb11c20f744a889d691c3272c059864316222b7c1b182a3065627446ae860312a2275c7df8cd90d7a275417488e10c7525463f38d6519ce0c245cf8974923b2b7c3d8862b18590b763d4860b05b91866305891c80c3186403049418ab62eb2492c2ad1faa3b2462544d79a2a003a269c4d709a601b2161c2c318dd248e0498058915f1e24553875091571f4c78d808315d9209e3d18826914f17d438bc2a910b1122624487171d61221e3d186ed153620dc3e486911715218e55d8b2719bd1f763d58a590f911e1e8b0811d0232356c21180588eef026c1838cb303a600d42828ff115151cde03a84dc8bb3003430985d88d6f1b3439b42c78f4a458475385451246))) (q (ReplayFast.packedGroup 6 0x24844db42e98f6210aa132c4bf045e26dc34780eb1241082e4e787b10abe0224105826503f60b3e4e784bf016627342ce84a10abe275c60188fb11b62c7c23142658f6212fc15c89d70a0e12041fa895d1d962c7c503420b897e25a447f820b0572275c283848112ba1b7c601420b92d223fc04484bf03f602cc0e0c9cd05f6275a075c0b30c0603aa0d8c0690079047e0bb908081d708bc07582e882170d9c6b640ef868e23f417640bd98ce112c24d40ad93b618743f180ad0092042c3d391570382047c05e86bd139a25d44d189d513a2272c2f881b0815b276c4db861d0fc625d405680ef06c6011c6418be313a222944e5835d134601a41518619089a26341678ab50b7d02b63f189a70159082634c869b081a103c205820b041a082422c885911ae099452385571a55099658a826488b30aac19987f504cb1f7c2d38a36815b273430e89750142275c00a89a3015a275413286170d7e17c40d8800b1395099605089b7096623b44e841b189421162056c9a312ea26dc3f1834d0f46328405691430ca6272c4e880691dd226340d8826513a520663888b5b1b510ade0e188188363451c15b81b082e702cc18e81732282349430c87ec93bb33d410e89dc93f33e5468a899093ef13fc4fa8683183927d627f897893e711ec18189f182862c72318c0df00b10a7e2d387de813b0eec318809d053e2732055c4ad09fe3c4c18c8f27128e0f4c055424d834240dc1269148926f180c49b49ef9a963d020eac16f03a90ea630383a90c710ac61588f7492df03ac3d4896e923f48b4301866f16691456360891f12ca14524f6c10f0011018e0318a3e93bb1ad475384210de600d22ecc589194a15dc3d1821b0bb10c36186818f158d270e3e58cb122650c2e18585be93371f9c4d349978fce03224bfc7ab0c163b62385c71d146d18f615a80490f4e182c56087310dea07441128fa08a4303e48d942ed9da606c20fbc4ad09fe3cac57c8592817f19f419181a90a4225fc00a80bf1f8a43dc1768533201218f412c83d103ee1c2a4c1c50720be005c07b808a80ef180c33c84ad1ce201dc6f7890301ae1ebc4c181d11b0e10cc86686c6930701dc6f78903035a09544c183931505260e30186790865030e30280c30a8525fe0d4867d0646080410282731e0a2f224bdc82310ce06ea06bc66d01ad195e6e786b50cae3b1a09ac6fd0fa504ce3be9027026a04cc18048fd863a19dc898429f9be622f447e8fd9053d0c9e01a83911c160c9c03c8119043e0d5a193c77d064e3abc4e183f292db0c640d58f3889af346426b496b8a121f9c58c496780f613fc49b905f128e181c1e98c631f29251e7328ed08a1b0abc1128730864b14341928658911f223c2094937926e0f4c3ac4937895a1d647348990809b013403d4927895a36d248ec4ad18c5241630380930b7923ae0118b9091cb0ac489448e18336467246fc2ad14f922de00784da912b182c44a46598102196429b807a912b1ce435d41058f060412447c8c3146d22361f78d78883f0f5420f42f79cca0bdc02c424f803e44341278a7880db12b404083170a0201b243bc67b062a25fa439c1c3124d2156116863e88672da486090070069095e7328302835f095c00681ae846f184c35c41d983b21c644a387d683b324240ec8b73123d076642a8aaf025e208c4338a370e3231f47c4823712ca259c48b8b05189a2edc3c5874d02ce07640dd42378f6e1ed408382370866291a42ac5f70e32340c57b826710aa3d623c3c71912aa313457b874c8a53181c304807282d30ad40b48034883f1be432042df820e220a0b6c4af21d64264847414182da050425787ad17d2108c3088d4520d608746f282591af905b60a0800d01d200bc3d682b502d30e4c2ee414181d205043d68169237a0e4c497414182da46f425787ad0286050429487871a8905b625787ad237a00c420f81430a523514213802101d205b415e817721fe33e40a084df09b20b7c7e980c106090b7e16f83048f0f1eb40748355125e107445a87870049105625787ad07a6105487f4819844a2062430c6cf0d9a2ec242acd35126d06f6291851f037a154440b4847812613d2315c8fb0c55210e17182df040920ce66989e284870f24540861f048647fa416c6b5088e36fa3fdd04719923c22382c70509b11e6e8238b8c8e0b212c1ec469393a23d8c4ea462d952e39b2315c26f18da3972269c1ab09a618fa2fcca990cb516fe0348ce28a6316c43a0451986361c12261c1a90b191026680899086c702cc28487e30a610cfe8b0923500b10cee15681cb21720c5485a8f910f360b9a19cc03106a50c4e31588e485a718f41d38a76851b0ad48a342398ace353210ac08509fe3af20e7c77f1fe205bc31d419d815e137c1ea83d3162e22320cac1f909bd04de316878481f703ec082cfc7033601ea07dc0811f8e069485140f7895a14346e388b7026e265a06bc6e51d160336305872f196e1ad4222903510a902c6076911f0dda18e43d18eff088a466c6528fb880df092c651403f9fe21e1201ccaf70519009e3028586800f1c1c37d91aa80032b7c01381d7000e3434000402780de2b7c1b187b916220afc7ed8d43000600e401f400780de2b7c1b187b90a92224c58882a303ae000407d8ce106760c24187838912ea10244e5400195be3efc1b187b90882) (q (ReplayFast.packedGroup 6 0x14763c7830916ae44e228ac2251e89141e3c6894f16222b7c428818f176231e46b591028977074416a425b855a182c12d8ff103a2089454b8352896706a43018c3d0ce218ec229908a82af055c3a0449b8c061912240c50b062e1962231c075001e0ca222cc66300e910d63b385d70ed110ae15a835313da0d6a214cfb70ef2313a20ac0011591102e03d8aef0669102657182e4880f17bc50f880687eb3a7c3a043eb82060db21eec5fb0ff1029e15d80a6874b3fc427d422984520d5a1b9cff708510d8e8609024845309f411442fd85fa3e421a3c6b90d662dbc23c8f488227008427e8112866b01ec45b431392ae23fc0958e0f11450b1e8de82c685f72c14095862a85e320ec0ce84d503f218fa0e0c55903810bb647d840684cb0ab452a425b8c161652119c6f71d0619b40d5917083c70c2474e91188383239c4b2843482eb14a487b41578a323fc2095c95711fe1f82091c3c9234d03de10c84db09ba11442c9811114b902762b188e880cb02fc4e584ff013a017400189b7002e01944e681230f5602fc4e582bf095a305c15a80f713f1048e02e80c3939e02a62ce8d3880cb027402e89d3000626dc4c6801700ca02fc4e582bf095e1eb463080a913aa2ae407b8b0d1f2a1a741d6840913a102a615a81410f5a12bc60b907102ae34547f989dd20d5027602e87b112f101964eb87b1017e272c02e89cf1f061fb4248882b0cfa263456d882b09fe358c04e875880bb274c02e81490a121ec47c1905f021226dc15f81c1018627544eb89cd0976245c28a923e80bb274c0a4850907ba1f9c7a389d11ac626340c7801100ba12b403289d50d261c844838a850fbe1d2c55940658a121f9c3cf8309031e17bc56183dd057e222412d89cd136e05d4151894510d6245444081e3143e3d944058859036e366c5a3405d895a14243f3879f06123d1c4c683dd13a2063c15f806500ba1c8444289d504b6174a032c7e71e8e26342848d6300221e7c18483dd13a2063c2f78747057e48bc36e825b136e05d41c5838d10d624540f38a1f1e2901763f38f47131a14246b180110f3e0c241ee89d1031e17bc15f8c0f120e243c4888a85123620fc404888b143e39cc3248f6503ce251403283e107ca228c4db8d2d0256048c12d89cd0152275402e8a6f1f121fc420582331761096e3d582b51a2a09943f38ac30a12161c382857f0b06411c7a88cf5043a1374705835b06b20e4c128907104b509962b68e61173212bc0ab8e591c3107ce597800a838314242b68e610f5a12bc20a8f4d1a023a9a0a4c0bf139503e64d78069130103be307860d00e643e205fc0f90a0603e40e080ef017e273425f822f0c1a182c3bf877903ea2c3c2d58db8817f02fc17640ef817e12fc05989cd0aaa1284077896511b62fe44e840ef897e02cc4e68149122a03bc18c8555094209940e087810bda39ac8f2835d0c2618441738a572432281c5478dd5176902fe3d880ef04ca02fc0e086030c0e182418c89468383099407784bf01f2070428180c905e227340598b0f0b5612d42798c4705c20fbc29989d105f625948ad835d195a07cc64d80e685f748bc07784bf1216386c0c18319167d0bc60e082ed93a21554250826518ee275a0e0c26501f2032407783190f62099429d826513ae12fc05989cd0aaa03bc18c87b104ca02fc7e881ab1cea03e44e98d7f0a061e847f8863318c61f643eb8373071216644ea8f9f09e6161c0e0414981de2aec56f814885d31dfc27b84f50b623db2167c22307d5036601180d884cb03bc4cd80f883f71acc806876a83eb16c462340ef83ea27444d1826501de03e43f38f4703f6273425088c684cb03bc07c84bf151a02ca077c1fb03ea03e425f80ef04ca0b3c11789b70a0602242d589a3227611341f7817d245e3ccc4a942cf939a155425080ef03f607d41678555094226ac63b89b0859f12fc3d88c5d062631dc4b2897d11b62eaa132c1f51bfd03be0fd801503ea1ec40778f8283f703e44cb8ac283eb0b3c33e867903f6273407c84bf0f620224064844d134609940fa42cf83f6273404489a301f22b2c281905f1ae204244db8265856a31544ba806913ae27543608b2c83f703e425f80b30cde07ec11789b7159627120fdc4bf15a202ca0b9c8a9073d03fe3378da923ca32ec337922f17ad015e1a382b903f5014e15a87db0fae0e2438890051a761b94818860518aa1eac3598a2f00ae088c0298fec81f303e425f87b101fe2734059822f118a26dc72a8ad102e503fe07c8747139e157c250859d01fe0cac13288a90fb61f5c1378ce50a36147423280d3066a28dc42c8695074a400c2fd87f484cb273c2af88d712be1ee459c835d055a0b3a07fc9cf0b3a12842af89b701fe0ad446b895f0f720d7413289a3059f0c6452f4265939e157c4af87b50f72091447b88d70b3a12845218ceb1f0217147678d5281ff22a43ed80ff0fad082e2ce88a90fb609bc575851d024e228a07fc26f0a3614740938465114503e64e787b1097e157c07c80ff016627342ce820b017e215c46c420b81661ec429041c19e9e195a07fc0f90f6232d407f852105c2363207fc4bf01f2273c2ce89cd05c203fc6d4884c81ff03fc17440f9939e157c25f820b01f225a447f82f1038103e63d880f90d520b3a07cc20b139e157c044826501f20ba48f2860b0b0e) (ReplayFast.packedGroup 6 0x1ec40048f13055a2cdc18c8f270c4e008c3c2846f0f5e140c2568f131e4e06ac3028a8b06320ab459b8c63008a21943b080ab09a6086c0c085e3039a3a7a02ec0ad0a060a743f3805d1632268a0b6cdf7041d05064e5854b139d03de3d591bd0d561a5a054c6b1145e106c57c802480a71eac30c4009856a002402987ad095e05040548d151cfe3a9c3798af1006902a60298047056a1eb400484af0f0a03dc054831f063205b410c846082db02a418c805301ee0c7c15a87ad001212bc3c2839102da382c23040f78152014c15a87ad001212bc49b8784815302a415a80530f5a0024257878509fe2b7456d8dcd1e56137457c906b01ee06641d986511eda11ec4a3850f1aa212ac7e941998012014c0a091df211e0e4476240f78c12180c48289668153002418e805315ba19f433f86770a1d022e08e838680a7014c4ed87a700120ad4045873101ee1834054828d00f602b427f8cad14f613dc7838e8081ef002427f80530e52276a054c05313b60ad4004808b0f4e1cc430180ad1306259a045c00900a6276c3d3808b095a48b2045c053015a27344e7859d00a6022a053c613014d022e810863d13b501de25682b50f56345460b8cac80a70024045807700a61ec44fb8053011601dc4e6800901ee02a4642922f13f627fc55f89fc81ef01dc3d88009056a1eac68a80f70332150c3098991001203dc3d881990a86184c3bf87ab056a345403b81db0e6e3e520edc4ff0011066602980090f560ad468a87b101161ba478581f681ef014c0048319033203dc3748f372255066600487ab056a34543bf89c108c1054e1a1805881ef1eac00482b50f0a143484990cd085621ba029c0770f62002415a80530f56054c30285430e6206640d18d8080a7022c03b83770116273c00484ff0cf22cdc4e6859d00ee0194029407781161ec400480f70cde076c15a80090cde12b462a860302ca0dcc6308d0704ee10cc44686c700ee074437d8a9101ca08a20edc7b109d903de00482b5049a19cc07b87ab03b6182c39e40f7811607cc3d880f70499094e66689ce81ef002433983cd056a12b427f827701ee094c3bc90c10e6a1b1c3308f7084ef19cc0048add07260e4417984490069094e33982ef00120f3427f84ad056a03dc3bc84330cca0744072827707b2008c129427780120ad425684ff079a03dc3bc8f2b03ee23ac129c5970451093604589cd001212b4101822f939e16746c64203856a307a0f9c08b0f62002418c88c50fda2b6a045c00901160a740f9800a83eb0ad44bf41f3801214243378b3708e612b448f83cd0c060ad454581f5096e0d442c2832714ca1e6c183824d1959022e02e808b13460024284905f06322cdc3138203208e1c3429b80831e4e1dec0f94203856a008c4b641f3923a00220ccc009056a1eac0a9850d0e620d1c2c8408b8012017404589ab12d6002a045c0090a12185c0f9861703321eac004808b190a0174917820312d626b455f89ae84070024045805d0c2e14243d882028117185c0454203a01e1a0c59b41998c2e00242568c61001614244b5829d0fce2b0c7ca884b1ea1022e14e800a810f14844ed400980121b32024c031005e05a2004c7b1015a0024050822f0d2609da004c7a70092028404382b50112094c52a808b0d060022045c04901123e7404387b1015a022c3d3822f056a295436f8c170c22080c3cb8cad0f9636241bc8a69011a01641a1834b060e3b1c35a4009809202247ce87b1015a1e9c050822f056a00242de87c10332270c89986a7126516f602480890f4e0ad412987dd14aa1e5c36f425384a602843d880ad045e0dde4e69155139d00267ce87a70142021c11782b50f3a1f0c1bb85bd040632c4004835908d233ba1bbc7a7056a2954129c6a91395080e60b8611128d021e117831d16821b343d880a100921e9c05680870d5e1f74396879304063d7400a83771a8e1f4400f82531f250dde1bb8f051f251cb63668057045e1ca635786df8f4e01240448f9d182e184465691c50e591b360a489da8d5f1ec405689cf139a16740508d8c8d5302fc4ed8693014236a4056884c8d270ad43d380490c0602243c2463d814248fa146c28d0c7906760fc819c89531e340c4818f131a1a4c4a684a910b217bc4e944a9894e12a43fa86958b3a2b543eb89d30e522c544db4693839619d42ce8ad50fae0e2438886650f02183c347c60d0c6f32b4183445988b23a9223cc6b90d6611e41a9419d89be06741ea86371f71091e37286050d661ac480a82468cc7184c7d94659976e06ee0dd8167000a2eea0cfccfb0cf6067a32bc2b518c22954307860d057a32b4859830685ef026c0608ff11966433c5f340c181360ad46e284fb07de433c62583071966030417b80e514c919260e8893d1fe22b94039462f83f218bc90041958efe02bc1ea81948a531824301852901260c5c4f74633967e3da230dc7710c362d82315c08122d907763e8835d03b918763038b448bf715c43e085fa8c331f442fdcb43043a32922ebc2a70ff11716301866d086500a62d180290fad100e4a78adf102a1f5a07ec3c90bde1e242488bef14c6253c4aa818f0322062445e8863080603f46f090ec8b7f09ac451447784de0c4a030c6130c221abc23b847500c2429a2cac5630d9a30822c3c6cf06ca2582224c3f1089114ee7f882252125))))) (q (q (q (ReplayFast.packedGroup 6 0x75c4eb8491013614647f888570b32371c27d89cb07c23d3c6248c1907f610041e28013101a203c40888d510a60a142e58125029a098c00c8a350dc50a164e589cf0a9205042af89cd1782276a13bc53f1399050e0a1847b006909ce6a181c7013614647f884fb21d62d9a138c1cb21360c143c08e6507de37ac86284fa84bb151c4e6424d813614647f8874114423a7c0e38fdf01b609ec14187810efa39941d786ba81df11f47a490130e8903ae76f84fa81b7026c18d830281971e0430781d30d1d03263038609195902ce8758733019202cc3058e2e816702cc4db90eb0e6616d404885ab173a46f43d480eb19ea038c111835b04ea032c06d40eb816626dc87580c901d6024439985b70b6a174406587a90b562e748de82231d4e1ad41ad841d04ea06f449440eb8c162f6416e40cb8166032c4db40b38b5643ac39980b30dce16d4075827304f21ad416e841d01dd03ae2d590eb0e6602cc37385b501921ea40758d270d6619ac13880ef81223fd2075d0eb0e6616dc2da80b30dce174407584b501de182c04885ab21d61ccc05986e701d616d43d48fb91caa126484f40ef8f521b9c1ed832b083a15148f780ee81670cac06490eb0e661ea42da85ab049a1bac059861108461d7435d866b04e2024406dc1bd1e5d02ce3d484b51cfe39941268cf5246a1ea425a8cad01b602cc02c4071812601c2126d0eb0e6616dc2da85d10b5609743c086110c160244126425d8b56032487587330f5216d435886b317b209c40488cf70ed1093665681bd05021d9c13a8306801300242314229801238da048c0090121089e0048328843700243f442198012267210ac009140507de00489d883e700243f741db8012286a0dec0090fd506660048a2283270024288418b801227a20bec009136505ee0048984829f002434341498012285208fc0090d01045e004868881ff002434240ef8dce1ccc3d48c450d6a22643c090de81d71ea452885271a81032e2db85b50f5243ac39986e71ef62e7406540db8c261e043d48cf50d4a48d419f811b0a89032e1c182c6819303241f788be819300242da80bf21d61ccc2d587a901223d3c6228b4d0d76326413887eb0ed902fe3058f6c817b01ec0078fef066902ce025878480bb017487840b1812613ea055c2b5016e0862050d22f04a5025e642878b129e208434d8999141236444d740898c0e0eac31f407180e20162042c22307224282032c4c90996019c614405d9b8211443158fc71c3e3cdc8294057895a318415a804f00b23a9c072803507220c0418390db03a609e41a98df1001216e427e8fa30651013e15a817b219a0c1a023c0090fd202f2022ce6f0d6900fe05788aa8017052c6b64009808a02ac25f8009016627344e98b21009e275a004c03f13460ae44ba803f008a12fc04482b900ae190c05f89db0012002c4e684a11aba1f1c4c6400b87fa011a004c05d007e011404480bf13b600244e680470c1605f412e83ef205a028c5694009801226dc005803f009e011415c805700ba019405584a1022d01964d882a316a1017615c8057008a02fc4ed804f0cde0a144e689d7009e02fc4ed8009097e26ec6d4803f134602ac2a584a1007e113425f8009136e0a8c4ba8287131a01a48208d7b11ba124441a818b0b36167c62688bd0e9e0d8406d4045808a0c7403289ca809f02840588045001627d2022c00b008a00fe01f804f06460174032808480bb013c05084eb0d99013e01f805d009e276c05f800b1ca2272a027c04f014236a40c9404f809e02c401f804f010b02ac0598096809f013c01f80c90f460214256814f0eb50326519803f00161fb418c806500b9013e02783250d9a02ac01f804f064a03ac050809792762732027c04f007e20bc4e6800b0196025c058c0a10d99025e49d80aa809f00fc7eb805d0d0500fe15c804f012e00fc38880a11b52182c0a787a3029203fc06487930f2a03bc4e680ab0b3a272c2a584a1180623ec47c88db11a2132c28d805b080a2db483e86ba807f1c440508da90c161e8c40c82ef0cca0fc42998fe7023e00fa04bc04f0012025c33786030162064e02380ab188227320acc1bd0a9a147a04bc04f0142025c4eb4149895a021411340ff809e02844eb40ef85c2011a04bc097009e03bc050800b205d03be04b80ab05c227342ce89cb19222742064c2e1139a02ac36289ca812f013c25680970f46099204bc009009e28cc0428097095a02ac06489391176089c4c687bb09223cac1dd8df312e903265eb808793a21afc4ea404f918a032433b800b0632276c05f80ab010e1fb458c8adb009e279c17080fe819323140ac40ad8f0203ba032c00b0429017605089db0292017433c8009136e2b7400583191ca9017605089db017e272c4e980a1002e002c02e895b057e276c03288f91572275436489cd13a2273c0688009136e153c2ce898d12ea1f6c44b814b05da35b448585c680cb00244db89db00162c3456f806513a217bc4e7889f15d61eca032c9db00ca1b244e68ad50157002c4e74065a45e32140c9915080bb002c022c0092321002e05680bf13960174284804520be002a022c065008a2732032c00b0a1200244db894b02122cdc4d140458016144c2568509015a1ec40048a8b008a268c032866f0c060d4425b8e7114ca1ebc3168c50808b03242568509015a) (q (ReplayFast.packedGroup 6 0x1e24457871f18b2253c2b2856315be291411e87b68bab0e0c35845d18c062da22e5c02501c611e22e3c38307b612622decf2700fe1e6a2dcc505096d08fe2d185a10faa1d3c11f8af7197116de1b084988afb038c24e4173a1d20fb45e240cf8aae033c0b984c88a4f0f041a1857c874b32cc1d244f78a92378c1e0447fa27e2e1c180432783520c5468e41ef8c06196c5f38e2f0e1d07ae3a084fd171a2a2c7a684f3204e0fcc24a85e283d30f642d88e9f0b6613f45c684d91e9a2cf42c884f70e06032473481cd096238a40d1832682670cfc2378478822316c408840bb8fca149c3e98fb7085e2c5c66080bb01b303fc06c40bb892a00cc18a82ff060204cc09c8a6703d602ea099c315092a07bc0f4847f017746742f385e1017604ca24bc1c70fca2c5c18a8497218e0bfa088c7e50fa613f457a8b3d1dde046427e87e509ee28840888eae84c71dec780421f8f063fc410f9237039a387404d82628b6b11cc07284b0829b053461b429ba1823bac8038035092a0a6c3b445af89fa13645458035218217140e98e2f05c21c1475f827f194116b606582e11c5e399486845ab862e258a2cfc7170ba90ec627c83b107e5098e13182b9044d0eae1d583cd004911fe24a847f0ec9166e24a83db0bcd165e1aa878308f1164e06e8276875f0ebc74744b586860f043e44451877630da088c323162d0026732800920f501c66e083d30a6612b42808dc11e96114425a91c10222068c0384591982645ec6e3458f862e3cd4182444784ba11e422391348a8b46f419f8035171e09f42a2458591e61004219457d86a612622bdc1cb1d5111b633d847904ba10ac20b83a9084e36ec012846d05324432211c351067e0ad46308d01084611a42968ffd1e9e09722bcc33f09c61f2c20b90788aef1824649416d84ce05b22bac60707a618e22b9c4ad1b3115be33d81a9169618bc320456d88de01622a6d0791c91151e30187a70c891516237835a8a870d448934541a1061bc229fc59d05d910162028498884711bc21186070f0905ce0b988d68a7b1c94574453786ea3d14471810d05ce0bac18a8b6a874328dc46185f114d62eec1d08ab28a5f384c3ec452d88020e0401a4529855a0c5c378827f1faa026c64f86488a4f1df43e4452199823db2289c60d015a144665682288a1f04f4078450d893247f424e45099b7a31fc3aa84788a07183c306807489ff183c8e1416998c2195c30780cb0c1a0e04237816889db0ad42568a2d013628a463044eb80be30a2043c08713ad02b6307860d055a0c5c049909b01590d8e58e836289a71df43bd809b145a27cc6e240ad8c0602b2224c3431f6d0a4633a81cb089109fe7ea827f0de1036e4d1801901b6350c18789d312ea09340ab809b052227542cc90a90712460a148ce9f02ad00e601c82908153184405444c7854a305217cc773098d0ace25082b285eb0bd417c41d98d82076215dc60705750b262d882c8828f1e9c0a344b58a26164a258c5130f5d12be28985b88957144c2c744258a261092078c51301e112762a289cc893314f44e644798a822732239cb85139911be75389cc88c748d44e644618aea2732226c579139910ae2be89cc81bb03744e640e381c62732074c0e91399108e29789cc884314b44e6441d8aee273220cc4191399105e2bd89cc880316dc4e643fd8b5e27321edc5ad13990f662d589cc879b15cc4e643ab8ade27321c3c56d13990e0e21089cc870316d44e64377882e27321b9c42313990d8620e89cc86a745844e64351896a27321a3c4af13990d0e3d289cc867f1eb44e643358f522732054c4b101510ca63d58478864b1ec473e410b86ca042a191c0210c690c7e237849c812b140404a431d8fca1ab218dc3a722790c66814819880e33fc403842fd8cf642ea17cc2f905f90c1618b892485f73a7c79442bb8a6614a215bc2bb056d0b863068dea85bb0ad41a942c9895a29b2163c51910810ae63048600853b1eac60b428d8f4e2b5a0e4c60b03910a1e3d58ba081670c6c05942738f56198a138c5b312a1098e30485908433180c45c414d874e4442092cd430431036e1848d4313460c3c05989748033350c18489a3061e25d400c89d30167026c28c8ff104e102463c48c071006253c4ab85650ac62b7c47f8e0304de3b3c56c40199346190c18789751a861e244a788d100320244092809b0a323fc460980db09f61e0415a814d080a098c0598d3884c7273432981410a35036e4d1830f12ea273c6a1906501b60e241394143a0ca27c406d4125812200644d18789129e190c18789751a860c247a7812508f63db40a682b517be050c832414d936e00044ed8d390fae1e8c3888c44824b024400c89a3061e25d4184812513b630d44ea86e70f461f6c3eb83890e221ac43c08c4a824b02444d189cf0f12253c18787b1000226dc17d8c350a920e044ea90211eed02464d1878912aa24644a78adf1576190c18789751a860c242cc8dc7013614647f889cb09f60f847a782850122276c6b38b3905920ad426583030ee21932048c6430b32268c18789750136350c28c8ff109f63d3c1f08019139e1e244aa8919156616744ea89cd0dce1e8c04885470a7a29442bd82991ae61da4388907108fa2ca40748f6d12de274200cc9a3139e1e244ab88ff12aa246445e8c4d129e190c18789751a86) (ReplayFast.packedGroup 6 0x6760ce8479093214047058e591f5906060838d6e82e7184420d86b082870d8424e81118c6a03a483840b78b0202dc3f284ad1dde13f454581730286409c37b85c5022217920a1c0b7028605ce27e84ad063a1de42c084d91dde3c8c3f28a2d0a6201fc1d383f3161616bc5e741438b0213f425684d9016e0c743bc8a8b1dde1f945268705204e0e9c2f585e5092a16648f48d38816f16042568eef09fa2a2c26c8173145a14c404d83a7006a399403a81cd016e09ec0a185bd220e06840c0414382e6160427e84ad09b228b41d38e65151614c401a8eef00ea073405b8dc502862cf408b850316b105ce777858109fa12b426c8a8b0016409c13a8f4d040239942f18b490b323a7c2d8923f0c06074c0b9822706060bfc27883ec84eb3bbc27e84ad1516409c2c084d90402178c2cc8e9f095a36343eb87a30e2238ec6c782791c9a0b8473241fd8232043c26f8e59093906761a381959cde12620b6c34704b1052e1a38119021e047e07884de817f05b4538400b80162c5c2c490f103fa002c58b8589032a10b41ba81f7023e06743c6895711fe02fc4e889d512ea273c4db85f101862b542ce8c410712052c39290b904ea35b205fc4ad055a0df41ba87a31cfe34544e08785195a02fc02c42db862a44c20cec4ad05e20ab40058b170b1206541be837b06ea07dc08f83430f1a255448c832313aa0b6c1c4819d22ea274c69c91390b3206d4902847885b71f6c8ac859905b6194c24c419d962e0ab425683430f0a16240ca82db0196137c296819c864712b41a187850dfa16241b086131a2a126465684010a5a0b8c44c920a85e307f40058b170b1206540fb811f03e61e444138955189a275c6d489cf010e2f5a0fec00b162e0c8c0fe422b85560ccc535840f081a28e20fec00b162e16241be84ad09fa07f426c8a8b0896055411542db85b6271a026c347009a136a116caa90c4904de1ef889481e312746de8478815f1f3411687d080c31e9c178842e809b0d0c1a3850d0a12136201fd0cd1965002e0058827007e16040f98ca50dea17643d1804d0b16107405782ad05d612f468a8249195a016403080bf8a1e03c427d8031017d018615687a306720b7403082e2815f002c01f8ca50dea17643d1804d001e1844631400b91be047c01f858103ee02bc6528791055a08c420e854900160bac0c189cf011f255c47f894f161a167409589d113aa1f5c6b7814b12e9002e01f8581083a002c1ff80c28017047c01f858103ee32943c88231009a10742a48f9d139e255c47f8ad50b3a383c4ba89b71b66002a01fc03f15f61e8c3e88d470106008415682eb05ce0c5477c800d095a3c2201fc137068607dc08f87a7007e08bc047879111be1de44ab88ff13a227544ba89cf136e31042f8859d15aa1c4439291751b66052c6b68eeb04eb1b2c4c6818d17d500fe09b877b11be00fc77784fd01062a2c26c8155040208ae2f182058b323632100c44b063d04de15687cd0fa212b409b84ad09be136404184fd045907f63d182ad095a135c7774195962e0dd441d870107aa065442a84de835f102c012403f9f6e1dec3f282ad179e00fc37f8b0b0dfa020c3fd82eb23ba06ba0cece590931047e0fb8205223219e42c48201061207f408f877906860674115838904e904fe156819b027d08ae25682ad060242ac05180350456102c00784d509d22bfa13acad5139d06762568021055a115a08fc2050cf207f400a830903ee4464256858900420ab43228785033a19cc08f86fd1f1609d422bc8e109be0f3c656881d00b246ec07842e3a0e241b213ac2ad05c604fc13a800f076e115c3af87631085047e33c8589061207dc1029119095a0ab43c2819d0c8a08040f987c920b60b8c1ff811e83fb07dc10291190cf2162410080210f4e0dd40fe82f18f9a08b658581f2840b19e42c490f08403160410080810a163a92100c67f06ea19dc2c0867903ee44642568201030608b40d484df0776111422989d10cfa3d9c4ea85ed0f463bfa100c6790042008c18481f7223212b400a867f0cee0ab4766811f0e020bc4793411f802a047c1028201038e3c1233fc6770b0219e401081f7055a0c2446f82e51a8e060c4ea9119035219f64eb8f6f13a119e60fb82ad06122c5c46f82e705ca020c01281a5223119de2c082ad06121f9433b8b1705ce1f4c0418b0a8cef16047db877b248e0c8e3f284fd0645081600a811f040919ce20e8343095a0ab41848e1f002a19141ba8b170ce6137c4708e59079e32b424c8303038e14b2339c2ad045a143409f8419001d191625682ad0f0a0c2417386450f9a1f4404183ad1616136427e81f2827f070c09f822a84eb0ab426a83cf081620740e1813f860607fc09f8275072919be3c481f68cc717bc38d8aa28cc32744043861e8cb7009465284db02321f421f6c3ed2399194e72c84de84b30d0c3e487cd04b2126465584788ca30e0c24c464d8aaa2e9c15946498d3e1a6c39284108c8b14cc842800e891f1e043098611091d18f619a83610d7118d6071862f142211ba317c33506e6184435841c58c1e07122dcc603187116a62828e9f1fe216e4423402b805616a2316c71f0e15175630587390ba9189e31386b08c570cd435882870c4f0d840124619868e15d42bb81328c031f5c5fb85c28bc3187c31285f5048247fa11ec4910772))) (q (ReplayFast.packedGroup 6 0x2c0c1e4894f161a02bc17b84a10b4e25d48718f85146e207c02f813c82ff0ab418a81a90c6501fe3d1835100fe0dcc49f4173855a0b520b6c7a3056a318429d8ff1043e00d469d851502b22dba0b4cca30f460f641a8807f08f20d84071802482b31cec39c847f006a1ddc11380a3176501563d183d907820d4403f84791cfe39341b9805482970ad41ba853700fa351a09ec6d30279052616a85b905b206b2057c3c10c16052457980ae82931cec39c803501d209dc1b086a30a99051e2508d8a827b38d45d441338f4628ec313412d95e60ad405783fd07b600d4111839110e102be1e080af06c20dcc83c80250016038c24540cd8fae20a42339022815f29cc293403f93aa00fc05789d7019a07da086c6030ce243a45e282830af5033638a85bb0006272c4db8789129e255462689190d86340c3eb8ead071204bc0668109131a268c87786f1055a44644ba80e711ea02fc2fe89d281cf12842d28d6d01ab155c41c40cd825e0e240eb8bc513a617dc50f913911ea25ec25082a9128502fe1a18542815f000c4eb81f70f12253c58689d11d56272a01fc03f03ed01fe1ec83c100a70d4424c403f93aa275c05780530f4e000c4848d030b320e2403f878912121694681812f12aa246438a832b007e228c4e9826b227101fe47887a707820d4403f8e49093211e483c837906920d2c8cd80e906ee106489380350016182415c814f149502be001832b13ae014c0478789129e2c34861408f99a227844d285f101b61e2c400894f12aa06440c48821189a0132029c9d7015e02dc38a8789129e2aec41080531a0610bc04783890d7a3d141038f8913a502de00189ca815f275c15780031a060e243788536807f0ad43018c6105aa389c0e8803f0cd61c443ec87d7071216641d282ff0136089a01fc3f109de00fa047c2af06ea1e9c00182d51efe353c47183890fb2433c38881ee80ff1e9c57687c301c6165a029cca309ee06ac872404d9212340c38a845d025e02fa019c0e7021a14aa005c3530265000e0fb80b70016268c02689b70006273c01980530b3a1f5c38890e91afe030c37b867b095a15d449f4053809a26dc05b89cf0016268c00c878d19ca255448c894f10422c4400181d7054600cc1a1841d00a61bdc33d808f0fa2274c1ae872b15d60b344118a370306219c46180ed0c7627542f687210cb1014e20e8033016e07cc2e0820502d9013605b8033028e07cc03f89d30dee273c005804d18822b5466387110712275469d80530c0a41e41ea819e809b02dc019814703e601fc4e989cf0f12255448c86f70f4e002c4d18019083a0d1c0268e4913aa456483c8aeb176e30d4559826b025e0f5441183e503ba024e15285d6811f19b437b8c371d0605943018343083a0d1c3e8903304aa052c087865b019a1cbc23c84e51b9e19a203fc5470065015e14b8f2e809b10743d3857103e61b9c724814320f100ce25681f7009a00cc00580b70f6200646cf89cf134627444db866f05463f6c4a7895718821f6c5868b1111fe1c446d9807f0d16015c6c7869513a61d1c25488d50bde29fc3708bea80af1e8c0e5805680ff0e344a78b11161a31047ed82a31b1a34e44ea84a901661cfc63d8181011d013600580b700660d0c20e819d009a166429689b70fb639543eb8389038e1c4410b80571b1e1b9c3e881fd06fd015e30582e11ce101362968599083a013427384e51a721f6c3eb83890e2214e2027cc610c1e02ba019c1f7006602dc2b881f30dce013c28080570ae21f5c38882730fb611641c487c50bf5015e28085991b89013e00580b7003200cc2b881f30dce015c3d3832b0f1a253c4ab8b1111a223fc03f826f0fb61f5c81083890e22014c1ae90790f8a10b40b991bd006e273c03b83070602089c0f881ed0c021da42a884830896172426f89d11d9e016c4d18ef317ba06443fe8bb11092207c06a846502b100ce02b87a7016e00cc2808c611b8e28b404d847b076612bc02790cd057900ce02b80b70066002c3d38c61056a08542ce81db198e0524306860f015e32b478384af0fb61f5c1c481691b5100ce019850100fe1e9c3ed838918c2371c51684ed025901d627984f507de13fc049403380fe002c05b80570f4e1f6c3eb8389027a318403a80331c16002c05b80190f1a1f6c137832b134607343d38c61056a002c3ed838909b606842738301060e072c1134033856a0d6c0bf8f070bba00cc25740758f4e002c05b805700fe00643c687d70fb60e2409e8c61056a09bc1958657200a01d40d081cd8a920c4a0d0c00b016e00643c687d7225e17b43ed8389129e234458687a709be0eec1d68f670c3e18540c4819113aa1a340bf8d2302b101d615a87a71c1601d41ad817f0bb904f67198e3103420ad463086570c1e1774306813d23de00d40b4c3010522089a057cc610cae18341c88393195a42c203fc0b71b3e015a03ac2b51c161e9c019839108d2032c7b683791d5e13ea02bc0b700161e9c20e819d080214b402b841d0ae2088c0f982e30dce0d842a64057801602dc3d3841d033a0e0403a892709b6137c2738e59051a15f40f98b0b1f1e015a03ac0b70f4e10740b4857300fe02bc83c83cf00ea13fc2c8416980161e9c20e819d0b321f6c1c4852d0702382c078849d09b2139c15a8c6102d2436c02783b70011068671980cb18c1) (q (ReplayFast.packedGroup 6 0xdfc12a888680c31e8c37687c91536047430286b30d62092c654405580aa00cc01f81f30006272c4e789d713a2274c815806101fa268a02ac033007e07cc001860b0082015484687130ce2395403787111882019c4db406f8dda1e8c35986b11206466c41b405580aa1f5c01f80030082275c4e88055188200cc0f9806100320d4430585990b4202dc4db806f01821cec39c8b87045102de756808e80ab010401f80031396275c4e887890066182c0f987110e3a1c7c02a8019011e26dc037854b06262b52047c9a313961e244a78b1119ca3f6c15183a3121a02cc70081911b9101564eb803f0e3a010400189cb13a21e244a6894f11a200cc0f98f1d00aa01842a489b70b3a128456a839f0a36310c58a88a701a60e6c3fa406f95e604cc21587dc80c33c7421584172071010601f89ce806707dc3c48061007e00cc8f081f3129e25544108919139e27544eb89d322b2455491f8ddb0bee3064197835104d60d0c03385990b460f843a489b7005a3ff4461886918c601040dd40618f1200cc642803f23c2000c4a78955161a208448c89cb13aa275c4e8808713a61984030923f14e23d0c33e87870c960cac0b38235086101364108b0d009a2efa019c03300de26dc01f8da9139e1f5c086859d1caa0ab405f406f800600fc01989cb00c3273c6d489d513ae27444db84890f12253c4108a7119ca3ab43ec8333041a28dc7169100809b0ed412f4033807e07cc019804d045e15e2026c03f03e600cc2718aed045e10aa019c7a7007e07cc001803300de021c02640338f4e00fc00186bd196201341ba82af00c21154255802506a24184472878500661834039404d8656023c00c832b0f1a01344fd8a0b1412242468185990b3a0e241a88656809b00644d189d513ae19f40c88955189a253c410804c811f023c4f3406f8f4e0dd43e5406789c615e42158aec80c300fc1ba8060807f07dc01f8067016e01bc3d18fb7021e3c8c4e889d3136e268c06d85ef0f1e0a8c4a78101161a2aec588890d1aae06440c783a31b962ec44c68ced049a2e5a087c03f02d2019a037c6e70fca01bc25a40d9878a0ef42cf8bb081772f1c39f83a3179901ae0c784a10be21e3c80d894f054a0a9c5868abb0e7e188c0358c2880cf00fc0338f230fca1bdc25a80031396128405d89d313aa17dc06c87e50dee12d400189cb09423c8c4db84291f6e2634087878f2232141408a410f8e42253c4aa894312320aa4155872315660f9c1c6829e81773c8c37b87e500063a0c3368603186e052c0c1829b077613441a180db139626dc4d184a1054609c44ba8dc900d23ad2033c03f0006019c642810f025a272c4db84a10176036606d816c81773edc3bd82bf13a627543908003139612844e88c85026a274c4e8878f06123edc15689d50006272c64287e507920a841cc87bd0f7e2c5c48a80bb01b2147424b8b86826b1c84250894f12aa253409a8b0d157620844698919114e16645e382ab15661d044ba82090d96019454083e50aae3bd48ff4135929e253441088d3114e1f7c1c5838d04550456378831709a501ae250855700d5043e0968067007e1f941e08449026a0d0c69c859904b20d4c131816b001a2c2c087811504ee166c2134067807e000c791815902e200fc0ac8f230e8e16ec0018fb702c614a488c878f129e25545868abb117a272c4ea89d1131a25d4250814707920cf42668eed0d96019c7504171939627544e880db094217c40b6c45f1525058e33a82da82b31f941e0816280df1e8c7db86e70fca000c791860515361f240378ca102b2328a0b4c7a30dce1cbc30586b300df1f94662806f0699058e1a883d904b104d6650813482b3095484386b90d2210920a5c429046505264f285f113c104f607483fd08f104b6791803e81cf04bc2df40cf86a20f6427940cd8f4628ec09980231f710136486804c815f3dbc88081630099023e04789e4807f00fc0fb407f961a2aec4698655150101563d1837504b500fe01f87a30006272c02a80af071203348bf89b7019e1f5c03f8553025a053c126897502fe036c4d180e705460d7c6f3412d93ae1e24756838d0b4a208c4338553071225544028643178a263408489a3055a1bc416a8975223205740738011037e0792067c9b70c0a1bb43d180030e2235fc35886b321d2466c0848837134605c416b40cd807e015405783890c0a1bb40b640af8c0a1bb400187a30fb21c446bf86b10d66466c41b824902e2328c0a48afa80ab000c4e589d70f122554626894f15762c344e883c9015e03344db8ead071a033c3eb8055028e12842d28f85103e04f46b64055936e0e343c48ead12aa24642dd88f500aa198c4e940cf871a275c00189cb0f123ab41c483c9129e2aec5868d7f0e3a1f5440f8055028e12840678d6d149e1b544d190b9131903364e880af0712000c4e589d707921e244aa8919117a0cac15a8cf11946052c4d1812d0fae03342cc812f114609ac0b48b250942274c9198159030104b615a83890006272c3888d7f0c1604b443884a1044648cc74f818185ee25d209ec6d30e9a08ec70d40af8006272c4eb83c90f12253c4498abb161a1f6458187db1afe1c7c05789b700aa051c25085a71dfa3e1440f851717621b4c52786d51752386c2f08773046a0cda057c0031396275c3c487db0b321f6438f8d7f0e22) (ReplayFast.packedGroup 6 0x32a031c567078a038200dc30f0f12253c5888abb144a3e0468892331aee0ef415282a701261fc440b83690ad62582009c7470b7601ac4d1801b07921e24009894f0ee217d42f98b0d15762b7c871884510a2018a00dc0030b761d1c0ad8a170bde004e3c48bef129e25540c7818903222c3455d807f117a1dd45208dcb0036203446582cb1cf6041c6f38012817f253c4868789129e2b7c4288b0d144a0f2c5d88dcb1aee0a9c61482c51ecd02ee05d878880d707dc4e5812d01b601ac05f81350f1e253c0998001028204944df4141825a036c05f806b026a1e3c4a7813300022c445868135024a3ffc2e991668267000c5888abb161a283c0ad890d026504d63978675039207142d441338006267c4098ce31bba2a047108edb112211041228062825b000c4da80bf014a1d1c091c789129e00f403ac3d906a21d02035c12301b602fc05287470a0a01ac917812d0f1a36c44a789bf007a01d2096c0bf0246036c03580b3025902ee01e894e80d7000c50e80b30006283c282899f017601ac4e4807587b20d4419f8074825b48bc3c7894f161a2fca091c789129e2c3409640bf817e07da065c49906e6002a05fc0030b7602fc06589e112ee27ac3f9894f058200044f281251371032e0658d2501861e3c4a781250006048c4df8001141d048e586812300023ffc4c589730f9e3ba2092c72f0c16349410182871fe206cc0e880a68247000c4c3830b133d032e4e88133245e032c0918980819748bc18787f312c2253c1b4836b161a2aec56f80cb1d1247940928bb08267000c50e898702b60c3c034878f0176253c4e48abb099a0acc24f83d9067e013a05fc0030c8616ec3a389b5135626944b883c90f12253c4aa8b0d157622f4422812d1a4a182c3978989017e2a7c77683e108b6232c7178be711621c3c1f48397195904b600189ab136a48bc2ed8ba8824b1e344a78b11157601a47798dcb099a0be45188569054a0a9c61440bb8be21e3c4a78b0d1622243405d8d56823b09fc0ea8fd4821f124411f40cd86a214b40664101895a271a07ec99313321c5435f83b881f3152423c40ed86e60972066c65108f203a401a40cb941203e465740c39f92049205fc9711c8a2622057c9af1c821e647b7874d047602ba033c90904be16642024055888a1092020c29307ba234a01fc0630c360b42019c54b00a9000e0fb8067006601043458747007e000c4e589cf02821e2402ac59d0942253c4a6895702562aec468900311fe0154264851b04de03441cd888e80cf00cc0208067017e0d445a440bf8186181437387a31cca18bc1b987330d723bfc6e880ed0ea62a6a05bc72f2049019e0fb8041006600fc00180c31396273c4e889b70196274c672872b00ce00644d182a3017d019e01f80330082030c4db80cb13a61e244aa89190dce0ab4033830902020e2405b87d70e2218bc047881d223102de1c487d52245019e15680330082030c4db803f139e000c06589d30f12339439585ef12aa246450f8a3712ae23fc4a78abb13961b9c3d18101071203f43eb87110c5e0d440478d1912ea32b42b08301062a26340338e2d016e0332080c003007e00cc02080c3136e032c4e9878912aa246437387a30fb21f6c38885990c5e0d440478d190a21033637387a31f720d8401180c3019a427413c906c819b1e8c7dc8021055a18bc06686130c6d03f615683890faa2aac1a881b51a321e1418386111959032e37387a30e5e182c69286b11caa0d8413284211f71030e37387a30222030c20b836102863cf41a940c38de60ad43d1907909160d541ac83530726087401a8025070610ac2be40c186ba11a205fc5ef0f1a253c575890d1c5635da033c18717dd010602081f680ab157421b404180ce00cc02a86f7007e000c4e580410a961e24250894f1576132422880c280cf0154019803f017e03040338d390b3246441a883430066015437b867b01961e04732863907a20ea417e842b0931032e1a883430066015437b846d0cf602fc0338e690f0a181c0648ffd01d6118c23980ef0ed20a646458025082e1f42033c34306a239a415a8c610c0e03242378067001614b41c890e080cf019c3e28422818300cc02a80bf007e000c90683510686030205fc351017e1714732840101462b92060cc630576032411440b78a9210ac20b84c90996009411884ea80ab01540fb408f86a202dc13f852c80df1294251894f161a3bd454040618be21b2c06040558f12015401f8003129e2aec4e589cf1562274202ac0611a7227444ea803f139e000c03087db0fae09bc1c4872500de015400c808e80df0d441a180610fb61f5c1c4871100de14b40e985ac80ab0d441a182ad00aa1e14065852c818306343104061807e367c00180410b42168c0308c85139627544e889d30e421e24556894f12aa208448c913922b209ac3a488a307420ccc1068e2d11a502de7ea809b036a131427d406186a201042d083430b3200fc00189cb13aa27442f8806100321e344a7894d104202dc3ec804f00de117c58a84a31f7902de4e580190f1a25344a78b11134627444ea85f10b4616842cc8727146e013c037845f1fb60a8c71680b303123722037c04f136d01861a88343007e000c02ac8e5055a144c3c2403383ee00cc3d1803f03e6000c02a86ed211a2a6c3e4811d00c21c444e78c4100ce)))) (q (q (ReplayFast.packedGroup 6 0x381c4038d6d1dc900a601f89a3003600a46ff801b0f16253c4aa8919100a004c4e9898d000613f42568e071f561d1c56f885100022c340c78c0f15421af41dd89b70f56018c2038a47024221f4838828f04e6077c17d81b5072202ac26e4029807e006c2dd8013097e00a49178c850f1636444a782c1133100a6917801b135a26bc4c490050f162aac3eb8097129e06e40db8b0d15be20847fc89010f6e29bc3ec832d0861006e01489a30026006c01f805703ae00dc01c804d13f61e2c4a7895515be00046268e0319d626fc6ed84911f1a029c6108bd50ac62912026c029007e015c01b81d70da208f44e7403980061d1c25f9153007227ec6ef83b8807330ac3c580910ac6253c2b28adf1c06376c00e88c9009a275201bc9d10006006c07e83350c1616ec02b81d7007e00a43a389a3002612fc3688c2b0f16253c4aa8b0d15be313470187b701c20dac16f910f085a10f462d87510c4a1c4438f871d0072060c4a4887b06e60e0c40f8d6b024200dc8f585d281fb16ec01f801b00521d1c4d18013097e02446ef80030e8e454c3c58c211226253c21c8adf1c060b7c8ad40918f16253c16089d480af00fc00d80290e8e268c084878b129e25544ab8adf189a23fc701805701fa02444ca89fb137e33ac6ed849119ae029c3da85630205029e35e86d71492048401d409180ae268c014803f0f16253c56f8e03161a006c00984bf0da230ac05387b705be0dac523823d0772141c31685a3012103f60018057134600a401f878b129e2b7c4aa8c4d161a1d1c8a98c3b23ca158c292878b1bb6253c56f8ceb1c06255c47f8955100a03f40c782610207292424885a31811015e01f8013003600a44d184bf13a216ec368810280770cfc01d401b8052006c01f805713f6153c2ce8c3280af30ac021c54f139d006e4e8801b03ae00a401f80a113461e2c4a78adf1c06197c0008955189a16ec00984bf0da21edc1608a4706ba21f401c874d0e2218b409085a70fb60e244db89d51a761eac16482dd04460bea00dc03f00521d1c4d18013022e006c0148747022e00fc4d1878b0026010c02b40a18dae1564610405792aa31344a78adf0e8e28246ef915b1212340c3618f590b4e2bdc242401b8f16253c56f8e0303c216ec25f86d118561564160801b0087182c25682c909fa010a00dc78b129e2b7c32f8b0d176223044aa880511a226646cb818f1b220efc13087710ee635ac2098a4900360c32021cf710c162a2c73b8042805300a44eb403b8baa4242014c003005200ec01f8111037a028433a81cb0246430414880570069044600981110143174c69280a082470ad407480a308020e4c864814482230f6427e811081f30cfc09e402993a2275c00180130076268c32184bf01f206f401f81230f16040c610894f12aa255c4b085630aca2c34588880511fe0da44c68bb1031e1a741308d91125a35ac0148c7915b1048e35e922f0c160cd439786b30d62405423581fa81f3004c4d184bf0b7603e401f4111870e0d1c19f819481f303e4081c78b1842253c5868adf10a21edc4c68e0d05bd03e600983470d7a48bc30583350e5e18bc73840a7993a38344c9403b80762742050d22f12c100ee3c6803f0076268c4a78adf13ae029c69280a0814f16ec00984bf058234944ea403b93a2268c00981110076190c25f898d1842156c3c5894f0ab22b7c428881b10fe21a44aa8805162203e201dc0030222268c4cf881306321e2c1168773212e17c42fa85f3129e0c3445683c700061e2c4a78893133e00ec001878b12aa20144cf801304620d7c7dd81b3139206d4053807b040500ee081881b176221e444e87f106de00ec38483410fb209a410841119346004c25f803f0c861b7436d878b129e2b7c32f881b10fe21a44aa88051622263407cc18f04c20a3c0ef81bf1a6e131a079cc2b0da21e2c4a78adf0f6e041c4ac855906da1e2c4aa8805189a253c5868241051618943a883f903cd0386083862119da09044414013802607da020c4a1008102fe57b8e5e815f06c44a740138026272a00dc03b0b4e148a009c9d10026006c035c0031f05006e035803f01b6006a035c0db000626d400989b10da230ac3c58555129e25545868adf104231345bd87b70bd226841ae806b00ff0cfc1018353126a089409b90cc80d702bc4d8401383ee272c009801913a2004c035801b007f000c4ed401b8f1a253c55d8b1115be214401f8773003501ae00189b51352157c3c68fcb07923bf44a7895512ae04ac91786dd0db62eb43b884a509462aec48c88ff17de133c7078103100e3bd44d68d25131100fe05f878c80371dc42fa85f3047200fa009c1f700d6004c4f0883301b6000c3a385bb134a27ac4f18789129e00044dc82c113ca1eac4aa8919143e2b7c42888bd1c0e2c44031807f093e1dd4630829d0c2200dc656801b05d206242828dc880ff1e244aa88bd129e35dc41e82a70035018e3d580f30cbe0dac67a83d906a22eb408880f8803700745d888cf0fe2124c1df83e507f5004e001806b0e8e268c0098a0f0036048c4be401b8006283c3c4894f000226fc4aa891916222aec5128a070b761d1c03482b307b20d4419f806300fe344400d8549190a11e4065c0e319ea044203fc003067e01a41878a0f0eea323460283691762372c0ae815f176e282478b8c210a92) (q (ReplayFast.packedGroup 6 0x4f42f2401b826e19b42e88603218200d48168b8f05de2f4c1a781370cda180c00d86f907ae36aa00dc1370cda05343b44007895a13f4545866d09fa12dc2e88603218200d45ac8b8f17a602ac00d82d5024a001c02587070df601e43cd404b8c0619b413e834f17a619941408def0ed206b412a85df0269001e33685d1171e006c16a8603006a0d3c86084ad000e10d404a401b8cda17445c790c109fa12dc2568603009601443cd8b8d09ea1734127400383ee268c001804f007e1d1c0344003800604e401940039346274c0a0801b009e00cc09b803f0e8e000c3c5894f015202744e540a9865602a44ba898d01da2fea054c4fd095a1b943d5907101de09cc3cd8f27015201e2001c747014a000c0a2c0bb139503be3029071050d000e28284ad0b7a001c15a8c131b8e026c0018c5501de3a7c2e685cf052905060278033007e1d1c0a080698f1a253c03489ca828304dc27e80030afe160c17e80c905d102be1f18011037209b43274069957606c4731401b83ee00fc4d18415003500c601885b31516028c1d8401b80d2013c0198747003626840578139895a13f4545412b8e0e19ec17e8605027101a603481f68127062c049889b02f501a601f80690a922e8c59c40e78f1630845d6895506ce246439586b680d3268c01f804f0e8e039c0278033026e000e27e84ad09b20f547a68b8d03d616c40018b3d084a01a2073c415015f02bc4dc40698dca41c435a82210e05013e0fb813700d200cc027833f0cda180c1ec835116d2161407380e901f2111c1e6872f0dca18aa073c66d0c060d8c2a2406983ee274c073806906561e34076c9551232037606e89d481cf00cc09b80690dca032c302833f07b20d4423c825d079a0eac1b9862b043a46f4388901681bb17dc50f80e680d307dc027c9a3007e10544db4049866a0d441ec813309323d3c1b984fb014632b48388f7a806707dc4e780330e8e012401f864301d9012601980dd009e04dc0348e550092006a034c03301ba1e344a78137012201261a8866d0c0601a42e284010091037609b8033009e0d1c3019191067e3182027c03301ba00fc3c6894f026e180c048833f06a22f4c296804e81232b7c59c89a30abe024207ec33f09350376019813702ca180c17e844d068e19b45b48bd30a5a00d406e847904ee0cd489b8a2a815f1554250878d015e2e92024c33f01d20124006844681db1e34060c54f12ae23fc582859d0fae09bc0958e0f1262100c17640ab81ae240c6f6406981960d4419f86f300ae01a204ec5550942344401e403383ee273c05580c1139600cc01f4069867e0ad437980cd006a03f41c9835480671e3409b86171f96268c4a78adf0abe1ee41ae824512ae23fc707812b157620841958a350586274c01989d522b217dc3908cc7013900ce4ab88ff129e2aec3a3868b0f5600cc78b80cb06a210ec21f848b0b86133c2cc805b00d209744ba8373237a248a060c0c10f1a253c56f89a30122429401f4091812200044dc409d9286027445184a31182099c5dd40c19352021420a89bc815702ac0fb409d99d602740a040ab939e030472a89b7026e1e34256809701da051404580ab198e03da0a2c0f7129e2b7c2ce854f0fae2754802812b102903de15a84ad067e31846808607019200242b640ed8f56091c38887d70fb216642ce8389019603b407b40e3889a0092013c4ad004d03064d1803f026e025c3c6894f15be105425689b7056a051c4e780c107aa0f4c07186bd0e0e33340a240e3856a12b433d8577125232b414c802500f218c2060c67b056a051c3c6894f15be105406086bd0e0e258466680e322b20d7419f8a6081831e342bb85750c7219043bc8183034e030456a859d0a9e11da0a3c67b0dca31542bb807a828b038c19f844d01e1030623780c1089a118401240c19f5a186402d852d01822f720a0c1791761039e75d8c3501ce2eda09ec7570bc504de00981f6826b0d5c7058b8c82670cd42e34003800607a2096c0030c99049e00185b480e3000c0384125800612c2023c003008d027e001809e8247000c90f412180062dfa08bc003090d04460018d168207000c89240fd8006342205cc003043502ae0018a1c812f000c0de409380060662048c00313d5022e0018a16810b000c502402980060e1200ec003141d006e00189c880272744001801b1f06006c4e980290026268c00189db010a12fc256801c810b1e2c4a78adf19d6273a00ec9cf00061e2c4a78adf0bde2c3401c8e07003a232440d8879102e20c44a689551232101c5d880011f56287c4688b110b461f5c3ed8c3513aa26dc3888389024e084c3d59021056a024c04880ab131a032c0428355125e022c0664093800600044db82b50f56234c04b809301960e5c6eb80b88157129c2a784130a3d02463ba830d01221a82053c33f08c21ba40a140978a9e082a048c18f030a2a8463c839d0fe1015e296804d87060972014c01b007e37fc01f8029002601343c5894f0b7612fc02b8347070e268c00082c1136e2754031c33f01f2032c23c849d0b320f6c1b987db006a46f416740578f16255448c85ef143e253c5868adf007216ec25f8037134626dc160865f13aa201c09085a720e2408404282fa809b006c4e940398dba1edc1208620806f1e2c4aa8919129e00dc1b38940806f2b7c42785ef143e) (ReplayFast.packedGroup 6 0xd74158806880df000400f802b00be00f409286bd1bde068c034c07b18c9017e5d180690186017c25f80b513ae1edc08389d50e2a1e344aa8c4d17ae244c7bc910e80d3030c72b805f80020d1c00f802b0c0619b4055803d02ca0094041844d09be0f4c3c6894f15be017c0d182b1184e37ba02fc0010a66118c02c913504ee2a1c459404780020cd41a883d90a8601bc24c403d8cda02ac06b8dcf016d00ae01e802b159201069178b0d13aa274419e89ca805700f401581250002007c256803d245e010461084fd0a92136c1568100805700ac01e922f18421e2c4a78adf0f6e041c4ea89b706ca27444e78c9d0a7a33940348bb0808b0d74051403d807a02fc3c5894f15be01e463885490aaa02bc00084ad09fa43c45c6804709b100f605f878b129e2b7c02280c1129a2aec3a389d1109e272c02f803c818326e432e89be808b007c0608001095a1cbc30584fd05923c4c5458cf523d20fbc05e8221105a0112060c78b0e8e02fc00f86430182273a00dc555003502fe0008351017e007a067c0010de23f540e88b1d00e646ea061c01f068e030a062c6d10221030e00080bf866a0992057c9b912b2279a055c0010c0640fa054c3ab07fa164a051c33b0001027600082c70133053c2c740938f162b848ad4079808631c2036d0fb0001010691780431841007e01f801f00f200b64db89d712b21e2a00fc9d300f2010400f89b713aa027c073401f8002007c43b802c80831d1c03c801f0c2e1a2c03689b71396027c2508bad18421e2c1b28367129e2c1478b81c101a2024c39580d306620104411406d8002007c589802d8e8e000403c878b01a2255448c88bd100a2c1400f89b7131a024c395806d005a25d443f8011004202bc74889cf07c2191c27e87430fad02564ea81d913ad024609885e680f3274c03c85bb003e01243c58955123234e442e89d480f3274c00f80490f16253c4aa8adf1042246469c89d50e4217dc5598bb71d76287c4e7812f04d616541f287ff005a207c4648879177610440b386990d9e218474d820e80930d44024406f86e614ca034c10b0a5d0086003802080cb001c0cb8ea28093181419a803798c60002011c0071cd60fac731401f807e27444e9801f0b76008c3c5894f1c0e26dc01b8069245e01ac01b89cb0b761e2c4a78e0700d21af42f78065009215245d6898d06ce01bc77e406580021e2c4a78abb0bde0c5402483c917de1524267818310ea2eb202fc4a10aaa398c453805f00c901a63c5894f161a17bc56f8039129a30843db8ff906ce0b7c1e18bb10bd2167a00fc03f00461e2c4e989d1129e2b7c88a86dd12aa246400f402f8dba007e4db801f139d008e01f8023005600bc4db404b800206940cd9047035d00be4e9803713a100ae25684fd070e3a9426c83d91516033c8b1847904ee0cd463f8377075d008e009803e8043153c29f4019800204742c6401393a627444db89cf0f12253c4aa8adf1232213c00f4007857e00060fb89a3000200fa001c04b21d1000606d800313ae1e2c4a78adf0042272c00089b711a2006400986030046027c0038e6b09421ed4618897506ba1af44ea87ab003236bc15a83291bf208944e78ff107e9008e06d878b129e00044db833f056a004c2a180188043036c001878b129e00044db801313ae00840508955189a2b7c00c80271b5204344ea87d90fae263466c8f59025e0a24242402181b6004c00c878b129e000407e89b6803307dc01f80db1346008400c80a900561e2c4e98003129e2b7c4aa8919100a313408485bb131a272c011807900d201d2015c78d0152008400c89d30b761c643eb859902ae008e557894f15be00044e5897500f2001c0154021895a006427e8a8b01b6004c00180b902263c9c011831f01321234495401983ee024404a802103ae00643c6894f013a0cac4e980a9005e273a04ac03f012a3954001801900261e344a78adf015626dc3eb80f7004e167412989ff0d82280204ac1d7004302ac3ec89cf003202a401089d28123028c00c8095007e026c00c878b129e024415a89cf0f16255448c80ab13a631043ec87d706a20e242cc8307169e13ea055c0031afd02560098dc7182611ec280809b0b22441c59e800d012902a600189d681470064001878b129e026404e82b520ca0e246bf87d8813b00fc048c9a3000202444de4099800612346e340958006053c6d540338f560d441ec83ab0066172a049c38d1dc9023636c828b0f6e090469b402b8e3200ac3eb4069914201a2003c4a1000d01e67018df51a1a291a015c12f114223bc015838e80d31c6455787d70b4e0e3c7c681b91b460fdc327404f81f204cc01a403386a216da017c0c30f161c6455789550fae31342d185a1017e228a010c78d12aa31340878b1e800707dc06d8002803f2b7c74d8ce5080d006e2a789de800f15546004003826e000c336804f0066001c00d85b3005e007c01088f3044e46f4028c3931de1008600f81370066000c027800700360e4c5e2401f826e00cc001804f000e006c017866d0b6601a402888f3044e008400f86bd0c5200fa010c0a304ad007e0288227039e028c0e88e65060246ec0468021003e0f5c0d6864080d305f404989b680a3180c591804b8e22284c3ec402f8b6600bc33686030a0a054404c85a909f2389c169801702de03148128faf0236))) (q (ReplayFast.packedGroup 6 0xec043401d805a003c02f80811896026c028802e80330064070801b0081006600c80e10036003c02f801d019e013405a835d0192023c07a8d670d7a044431f86c123360f447928f3d00e5006607080bf0031038600d8dfe800f001c0794001822a000206ecf2d0001036e2b7800081b3123c00040d79f6a0002069c27f000102f605e800081a32c4c00040cfa1e60002064c1750001030e4e08000818339e400040bf8986000205bc3ff000102d64b18000816707e400040b191be0002039c073000102be25c8000815b3c4c00040a9800e47fa052cd4b0001028e82480008133001c1b6408f9f8a0002045cd290001022685a8000810b42e400040839cea0002040cfd5000101f6003906e80f73cdc0004079967e0002038cf3b000101be041800080d30204000406585d60002031c2e70001017e157800080bb0dc4000404d8352000201ec315000100b618b8000803b0c84000401b807e003c00e801b005a00043368603055e0c5c2d58b830df2013414d402d8002007400d86030cda40fc00782af005a017c37c85aa8037000400d803d001e0abc00e802d0e8e029418b82bb0b56120437c8305023a3f54625805105ca38240bb8389068a421c05d9196803700f400e8001001e0abc0168001062e003c1578071023a006a029c00f065603744e9403d801e0cfc00e835100020aec01b402d80020c8401e40238756008a00ec03f005a00743a3805d00a602940a2405380020c5c00782af0102142c2c688df127a2dac12a835d1e6e411c85184e10ef63964229823700a5017603a802c8047008c1a98062805b1d1c052802d028a00740008081001e0abc18b858d11be24f45b5835d1ace03d425685490d7a48bc26f87ab1cb208da016c00100ba1e244a78b0d15be003c15783170059017600e80010102003c157831711be24f41ae802300a748bc07a404d8726412a016c02923ca3c947cd911a8053003c00a802306a500760158001005200742a0808480570b1c0004029803a1d1c05281450002003c157802c803b00a400e80010f12255448c800f0056023c045404793c20524070403187b2014a014c075005100ae00083210cea342c85a80ad05e9008e00080cb004500a60008321001e00a40158001001e0abc3c4894f15be479488d885b024100ae007801506a6007e000819b056d005600780cb0de6005400f402980020cfc040810511be238479b80a708c2137c07883cf08dd008e112848b0c263cdc374863c803f0004007833f01962ffc1c483930fb600d42cc804c802b00043c4894f15be003c19f835d1e6e359c19286e90a92050a009cabb15be008a008c00101ea3e645f5400f80220c24007911900260004156804680270044007803f223200c4015400f80020044184805d055a003c00981a91a963ed425981030232274c0148f3f04a200541eb81ff0f1221b40da8955104a2752007c0010022017418480130352352c7da81170c3a020c00a800f10e600a2009c0010026007c035405d8166000402e80650352352c7da82bb022e016c081863f0776466c1eb8089058e004c3c4894f1576272c6c784cf0b320a12032c01300d5017600082ad0059012e4c7831112ed010604c800080270004156801300220c240209119008f312c13f8fd51982327c0e88ff101362b9406740418002007e85c90b5003e3304227402f871207443ed8ff10b3242ca009c011002600bc88c8031800209fc378850500620e52017c02f007d00f615d806c805f00040178013055a004418482c7007a01b473a83270c0e03240e3881d0a421c3a01ec02f13a6075c003878912aa24644a7889315be2aec58689b713a2272c2f78a81108a213c74c8a1f080e090c6b6800502c21f6c0948a3c805f00440098309000212b415680fb09fa2a2c789804b05ca00a414c90670386071c17d4013807e004c015c00100224464156830900320474182827f0de200346608c9f0056006e00d84088057026c1a88df0802700fc0008013012e0ab40088309008e00ac0368fb51a960aec19381030232071c0148299025500ae3c4894f12aa2b7c48c89d3007a00bc4e84013808e00ac0098001055a004418481a90cf6078c59f8193220d00ae0008351008e0ab4008830904fe1bc404d85190a5a33041ca84fb005604ec7a783b304ba01b419a804116ed011e0008877002500b602e800080570fcc0584011802200fa00fc001062a072c85a80b305c2005409f8cac802300443c6801f00de275a00fc01f005600b4008878d12aa31344a78adf00ca275c03d87b50b76152402389d50e2a340c4848f59025e117457b88f480cb004472b8049005500f604f87b48023000400f802b007a0044092802d0cda3dfc0b94011805600b400f803d00f201ec4b0835d00060044000806900fa1c1a008c9610f1a253c56f87b5020e255445e8805003e00ac01e89d5129a01ec2dd87470c2e26dc2c3898d12ea272c0088567148e205c43e88cd10be3bb403284c10bfe0362034c0010cda3dfc61b919b00d101ee5d1911480f30004015802d003e19b47bf803d0156180c35e8219186e466c02f80698cda02ac1d58def186e0d4c301803705360ff40548277004a0f44093405f812e45e2016c069005a017a037c959136d01a6000805f0056007c33680ab007a05940128125010601bc5d180010f6e) (q (ReplayFast.packedGroup 5 0xd4400883d90062110c23c80b9012100462a481210222019c88d4009802e0014000800b0012004c003c04b13c2001c4f34009801600140078009002203d41ae807e8023003c3d580090d7a00bc6d780e90726302c45a835d06a6359c2a4804f0039002e00b800b003648bc0028001001e0cac88c878b1842024c4a7855b0ab22c3400840178012003c02f803d011202145ef8051071200d41f885f88017006c005800f245e0024000802322320062005c0090036003c1a3833f007a008c63080af08c201ea002c017003e1e244a78adf23ca027c00b922f003e1e244a78b0d15be479407a80050b76011c2b38107001e0cac0058010800b005c917801f01ea1e244a78adf23ca041c5868821001e0cac090911b000a17c40308ced0131002e00b922f0012007c07a8789129e2b7c8f28549161a208400781d7000a19d419f835107b200c407c876f218207140054005820e48bc090911b1ec617c41208ced176202a4460800502c21922008c98d13a200444ea401f8052005c9178001003e4464610854900122e3405b84fd095a02b41648001001e2a2c8f48433006a05541f78a6520fe0e4405e87f7196500a600b922f0002007c88c8c210086005c9178001003e446461085490012003c011c347067e00dc76980b70c1a11bc08f401f801219d400b922f008a03d200bc01b002e002400d800f0c161cbc14380230051006e00781f5001100460308098801300240088001223227443c7894f161a2b7c642922f001e0cac61080f5007233b400ac107013100260358009002a005e00989ca802b003c3d580cb002a00cc02e821d0a6900561a880150013002427e84ad001e1eac02f8e7f1a2a02f2004c011012e003c00b84ad0f56017c73f80771a2a002402c80df01ca33d483880ff0eca03ac23884ae802f12b43d5805f014e032c03d84690a6a033410e80e28023005c9178010802f01ac00d8017001e017c01e8789129e2aec56f89cb1cc639ac02d835d00c5006e00780cb06a21eac02f803d00a21bcc02b803480271e244a78adf0aaa004c3da40198a923082009c4a10aaa003c19587891ace310c4a78245087e004a00bc019002e004664289d1007a003c02f8010803348bc00bc00f095a1eac02f803d003e318403b861101b20c0406181528003000401f4007800e263a000c00f00be006428280170002006c00c809d002d000604080010975005e020803b0032141400d800f00be00b401580811896026c06980510002005c58e80c71d3e14c402d84f90efe0fc423e847502463fac096404180ea006201dc019001e01a43cd805d01610076062911a8033007400c402f8d7a) (ReplayFast.packedGroup 4 0xfb803f000a0004007805f00060c2400480070006274c00980050612003c02f80012232013403c806d01a235a476e89d48013030488c400780060c240028001001e446402680a501ae01c4059835d07aa336c07a4003801600640018007000600643a380091395000e00c800b0f1600140068b050022000c3c58955100a253c56f8001001e0cac4ea8975131a00544eb40118cda02ac0b284ad001e0044301800f00be01ec012806f00ca060c0008975131a008454a89cf036a411c05686670636137a003c01b01421e2c4aa8c4d129e2b7c007832b000e33646188715020e005a00dc00913cd001e3c5894f15be0004007832b143226044f280a11cd6001c7af401581423364618808d00290066006800f067e001402f8542802f3de404c4007800e01f2005c00b000900360068013800a002c04a89d280170004007805f004e002c62a86ef1fe201ec04180a305e624d2008c04d0cf6036c20f870700de022a006c00d0f16255448c8052801b0014372800f001718143d5804918c23fc429d800d01ba015479e40098f16253c56f8abb001e0cac2aa84a11cd602ec6108e230ad210fc03e400789420352002c03f000200140058789129e2b7c00b800923ca00442aa80068023002c3c4894f15be00248f280051042003c19f85490002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472481 : (runProg 6 (evenMask 217) (s2472481,get4 s2472481 0) p2472481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h107 h122 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2472481 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z4143,Z1001,Z1001⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2511⟩,⟨⟨Z463,Z3563,Z463,Z463⟩,(R u71 Z1155 71),Z2005,(R Z2694 u100 100)⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1371 91) u123 123),(R u107 Z2253 107),Z2796⟩,⟨⟨Z840,Z4027,Z840,Z840⟩,(R Z1529 u96 96),Z2367,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4163,Z1043,Z1043⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3608,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1216,(R u57 Z2070 57),(R Z2726 u61 61)⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,Z1415,(R Z2301 u61 61),(R u63 Z2817 63)⟩,⟨⟨Z878,Z4049,Z878,Z878⟩,(R u1 Z1653 1),(R u63 Z2390 63),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3439,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1074 6),(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,Z1274,Z2122,Z2755⟩,⟨⟨(R u71 Z730 71),Z3833,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),Z2325,(R Z2856 u127 127)⟩,⟨⟨Z925,Z4084,Z925,Z925⟩,Z1698,Z2450,Z3198⟩⟩,⟨⟨⟨Z427,Z3495,Z427,Z427⟩,(R u7 Z1118 7),(R u7 Z1971 7),Z2639⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,Z1309,(R Z2169 u122 122),Z2777⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2342,Z2903⟩,⟨⟨(R Z974 u52 52),Z4116,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1746,Z2482,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,Z4148,Z1013,Z1013⟩,Z1858,(R u121 Z2523 121)⟩,⟨⟨(R Z471 u66 66),Z3569,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1170,Z2019,(R Z2699 u100 100)⟩,⟨⟨Z656,Z3776,Z656,Z656⟩,Z1375,Z2261,Z2802⟩,⟨⟨Z854,Z4032,Z854,Z854⟩,Z1534,Z2372,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3390,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1053 u69 69),(R Z1902 u69 69),Z2570⟩,⟨⟨Z548,Z3620,Z548,Z548⟩,(R u57 Z1234 57),(R u57 Z2083 57),Z2736⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u96 96),Z2305,(R u63 Z2823 63)⟩,⟨⟨Z886,Z4055,Z886,Z886⟩,(R u65 Z1673 65),(R Z2404 u43 43),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),(R u70 Z1941 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,Z1281,(R (R Z2138 u44 44) u58 58),Z2759⟩,⟨⟨Z746,Z3840,Z746,Z746⟩,Z1460,Z2329,Z2863⟩,⟨⟨Z931,Z4088,Z931,Z931⟩,(R u36 Z1707 36),(R (R Z2460 u44 44) u64 64),(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z437,Z3505,Z437,Z437⟩,(R u7 Z1126 7),(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨Z622,Z3742,Z622,Z622⟩,(R Z1319 u122 122),(R u107 Z2205 107),Z2782⟩,⟨⟨(R u1 Z808 1),Z3878,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2348,Z2908⟩,⟨⟨Z978,Z4120,Z978,Z978⟩,(R (R Z1772 u3 3) u43 43),Z2486,(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3353,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1874 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3589,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,(R (R Z1189 u8 8) u32 32),(R u36 Z2028 36),Z2706⟩,⟨⟨(R u70 Z668 70),Z3783,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R Z2275 u100 100),Z2806⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,(R u91 Z1571 91),Z2378,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,(R u6 Z1912 6),Z2579⟩,⟨⟨(R Z552 u44 44),Z3642,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1251 121),(R u121 Z2098 121),Z2747⟩,⟨⟨(R u71 Z714 71),Z3824,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2311,Z2835⟩,⟨⟨(R Z896 u66 66),Z4059,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1681 65),(R u107 Z2413 107),Z3158⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3470,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1097 70),(R u70 Z1949 70),Z2623⟩,⟨⟨Z596,Z3697,Z596,Z596⟩,(R Z1293 u58 58),Z2150,Z2764⟩,⟨⟨Z772,Z3860,Z772,Z772⟩,Z1475,Z2333,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u91 Z939 91),(R (R Z4095 u32 32) u96 96),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1725,Z2466,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z448,Z3515,Z448,Z448⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2677⟩,⟨⟨(R Z630 u69 69),Z3754,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1351 91),(R u107 Z2214 107),Z2786⟩,⟨⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2358,(R u57 Z2926 57)⟩,⟨⟨Z986,Z4134,Z986,Z986⟩,(R u107 Z1789 107),(R u57 Z2493 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3376,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4158,Z1035,Z1035⟩,Z1883,Z2548⟩,⟨⟨(R u107 Z507 107),Z3596,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1202,(R (R Z2059 u72 72) u100 100),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1405 91),Z2283,(R u63 Z2811 63)⟩,⟨⟨Z872,Z4043,Z872,Z872⟩,(R u1 Z1644 1),Z2382,Z3098⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1067 6),(R u6 Z1920 6),(R Z2588 u122 122)⟩,⟨⟨Z557,Z3653,Z557,Z557⟩,(R u121 (R u91 Z1258 91) 121),(R u121 (R u107 Z2106 107) 121),Z2751⟩,⟨⟨(R u71 Z723 71),Z3828,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1450 u61 61),Z2317,Z2844⟩,⟨⟨Z905,Z4079,Z905,Z905⟩,Z1687,(R Z2432 u127 127),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z417,Z3479,Z417,Z417⟩,(R u70 Z1103 70),Z1958,Z2630⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,Z1300,(R Z2164 u122 122),Z2768⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3864,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1479,Z2337,Z2894⟩,⟨⟨Z956,(R (R Z4099 u32 32) u96 96),Z956,Z956⟩,(R (R Z1742 u66 66) u100 100),Z2471,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z454,Z3524,Z454,Z454⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2684⟩,⟨⟨(R u6 Z641 6),Z3759,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1360 91),(R (R u107 Z2221 107) u123 123),Z2791⟩,⟨⟨(R u65 Z832 65),Z4023,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2362,(R u121 Z2939 121)⟩,⟨⟨Z992,Z4138,Z992,Z992⟩,(R u36 Z1812 36),(R u57 Z2502 57),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z4144,Z1002,Z1002⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),(R u121 Z2516 121)⟩,⟨⟨Z466,Z3564,Z466,Z466⟩,(R u71 Z1156 71),Z2011,(R Z2696 u100 100)⟩,⟨⟨(R u6 Z650 6),Z3767,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1372 91) u123 123),(R u107 Z2255 107),Z2797⟩,⟨⟨Z845,Z4028,Z845,Z845⟩,(R Z1530 u96 96),Z2368,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3610,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u57 Z1223 57),(R u57 Z2072 57),Z2729⟩,⟨⟨(R u7 Z694 7),Z3810,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R Z2302 u61 61),Z2819⟩,⟨⟨Z880,(R (R Z4050 u32 32) u96 96),Z880,Z880⟩,(R u1 Z1655 1),(R u63 Z2392 63),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3441,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1076 6),(R u70 Z1935 70),Z2594⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,Z1275,Z2124,Z2756⟩,⟨⟨(R u71 Z732 71),Z3835,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2326,(R Z2857 u127 127)⟩,⟨⟨(R u91 Z926 91),Z4085,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1701,(R (R Z2456 u44 44) u64 64),Z3199⟩⟩,⟨⟨⟨Z431,Z3498,Z431,Z431⟩,(R u7 Z1120 7),(R u7 Z1973 7),(R Z2641 u123 123)⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,Z1312,(R u107 Z2200 107),Z2778⟩,⟨⟨(R u1 Z800 1),Z3875,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2343,Z2905⟩,⟨⟨(R Z975 u52 52),Z4117,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u36 Z1747 36),Z2483,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4149,Z1019,Z1019⟩,Z1860,(R u121 Z2525 121)⟩,⟨⟨(R Z472 u66 66),Z3570,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1176,(R u36 Z2022 36),Z2700⟩,⟨⟨(R u70 Z661 70),Z3778,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,Z2262,Z2803⟩,⟨⟨Z856,Z4034,Z856,Z856⟩,(R u63 Z1549 63),Z2374,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3403,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1054 u69 69),(R Z1903 u69 69),Z2571⟩,⟨⟨(R Z549 u44 44),Z3632,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1235 57),(R Z2086 u43 43),Z2739⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2306,(R u63 Z2824 63)⟩,⟨⟨Z889,Z4056,Z889,Z889⟩,(R u65 Z1675 65),(R u107 Z2409 107),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3454,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1091 70),(R u70 Z1944 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z579,Z3689,Z579,Z579⟩,Z1286,(R (R Z2140 u44 44) u58 58),Z2760⟩,⟨⟨Z752,Z3854,Z752,Z752⟩,Z1462,Z2330,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u91 Z933 91),(R (R Z4091 u32 32) u96 96),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1710,(R (R Z2461 u44 44) u64 64),(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z440,Z3509,Z440,Z440⟩,(R u7 Z1127 7),(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨Z625,Z3746,Z625,Z625⟩,(R Z1320 u122 122),(R u107 Z2207 107),Z2783⟩,⟨⟨(R u1 Z811 1),Z3879,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2351,Z2909⟩,⟨⟨Z981,Z4121,Z981,Z981⟩,(R u107 Z1783 107),Z2487,(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3372,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1028 u5 5),Z4154,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1875 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R u91 Z503 91),Z3591,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1190,(R Z2035 u8 8),Z2707⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1400 u27 27) u32 32),Z2276,Z2807⟩,⟨⟨(R Z866 u2 2),Z4040,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u91 Z1572 91),Z2379,Z3095⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),(R u6 Z1914 6),Z2580⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1252 121),(R u121 Z2100 121),Z2748⟩,⟨⟨(R u71 Z717 71),Z3825,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1439,Z2312,Z2836⟩,⟨⟨(R Z897 u66 66),Z4060,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1682 65),(R u107 Z2415 107),Z3178⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3471,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1099 70),(R u70 Z1950 70),Z2624⟩,⟨⟨Z599,Z3699,Z599,Z599⟩,(R Z1294 u58 58),Z2154,Z2765⟩,⟨⟨Z778,Z3861,Z778,Z778⟩,Z1476,Z2334,Z2890⟩,⟨⟨(R u91 Z942 91),(R (R Z4096 u32 32) u96 96),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1727,Z2467,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z450,Z3517,Z450,Z450⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2678⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R u91 Z1353 91),(R (R u107 Z2217 107) u123 123),Z2787⟩,⟨⟨(R u65 Z826 65),Z4018,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2359,(R u57 Z2927 57)⟩,⟨⟨Z987,Z4135,Z987,Z987⟩,(R (R Z1795 u67 67) u100 100),(R u57 Z2496 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1884,Z2551⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3602,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2060 u72 72) u100 100),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3801,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1409 91),(R Z2297 u61 61),Z2812⟩,⟨⟨Z873,Z4044,Z873,Z873⟩,(R u1 Z1647 1),Z2384,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3433,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1069 6),(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨Z560,Z3654,Z560,Z560⟩,(R u121 Z1260 121),(R u121 Z2107 121),Z2752⟩,⟨⟨(R u71 Z726 71),Z3829,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1451 u61 61),Z2320,Z2845⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4081,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1693,Z2435,Z3187⟩⟩,⟨⟨⟨Z421,Z3483,Z421,Z421⟩,Z1105,(R u7 Z1965 7),Z2632⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,Z1301,(R Z2166 u122 122),Z2770⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3866,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1480,Z2339,Z2896⟩,⟨⟨Z962,(R (R Z4100 u32 32) u96 96),Z962,Z962⟩,(R (R Z1743 u66 66) u100 100),Z2472,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z457,Z3545,Z457,Z457⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2686⟩,⟨⟨(R u6 Z642 6),Z3760,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1362 91),(R (R u107 Z2222 107) u123 123),Z2792⟩,⟨⟨(R u65 Z834 65),Z4024,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2363,(R u121 Z2940 121)⟩,⟨⟨Z993,Z4140,Z993,Z993⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),(R u57 Z2503 57),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,Z4145,Z1003,Z1003⟩,Z1852,(R u121 Z2519 121)⟩,⟨⟨(R Z468 u66 66),Z3566,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1158,(R u36 Z2016 36),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z651 6),Z3773,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1373 91) u123 123),(R u107 Z2256 107),Z2800⟩,⟨⟨Z847,Z4029,Z847,Z847⟩,(R Z1531 u96 96),Z2369,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3386,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1048,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,(R u57 Z1225 57),(R u57 Z2074 57),Z2732⟩,⟨⟨(R u7 Z695 7),Z3811,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,Z2303,(R u63 Z2820 63)⟩,⟨⟨Z882,Z4052,Z882,Z882⟩,(R u1 Z1659 1),(R u63 Z2396 63),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z391,Z3443,Z391,Z391⟩,(R u6 Z1077 6),(R u70 Z1938 70),Z2607⟩,⟨⟨Z575,Z3666,Z575,Z575⟩,Z1277,Z2126,Z2757⟩,⟨⟨Z735,Z3837,Z735,Z735⟩,Z1458,Z2327,(R Z2858 u127 127)⟩,⟨⟨Z928,Z4086,Z928,Z928⟩,(R u36 Z1704 36),(R (R Z2458 u44 44) u64 64),Z3200⟩⟩,⟨⟨⟨Z433,Z3500,Z433,Z433⟩,(R u7 Z1122 7),(R u7 Z1974 7),(R Z2642 u123 123)⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,(R Z1317 u122 122),(R u107 Z2201 107),Z2780⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2345,Z2906⟩,⟨⟨(R Z976 u52 52),Z4118,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u36 Z1749 36),Z2484,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z4150,Z1022,Z1022⟩,Z1866,(R u121 Z2528 121)⟩,⟨⟨(R Z473 u66 66),Z3581,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1184 u8 8) u32 32),(R u36 Z2023 36),Z2703⟩,⟨⟨(R u70 Z664 70),Z3780,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,Z2265,Z2804⟩,⟨⟨Z858,(R (R Z4035 u32 32) u96 96),Z858,Z858⟩,(R u63 Z1550 63),Z2376,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3412,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1055 u69 69),Z1905,Z2573⟩,⟨⟨(R Z550 u44 44),Z3633,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 (R u91 Z1246 91) 121),(R u121 (R u107 Z2093 107) 121),Z2742⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,Z2307,Z2829⟩,⟨⟨(R Z892 u66 66),Z4057,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1676 65),Z2410,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3456,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1093 70),(R u70 Z1946 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,(R Z1291 u58 58),(R (R Z2141 u44 44) u58 58),Z2761⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3858,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1466,Z2331,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u91 Z935 91),(R (R Z4093 u32 32) u96 96),(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1718 u2 2),Z2463,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3510,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z2674⟩,⟨⟨(R Z627 u69 69),Z3749,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u107 Z2209 107),Z2784⟩,⟨⟨Z814,Z3881,Z814,Z814⟩,(R Z1502 u32 32),Z2356,Z2910⟩,⟨⟨Z982,Z4132,Z982,Z982⟩,Z1784,Z2488,(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3373,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,Z1879,Z2537⟩,⟨⟨(R u107 Z504 107),Z3593,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1193,Z2045,Z2712⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1403 91),Z2278,(R u63 Z2808 63)⟩,⟨⟨(R Z868 u2 2),Z4041,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1584 u96 96) u127 127),Z2380,Z3096⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3424,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1063 6),(R u6 Z1915 6),Z2583⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,(R u121 (R u91 Z1255 91) 121),(R u121 (R u107 Z2102 107) 121),Z2749⟩,⟨⟨(R u71 Z720 71),Z3826,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,Z2313,Z2838⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,(R u65 Z1684 65),(R u107 Z2419 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3472,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),(R u70 Z1951 70),Z2626⟩,⟨⟨(R Z601 u5 5),Z3703,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),Z2158,Z2766⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3862,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1477,Z2335,Z2891⟩,⟨⟨(R Z947 u67 67),(R (R Z4097 u32 32) u96 96),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1736,Z2468,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z451,Z3519,Z451,Z451⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2680⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1354 91),(R (R u107 Z2219 107) u123 123),Z2788⟩,⟨⟨(R u65 Z828 65),(R (R Z4019 u32 32) u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2360,(R u57 Z2928 57)⟩,⟨⟨Z988,Z4136,Z988,Z988⟩,(R u36 Z1800 36),(R u57 Z2497 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3380,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,Z1886,Z2560⟩,⟨⟨(R u91 Z512 91),Z3603,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2063 u72 72) u100 100),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3803,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1410 91),(R Z2299 u61 61),(R u63 Z2814 63)⟩,⟨⟨Z875,Z4045,Z875,Z875⟩,(R u1 Z1649 1),(R u63 Z2385 63),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3434,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1071 6),(R u6 Z1923 6),(R Z2591 u122 122)⟩,⟨⟨Z565,Z3656,Z565,Z565⟩,(R u121 Z1261 121),(R u121 Z2109 121),Z2753⟩,⟨⟨(R u71 Z727 71),Z3830,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1452 u61 61),Z2323,(R Z2853 u127 127)⟩,⟨⟨(R (R Z923 u3 3) u27 27),Z4082,(R (R Z923 u3 3) u27 27),(R (R Z923 u3 3) u27 27)⟩,(R u36 Z1695 36),Z2437,Z3193⟩⟩,⟨⟨⟨Z424,Z3488,Z424,Z424⟩,Z1110,(R u7 Z1967 7),Z2633⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,Z1303,(R Z2167 u122 122),Z2771⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,Z1481,Z2340,Z2897⟩,⟨⟨Z963,Z4114,Z963,Z963⟩,(R Z1744 u66 66),Z2473,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z459,Z3546,Z459,Z459⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2688⟩,⟨⟨(R u6 Z644 6),Z3761,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1365 91),(R u107 Z2250 107),Z2793⟩,⟨⟨(R u65 Z835 65),Z4025,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2365,(R u121 Z2941 121)⟩,⟨⟨Z995,Z4141,Z995,Z995⟩,(R (R u36 Z1821 36) u44 44),(R u57 Z2505 57),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3337,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1004,Z4147,Z1004,Z1004⟩,Z1857,(R u121 Z2522 121)⟩,⟨⟨(R Z469 u66 66),Z3568,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1163,(R u36 Z2017 36),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z653 6),Z3775,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1374 91) u123 123),(R u107 Z2259 107),Z2801⟩,⟨⟨Z849,Z4030,Z849,Z849⟩,(R Z1533 u96 96),Z2371,Z3052⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),(R Z1901 u69 69),Z2568⟩,⟨⟨Z538,Z3613,Z538,Z538⟩,(R u57 Z1226 57),(R u57 Z2081 57),Z2733⟩,⟨⟨(R u7 Z700 7),Z3813,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2304,(R u63 Z2821 63)⟩,⟨⟨Z884,Z4054,Z884,Z884⟩,(R u65 Z1670 65),(R u63 Z2398 63),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),(R u70 Z1940 70),Z2613⟩,⟨⟨Z577,Z3668,Z577,Z577⟩,Z1280,Z2135,Z2758⟩,⟨⟨Z739,Z3839,Z739,Z739⟩,Z1459,Z2328,Z2859⟩,⟨⟨(R u91 Z929 91),Z4087,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u36 Z1705 36),(R Z2459 u64 64),Z3204⟩⟩,⟨⟨⟨Z434,Z3501,Z434,Z434⟩,(R u7 Z1124 7),(R u7 Z1976 7),(R Z2644 u123 123)⟩,⟨⟨Z619,Z3737,Z619,Z619⟩,(R Z1318 u122 122),(R u107 Z2203 107),Z2781⟩,⟨⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2346,Z2907⟩,⟨⟨(R Z977 u52 52),Z4119,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u36 Z1752 36),Z2485,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3352,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1869,(R u121 Z2529 121)⟩,⟨⟨Z474,Z3583,Z474,Z474⟩,(R (R Z1187 u8 8) u32 32),Z2025,Z2704⟩,⟨⟨(R u70 Z667 70),Z3782,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2268,Z2805⟩,⟨⟨Z860,Z4037,Z860,Z860⟩,(R (R Z1555 u27 27) u32 32),Z2377,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1056 u69 69),(R u6 Z1909 6),Z2577⟩,⟨⟨(R Z551 u44 44),Z3635,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1249 121),(R u121 Z2096 121),Z2745⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,Z2309,Z2833⟩,⟨⟨(R Z894 u66 66),Z4058,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1679 65),Z2412,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),(R u70 Z1947 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,(R Z1292 u58 58),(R (R Z2143 u44 44) u58 58),Z2762⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3859,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1468,Z2332,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z937,(R (R Z4094 u32 32) u96 96),Z937,Z937⟩,Z1724,Z2464,Z3208⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3512,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1130 7),(R u71 Z1991 71),Z2675⟩,⟨⟨(R Z628 u69 69),Z3752,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1350 91),(R u107 Z2211 107),Z2785⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),Z2357,Z2911⟩,⟨⟨Z984,Z4133,Z984,Z984⟩,(R u107 Z1786 107),(R u57 Z2490 57),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3375,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1034,Z4156,Z1034,Z1034⟩,Z1880,Z2541⟩,⟨⟨(R u91 Z506 91),Z3595,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1196,Z2051,Z2713⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1404 91),Z2280,Z2809⟩,⟨⟨(R Z870 u2 2),Z4042,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1640,Z2381,Z3097⟩⟩,⟨⟨⟨Z368,Z3425,Z368,Z368⟩,(R u6 Z1065 6),(R u6 Z1918 6),Z2586⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,(R u121 (R u91 Z1257 91) 121),(R u121 (R u107 Z2104 107) 121),Z2750⟩,⟨⟨(R u71 Z721 71),Z3827,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1449,Z2316,Z2839⟩,⟨⟨Z902,(R (R Z4077 u32 32) u96 96),Z902,Z902⟩,(R u65 Z1685 65),(R u107 Z2421 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3477,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1102 70),Z1952,Z2627⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1297,Z2161,Z2767⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3863,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1478,Z2336,Z2893⟩,⟨⟨Z951,(R (R Z4098 u32 32) u96 96),Z951,Z951⟩,(R (R Z1741 u66 66) u100 100),Z2469,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z453,Z3521,Z453,Z453⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2682⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1356 91),(R (R u107 Z2220 107) u123 123),Z2790⟩,⟨⟨(R u65 Z830 65),Z4021,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2361,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z990,Z4137,Z990,Z990⟩,(R u36 Z1806 36),(R u57 Z2499 57),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4162,Z1041,Z1041⟩,Z1889,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u107 Z513 107),Z3606,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1214 u72 72) u96 96),Z2064,(R Z2725 u61 61)⟩,⟨⟨Z682,Z3805,Z682,Z682⟩,(R u91 Z1411 91),(R Z2300 u61 61),(R u63 Z2815 63)⟩,⟨⟨Z876,Z4046,Z876,Z876⟩,(R u1 Z1650 1),Z2386,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3437,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1073 6),(R u6 Z1924 6),(R Z2592 u122 122)⟩,⟨⟨Z568,Z3658,Z568,Z568⟩,Z1269,Z2117,Z2754⟩,⟨⟨(R u71 Z729 71),Z3831,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),Z2324,(R Z2854 u127 127)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4083,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u36 Z1696 36),Z2439,Z3194⟩⟩,⟨⟨⟨Z425,Z3491,Z425,Z425⟩,(R u7 Z1116 7),(R u7 Z1968 7),Z2636⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,Z1307,(R Z2168 u122 122),Z2776⟩,⟨⟨(R u1 Z795 1),Z3873,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2341,Z2902⟩,⟨⟨(R Z973 u52 52),Z4115,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1745 u66 66) u100 100),Z2475,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨Z460,Z3550,Z460,Z460⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2691⟩,⟨⟨(R u6 Z647 6),Z3762,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1370 91) u123 123),(R u107 Z2252 107),Z2794⟩,⟨⟨(R u65 Z837 65),Z4026,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1528 u96 96),Z2366,(R u121 Z2942 121)⟩,⟨⟨Z998,Z4142,Z998,Z998⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),(R u57 Z2506 57),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472481 ok2472481)
