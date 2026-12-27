import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2473894 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 141304224653501) (lf 286727) (lf 286727)) (node (lf 1026915284114751620) (lf 16107233392) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228309039) (lf 17248788689)) (node (node (lf 1695879) (lf 3162407) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 12080185396) (lf 11611234469) (lf 11611234469)) (lf 44535120437257) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3490135) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 62129722712109)) (node (node (lf 2214846487) (lf 3506559) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 52232909905995) (lf 1076488969238724782))) (node (node (node (lf 172037) (lf 17249050865) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 1187912) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 6913024035)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 101715631349909) (lf 3539301) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 6107586627) (lf 139104396091627)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 999920078253867210) (lf 141303419363561))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 16644186232) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 59930162520101)) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 704584) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 1117024664621465828)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651925158) (lf 121510330785989) (lf 9298240007368016167084)) (node (node (lf 6644080675) (lf 16107217008) (lf 6644080675) (lf 6644080675)) (lf 4094074925) (lf 14832853197) (lf 811059))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 138548666662936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 117110136348821) (lf 3490121) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 14630469718) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 5839167561) (lf 7449960527)) (node (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 1135011022429913244) (lf 1826911) (lf 141303956300009)))) (node (node (node (node (lf 1204357) (lf 140754468700348) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 105015844192430) (lf 122060556337312)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 9076843046387410583718)) (node (node (lf 819742003734659206) (lf 3440987) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464596172608782356) (lf 136354877866086) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448525) (lf 68726792478797)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 12765561280206010400794) (lf 62129856946225))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 1187926) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6644392003) (lf 15504023779)) (node (node (lf 5570256915) (lf 3424565) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 62129454227497)) (node (node (lf 828746454143238280) (lf 3457383) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835947542) (lf 14295916691) (lf 130307900350669)) (node (node (lf 1318945) (lf 14228168788) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 999919527894007962) (lf 132507057856721))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 10994736881380318601250) (lf 98966247473176) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 55531042054213) (lf 13134550210374361710628)) (node (node (lf 46732801155093) (lf 3440961) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 15704342600) (lf 62125695672361) (lf 62125695672361)) (lf 15906480331) (lf 136355549880550)) (node (node (lf 120407194820755) (lf 3457393) (lf 120407194820755) (lf 120407194820755)) (lf 9076653868811560468630) (lf 120960574963908) (lf 9298240007367613317292)) (node (node (lf 3422904355) (lf 16912523388) (lf 3422904355) (lf 3422904355)) (lf 8389107741) (lf 139103053766869) (lf 2023635))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 589864) (lf 3288703019) (lf 3288703019)) (lf 56630687899719) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3293515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 16107044950) (lf 3959840803) (lf 3959840803)) (lf 100949364644900102929465414) (lf 130307900137643)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 5839069209) (lf 110620845065368920025317422)) (node (node (lf 29140078370853) (lf 14228185172) (lf 29140078370853) (lf 29140078370853)) (lf 4228341815) (lf 6376054863) (lf 140754200477928)))) (node (node (node (node (lf 1335431) (lf 25636487262) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 1187880) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 140752254009504)) (node (node (lf 663569) (lf 3506473) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 136351522422836) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 62129454243941)) (node (node (lf 18143619768329) (lf 3318163) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995733) (lf 138554169589866) (lf 103915996995733) (lf 103915996995733)) (lf 1728595) (lf 62129722662957)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 122610379350171) (lf 13577312605488510992432))) (node (node (node (lf 73735) (lf 3260675) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 15302008932) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161584323) (lf 15772475619)) (node (node (lf 12013707411) (lf 3359031) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 66528037642313)) (node (node (lf 50029725442067) (lf 3391851) (lf 50029725442067) (lf 50029725442067)) (lf 105015777091751) (lf 1744981) (lf 139104396091621)) (node (node (lf 88521357631641) (lf 14630821978) (lf 88521357631641) (lf 88521357631641)) (lf 4094124085) (lf 51133398294557) (lf 132506789224625))) (node (node (node (lf 630789) (lf 3162383) (lf 630789) (lf 630789)) (node (lf 129204227498147) (lf 116558433779736) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 128108474425541)) (node (node (lf 99516071190675) (lf 3391811) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 14227783764) (lf 132503030849709) (lf 132503030849709)) (lf 14832738501) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 120960574849172) (lf 62129856929839)) (node (node (lf 12013838499) (lf 10201653272) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 14832804045) (lf 1728691))) (node (node (node (lf 647185) (lf 3244315) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 15301640232) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 13208364209916567371814)) (node (node (lf 47830433718291) (lf 3211601) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (lf 16040730831) (lf 1071986469458690218)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 8120868889) (lf 132507192058063)) (node (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 516151) (lf 14967070879) (lf 140754200363192)))) (node (node (node (node (lf 1597603) (lf 210014103650366) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 12215001142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441185969646010400) (lf 6778806339)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (lf 129206509478091) (lf 66528037642343)) (node (node (lf 84626873552489231146975240) (lf 3375461) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777897163571364) (lf 5704933395) (lf 68726792429613)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 122610245066955) (lf 13577312604388730732592))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 15704662122) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235342531) (lf 15772442787)) (node (node (lf 14161207443) (lf 3522871) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 132506789404901)) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802505322663) (lf 6241820741) (lf 139104396091565)) (node (node (lf 725166411895472272) (lf 15436128358) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 68725718556701) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878448541828) (lf 130307766132901)) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 128657088397396) (lf 1466419) (lf 1466419)) (lf 1695823) (lf 61030076801067)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 8120639543) (lf 5839052823) (lf 7584210991)) (node (node (lf 15235080355) (lf 12080701492) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 16980353181) (lf 16577781943))) (node (node (node (lf 1433745) (lf 3277089) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 16643981352) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 128108608643239)) (node (node (lf 47832447049751) (lf 3424597) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 138553095848026) (lf 12282388627) (lf 12282388627)) (lf 14966972615) (lf 1941613)) (node (node (lf 14832607389) (lf 3383707) (lf 14832607389) (lf 14832607389)) (lf 101717040857240) (lf 52233044189259) (lf 1080995317913796814)) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 14967087265) (lf 208915598770236))))) (node (node (node (node (node (lf 286739) (lf 141304224522429) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 16643981319) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 4228309023) (lf 14832771233)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 4899512329) (lf 9076870068535266394310)) (node (node (lf 711652314142883974) (lf 3211609) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 62127843434569) (lf 68726792478821)) (node (node (lf 4228128799) (lf 3539327) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 52232909905947) (lf 1974385))) (node (node (node (lf 303109) (lf 17249018097) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 14227767313) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 7181459523)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 6789122479188201341064) (lf 3359079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 6107586579) (lf 132507057873101)) (node (node (lf 14966579351) (lf 589829) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 999920078253867162) (lf 132507192074449))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 16912449553) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 55531981545509)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719401) (lf 14630469704) (lf 3288719401) (lf 3288719401)) (lf 14027432139) (lf 1117024664621465828)) (node (node (lf 120407060603027) (lf 3375473) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925142) (lf 121510330785941) (lf 8855504637150434525356)) (node (node (lf 2886000675) (lf 16643981317) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 16980353243) (lf 679987))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 1053944578930204834) (lf 12080021544) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56629748359235) (lf 1044961022799544484)) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 15301640278) (lf 3959873587) (lf 3959873587)) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 6241361941) (lf 3473785) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 8120885333) (lf 7449960495)) (node (node (lf 29139809902627) (lf 589831) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429847708) (lf 6376087639) (lf 141303956299961)))) (node (node (node (node (lf 1335429) (lf 139104060407996) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 10200743953) (lf 56627600613411) (lf 56627600613411)) (lf 105015844192414) (lf 140752388325536)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 9076870068535266164902)) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (node (lf 11363446580124630417428) (lf 138553901154406) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16174948559) (lf 68726792478765)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 12765570287405265141786) (lf 62129856913457))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652230) (lf 14630469649) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 97322144410151951708749891) (lf 15772459235)) (node (node (lf 82814444134824463330082835) (lf 3473717) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 12482838586) (lf 11879702699) (lf 11879702699)) (lf 1053955576194228418) (lf 66527500738633)) (node (node (lf 828750302635278472) (lf 3506535) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437233557518980268054) (lf 14698569923) (lf 130307900350637)) (node (node (lf 2214846489) (lf 704517) (lf 2214846489) (lf 2214846489)) (lf 846779546229620890) (lf 1810525) (lf 141303419347153))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 100065759117336) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 13134568224772871192612)) (node (node (lf 46732801187861) (lf 3473729) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 16107044936) (lf 7583703085) (lf 7583703085)) (lf 14027432133) (lf 136355549880548)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 120960574963860) (lf 1957999)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 121510733455517) (lf 2023603))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 14227767336) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 61029808365607)) (node (node (lf 7822230220957885309060) (lf 3342667) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959840787) (lf 16643981398) (lf 3959840787) (lf 3959840787)) (lf 14027448523) (lf 131407411962027)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 8120885273) (lf 132507192090855)) (node (node (lf 55528357437477) (lf 704519) (lf 55528357437477) (lf 55528357437477)) (lf 516155) (lf 6376054815) (lf 1153058410315186360)))) (node (node (node (node (lf 1597575) (lf 25636487230) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 12080021521) (lf 56628540137507) (lf 56628540137507)) (lf 4228358193) (lf 1859683)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 138550545711156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703115) (lf 66527500755045)) (node (node (lf 2214797335) (lf 3342687) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447573) (lf 136355548954736) (lf 103916265447573) (lf 103916265447573)) (lf 5839167571) (lf 68727060930637)) (node (node (lf 10805829787) (lf 327685) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 121510733439179) (lf 111225344864161882050265136))) (node (node (node (lf 188423) (lf 3293443) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 15435874321) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235326147) (lf 15504007363)) (node (node (lf 14161191059) (lf 3408183) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 6241755211) (lf 66528037642281)) (node (node (lf 50031738724379) (lf 3441003) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 6241820755) (lf 132507057823949)) (node (node (lf 10805829789) (lf 15301640197) (lf 10805829789) (lf 10805829789)) (lf 4094124077) (lf 68725718605901) (lf 9445818464107210014928))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 10201251864) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 128108474425509)) (node (node (lf 117108257235091) (lf 3457347) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457409680) (lf 119860995244116) (lf 97318457409680) (lf 97318457409680)) (lf 15906480325) (lf 61030211084331)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 5839151127) (lf 7584211047)) (node (node (lf 15235063971) (lf 327687) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 16980353237) (lf 135255098540210))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 15435874344) (lf 4094042157) (lf 4094042157)) (lf 113263053914246) (lf 13208337187768711561254)) (node (node (lf 30238650343447) (lf 3342673) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 128657491050586) (lf 12148170899) (lf 12148170899)) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 3473789) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 8120770585) (lf 132507192058031)) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516143) (lf 122610177917086) (lf 2072701)))) (node (node (node (node (lf 873787397950718084) (lf 210014103650366) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 12482723857) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1441185969645944864) (lf 6778806307)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 12214517814) (lf 4228259887) (lf 4228259887)) (lf 120410282221763) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571348) (lf 6107619411) (lf 110016382146554406048989228)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 122610245066907) (lf 132507192107241))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 16107044881) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161633475) (lf 8634112179769926238370)) (node (node (lf 12013756563) (lf 3359035) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 135802505322647) (lf 6241820693) (lf 139104127590605)) (node (node (lf 1335331) (lf 15704342533) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 12839352759550854397980) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276495052932) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 131955623329876) (lf 3691421747) (lf 3691421747)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 2214830101) (lf 3375481) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 52232641470535) (lf 7449960551)) (node (node (lf 12013887651) (lf 12214255623) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 139103053717709) (lf 136356019617974))) (node (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 16912449576) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 135805726957799)) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 126459138850916) (lf 12550824099) (lf 12550824099)) (lf 16040714439) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 3408255) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136351858475188) (lf 52233044189211) (lf 1080995317913796782)) (node (node (lf 125906229436579) (lf 15704342535) (lf 125906229436579) (lf 125906229436579)) (lf 4228341815) (lf 17248805073) (lf 208915598639164))))) (node (node (node (node (node (lf 548899) (lf 140754468831452) (lf 548899) (lf 548899)) (node (lf 1026919682631049348) (lf 16644104312) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 105015911309487) (lf 17248788641)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 12080300084) (lf 15906218155) (lf 15906218155)) (lf 99135754491495030974873608) (lf 9076870068535266394278)) (node (node (lf 819738705199775878) (lf 3359067) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 29140480991253) (lf 128658296356966) (lf 29140480991253) (lf 29140480991253)) (lf 62127843418185) (lf 59930565189709)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 33539064487979) (lf 12765570287955625001034) (lf 62129856946281))) (node (node (node (lf 565253) (lf 141304157634800) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 14228267092) (lf 819750800901554310) (lf 819750800901554310)) (lf 5033730115) (lf 7181459491)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (lf 129207314800843) (lf 66528037642341)) (node (node (lf 720660063086346376) (lf 3408231) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307680295) (lf 14698586323) (lf 132507057873069)) (node (node (lf 14966841503) (lf 1089608) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 999920078253801626) (lf 132507192074417))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702001000833058) (lf 16912621692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 13134568226422340206660)) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703087) (lf 15301640264) (lf 7583703087) (lf 7583703087)) (lf 13758980293) (lf 131957033582820)) (node (node (lf 120409073885339) (lf 3408241) (lf 120409073885339) (lf 120409073885339)) (lf 9076626847213796245654) (lf 117112149942421) (lf 9298240007368015970476)) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 14832853149) (lf 203416228479026))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 12214255656) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834058006599) (lf 1062975421309026468)) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 15435874390) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 6241624093) (lf 3539321) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 5839167513) (lf 7449927759)) (node (node (lf 55528088969251) (lf 1105992) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022027194524) (lf 6376087631) (lf 136905775456441)))) (node (node (node (node (lf 1597573) (lf 1153060608667254972) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 10201735192) (lf 30239724216359) (lf 30239724216359)) (lf 105015844126878) (lf 1153043565163184288)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 9076870067985174806694)) (node (node (lf 18143619768341) (lf 3277149) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464594523139899412) (lf 131957099724906) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16174948557) (lf 68727060930661)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 122610379350227) (lf 62129722499121))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 15369789635)) (node (node (lf 10134659219) (lf 3506485) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 1053962173398212802) (lf 66527500738601)) (node (node (lf 828750302635262088) (lf 3539303) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835849238) (lf 14698569875) (lf 139104127639757)) (node (node (lf 2214830105) (lf 1089622) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 51133398294605) (lf 141303419314385))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 13134568226422339960868)) (node (node (lf 83417800140907063963435012) (lf 3522881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703081) (lf 16643981384) (lf 7583703081) (lf 7583703081)) (lf 14832771277) (lf 1925227)) (node (node (lf 120409073868947) (lf 3539313) (lf 120409073868947) (lf 120409073868947)) (lf 3825655861) (lf 117112082825364) (lf 62129856929895)) (node (node (lf 11208532131) (lf 1187975) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 139103053766861) (lf 1859795))) (node (node (node (lf 253969) (lf 3162395) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 704552) (lf 4094009387) (lf 4094009387)) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 1237015) (lf 3457359) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 16912449622) (lf 12282405043) (lf 12282405043)) (lf 14027448519) (lf 129207851638955)) (node (node (lf 14832345243) (lf 3391869) (lf 14832345243) (lf 14832345243)) (lf 8120639529) (lf 8120868937) (lf 132507192090831)) (node (node (lf 55528894308389) (lf 1106006) (lf 55528894308389) (lf 55528894308389)) (lf 4228309039) (lf 12913148743045081579550) (lf 140754200477880)))) (node (node (node (node (lf 1335443) (lf 25636356158) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 12080783412) (lf 56628540203047) (lf 56628540203047)) (lf 4094107697) (lf 6913040483)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 113813212455107) (lf 57731273498697)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (lf 6107603027) (lf 68727060930605)) (node (node (lf 10805829783) (lf 1089576) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 121510733439131) (lf 13577312605488510795824))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 15436226662) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624729795) (lf 15504007331)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 62129453998121)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (lf 135802505339063) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 10805829785) (lf 15301910628) (lf 10805829785) (lf 10805829785)) (lf 8389107771) (lf 68725718605853) (lf 9445818464107210014896))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 131953275027600) (lf 125358553464916) (lf 131953275027600) (lf 131953275027600)) (lf 15906611405) (lf 59930565173291)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 3825655849) (lf 6376054855) (lf 62129856897103)) (node (node (lf 11476983971) (lf 1105960) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 14832803997) (lf 16712130791))) (node (node (node (lf 9961593105864873607174) (lf 3178785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 15704342568) (lf 7315267629) (lf 7315267629)) (lf 126457193447558) (lf 13208364209916567142438)) (node (node (lf 47832447000599) (lf 3375445) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (lf 14966972619) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 3539325) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 1549304248150851608) (lf 131407411994831)) (node (node (lf 88255274414894044026257412) (lf 15301927012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 516127) (lf 14967087313) (lf 68726792364093)))) (node (node (node (node (lf 1089541) (lf 141304224751857) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 12483436602) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969377509408) (lf 7181492323)) (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (lf 129206375243971) (lf 62129454243881)) (node (node (lf 101715094462613) (lf 3424613) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 5839151171) (lf 110016824881924623630434348)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 122610245001371) (lf 141303419363565))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 16107315312) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 1876069)) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 135801968320663) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 2617548835) (lf 15704563818) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 12839492372788570325020) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 3424531) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3424585) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 13355938164705535475754)) (node (node (lf 4093911069) (lf 3408249) (lf 4093911069) (lf 4093911069)) (lf 66524279136297) (lf 52232641470487) (lf 61030076833871)) (node (node (lf 15235113123) (lf 12214919222) (lf 15235113123) (lf 15235113123)) (lf 851282596235411612) (lf 139103053717661) (lf 2039929))) (node (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436416071) (lf 131407277777063)) (node (node (lf 87421443301523) (lf 3424599) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 128658162139236) (lf 12550824083) (lf 12550824083)) (lf 16040845519) (lf 68727060930667)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 136351858475160) (lf 51133398278219) (lf 1080995317913600174)) (node (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 14966988961) (lf 1711436585126035516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754468831420) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 140752388325584)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 119858847760436) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 819742003801809030) (lf 3391835) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11363464596172608782372) (lf 131956831289446) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12396576851988690042896) (lf 59930565189677)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 62129856946257))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 704529) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 106993846205060452603936802)) (node (node (lf 5570224147) (lf 3391797) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 129207314768067) (lf 62129454227529)) (node (node (lf 828750302635278484) (lf 3424615) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947558) (lf 14295916739) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 14227767301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 990912328639266970) (lf 141303419347177))) (node (node (node (lf 79174032212100) (lf 3195149) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783114616866) (lf 10200875032) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 13134568226422340206628)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703017) (lf 15435874376) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 136355080093924)) (node (node (lf 102815008776339) (lf 3441009) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651826838) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 6644097059) (lf 16912449541) (lf 6644097059) (lf 6644097059)) (lf 8389107757) (lf 121510733455565) (lf 2023651))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 12482723880) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 7822230218758660702340) (lf 3244363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405331) (lf 15704342614) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 8120885321) (lf 7449927727)) (node (node (lf 55528894275619) (lf 14227767303) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 6376087583) (lf 141303956185273)))) (node (node (node (node (lf 1204359) (lf 7449862207) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 327697) (lf 56628003282983) (lf 56628003282983)) (lf 105015575691422) (lf 140752388227232)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 131953475846196) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 1677910037) (lf 3342685) (lf 1677910037) (lf 1677910037)) (node (lf 11363464596172608667668) (lf 136355146301546) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1080978823360118928) (lf 62129722662989)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 122610379350219) (lf 13577312605488510992464))) (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 15301640209) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 15369789603)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 12482953274) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 57731139051561)) (node (node (lf 1269787) (lf 3359083) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 981901281160872082) (lf 139104127639725)) (node (node (lf 10625473221738958618640) (lf 14630469637) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 68725718605909) (lf 141303419314353))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 10201137176) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 130307766132963)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494582086001678942224) (lf 16912449608) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906513101) (lf 61030211084387)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 990909030104334484) (lf 7584211051)) (node (node (lf 11476967587) (lf 10200743943) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 139103053766813) (lf 1859763))) (node (node (node (lf 385041) (lf 3195163) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 14630469672) (lf 7315234859) (lf 7315234859)) (lf 98530627489893313900199942) (lf 13208364209916567371846)) (node (node (lf 30238247673875) (lf 3178833) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 125358956118106) (lf 12550840499) (lf 12550840499)) (lf 14966989007) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 5704851481) (lf 132507192090799)) (node (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (lf 4228309023) (lf 14967070927) (lf 136905708339384)))) (node (node (node (node (lf 1597587) (lf 210014103650366) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 12214255633) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969646010416) (lf 7181475939)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 12214403126) (lf 3288719403) (lf 3288719403)) (lf 120410416455883) (lf 57731273498665)) (node (node (lf 3825410069) (lf 3309923) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 5704933443) (lf 68726792429645)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 121510733373595) (lf 13577312605488242360368))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 15704342545) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161600707) (lf 15772442819)) (node (node (lf 12013723795) (lf 3473719) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 66527500509225)) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135802102669479) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 10805813401) (lf 15435874309) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 68725718556749) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (node (lf 131953275011216) (lf 126458065109076) (lf 131953275011216) (lf 131953275011216)) (lf 8707854109071898132676) (lf 59930564976683)) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (lf 3825655833) (lf 6376054807) (lf 7584211023)) (node (node (lf 12013854883) (lf 12080021511) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 16980353229) (lf 16712130743))) (node (node (node (lf 1302673) (lf 3211553) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 16107044904) (lf 4094009381) (lf 4094009381)) (lf 126457663250566) (lf 13208364209366475784230)) (node (node (lf 47832446984211) (lf 3391829) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (lf 16040714443) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 3359103) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 1794139) (lf 131407411994799)) (node (node (lf 99517413499043) (lf 15435874311) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 17248805085) (lf 208915598770268)))) (node (node (node (node (lf 73733) (lf 17249050873) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 589841) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 6913024067)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 101715631349911) (lf 3457381) (lf 101715631349911) (lf 101715631349911)) (lf 846776247694688404) (lf 5839151123) (lf 132507057873125)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 120410684874907) (lf 132507192107217))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 16643981329) (lf 58827831877675) (lf 58827831877675)) (lf 8338874188302428700867) (lf 57731139264549)) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 14227767368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 7010591510958326464662) (lf 12544200348022960848916) (lf 9298240007368016167116)) (node (node (lf 2885984291) (lf 16107044869) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 14832853205) (lf 811091))) (node (node (node (lf 1286277) (lf 3490067) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 136349643374616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276964839556) (lf 1062977070778040516)) (node (node (lf 117110136316053) (lf 3457353) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 138552693194836) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 13355938164705535279146)) (node (node (lf 6241394717) (lf 3424633) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 12617996332616565440534) (lf 61030076833839)) (node (node (lf 8338730055520019054755) (lf 12482723847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913260) (lf 9298154428528259072156) (lf 206716307046456))) (node (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 5436416069) (lf 135805324288167)) (node (node (lf 100615582834835) (lf 3473751) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 131956697071716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 136351858458776) (lf 51133398278171) (lf 1080995317645164718)) (node (node (lf 810742502000967812) (lf 16107044871) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228341791) (lf 17248805025) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2473894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1172634cc6918de29a43548ac498df1ad43538a7098d331a457f4c6d8d1e00ac01689a50d461abc4dc89b518d718a43314c6995961abc53b4c6796ae2b1c3578a7296af1a5434b8a68925f173c5ab47fd8ffa25ac420892f129e1b6c2c087c498c331841854c6592c61f7a489c74b102122be45789130fbd316615887b291bf252c46f4c23851a01aa5ffc3f110252fee30982070d092f761bb87ec911f0ddc3f5455d8aba223c1af8992972f246c3fb498986961fba48dcbc112d5229e4d38c591355223e4cb855d13560d2c611898f01da26244c2801d1346011c09480df0ac2269a41bc753175115764e1855d1236265c0118021111e1f5c3ea899b136e0b6c18588a7106e222c4d18b971325223e611898f1236265c3f6802300420dd44cd899305b60c2c45388371116223c3f487d5136e08441f88bdc911f008c00f868f17fd15764e1891b132e03b44d5855d103e208c4e389bf111e0f9c1f883eb1336267c3eb8bfa98c725bc445455d9236265c611898f004600841ba87e30fce266c4c982db06162294420894f12ee31741f8855d17ba204c3e2820704221d2c3098685136d318616d899a98bf25e448c4c5d87e220525cbc023003e0844351823691fb258447e48fb92f223ea48dc9ab1846263c48d8377172e1fb248dc0ed18ba246c4cd4c5d9356155c011801f07e220544bb884111123174347899317ff2ffc11b4c5d9846263c1bb87ef172f2e5c62dc9a718b315844d14b978f96262400e80df172e0c6c146831c98af0b3411d4c5597322462629c68f0d7a1afc628c9b7177626ca627c2070ce93136280860c9897142426b4c4988d219ba623c62b0fa5305e26e8c16922720fc4b2485b922620d603a883510b5309e3eb87ec96ef0eec1c4491b904626fc40f89c70fae0094011801f17e62e941b987ef07ce081c3478993046e2ddc44589b7106e1aec48d8c26988b1f3c3784c4386e61fba611cc23135531060a683ac987f1ccc0354893907e224a61ec765102122364b0888c9877205461ccbc1123130de61787fa986b25dc42089190c9130ce37c87f8977700940118bba98631ccc3de4c118e6e3042617cb2d115130b63a98c2b8c2a19ba614c6150ce5309e4d9870d0c99309630a87530d2219c2611c56913453086609888a983f0ae40444c1d8d7a1fa260dc3730fd9306660a88c6982f137c4084c1592de229a603cc071021304e4b7891a98231ce40354c0f96521d4c5d54c0d9762204a33bc75b0ced302e45889791189302641c895e980f2f0c594486d92ce21b2602c95f12c22322601c1a5081d300640a84e7102521be4b4886e97ff1a3c011801f042208ec4db82cd0d7a26fa5d3cba711492ff63ab881097f70bd41a1488f804600841e2830f114a229c5fd88a89077223c20b883b11952fee4208837107225dc46389711026105c3c487f897f3142c3dc4bf792c624a43384bf588aa01aa5f9c7d705da0dcc1a14bf1876a1fea5f7c83b111d2fb63e288a512f2253a5f5c44f0a912fa639e806a97cf2294420897710212f963fd8be392ba2f864b7896c97bf2f044524b778046007c1b987ef0fda1a3c5ef823716ee25da5efc82310261d4c4df4bdd8046008416d830b064e2f6e5a088a497b320dc4924bb99772223a5ebc74b0d092f462928bd097ab1d2c4094bd3894e16a25e8c5bf0b452f3e1858bcd907e22ba5e5c95d12de229c1854bc9903e1fb247bc96f11ed2f1e48f88aa978b18743ad866e9787256c5e0c97912ed2efe38689b2977b257c4b08946977718543244bb99296258a442c95911092ede1c388bb908222ea5dac989130a101c20280889123008c010830a907b20f444848e18d761fa241ec83d11c12ece3938806976325844be4baf8c3a1f125d6cba712b52eae4ad8ba9908225dc4094b6d96da229a5d3c84112ee20525d2c2ed0fae0dcc1a24ba38d7a2e8641187e8973f11b430e875d0cdd2e7616e83bb060d2e6e16d834f04220c2c33988a5173325e44914b978f961f242a5854d063605e4268806a972b11243244b938c2a191a5bac4c716e9043616d897712fa210441c88a5118a22d41848419021a0ca25c8c29704892e3e331866109a61cd40354b8d8cc61984269845696fb13ec5be4b8b84b61bda5c4c6170df61b725c3c7d50fa52e1630b87030db52e0e30b8703166e1b6c5c0c96b16ff25e44974b7d857a02225bdc4c9050a01aa5bcc4c90b4d2dde4bc888896eb13244024b738fa20e642d14b718c5e1f4a5b7c91b16db25bc4ae4b6b864e19c45b4c8b71253252c4944b6784260854599cb33000d2d961d381a50b452d8e0a685a2923f20ec48f4b6181ea0ca25afc211064d2d7641b88a706112d6e31887d296b307fc3324b47800e07bc5a34b578b9a01aa5aac3d716792d4e37886f70522132403548538572077a423c853105b015c416884696a31d343384b4f905203145a6c827000d2d2e31b84a70de92d260038b4780ae209c4b38844968b0c9c5a1c95b168325e44584b3f8d4a191a59ec72f0e5a01aa59dc3fb10252ce63868b37878a1fe259ac4a1087d2cce03a882b12d2214a598c85300e92cbe3fb8b2d907225c2595c433085e1bba594c6990fbd2c9e35287de964b114c2a64b2381be1532590ca8b0d322a3a58fc36d14c92c7656b869915b52c6e54b856715352c661ac836314f9) (q (ReplayFast.packedGroup 6 0x373648d87f892db25bc4b687f89b970a041d24213842618843384dc98eb620426e3c25b0749371611e8b889b8711a455f4dc1875e1fe26dfc70d0ff134563868db8924734544914dbd95a2159c55f4dbb8a362b4a6dcc7910ff22f844a24db7875a0e940b58b52987f1be43cc47418e6a30fa39fc73f00d21d0267ac0bd19e936d6323864d0c321132493c961124e19c26d9c6a9199136c617183fb071136be11083489b5b019c0328742881714942e48809190210262d0829102d62dd403543478816020c204433f868e1f2c19f4dab880636a62f58814997b18d43ec8cbc9b4f1f046af88129b4b19d4606cc0d124d333617a87d3074a0eac2038ccc9b4711cc27684fb0f6d36862038b7c9b3f2db41834d9d8bba176c0354d9b8bae17640354d9980ce01a41ee4d97863a0c640ba80e49b2b0ed455b4b8d971a364e01686629b230d546c7c2e307d20c9a6c6c9510f892dae30e8b6a983f00f460f4d8b805200b42a64d898d7e199a6c3c28907b9361616e82db152935f60f68d7d18bd360e2d185a5087612aa6c0c6150c2e2c126bfc16b0b4d21464b388509afb2f1c1834d7b885e12aa62ac66f18aa19126bcc02902ea30426bbc029005a153a6bac2dd060d35ce38187f69ae30b343cc4d6d8d221912420ca21145235b442048f992c223e26b7c3a30fa535b62df8561144933763c78cdd128924764b0891c90d725844354d5f9abe25fa6b4c3f11ad135ae37685a89ad30b6c645834d1ac1359e35f87ee9acb1c346168d1d0fed23764b088dc99bf337c2df88409ac718743ad8cec9ac325c445a83289173233c45c4d5f925219ba6aec6ed0759356e3a9874f146a18c451c4d598176053a693c7271a4d355e3148d5585da1f4a6a9c6150e1a32326a4c2f50fa534fe3a586f099bb25bc6a4484199a6026404a805900ba210451285df1a7e33745204d5183da0c2a6a7cbc3102135366a388149a9725244654c1d8faa30726a2c6150ea62ec63e288111762254a4bbc691185a339c40a48418ba621045168cd3013202542d5860f199629044bb8a289a3f178c2af49778a362914518805b00ba208c51e87490e1a178c3fb896b12f224144bb85851022331c243874b0ea628e46708a349a070bbc6234ccf8d761a12420ca2d19a6026404a805900ba351430785df0b5621046674ccb9a3e28a2420c3af1452178c28d8a4500b601643fd896b12f224144bb8587102a204409783e71442159c5208823147a0f8c1f2884105ea34943eb8bf31996340a6a4c96d0fed333e5148a2d0bc6146c6698099012a016402e8d450c1e177c52285ab199e25ec4b7896d120e161c097884117e2287417a8c8b142a352468f8a409a931f5c1b987ef06360c642a186530fa5333e03c807700b6016403d805d102a204462e83e707d61d2c50c8a1d05ea0e941d38151199e005400b825f095218ac37787d30e3e1f5c4124d459a8a28826a3cbc30fbd35166a28a410ba615b45124d4599a6026404a8d3e9a8725fc6a0c7971293252c4a44d3f903e183a69ec69b189134ee35d8d39903e1fa269bc2f30fa534d61f588129a671bec6974d31802a00642974d2f8c2e191a696c7c1064d215642a80749a571ae432f4d298dfa1fda65cc017029a32e25c0cb810db9349e3e884a716960e8c2d44d25812a024c1bb8d0e98c7318c4b64d238df21982690c3bb0ff5347e2b38a2099a7334c03d80770b7e17ca4afcb270e1a257a68ecb9912d5346e3e086709a331e3c68bc9771a2b25e44a14d138efe1bba420ca1900f201dc2078c5d12ee21044b587fb075e0f141da8a15143a344617783a69a1f037c0964d0d902a342e48d87fa9a131fdc683c91b102134164af87de9a07331c3a98a3916b628d2680c74d19ff18743374cfd85b60c1a67dc0c119ed33e61bd80df06f933de220854c99eb336c3e94c5f83da2e4a458cc5f11611bae37583ac9073249c41c8cf392fa2042678c6bb0efd33be37c864499db08443384bd984221f143388bd912a133ae1f88c5d064e33a64be88b592c222d2673c97d19cb25844934ce383da0c1c5e38b9499c318c43774cdf944a33762b68a2099b7005400b863a99b30ebc3fd4cd783da0c3a66ac2cd0471334e5128cd1945215845104c1b8fae306a667c07700b2333605e8150999701dc4e680b9020533261668790998f1d3c4084cc58a5a053a661c3af101533065b78646997f08843464cbd84421a2265dc5c3101132e625585a8996f260c466c419107f20fc4664cb5965a3272659c2db19630fc41934caf81ea0b8c1944cad845a1e42596cb2d123932ae1b982ed063132a62238644994f14744144ca581ea328e1f48328994320844064c9f8df2202a64ec7030ff1326e1f8832899330fc464bc327181a22d264ac6170df61a94322482b92d220aa423c84700e9324e16d832899231d6c3384c8f86c60b741d88306908b211402b4b2f8e9e28f24afcb2f12bd32362248644969b0f9c1d2482990522d32645c3c50ff532260648308990f1914642cb2f1239320e03a876910b224444a0481787d6205a471c96711c50f8621784c508b90f7e1f0806507bd320629285a298ff202440385dd182131f64208977167530c62868c3098f7133c265865e98f31dcc10f868498ef2dd42544c7589aa01ac2ec874698e7134422b4c718d461a5c5624c6f89a2) (ReplayFast.packedGroup 6 0x39d635d8ac69ce71f5c3f44e7190ca21c25d8c61d0eb62ec2737c4fb08e539b631486bb0faa1a0a735c52708a610fa734c6290cbd399e1ff83fd108d20c6067883110cd39961718e5c9cc71f5c1ba87ec9cc304d45a44a2d945a004c007801112152636166898c9cb7396c09b486990d2215272fce2b1cbb23b44bd4ba787d62e9c4ea4e5b90de2cc272cc36d06c6298a4eac3b113a9395e17183269cab09343794e5387d20ed420b4e5184b636da727caa30e062a7a726c19f02a1392e3a0806b1c9311543324e47856e0aec0ef4e45843e1a32721c25b1bea1bc2720cdf50ddd38fe04384f50dee272412e4c918c3a3242718ce311c7b0fac40a4e3b9c562a946638aa29c731d3436d4e37833e053a71acd811c671c0c3224e3198ba2a52717c953122e38b630b86449c2f385c586870315fd364e0158d929c570fec40a4e29805600a418e4e278c720bc43e94e258f421e9c3774e238a4e388631b87d29c3f068c0814e1d8346042270dc6330d05024e17887d303a60c62023c093008d386670c8a6506ae291a70cc36b06aa292a70bc6fd0e1a2bf270aca5501ea2a72709c6370c72006a708c54d02ee1522707c2f30a521f4a6c6c27f0de135f6217844f13f9278600a82f313c131e63868a88985b0eec38689e9181730bc3fc4a0980ce053a502c02b00520c82500c03f007a1a324fec6ef13921d224d8c1cf136127e635987de93eb29244f8c37514f927b631586f10cc2076c4d849e983da2e724f2c69114e5278606c89dd863a0c6c146820093b31494253849f0b1e11642a449d585ba0d7c4e8c1ed060d27361f48355082d272e253843e93931bbc14286f693630a040ff498d85c60fa41aa8211064e2616605841692f307ac5c9496f8d2e35f24b4c6911859006e4e0801a92cf26b44b34961935225824acc99d12b1255e4e4895692ab27144aa4953937a254a4a7c9a5129d252e4cc894a927f264449f4939937224e248bc9b5122d24564ca891492232684488490b9362242a483c7d918f124164c689069187262c4824039804e00e2017c987005d022600e88c2808f009c023401f811600c400f401380260222008c0110111003e00780888037280400d496793da006a4b0c9e9003525664ee801a92af282400d4955940a006a4a9c9fd0035253e4f2801a9297276400d493f93a2006a49cc9f90035245e4fa801a922b275400d491193c2006a485c9f10035241e4e6801a920b272c00d407f80fe006a03ec07d003500fe01f801a807b00f400d40398072006a017c02f0035230e4c2801a8103020400d403b8076006a02bc8c300ad01d64888074800f244400348e9922223a2425c93f109520ce49f8832906324fc418482f92b220ba43ec95910f921a64ac886890cb2564432490192d224e2472c96911c9225e4b4889690c725a4431489592ce2252440c9671101217e4b0885e8157258405548ed92de363242bc96f10ad234e4b78906917b25bc45e485d92f22172467c979120909f6467827c9183233c460484f922a213a468c9151215227648a890089d3252c274442b929610aa3e2c9570f89217e4a987c490bb253c3e2485992aa1f12313c9170c4d13a647684e88857234c215485791a210aa13ec89d04f902ae42e80aa909f217c055407590b201d2425c85700e9015e42780569093212402b48339096015a003c833000d20c64188006905f20bc0034daf8d32368e34f8aca971718e45c54d658d223592086c3510219338e3578ce298ab185462a4b67806a2d9a6d0c03f1b4533d605d8cf49aa71a6c6a94cb98a5a32e2413c023104d19de30e86769aaf00fc6d04c7985ee36ba639c7d91aad317e34b8c5e8a0f18d463c40fb806603ea167c08f059d06be04681ae819f008406741f5804607d20f8c02303e107ce01181f2843300d410c4217806a085a10dc035043511be01b846e889b009422640458122141a00fc01f0089033601080cc98df00b4639450f805a31ba239c03f08e511d601f847488ef00fc23b445b805a116a023c039008d0b4e04c850e81c700a407140e78052039a072c02901c903a601480e8812f025c16942d5812e0b5216bc09705ad06e604a81b8972309a45c84b7d807e2df2081c03b0205041e01d8106820b00ec082422b807a08aa112c03d0449042601d810888af00b422b40eb805203aa102c02b040908a601e8228844f00f4113445d805a117222cc02d08b1117e016845e840300ac10042038056080a0ffc02b03fd374e0148dd29af713146bd43e1805a0f82413c6150c3e188400381f3104e259c43d4e0d80d20f92705c4a50b412ebe68b881292a325bc4a88bae9c131ed427887bc88f311e43c74e07894a18c43ba86ee9c0b0d445b04935929624d2701c4011025380618388a992c222a26ffc5e315a524c64b789309bfb092c15f4dfb8faa1fba6fcc19f074d37de28d8ad09beb1c8c392806a9be72cf44034df184a60e92428c85100e937be24c86ee9bdb0a1412f4deb89a2199267fc46919fd37a626286649bcf0f343fd4de585520a9c1934de382c60c22426c057122221326f0cc090fbd377e3e883a69bbb1bf43fc4ddb8f6a133c3dd4dd9998e246c694482b9056001a622cc450749235e4ac88d69baf0a6c14c83269bab0ebc1d248d592d223526e9c0af02d203a26e8c1d703aa0e926e7cd170f21))) (q (ReplayFast.packedGroup 6 0x7b46994fd59022331c3a98b0491c31f544704e899d1229b453c856714d13f4e2b18a6a9fa3325461c8cc69d130d7c16e8e889ef33de47cc4fcf8706204a7e6c91f10b13f2e0f682369f93024404787969f8f2b242b68ad89f8b0ff47e1c75910252fa639d8be89f833bac0f68a2e9f7f158c55f4fbd8ace2b0a7ddc16f0c213ee648e86469f6315b45624cd399a63ec27dbc029005a26a42e9855099a7025404c8cd30c213ed62b38ac89f672ba4565856716253ec604a80990c1d3ebe2e9880890871d3c409401f9086007a7d6c04500ae23ca2d6c58b0b0a04d409985ad16913c26280861087730b741dc8f08969f2d3c4224fab88961c3c75c4fa58df61912744cfa11f4a3eac5018a3f07d63a227d5c9f912ca3ea641f8fa787d63e627d2c35f05ba2c4c4ff89bf14762b2c1f583b10d6e1f7c4ae895b182a22f45e083b7191e0c241c483871802204c0f1818b013e055c151807510962cc4415889b10e6091c74c81389f430d7c7d08fa387d63e6473e88149f432c4c56586b71a993e7e5768567159d3e7624f82d29f372bb45678567162d3a2674483b11ef3232446388c5115222f45e083b71aea0e247bc83869f330ec47434f9793aa2bba744c3b11d113e563ea86bd0fdd3d1e17b8f469f270ef47c8c7150ff132b6612870d195a2e4a7c7c70b0ff1330e2d58cc29f1b1aec3304f8b8422395a105c621041619c27c4c5491f0f10bc7c2c4c508b13e0e46a882d03d636d2769c7c71da537ae3158deb0c56199433087a11656115a7c0c29b04713dfe29285c90a953d2e7a581ae9efb21cc44d862b16961bd424f8f7703c20c3406285350272217c0398f1783963c5a7bdc8a906113c1e0f68f071de53c96426889b07760b747924f799802204c0f1818b05463cee598874f1e753dde22b8664985f30bc6904f7586ca32227b4cc2f06113c965ce8f251ed1357e3b284671abe30f27b2c7150e1a3d944164f7385921c543c84f718042008c1864f6f8d1e1a747b387ee9edb23f42af4f6b847a1d2c3ac82471136213451b8ee514653da61c681e3048d3d9e3ea87d715413d964d986bb136d3d8e1f58e77876239da7a6cf4d0b413d8638f865e9ebf26c437a4f5d936219827adc52d05f21f4a7acc895048d3d5e35c86290e6219827aacb0f0c2e2c026a8c0c11aa13d4e28286ff0f1d3d4617b8f4f8c721f4a5b8c2f716e13d360cf85a69e97212c43c4f4984461a327a3c21d06813d160b480af01c53d0e0b4854e9e8322f44634b438d4208443ef8b431cad378e16e8de29e7f1c9c4054de38772378a79ec4c110593cee44b82469e731c9c3324f37847a1bc279ac3bd0ff209bc1c34f338e3225e2798c2e319452d163508211168a1f7a797ca15001e004c008894a93db27b43e94f2d9cc62952795c91b10293ca656b875315b5061e0c380a502713c9e30a86970c913c960c48f0e9e470b741dd8d210ff213045db8f2102b2058c1c48309115222fa790c5bb1066243278fc01112293c760088954976f0b745db4f1b965a1fe278cc75b16113c5e36a82469e2b2b74292854a9e2735d41db81e316913c4622985489e1f0b741db83091066027c43981389e0f03141864ecf85ba0eec7868c0112fa25ec4548be1117a3b3c1db8d21071216dc783886d10893c3616e83bb109621444398f0d1a421fe42db85b9108a2ede1db826f176e2292786c2dd12e225ac45488bb1e0e0e22785c6d9048d3c26065830c9e0f0b747678309018a04e2782c92910b13c0e30a8ce29e03091c1c64eff8faa1a3277ec61715193bee547875315153be6546874f151d3bde40488070e7a24ba77ac6290cc13bce30d861910553bc631586609ddf075412e4eed90ba24643234eeb8116023c11d4ee9871221a609785a2854f0a74153823281f70ca46f2886901f53b9e76c82469dcb18c43784ee388921932770c9b50e4e1cc44de874f13813b7e57f874f15f93b7630b8ae69db7081c6484ed98a2e3b5e311885e9dab18e4769c2510de13b4607a8a46984f0d2c1a68c2714c93b3e16e83b91d9b032c1844ecb8026003c01e4ec98dba12d43714e8b8cc6197c0e68e8a9d8f21bc44b8247071a027c09c4ec5912e2cc275fc6290e3e3afa761c62b0e561992760c6291d7f1ae43304ebd83da1ab44578d749d7705d42a54eb983da193275bc0c10a9535fe58a87531615102640488050812168a205c5c91012201414885251aee102c6bf87270e7601ac0b581750b4e153c75ac4f51af53ace75583889aff17244048805052214946bb840b1afe05d40358b750b4e02bc71b4d7f852214942e48d770a9e134c22c806b085e35fa758c28d03fd3abe3b586829d5b1d3c59d4eab9182260a1dbc2dd076d14de18587bf0a6e1922754c5170a3220a2753ce9911da3a96291882e9a9b0fac1b68d4c9d471c7402b893c9d430ffc40a4e9f946627dc4234e9d83da33ea74dc6b7158933ee6098c150c9233ec1854e998c463a5e29088ec9d2b083c1058b329d271adc3ef4e918eb6353e6a787de9d1f1a8434f8a689d1b198c32f8e8b851e07fa744ca791cee2c4a743c2cd082d0ede1db8e8583d20c1a63bc72718ee36744024c778e7a18ac403828d0506199437886f508a613dc63b4e8391c62112740c2251cff00640e68b8c9cfb20fc4c14e7b88d22a0273cc6bf0cc139de166835f082d) (q (ReplayFast.packedGroup 6 0x3dc6319863512a53dae2728f5d83222cc279dc0c305c20c22063c3c506c222a448e830f060e031c06187c105be191c32487170e32110c5a44bf58a9615340bc8bf496a318745a84f258cb2196c26b4f238d5a1f7a789c011002600ea787c5e518793af61b38ebc9e1b1dac3424f07805200b42a84ee78ae63b9a780c6a10fbd3b9e2b48aea9daf15ac5604ecf9e4e11042a44bc786162f1c7934ec588aa34aa759c5e510213a9e2b685631581348e57785e315c52ede28a858696db1434303458395f2178c57643b992ba1f7a117c8211011072e117800114ee0fac4e98a0f07760b740e5858314f22db440a8fc5102630043a5874f0ea629d45398bb712e225ac45488bb070e0e240c583b8976f18c41dd87f90df21c3453886f10d763d725b6c5311326283c1dd82dd12fa25ec4548be1117a34843fc8f93070e0e242d785b70b721be438686fd047a29bc419884d14e23df453a43b9966221bc44b8c2d061a0ee40628ec5027127b65b683088b072edc0e5c9d31326283c1dd82dd14d6078c53c81cb0b0625ec7e2881318021d2c3a7875314ea29cc4f6897112d622a445d83870712062c425807510ce226c6168b9d061a027c0ab8361019d30b60df826b048d27b63ea863113a6264c50783bb0ff23b3c37c870d14de29c429286bb13d9072e4c98a0f07760b7440a897d12f622a45f088bd1a421fe47c9838707120564389870d1e4220cc426857f10ce21fc42f81cb03e62e7418681171ef12ede2b18a6c838307040f941e394d2159c5364001845e3acc75381e307d600025d4cba912d500061af8000906f3c1c598458387760b745f088bd1a421fe47c98ecf07121c4c1dbc1591e4100065db8583076e20dc00088a51859000669085b91f2616dc426889b07761fe437e85af05ba22ec5e08f0d070e3f140008246985b0edc7ef8d20876f20dc5db83b6906f0b7441b8890976f30b41dd8a2f176e28cc35d8fa71192231c31488a917c22e743fc81e11a452ede34e8753175e3f221dbc3b70b073ea44ba43b79e46178c4f58ece83c73a9c1f58a3b137e27fc2c1835f07760b745db897112d622a445d8bc1173a0c241db83870712204c60081e3018a062c151885500ea20bc44d8ee6976f0eec16e8d210ff216dc2dc8bb7109a20b449d8ed70e3627a445288bb17820e1c1c488131802062c1518b309daf0b7436988a91db20c240628f128da722fc4be86d28b070d7c56d8a3b137e27fc1dd82dd1e0225c44b588a911762f045ce8309076e0e1c1c488131802078c060809f03160a8c42a8075105e3f8444d8af5048e160c76b4f01947626fc7ee8f229d4f3e8c7534ec78e1a1e62753c3bb05ba27fc4df8a3b07d620544be897b17c222f469087f91e6a0e1c1c4835f02b21304426893b109222a41dd82dd13d22e74184871b03c6027c36a882f1d4e3b647904eb3845e3e841af83eb1d8e3c0451f8a0313860eec16e8eb30bca179c767897112d622a445d8bc1173a0edc1c38fc51026078c79d4ecf8bce17941dd82dd1a423e4c2bd85b30b6a0e2441688c11662260c7e24eb39d8e3c0451f8a0313860eec16e8af71d6625c44b588a91e1a0c2456e80c11fc13ace7638f01147e280c4e183bb1a421fe479187130b723c344528eb30bd62baa759c3bb05ba3b3c7878eb31f893c361dd82dd11762f041c48fc51802062c7864f0187760b741b386b313f225744b1895b17c2305445e8949178234843fc8f931ee20c1c7e28de30df21c4c37e81e31e020e1c40987531ed53c066f182dd07763dc44078fc9108a3c9444a857b1e011b4e1c386d310253b1e7638b129fbf0b741dd853b06113b1e1b38ec71fbe3fa656d856315d13f7e1b382dd07760c240608fe11fbd3f9e2d985b51ccd3f964b588cf0b093e6646089749ef304d409980ce907b20f42424c27984e2ba2763cbcd12ca1f7c744c6b71595309e2b38aca845f3a241178a7b184e178440f83811fca29bc762c5e314d932261b08c88984f207c6138a6d14ee0ec41f582dd102a25ec45e8389070e260c41f897d1152207c4e983091aea106420b80c102ae027c0df826b035205fc1628d4114d6144c064885f148e06bc4138e6310ea2994440821919d5350640f85d30aa2184430584ef09960b4a36cc51314d508be74482dd045e1b645038a43162a0fac1d8835f1ef11b667f3881f0bc20e047f2835f0db220de60a88c71f4d1b66763881f106e1b644ea8ae28db3179c2f283b7103e178416e88e11a823fa428a83eb07623e646ba88c9118e23140f1885f117a2f041c38fc510261b643a9824713ee28cc7624fe995ae0fac7cc8753175223126a0c81f11c2174c303850115ca0fac1668f990d3a1d4c6a088ca906f3e5c1f58f9911c2231441b8af09d8f0b742f585e90bc627bc51583eb07620d7c7cc88c9118e231445488bd178235d418483b707123f1440981e302ae2cc43a78ec69fcf207c2f083811fbe3f962e1860b100a20240b88fe385220f727f0c5250b7e152a42dc6a91a6517b642d85ec9fbf2bd47eec5e315d108be744822f1f462c527edc4351fb313cc239422f845e3e8e1af8fa2845f207c16e838107d60ec41af8ba7102a2bfc4be8983115222d4672883f1aea0c2420b822f045a395c55287d7138228f473187e914ba1aec0648b0715b632442058c7716193f5e2e884589a67) (ReplayFast.packedGroup 6 0x40ce842881f133a0fc4006800b0012245416d834d0b8641f440286f9211a0c9c10889b911c230744da90330035423640f85c3100a1be483e800d0016002445988b7182a252418381ed136a3b84398801b18da33221f6c00d001600248428915133a0b6c1a683ed0586083419388b5119242244ab908d1216170c83e8416a11b0024005800d133a0d3448a82db041a422e2f18ceaa1130f1420b508785b60d341f780f906513b361e18ecca10b18fc4d4800d001600242b189549937267416d834d01da326a821c00d00160024821463f801a002c00485311f6e255c78385bf1216146c6c58f070b560f144ce82db069a00b4006800b001200ac3e6863f138a30dc183891503da26d433286630d7e1aec63686f9003635dc49c5057832a042231fc7cd078a00b40158c8b12e222a4604885f060e1f7c347863f20ad420e40a8c010bd942064d690810aca3eda840c009001600344ab899d135a03d484085ab1ad142061e2899d135a03d416d834d005a00a42a889a901920c244528b41193541fe1bc87eca0fb00340058009075e0f144ab907b903e202283cc93f135a15a44d250038422400a83bc66320eb1f1c3f45073844a1a32838c76110a14166016802b0d1e1a8482c4b4d847a2d32201c4030652063c40a506f897a1fda836c09f026d41ae1e58f90a0d3100c079c0f30651419e33387450c56198a832c5250a9d418e49f90618ade253a82fc5b70fed4176212848ea0b722e4195505998d626e282bc663136934ce3548d3297ef08441ae8bf713f12f663a6861d17b141563ab85e91031044e089841882bb10740ae84169bcb0b146f28790a04700b40159022a0a707bc1e08306a0a310046f28812a09f0964378504d8bc238c2089c1a901da00a40138113024a2642825c53d0615410e355894e9343003400580090fa2410c006800b00122684824c955208f15b44a750458d5a07b4660ccc10fbd410e6c58960a07f3aa443d81f0a07b186430d8828a05325243c8501f842208ca781c68f001a002c004882300361c3459b89711fe224526c9c3c51aef0b34605c7531b712686006800b001226b480f89a9134240e2502cc0b061126860058009001a40a44a5901f135228146bb89570f960b64014802700c626841ba83c51b261fa4781801b207a06a40928e1d0212183c04282d29e071afc78189b4a07b002c004800d2052252c6bb8957078a245480f8a0505b21f3c031802b059a107c46488c711522f8418381ed2079364e0058009001a40a44a58d7712ae26841e2891506ea267450287cf10461f9c00d8d9307e226d438690329343002c004800d2052252c3e58029004e1fb40968129104606d408482f503962682814cd77207e40a44c8503fa03e40fc4d45041859a273281fc565135940f64da8c331eed28166bb806100be0d2c81e899905de281281ec35f132940de2348d00a06707b435482cd1fd6232420b4d77a06e1f446bb9033135940ee2f18c5ca073159449f5037801a002c004894f0ba626a481ac561135940ce4d48561134940c6006800b00121a3c35d86bd136a006c6998914a05f11cc346502d88de006a815c70d00353c0e006800b00121af449c89151e062692814c06100be0bbc1bb8a0587c62812813c0cb089611145a45025859a2452811c6f90e1a19944da502189ea169a80fc7d11b1534be0f78d2ea03b1cac394806aa0370ddc80cc0df0635405e03380650e8d4056235846d1665404e1ec83db00d5308e40388050cc205e4611501187aa0f5c6ce806b09a62012807c40b0b92202440283d507ae134c0355005851a4012806c1450b4d402e4b887f8a01323b445950078e961ed2802c16b07c9400e4928670a0030ca45aecb5d11653ffe3e583a7075a0a0c1f24ffd874e0a0c1d64ffb876a26327fcc1930c113fde14f81c304893fd668883ab056a37b27f9c2cd0d661e5a7f8c3c506be07b47f54d6187e20b6c6b08b369fdf1aa430b874f0c8a3f366d98f8398262512699c6171f9a34ca478c0451f0623c27f6c3c9035a107a7d6c7f90fee0f241e384b91f593fae48e88a91fbf191c7eec7c1060d3ea62928fe10b7e3d142d189d90b4d3e9e40b8d171b6535062e9880510120a446a0806b1d5f133c0ccc6070c2206640dc4d4182e205d46a04d6586e61f5c5d28341015a101c0814cad9f9a19125a3c61b05be217a477c1e7168d236e3188eae91ab0f2c2aac7190ff111e630d82df11d911be38686150d221d4c656846f0cde31546b2892519ca009425e8c1317c2251c5c987f91f921e3c0b2827700ae305c479847f008911be3a98cad10221a4430a870d08f213944778947128a24745f086450fee108c46a88db0aaa11ba46ac4bd11aa14e42264fa186e60d027bec0371f4123be3a98cad1022139423c803710263df40c886910c2a1c347e4878f10a223bc7d38645123e25cc3fb84b900893e9e27284b7008932b63a986910c2a1c344be897b12fe24746728be112922e4c3228bbb184a32b43fb87f91f9209dc0de84bd02ca213443f8b3703e111e63a986910c2a1c347d3881112fa25fc48e894908f219127d3c469144e1d4c348870d1f4e11f43c74fa7806e1d4c34886150e1a251c4a28943123a2f845e08b930c8a2eec3fb87f9102609dc22381651efa3e864168f6a9efb1d4c348870d054a0a6c61289230f21)))) (q (q (ReplayFast.packedGroup 6 0x134c22c50358012174c18887d1010224143988be90e760b4c2a5903502de182281ac00901020c44393873b095624145f485d30fa201f42a581690b4e17ca819c4590a9d3ede2f188108623174c402881f10163c1c00d831112a9362e26284a8862300243e587d10f9e00f401f854b06223edc4a58c1506c625745948d8b0fbd3ede1d782d901820c444a5836306113d760b5814e9e0f174c781c8211009367e140825c932300244c84d8b8d1e1a2449c4c6d8e72201a4e2c16d02a127061a982db1b3e1f7a4dcc4dd1eb926a631887d90d1926664aa89959372259a4c8c74b0ea6280449c490b84020c7a477c5eb07ea2062015c44b088a23ba013c1b90c1900763b38670801b07ac0f28b488017079c16f830a80130074006800b0012009c4cc802b06e60dc40c2d03312a900ae0c28027801a002c004802b0696242c4e283611322009c4e089a892170d9c4ca402b801a002c004890b005641224e0d035129d00ae4e0802a936b15844b3402b803a1f5c01589b5001a002c00487ef0fda207c78189569383242c00e800d001600241ba9062921700ac4da800d001600244b08f070b5627044ab890b0fee31b44b8490b805626d448581ed132930be2b3896692170024005800d12c227044ab83c512162554004800d0016258478389c112ae00ac4da85ab191625c460490430fbd27062e98f06935b30bc5ce490b8012003400589611e0e16ac01589b5003a26b46c585110a4a242c2f18fb712ae1c3464589c112e2208c45488fd1cc641f4187893f021e157a849c6310eee413a848c5e31a99423e38c83c70ff142360cd8102a10b178c66350818f3e1832636c91518da3fc26d0c0971b41419e1e081ef061d38a616381eb046525be1d882dd12dd31c62f38814969b17a461e47698ed2089a0c2c18513311da615d8768937b1d6c40949a58886186432449a187ea211a014c5e31029009e00e8029004e398c09686051e0d06164d08e288227168427e86ee80c7060c0c2881480c3020c081402b98e22714015800d0012002c00e89a500c20dd449f856f1f6d018663889c5005600743eb8bc880bf0ae4113402d86ea040a015c00b0012003463889c520ce252c4ab802b0036018c089868f0d7624546c9893880570024005800d12ae31c44e2906712962684030805f005a00ac6c486bf07ca1be438f866318d62cdc4de8613127225cc4b5875b126a2f0469a86dd10262d344885079859a0f146dc5067803a2684014802b06e60c72031c061005a018c0159066a0ef105c82cc7f920472f844634f39844e0d22638c00d001600244d689b98ace253a4cecbe1166d0a661528298838b07140de830685330a6420b498b8c563ce24c3c2e70a3223b21f6c09d1691044e006800b0012408a00ec009001600341f68999133a044c1718911210a255c4d0802900560c7c1d7801d0036261c81187f8930f26741f8908112ea20fc20b82cd132900761f68999134200a4015831f075e26741f880090016003408982e3122242144ab82e505ce1f04840898b130e007483c87fb12e225ac4ba8ce518122f0441f90591802204c40a8419082e271414e81851046307483b89b91662245449c882b18e219cc23189a4a0f30fb44cc89a1005200ac18f83af063a42344e28377001a00240059078a11b0024005800d07da26644ce811305c6244484289570b563c1c4d485b70b720fc4840898b130e007482c895d12b625945f08bc1107e1fe44098c01102a106420b829d030a09d44235085934200a401583d3063d044e4ce83f10225408e37e870d2046254c31589b48227044c840c3ed133226841a58e2882270fb44cc89a10052003400580090056044c45b88b5117224a4464896520b2271418f83af122a105c16689c11372208c6368c1d127241dc4da861520fa19ca83bc02d00561afc83b507d801a00240058c1d127226b4234894ea06724fc2b5896682270034005800902262324604903312aa4166006800b001224543ef86ad20b226d2819c99d06520fb44cc89a100520034005800900560c741bb893f01ea259a818c5af0ff5044e4ce832907da26644d0802900560c7c1d7811293730fb44cc899d134200a4006800b001200ac18f83af122a105c10882cd137227047b2c82318393a161e08e8484e30f041838271082d1b3e36788549db309641d64dab90fa07ca64dc4e50cdd2506463883797c2322a1f6c009001a002c1f689668ed30acc37846cf910a086231fc2bd081d14be2d5860a87db0fb4006800b0012421448a863f1352144c4ce82db069a0fc429789571e56204c6008dab0d9e1da419346cf9316261c5988901078a007445988b517c2305447688c9166e1fec18386cf106e42243c482790b6e1c6a3b4c00d001600248408991122a267410889b90faa0824103898b130e0fc47958c011b5601d44a08b3110261d2c1e2851305b60d340148027003a0ca464d80f7024a20ac0d484191192231c454885f1db22f8476686130ed22cdc34287131ec93cae1e283f105b60d344be89831dc322a445a883f060e0c9c116908896b716bc2f18f2b191514be4ce83f1001a002c0049085122a18fc4d4851305b60d34031802b103e40cc485852f0bc62d6c49c8211064e22cc45a88ed12fa184c30a881b136a3b847bb4b5b9342003400580090faa1fa48188b5b12a5) (q (ReplayFast.packedGroup 6 0x44765514f803207fa8a6c01503f6365a8a5c3c522930d3467e514785f61f4a8a2c307061e0b84067514380860dac11d514193620e9287fc2ed1b2e43fc00a90cea27f0ed4820513d87761fe289dc3f1212944e613b8273046544860eb822497af081c5eb505ba0b624b288ac6bb1bf5443e0e78200a21b0f4c4054fdf81be153a702c25b0de1349606f831e99a70f147f8900a98cb247c6324cd1982630547ef429b8832107c14d82ce999700540e68d96975f0b6c1954a458c3606f43234a4190a228f63b38813054a28422aac3bd0aa928e62a8854b0a4e116251ac2db1c09038e00b80e29463144c42e4a299a16204a512c8830435288660a830e943b09d413d841e942b0fd440a4a118c2a19c2506c2ed1f4124163818617193a191c1d781e1063121060e6820081330db479140958e22211203dc3f10c2a1a5c1088c0d0ce101e63a78baf1b6501de108892680bb1c84402405994420164886405b82be106202cc059143a334c1f58095108202646688a250c1217844118a3d221e29141da8815130620fc50882cd1cee105c50a91211a4a283202cccd1144a01e403b807b1996290402c9121141a3494797835f142101666658a41146a28a404a8841013218242f08811221e291403d807900ee33445128a0d1a4a3cbc1e2805900b60f946698823147a025442080990c1201744be897b11522f8459c8b3714621be437e8a390be614947f085490182034c2298309120a0b6412d90bc965f0f1416d8308946b334c51a8a39199629044118b2e946b334c51a8823221928d651e874b19a621046688a25221e017404c809500ee01ec3a98825146a1f5430485f30a4a3f842a487d3016235f488a51378b6a16cc4164d7d88a635f289ac77f0de144ce1e491318b721fea897cf2b18b944b61ba87eea01f0b14807512b8b0a1fdc24386f90ddd44a640a870d1b99449e20781d50759449629587d2a2470d5c06483c505b62d74884512186d62842701c7591c05447e064830e96c714b45b1511d83f60c7a88dc3f322331d9c40951178d6a315e021836b18ad445617d8904a2270ed43fc5111878e105a26ec4dd09ce1e3a887ccd3103e44366658a40a2171d3c69a510987e22d82883c4a70b414416166841ea20721d40d751018d66332287fc31d015a365a6adc275082d337e37c878910160ebc20b405d9ab6290466f805ca1fb05341d550f98e06191a87ac5b30fed01765108d5b14821f3402e856d0ae6289450685490a96034c21990f10c5e2412643c70d190d43ce2d787f69ab721043e6805d1ab628942a4843308b21f344208d5b144a1524219854b0c5e241451080d3141a28a62b48a289ab7334c87c90f5146243cc51086130d4e112432289191782210404c80950c1217846ad50fb88661172646c6a71919356e6ad8810a1e743d45188cd30e1a43ca87accd321ea43e64118a3ca1eb18bc316890500ba01ec31584ab147221043e68099012a01e403b90f5148a1bf430485e1198e25ec5f087f70ff216bc1da8a2d143a43de0a685a6a1eb207c66950f3903e2912878c43308b143be2199042a1db0b8c78250eb8a36397401440b7817202dc3e950e98a4e3c42873c12d025602b4084468b8f8e1a2a872c7d90fa5438e06f854aa1c319243e0830aa1bf10d437750dd8e52114437784fb087d436e17782ed21b30ed454a50d787a60bbc1d250d58df61b6a7c2cb2b1f09434e54a8d63156d43464c1883f082d433e1a2805f06853d0600b80e4939b0fa417189cd1e820e1a866c25b0de9431e18e831902ea431a865c2ef063243261e783d100d5431e148806aa18b2c1c861c6b1158d214e31c86e5051e214c6db50bfa17e16842d184a502962864860c259074a0af437850bfa17a096485f859d094a0e9c0d28a18a17f1bbc2d384fd0296286285ec3ab0b3a1bd27e1c29b1f8542ee3fb87fb0e260efc42249818f960e9c1d68179050601aa468c8d11301323637d8c8ca17318bc33250b78a5a14ac4ac50b589aa05e40354ea58a423a92859c16702a142c685785d91b3630441ea88069cb7162c2c2818902b2396a857c809100a0f5c60850ad967a0f6c40450ab8a9e197418f50a9923a22a47ee864899531c5c6544a1994320044007801312b1429e316862f12b142964098c0100c60a7459850a3804a008c32650a180ae24f438d509f8c823f7284ecb2716de325284dc0d901c20542810c5252042320284cc0b91c3d425e50680110026003c49f509585b60d34193507d8fa21f241a083450342040a831cf8b064e0ca410880f514b13e2e5728f8b155d412618e80b31b2d403e165884680130024807501180124042809c00920253c4e0048f1297d300245f4501d801240726f9c0091be5308e0048c2297eb00245fa4d4180123502204c00908113bde0048ef69d9700247654e4b8012392a63bc00918ed390e0048e429ca30024728407f801201fa720c0091c8101f6004807c8077002401d40818012020201ec009007900fe004803e940300245004d9d801236723a0c0090e81366e0048d9a9b6f00246db4df5801237d26cbc0091b2d31fe0048c7e98eb002463a4c1180123042497c009125d2dee0048b7a971f00245c74b5980122d62035c00900d52d4e0048b52967b002459e4b5580122d5281ac17902da0ea2188d0350ba60c443e885492087) (ReplayFast.packedGroup 6 0xa5c57391f70e96204c1f383ad02d60544042808303361dfc48391f987e22a6a14bc6170df6331c3a786dd0bce17943c882971662225c5c851f78f9a2e2c3788b55052213243a450b395d21494294852712ce1f443e487cd07560e940ce83e702a2204c033874b0e9e1d4c5738ae5171646a43468e450442103a520c52515c246748f9895b1782258c494895d12622f8451389eb135614a43e887cd21622bb452083af138a0eac1d2819d07ce05448598813180220540a9874b0bc2179c8fb8ae70c2e1c0c6b987630b6615e442886e104da21128fbc7cd0f561bc2520ca2713d626ac64e87f90ff62b9c37c87190e2e16d437888450e961dac409881115ca06442f28693148133e618c8cf9063d4676294852712ce096c57391f312b62f044ae893117c2304c8fc874f15d247dc3e6874b0a52149c4b381d50f92096c573875b15ca1a343428473010a2b04536868f0ec214940e78a2713d626ac3e8853121f232748ce81ed075e205454283e71a22426c18f51f98a52149c4b3825b15ce185c11e8b890dba2ba438191f795da42c641090b0a3e747d48f94b818c2e32743818b80a3eb29b435b8ac09cdf1a147378688a3e71f7c8f8c36d14d947be23485e31585320e4098c011905356e13d8d5aa3db0d541728209196147ae0a8806b033a0f548f4c24f0749479e3b6876f001d47968f286370c7224528f2c6ef0dea0adc3b68f1ea3c7478c53886a115f5478e34986ad14e5214e58186ad14f5016602c8852a16b016485a498180b22602863c059218d432e02c90caa163016485850af80b242ba004c0590011404602c9010a02701648094be980b22fa280ec059203937ce02c8df2984701646114bf580b22fd26a0c0591a81102602c84089def016477b440b80b2102a725c0591c9531de02c8c769c8701647214e5180b23942720c0591c81004602c8010801f0164007401380b2004a6cec0591b391d0602c87409aaf01646ab4d9b80b2366a6dbc0591b6d37d602c8df49af301646bc4c7f80b231fa63ac05918e9304602c8c10925f01644974b7b80b22dea5c7c059171d2df602c8b7c80d701640354b5380b22d4a59ec05916792d5602c8b54938b0eac1d2819d138947860148af8a3bf0164765800f0026004401f8686a3bb18543498644a3b701642e585c700d5476606f817102e640643e8854aa3af0d8c59450f98c2e43e28eac3611e75474e02c9013100e4746147831e9e3b01640098f1ca39f20ac41682df1d0947363e684d309aa153a0e1c3590385472e305860f099a0b4a0e1c1c30fbd432602c90c8a3930a348e3c17907c54716148828f0641408e81191128d9f2cec3a98fc51c56139c1fd82e31cae100c367486390c621da8e1c6330c6a24528e0c059167a1bc2840c79d21013c7e02c80131e3d37e60d28df888270d3c10886970c2a07b4324891912422d044498bcd064e08cc2098306a37f1f2c3e786891c3646f615d8224a37701642e885d500d546e617c8015174a0dcc05689dca36f20646738a10a36b171c2d351b387e22062660c6a5198146c637a86ef056e09728d7c0590022003c0098910a35b1bbc3798639056a0972856c059215a20128d5c2110d4619ca8d4c4f3086a12a28d3c0190946097a8d2c059093e01ac2e2813f0b45468e00b8102a2bf066c8af47ab8c161eac30451a18dfa2a328cfc6b90d09467630b8c9d0e0635cc3b186471952059413b8833105a243459885e70b75466e0a283aaa333094c3785197952246565428567150141b65e080289103220443d4f59878e0b2c20b41c392ca20fc4ad8b4112ba22f45f083b505c62fc48898f931cae0e241c384c102b21bf4422829903863d620c5c5890b0a062c8365193834202fa8c8c97b16750cbe1fd82e3065d03f607e807ca31f0b4c303518d8fee246c62e518b88de2a3a8c4c7b504fe025a8c3cd35230b246c8895169889245a28c1c2230d094606476897b103545fe6838d72a2fb1d6c546517b8392091a8bcc5eb102a06342af517780b2129c24f8145029a01ac429807ea2eb29fc8b9d11322e3246c71e516f8eb601ea719c6171c653156234870318a945b6224916b88d245a634a8c54a2cf29fc1718a7c99470d346515165956607b45335163869a0d7c532516195721c34559515f816a053a6a9ca8f15062a2c6a98a809e2701640078f12a2bb18548ae4d6d8c2a35b28aec66f0d2e456e3488a76a2b33c14680515782ea0f928aac3ad03aa089a5aecb5d16c1442602c80110026003c4ab50dd85763b2e02c8eca97b31a745ec4fef8df63fba24ac637092938d61ab91089a5f1b3471a477b8e0e34ba345c05902d201aa343c68b0d0d1de63bc80870ef523c604888f08b5b14542d6400d80460032015c02300552fde3508bf6a02b00dc80a41cb8602072a6f5c71f1bd53a5601a8e94892b125486e4d61869a35826b2c2f51ac941161b390449afb10cc6be4e9f936e3a7a86ac61721a925be1af896e9d0b0d7c7424ec58e663b127d5c6a91f5525e634b89789c7f13f471f4f338d2e3cca877c69b206d323630b8c8c937302444dc4f6b806e3daa722c6351c89433631c90cc9e2f09bc78b4e6b8c5a39aa777c2b31ddd195632a90ee9b3f073c6cf4f718c623dc28a9c0590022003c0098938a11b02d4846515180b2003c00980111401307e02c8c1e9d97))) (q (q (ReplayFast.packedGroup 6 0x204c3e6851117922bb41da829715d61f245f688130e9630047268ae9104630743f48ae50d7e26f45718ae70c2a1bc442f823d23fd39363a58a2713d626ac3a786cf15ce3cdc1c34bed8e960a5c57585290a4e259c3e487cd05c60b7454d8a851836208c574874f0ea62b9c57286ef04423f6434642a38f9a14442928bc915da0ed4570829715d614a429389670376289c4f589ab0f9225f44bd8ce517c222f48c286f917da1fec72685e70bca16cc2da857b0f820b8c16e838b15362a141378373183620b43f7882316621a3c57482a3053e1c343388ae3222a2b925f6c7cd0a2214945e48aed12f62fb41da829715d614a4293896703761f448b98e4d05c60b7454d8a8506e6306c4118ae90e1a2b8c0fd86650a8a0c72726cae10b6a16cc4bd88bd17c225f451389eb13560e1c1c4885f1e6a08f409a86d510922b9c41786f50de2186430f84f715c62b946c586bb0cbd2fb65f08bf097932fb414b8aeb0f922f225f6c29715d62fb4542881f0ba60ddc6a08c8f9012201439bc73720252fb614b8aeb103e0b7414b8aeb0f9214443f481cb0d7e1af45718a6d15ca23064ea861517d90ece0fd8664852f47c48f98965107e256c5e0895d17c20ecc5768297155e14945708a2713d626ac1da83eb17e2444c20c84170b6616d46ad882d21490e164be897b1262217c1c286dc915f25744ad8be117823f1445788c10eae3aca460c3ff1f263f9c42890ba915f256c5e08fc512ba2f847c988151802179c4288b31226e42ea367c8bd118225ec4ba8fc5102a3e4c3fd85e70b6616d442341c387d2070a12bc25700210ece8fe8297155e0ecc25bc1cb15090ece14b8aaf07d60ecc7268ae323fa2ba4352852515c214a429389670376289c4f589ab0a2212dc3ef895d12b625945e08b41107e38f469a8fc51802179c3a7875310a22cc42e98ae715ca21d44578a9b05c61b3c19488ed059a3bcc20e815d01de06ba457c5290a4e259c3e88221115e0c7c1d78417059a29b2457c52901be038483e8b3d0626202a25bc7d1233d0ece7268ae323fa2ba43528297155e07841d98a8506c622bc64743b38a52149c4b38a6d03ee36740f08e4d15c647f45748297155e14945708a2713d626ac1b682cd0d4a0fac3ef8d4d12ba258c4ad89650bce17946098949178220fc7e28813082e05744288cdf076621143cc84b70c9947f67838737182217748fe8a85202608ba8fece4d15c60a5c55783b123f947fe45f8386a3fb3af453651f58fa207dc1ec831ea33f0d2c1b7831d01be294a726c297155e14a429389671c9a07e46ce919f100a47d44108ae8a3eb0a5c55785290a4e259c72681fb150a29b41b381e103f236748cf880b075e35d460a895d13f1467e0fd8a850e62072a726ce4d233e1cc467e8a85052e2abc0008a6ca33f1f3440585410cc93dae1f58aae9c9b0a5c5578cfd150a39340bc81cb0e623c0a726ccfd150a0a5c55787cd17d219942a088051042072a724c2210d9133f667e83d907b6392267ec7d1063e47ac2a189c197d2202a14bc52515c2289c4f589ab0f9a47cc4ae895b17c230545e0829715c627048cf83af19fa0f9c1c9881318022054858874b0bce2bb43fc87fb0df213042da86f115ce1c2c3b1884699fb47cc4ae8c1512b62f0414b8ae31382467c1d7896312522f84294852712ce289c4d587d10f9a33f40a983d702d62bb41d687f90ff6096c0e786f909822b9c3308ec10e161a3c572882d14da1d6c6488bc5137a20441078f6a99fb47cc4ae8c1512b62f0414b8ae31382467c1d7852517c247c4294852712ce1f443e491f5075a42c40a88e4d15da066c0c987fb0b5647f40f081cd03f60d245428cfd153547f63e68b8f23f718243d6860aa3eb1f348fd519f8a52149c4b385250fa21f243e691f5233e0e948fdc1cf049e392a8cfc3e710261d2c8cf83ab033a05428fac5290a4e259c3e887c90f9a01948fa83e7102620543a585e1216246ec576919f075606740b391fd03c207ec54291fb002210148a58a9aa3fb1f443e681df057247ec008519f84b6075457389bd233d47d6294852712ce1f443e487cd074a0e9c6e8825504b605b409e816715ce00448fd84fd23e947ee2858608a3eb178427c88110d1a1d6c572519fa33e2b928f5c7d101c20c7a8cec7cd0cca11542a0913990163f0e1eb8a4187aa01aa4e0cae9052e2b8c8f9895b1782258c4a4895d12622f84294852712ce149457089c115ce331c3a78813148208f40e7824f22722bb47e186b1158144e669486fd0af21b7a7e1d1bb0a4a2b8466385e50bce1d3c51389eb135639240a983d710161be43c886df1f860b2c859c489108d39263e6806b17d23922520c3e70a4a14a429389670fa21f243e683a5075a0ebc0b58151033637745768be923d611541f88665153607341a449c18a4a2b84574829715c647cc4ad8bc112c62fbc4ae8be123e214a42938967144e27ac4d587d10f921f3412d89c107ce204c60088150e961d4c3ac85e717161bc457288510df24074393872902a62bb48d487f90fee1a342d9820723ea211489c8a6c9383259c12d83a5075a36dc1d7816b02a240740428083033643343bf8d8b120e199432f8a9b03c207ec34789c115090a5e8f9895b1782258c4a4895d12620e04294852712ce06ec2928ae1144e27ac3e8863d233a290457486a52166) (ReplayFast.packedGroup 6 0xf1454452b3a502006495992b90d894aee0fb8292a5731ee42658458a5671f9c3f0809298731b1c958826108224ad40088635255a48c41ca880b0a4a35ec2d084050032116403481e10bc214941f3868f040a2f262a580df1f3630e45d68bc898732c045878815187243e2958c26108224ad400882b5057a4ac431786f125654ade2b38aeca56b06940ce8c80a563497495852b38a4a00542a5833924614ac604184110032005422c8067029e48c2957c4731c894a9e70b92a71605497631c929e8823098400c841124ba18bc32d92ad0022052c0d285a51af6127c22b52ad85f60ae4955c25503bd4aa62f09273254a20544be891d0c8a385c953cb110df62c525e4cbc90fbd4a965388afb15fa2a7c4de8ce71ac54a8e5838fef16094a8656c8a9915aa2b6c56b8a6b0e9e01ea208c26108214a7e15e82b50de14a6e93b926594f22aec0008a90a4ab1bf48b944118032116c22b862f0cb6019c26284111c1706940ce85a4882300540088c1f029e0ad42d387d103bd0ce60b4814e84c34954932929b0cb617bc2928e0b0a4a021404384110c5e4a7417b801520421f4c0a787d700ca098419c529d85ee439294dc08524aa499400c801508b2019c0a7902096ef0b745bb526995162a1454690ef1501499600c926924c94a6630e8670a52f2b6c2898ae8a52b2b6430e8ad6a5272aac948caaf251f15a45265271955e144c5565267829e019c22b5265810a495400c801508ae019c0a785ef0b49495604382fb24ca495481085250742499c317865b0d7249c2946c413251625f440a528b923a33949439289a4e64a0a943cafd15c62bec562846917894a0e3248d2f151a07b453a52678bde499a93bcb190fbd38ce5878b011c662c5a933d26724a93c6678c8b0ea4d72bf43ad8afaa4ab17bc932925d0032115c26592550f42181a19cc7d303be0ce43ed526585f6021c932926b204214941d09281250618bc32d92770fa54a0e2f79282a50b08443675283a4d6499e292801924ce1682209cb03161629ec5548a9305b6104a940c635170d49fe58386cf161949f65678aed24f715a45305279960e11a456552778fae49d611581dea4e7360457e861d15f549c60ef822b06721f4a937cb110d9e2c2a932c2fb24ca18bc32d926b204214941d087d303be19fc364526b8bde49aa936caed15be1594530526ba4ca196c31782fb0032115c92a84c5219a16943bc83a10cfa077a934c49708ad499600c926524cf125c22c5265a4ba1494931c5ef0b41498640a925f9872191292ec01908b5496e3ed87d2a4b319fc3e9525795aa2b6456d8fd115b932565758ae315d2325457352558cb618bc17d801908ae131426585a509fe0e8423a868103bd494e1eb806aa4a3132c22b499193221d4c3a78f711271493e1a58353068a2862617c081185e3c72926c7910f1e1fe43fb850502ca09ce1398f20a49708f42bb88c30112020403f8ded04be254c133806905061d3c255880b0b4244242f086fd102225ec5f089310dbe1fe43fb816509663c82924c14502ea0eaa5b3cb67064d40b68168916a48f1354377524580d6127c720524385de1bc43918df5233743248cd52418342066c1d6523f8572103a91ec19b016a042291dcb0b0b5e2bc291cc047025948de0f6835f046d441e17e83ac87f314ac88343f787ee0fe45985235841e1d7e3af8670a467132c2688610a2b318748ac4c6d87b231b2918c525204235ec2d3522f8b92149477b88050e4e2fa40b581752042169c6bd854ea45b1f1c7208df51f0948ae34686870c521b2a730c1331cc148a61b68e8686ff03fc1bf431185f20bdc18852278dfa41e27e6c85b0df63f32912c03d06913e667cc8388a44715c42b68a4ea4430f1420c521f808e049290ed0dd0d11486e1698610a4330abc3dc5217890e161290acfcd0c8d484e27e81a5057a0042908c7770eea3c4a907c7bb0f660a2c04b520d90fa2122905c2cd1b714826009800f0022259a814c6fd205121a65f883890b5621a2903c6f91de1481603584550a91480e033816f24030b4c30451ff9b2e03948fec065040147ce2768472a34b46ec2a5519f83f60c728c2cbe317e141c60fe90c70cc919ae0238128853f17c48d2426b837a0a7c135866a8ec71d8c838513781b60c6a3d3c7af0f4e0a4a79ecf3d0b4542962928c811e7b16840a2849f00d522061e28299082e0c1c138822d0cd7086444081f287db0fc4335861f07d909d61e288c912e225f48448419166e322c13a90a502be3cf2297c3c5119225c420c8c8b035214ba7f3c7cd0dee27247774fd98a5614b449c4df1882e306660c830697db0f546f84bc986de0d64525473798fe1cdc41cc807100a176c80943ed878a0d3416d881312fa25ec4c188a9116a2f8441f83270652322c59b8271061207140b184c107d90a8e1f582a28d9f1d6c41c8c908547149414b8aeb0a52149c4b387d10f9214443e68bc915da0ed41518813102a1d2c2f08bed1fb22ba43a787530d9e2b9c57282e305ba393454d8a8504420dcc83e901b01be410c14890b50aa13f6614b8aeb0f92208c60e87e915ca1ea44de860715ce17546fa46cf8df22b8440a85e710261d2c6008a2713d626ac7e2874f0ea62cc45738ae51c9a2b8c3fc86cf12e20e2442f81351de5393639486bb1cda1a148d481d50ded2fb62928ae10546)) (q (ReplayFast.packedGroup 6 0x4a7c990826126064ca427e8013129e33c49794c3580be10449818c34a657432418f52cfa59e1044995932f00be098434792b52642178429283e71f0e4ca42d3874b09fa0e8400986f5129e184c3189153103625f46728c4924114cbe208805f057a3e1c994532d954a29dc7958a8ea6574afc967531f86b21f7a967c41100be09841f08e0b21ee30d498f932909fa4b3a994c6ef0de61f341d085a6a63f0af4595807e986b16842d287cd07421bd2208c411186a4ad402f86511f094bce0078c2e9f0b4a7c2064cf18d7e33c261ac05f0822194494f8261186a069471f80130a6530d602f84110ca209841fc85329413067403e852d0b4514ce981853308ad1046208826100be282495a92bf1f0a005c00784fd18693e16130805f14124ad42928f870b4e053c033806521e246c261acf85186a116295fc525235b3e1c2d0441180be0af47c28410a1f73dec4be504796024afc58b4a0987c2382c2088a0925a6168471f84fd21f630d603491ac94130f8450480130b4e11743e6853380d246c2208c2bd1caa46b202fc2610822196c9798533186a017c402880b072a0f541eb8391246201ac262845121ee169c01e803b0f92103c1a287e7263d017e13084110cb614cc61a92f30ca20f9c347805f08a61494918814d073e253c3e98c2f0d7e1aec3eb932680bf0984208865b0a6630d4979865107ce1a3c82386bf0d764c0c87b805f264e14ac00985ef26454c9e4ac89530036245449c92d7264b339c4de405f80be0bd43eb87d30a564b4c7ec895712a6006c48a803b0eb61bf45d290791e5d411e13084110cb614cc61a92f3264a4c8496a9046a64b2d8c991852b208d4c8e5b192f10b4130d604382b5055e4b146bd90f70b4e01fc1ca814508a230d2990c00f09ea43da98fd30321ee266298ec2f50a5611443e98335219543de29690f6a08f25548238960a637071444046d3937a2ad416e83bb0da644f2982d2970a264c1298ccb1115522c2c6b18a7aa5974c649658a84a63336140e58ab724e22a5455a8a6717b22ae2965ca8f14fe29f45468a8314c64b2c5455317959a2bac2b48a5ea62b0c8419c85a6a6272ad48698a66a6231df48a8530f9d4e36f2981c4c5085e115a980cab50ea62ae27c5ca9b1f1629b2299d2f30822196c3288261068e103404392c51af614cc40585a702d60ce40a7801705f21f4c19a92ef1efe366422b52559cb21f7a8cbcabb15220b741c44533a5e6103413092c5055e0ad4208865b0a66114c22a807f0a96036406b83df186b0a4c0354533a5e610340438d7b04c24b141a384110cb60f9c34785330fae1f6419a85a7025e0ce497792eb232e30d2299d3010bc24bcc20682b9068e104432d83e70d1e4c0c35f86bb0a664954983cabd03962a4a92ad255260e205425b897d0ac215646728ac7178a2b22983c81512fa260c47e883f096e144c2b0930715562a0473b8a68896f12dc5574533974a0dcc17680ed06320ebc299930d95be4c2e5768561159d14ce92a881512fa25ec47e8be10ff61fe429993070dfa4c26564856115cd4c1e57492790abd495656c8aad24aa2b6a982c6fd15cd465e1b19196a6074c04979840d05720af404384110ca20f9c34792e30d1a4bfc6a6c5e11d4e2ab46a68a6aa6034bcc20680871af6098496285a0a5ff2c3c5668aeb16124bf64de846919ce2f1297dd28f15554be656892f7957e4bd62b48a50a5e702146bd8e0aa5d730d43ef895d12b6302445e8bc1102645f4930899f13be286c13a8abca4c30b741d88388986b2b7455d8b0f15d62c2454882dd0a262f2630e8e5d137902ee3e985a30b4202ec97844118822149497582612462053497885a10bc20e54405814507424ad41f384410d1e4984207863f247e0abc03f842d089e10cc035829317923bfc0f0868f24e6205461a92a49793178434781e11792080a930c5e107ce110420285ef00264982978cd7b085e0202977c2ed063945968b28a7ea5db24746728645250d4b9e29292e6a2fb45f45455261a212245c4a986170e064982975c411256a4b9629292e524614ba619c8fe0a5cf1694972c3390a954b8e2168472a5c32c443ad8b0aa5bf2b1496ecae30ad2295a96dc20305254b562f78012a0e71f5483952d1801e006a6a4c7d71a91104620883e11c164b441f092d50b414b5e1088b5088234b5c1f08e0b04c20f9c15e82b9055e101496285a70b4205341ca839f00fe202c2084fa586c60d34553441188664ac420884410bc21a3c7198fa51dfe1b127d2d2571f4a20544be891d192a158c7aa4e338bc21a3c3dc92d90bfe30ec1a5804721ce386261dcc3b102a25f460487df1c654b663f087d2a5af0f8470592b307c2169c96ac52b08b54b4e295852d01012826009800f14121172968c5ef259f004c22d52cd9eba202a7d2c81512fa247464a856316022c3c7d28b12867302bc19c52cb85c64b262898bd8a58f1914656891f24e225cc88952c58a5614b403f52c396062c447d28b14a583385c3fc52bf961211bc58952bd8ac62bb2959c45b08be005c50452b18996117a946c4cb0f7149762b18ad89873019c03483e2882310b422d426184c2104495a801125624a3492e8c38a51b18bc32d92ac98734ac41308411256a00449188395101614946bd85a10bc20bec20282af057a0f9c2208c3925024acc347928ca573) (ReplayFast.packedGroup 6 0x9840e186512606115c29986ef0dea3894265876d27ae095a617cc2f129d070e34782610ca2196c9de93cd0d92381c9ed845505a614940e1929b12b62f0482693d08387070c67c53dba606115c9d784cb104a4f5a9ecd39f10254f5e2f885a5032618329eac0dd0a954f4e06e91a4a7a320943034113894a044a9e7cb19278d2d16171835d16894cee12b933aa79b1b24130865100be1f649ca852518e64f029cac7d91c0e4c0c29993af0dea0bdc483939503461692287c50f06714f2e7558b3aa793378c7904ce1a606115c29986ef0dea0e44033801519c202143bf53c78e96353a9e2c16b1ab14ef69de82610ca21a3c61c83df278a381c22b852503864f1a9accbc11c61070e3e582f105e64d640e153c78a4a1f4c33d86f1050601ac07091a4a78b0f7c61c93bd04c2194434784570a4a4f143e582f105e64d6404081c2a78b149492d41c380fe070a9e0d3c10fa54f0e93185f10a1e168a9e0c2f705f24efe48881cb1295498e2529262a6771bc486e933b0efd4ef61308c3907be1b24639852508ad4eee1c3818902714ece3e887c906923b2c9d9803c9b7b36f45758add0aca297a9dcd10514e5091e1c683890542091a0e1cf1d002246bc8848a190036022446181c2a76f11a48d553b5955e2a6c1f48f8aa7671f443e4821d06914ec63e88e4725894ebe9818533072200429d6c2cd14e14e8e1718aa69c8b45447228a0093db27b43ef5387815a00ea130d38704c14e3e2f893a699c3053c12b84fd0b491b0656a93a315bd09361c8849f27321bc4126938e87231bbc15b86f484c3098467083910d814eae9d48753154a38ac55c53a9956a38ac550502d801e44248a980112059143e041877f27151176041877e8293052403e43919c0e18c422e8f8708b24ccc37791b500ce1ddc0cf839088bb18c4703850f08ba0f8403486f51e9a095c8d853a78b4a18240c9814ea74b2a7c2378aa4a7472b6c2378ad6a5d34ba495f53a198720c7a9cfc3f115294e767c38f4ca7370eec1c64b4587f62d129ccc63904ae1bc29cbd38d0a954e2e09f8149271601aa9cac19b02920d240ea807ca72701ec50c437f86920d041bf803a99c3338413053919cb2353a5b7cb6f1e4d4e3e035825d01ae01fa9c6c5a125ce169a670cf870d8e1dac670538b9daa01f29c4c339063d459e6c2916684c309849c3c52508b54e161a1834100760874789538387f62a62973c19f06710986973826125d2116a9c0ca530ace293a974c5ef1af617c497485a6a6ff0d647d28a7ca6fb0fec5535057825a278482b8128a6f72af45858b1115521d6c59d5375953e2a8c7278e2ca5cf09847c3845908b6132c2d2860903264b9a99ec3eb15654cce7c3845909a21682967c3eb15794a8e1f58ab6968707b45494391801e053a130c5bf0a1d049e55e8b1714f62aa41ae83e91685017e02f84d104c2049c99e80170a5610bc2199333259e4a8c32d8d4926ae0e44207537195962ba42b48a5c9a1b34343a9874f16093436583875b161917e69a08d1d26a90e460238d490b560f9c1578bad07220ebc1ca83d50fa616a43f285e10bf204240958d0d24f94d6e2f784fea63b1f5c3e9522385de4dc219dc6bf08b1049e99e92a308a6196c130852b26664b3c217805f09a21a3c9ad8127269a1714035852b0d1e0cec2078bad856a0abc149433b87ce0e5486485a924ee17845d64127885e10b4219852b259e114c2e2801707ce101417a9379263a004c3e9877925fe03a42f78335067613fc30181271b7b488c6de535ba546196c130933d0a564ccc967842d085e017c26885c500d64d6c29585a907420e5414987b126e94cce219842f0a561bd494f8b2b074216a40d29332a56b2c04587861725694de617a90e4a6ef094c37a53758f4e0a4c90c87a526e713fc00952cf834a4b3a76ecedd15c54dc617d8202a6df1f3c31c9330a6db2f54378536b95da2a4c5548a3514c14cae177932aa6d34a7c12993678de21bd4252877ea6cb0684789536395461bf455253618dfa4d7e3a6907887230e741c88292a6bb163c37784fd0efd4d663e98e2705e601f2130d2a300be098499e845326b21afc2fb935318360d1a9acd33d04c2017c9ac86c9034a4d6e2f785f70bea48640095359a5464cf4229805f04c21ae49a9858d18e60d1a9abc5c500d5098602f933d002e14ac2178260a6ab2a3c6948a8ca6a74d2425b81cb15064d462b08a80a69f0c7c18c837101c94d3656e8aeb269715845665349955a4d1e5558561155d4d162b08aeca68705dc0bc831ea67b017c2df933c9d272f0c7495341a4d22a3a99fcb11159e2bb458590ef16294cf6637805ea677077c03f5339955a072c541533794f22c4c9138a90a66b0dc4977533389fa004a998c0bf00f92d0e55e8aa916162c5c5a18a7aa4330af490c52a380be16fc951532f89a21162994c2f705f20202130c2610b514b3e042819d1af616a295acb01162e321c58952a380be3eee268845e986b29cc9518afa88232b7c5768563162d09860b6819d029d017e130805f08224b3c328865b253e30d42298525256a115499493210102253c97986bf0d760b4c3bf86f104a60e7403592d91f76152a994c525253e2d8c8528c810102094c1ca839f0de20a4c62387a50cf61dfa678cf3f07aa0f5c1c9806b098a1bd261acc35034a104402f92cf0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x24a45e093fd192226f41928950a7fb2b1c2b38ae4a7f72a9c1f892fe9c4b43dc34792451c4a0e443a5876d0c0e4f5c78f8f1d0bc24fe61b68d4ea7ef433404093f58dde0e443bf53f39bba25c46728c0916a24c7c58452f19f8e2c3a1f0c2ef098a0f84864865b074a3444995814d0d16094c12792f083b7076c0e18f8708b213449cbc525272d4fc603f808100fa40b29f7cb0b16062c5453d8aa90ea601ea17fc7cb0fca0bfc146831aa7db11bc55953eb83962a229f3cf8727194f0e9c390ce83b7116c0e1c1c303b64f0c40f922ea787076c0e18c6f19c3207c40241db99c216fc0ed53c18ea624467958bfe8a1f0fc46d242ff8f961f9418e41db9222338422a81c30d761afc32d86510d1e076c2878b4505fe4efe0e583b5151e2a2c531898d14f94d86292938d246235ec972c0850671143e0e186510d7e3384292891125c90bfe5338ab5157229fc9b08ab683b71494972811307be152c2878c810bc24efc05882ff03b61bc43bf82b1052601ac06e84b71c6225f445a92fb03962a2c5318d9114f94efe29281130a960b4c96c852502264f0c308816f0372034c99d93bea5cb1f5c9e0491199c214940e186bb0d7e19444888d1325c94e9e5518b05131a29d2972c5251e9a4b92689c3910226344a488c1c30ca21afc35d8ce1274e11544888d7b010a4b92488c525094a0b4c48887e10a96438c07081989223383c7138910a74f14943eb8d54a59746bc0814ce183861aec35f865b0ca2017c7bb8c6f19c24b2a964cb0b162a29ec5888aed15be4b24554538f8fce0dd40cc52cb89964c0c637865b0ca2019c6ac86bb0d7e30e49f3938f0fa61f5c965538f9ab21afc35d87790a5a11d49ad92cb274e4e3c9f4c7c9270a4ecc1ba9098a7cf35649e5831f0a5a4e329f2cafb14e6275454553e385da0dcc97787d303a627729f0c3e91541244648a89110036256449c8ffb12ad4f7e1668d14a7970c7c18c837701c935663e885a71e9a35629d7cc91161d45c68b88bf0a72b2fc448d8d348387070c9c0c5bf18dd4dee55e8b0b162a4c663a98d34a5d70d9c6a75185a30a3fe63ef8fd386da09826c8c2111b2135361da83c514fd14ce99f82738ff61fdc6ca86fd17e22ae2130cfd314d9070e13085330d7209cc0e1880b075e194402f868f1a9a149422a92310622404c09791671ff22aec5878b13154e0fac1c4874f2795353635c83af0cb61a3c981845700ce132c6cc8d4d15762c3c5898a790e9e0b341f58d35130620fc8208417154e0d2c3ec82ed06864bbc1a08e49270d479e73e8d349a9b479c6a685a0a3cf14b46a693a68a67070c40288210d9109ce13081c30ca2017c13986b90a6629e45898abb10160ebc16692eb0a4a0c448f38aa6a5d72aec98193950dea2a9c11e89cc8a6709cc13086b903861944347880b075e14cc292845520260c447fc51e7a0822734462823d17821bc43a58d349ff3396499487df12ca20fc8f38ff914cd0c463ec83110fa5479e0e58a6307d648a2299ce072606115c29993af00ce132c00a938e9ff32a54753c3f1245109ce130827303851b4e5558567155d09ce402880b0cb6194436487a11c4a1bc498182831c9605d47bf41c384c21a3c0e182730d723a9c3698ff8968b4c64673937a8da714948f38ed721c649dc4ae896312b630245f0892917824c4c98c8b45160a2a8454583fb0da52d165a289bd07f62c6a933c0f51e612d1655b8a75168a2a8a7fcc68f0386098413986b91d4e499c9818ff924ce49dc4b1892926262c646a683eb0b4a04bc975526795762c3c53c8b0915ba2a9c57582e31ac618742898f049ff3070c1308ea71ff2115c981865b0ca21a3c61c8d4d0176169429692669d4f3fe40e192e51d4d04761a0811d06913b5e9c08ee71dad4f761f58aaaa743057c20f4ea784c209cc22b93030d723fe40e1865b0d1e3a9c9d04995801e26529d0d3030d1e4e2c72c87df12b62f049d085e11a9e4a7640a929d25454e862d292670a5a1682753cea706724c542d253899d963c4c19f53159a9a4e2a94ec75b25353a9e17693a084e73fe40e18261253a09ca71dc6fd0f2102ee98a834b0fbe256c5e08e310bc2169405d938884e74b9413940bb8f960bc405d4273a69a1a3c2bb93dd0bc209344bd897f17c225247538fc71446269c56f827315b5093671d824d156d4f7632d845700ce4c0c2d283391ab24e849a953db95762c3c58b8b1307d61bf43a78ba922254f466868d4ea79b2adc6488ab4a77b14b49d953299572072c54742738dfa3774694874f0f221e3c0b284b904e54a76130805f0ca2196c0e18ff9279a1494364929d265102d605a803aa65314943ec93bd26224ca43e9529da53a4e1c2a551a1a3422a3a9e6c82508ae132c03393030d921f649e6915f0b4a17bc9719311044648ac9d885a6a79b1f649de93110bde181a9dec9070fb2088c03f82f906914eae99c92650ac612da7fcc1c3010a35ec7fc85251e994e2e55d83eb25fd3fe60428d7b08ae132c7fc537d8f923d327fcc5f11ff2169294dc3eb156946be0d191aea3cf2aec9be92fea35f066c2d24e93a7562042126ccc71571070e13086512536070c9c5852502263a4c9cc854b049a003c979894e9d271d2c3b791e7002246bc78f8f1d129e34d41b68e92a717098494d8455038617c4640938b03261e843d1860ca537) (q (ReplayFast.packedGroup 6 0x17bc008435386a619ec36353f3a4aa2574609927327f24a0c5a18648a79f2c2c9448afaa5ff3434408467f961e2c5c65a8b0086a7076c33f90b10cf6194432d835303b60c9417d87d302361a3c97f8eb51e9a0bec3ed85ef27d14bfe17d81bb0702168499884871af6099ca0684d9040e4bfc9e793f31f6b3ed457353f38d9e4ff297fca03147e2c3c58492ff0c3a0fd41f98c910eb601d4492889b1262091437153cf9cb21f7c4b18c0912524f3c5468a3713f62c144dd8ae716222b242348275101e19d29e7ce590fbe258c4948c9127f919fe0ed83250ca20d4c17d87d30cb619ec08d805f0cfe202c1ea93310bde17c49f487da8cff194417d87d30cb619fc9988eb51e9a4f3c2f7925aa79f39243ed53318b42168c262814500d519fe17d868f049e50341d282071c920ebc998867f154d4cc69bf87df12c6256c4948bc11a1a204c34092991d230fc4551467f961e2c4c9f98b1686a719ec19281db0236017c34793230bc23ad487b8955129624e44a98e91007600f41a58353067e256233dc1db00be19fc70390930cf60bec12d8011249f052c1d64999864a076c79e83d5101519ee33f899903b6424c3188e07064a046c347845b1f0e116499991b521ee3d3437786f50bc225544a5803d00761d2c33d83a3249e353a81cd03926430bf43e9503992aa252c00d891513224baa4ccc67f0c620c940ed805f13320bec728867b188d2666192867f03b6424c3189379008e381c08d89991e7e20141ea83d706f63cf403585ff0be21154990920921ce40e44b04999864a19fc0ed90930c624de435c8e070236017c34789990bc24f3c262859d28221f2c1d383ad050601ac0ba912f03464cc2897c5e126423cbc50c9109225e3c7aa08cc4705fa255400d8b191322353a9e7d0f70dde4f3c4aa499983b62d8c4cc467f864a19fc0ed93331f0e3d34347811b21ee504422c8069040a0bec2f790b6a82311044aa894b122e254c48a861703da0d9c63286489b9f331c3a78dcea81f13e427e868ca8170bec85bc63524b6087c008467f864a076c08d86510cb61ae4a05923108aa052c0a6814500d645643e9867f216e503612781dea16f456404093230bc242daa05c1db064a194435c865b02364c0c87b8f4d0b4245642f085ef216d45663e582fb220942de9bc868f0fa619fc92d89550036254c58c874f1a9d0c96292845b0a4a0c94a04852d0f9a076c35f930327ee0c9467087cd064a149432d8f77099601a4033940908ea4c0c35f81db0236017c34790b70ef21f443e68d1d26b6496c1f28dd0a16f14b43e887c90a22252c01e894f00763f644b3801b12a60d2423490b705b64562a04c6bb08b50c96292832508b52d0e5a18a7aa80f0b6c699510580fe020403e93109c4b0fc4552468187e22a82192d1050d02149422b84cb26061f4419246818a4a14b44da81db1016149422b84cb26061ae432d852d0fa21f348668d1d1c4a17bc2d2839b03be1a0433e935aa20b196c2968525220a501c4dac961136a253aa03c1db0a4a4c0c22b84cb00d2019c23a811b00be1b241f28d1d0fa21f341d38dd10b36496c30387a126b5500649886dca54b0f146ee510583b642c43644dcb961a441453a418584b60eb208dc1db00be0bbc08d818509a2151c8ed90c91b964caa925ca9f07e24a920c2c1db023614940c2924b05de11047f080d9280e1af45c39281122a50047b85407823606147f080e10a4a438c0ed924b08b2132c0cc940590461b12925c2ef0ca2196c22a87d30fca432a697d1e900d5061608d85250a96036407090e303b6017c9259405280e3e1c22c93331e9a132c0c285ef1a5e1ebc0cc540780be076c08d85250a96492c36554058a4a152c363924b81b20384292853105de1a3c32d845521964324035834b074a3444129824f029625544a993230bc2492c6a7801b0eb61ae449c411b98de046c22d540383c21932a00c9171fde006a697c2ef0c6a004410f8255057e0eb433d859b0fa532d665a8d2ea7f32c04538926b27f14fa6008821d24b54c9e587809914e945be5728a6d15ce45bc54d52ab95ae29ac56c916f153134760a585f10b490f8656b856315c9046e0ed805f07c243dc17786510cb6046c35f86bb1eee019c03484cb27960ebc87b910d05de4fdc9f48d490b4e0e6c3478d1d040e077c9559326a7f725f4672933ea7d311d43bc935b075e43dc17793fb0be2166c9f483ad1a3a081c92d93ffa58a097a9fdc68f075e1f2423a877926b643dc17785a50c0e052c1cd87e7270a347410381df264e0fc485b4d1d8d1e34342878d1d17fe4bce4be897b19ca2f8499f8c911bba2c1a68ecaa1154a2aa45a88d1d1bb9143e5648b0515ce2a8c234850e8237076c02f83e1221a0bbc08d845709960c92978c74f1549389632d865125c63892192c65b1d82209432881db21ee1a3c30393d70bc217bc97183251c4a1f4c33f925b129e01fc97952ab87e2256292dd2ab002138963e48e4527624c42192c6ef07221d2c78f93f91e39046e0ed82ef00be0f8436490f70cb6115c03384cb00d21944712811b0bde17c44cc801104aa0eb40ef859b043a496a08dc4750d1e16842d286090c0e14440a581b90f424d6c9ff811b25e24ef49fd8b1b27fa4c7c30e896312b621744948bc119220c944de53ff8a224cd49fd8ff91f8e2c6c4ae896312b6) (ReplayFast.packedGroup 6 0x256c33fcbc1067b20543d28cc71c490cee19286c8866f1f6c19d4325823610bc21981130a563d342d3805f064a0cdc19e87af0f4210bc29585a707360e647a684330bde35bc009433d866e1ae43d787a10f5a05142f08433085a14ac00c805f08821a3c19e82ef074a2e6c034820104be0acc34687d906320d2c719867f12430fc4553467f8fbe25744ad8c13178219ac3d28e2d0e063e7a335cc5d153d0cf6219852b067a113c9bc80470bfe0dec8738dbc867b0064101806b13320a4a19bc7af0f4205142f0805f08821a3c49083af07320e6c19b867f067a432422785ef00263f1c15f8bcf040e32d4937433d8d1e11041d7867f0bc24fca19bc7af0f4214ac00c801708a6114419d85ef2192004c07482bf04520cdc19e866b1b792f3e562856715c52e6e035899984964b52490c6c70cb611442f7806b0026092c3d34325823610bc21981130a56169c0a28f4d0bc210b402f84410d1e0c944908bcf05de2e6c86483cf099626643b987b9055a1a343ec8dc714f22a9c1f883551875371e6e38b1f86b22c7a6e3cc3b0fbe256c5e08dc718ba2aa26e3c7df12ba304c1f893749333004c04b8998973710cc1d28b9b06a70aac1a94b9b80322e6c12f4bcf9242046c217852b0b4e3d342198113064a051402f8bcf1c1a248408d852b085e3d342d381450866044c192805f179e17bc009877307360e6403582891adf496415f4c5596862c0a5e7c019040610cc2168bcf00d6132c9bc8c550ee61ee415582ad074a1f2c3464c558032004c12f8225074a1f2ca074bcf88662e6c168835305252e6e009899904fe0e943e582f52242503a4ccc4ef09fa1ee2490c11b085e14ac2d38f4d0866044c19286c68f4b3174551435384960adc946806a864b0514295805f0d1e196c22986b908a201ac2f7801304960b4414990c907320cec3ed80470bc2076c3a587b9057e17f419b833d025636f20edd39110222c3c5668b0915d625f430e8ce51891044e2958f4d02260e44009411b86a60c940ed87a51242046c2d085a326464cc45b98d7b07364a041468087266619444cc411b86a6338408d4913951e2a94712834d082d0cee32887d28237076c192835312421e9475a85a707320ebc489928107361784220868f02360cec9398d0d102225f44bd891d17c24b04961433b8bc20ebc34786510cb61aec6a481df040e0cea5b7cae70aca296a19dd27f1a1a3f54979850e82371e940ed811b064a0d4c4908eb50b4e0514706833a9333352493a49139d6a17844cc891292431e941a9832503b6046c02f880b12424c8c99882fb23d1248675a8f4d1242244c17d93f892273ad487b85e108821a3c2bb89530112230c4ab801b0e9e1bf448993f11c5e502448f8c13129e14c44b989452499244e87b868f0ca21aec48949219d6a1784220868f0d7e1af422d899905f60e940ee8d490826152c0608b6f14e62a2c57d93cf154207b449082db069e2f3a5b7cb6f15122a045468a8522fa31525b7d28b16de25f46e48a7496df49cc945897d102249ac3ad81ed15922a8c57384691735266635e86bf21ee1a3c31d8953122724e448a8d49250a25623d2c353064a076c6b787a516c616842d18f3d13322dcc0a5839b051a131419d84a503b6244c31c90b72675244e262833b094a01fc89786f10ca244d23d2c35319c2017c0ed8dc7122635bc02f81db1b8e0c945b7903921ee1e9489ac63127e140e67c38b6f80be076c6e38353064a046c32886bb02261e949818b6f0b3a0eb462382531ffe05d45fa49139ade0d4c19281db0d7e3e1c22d85a707361bcc3d08009122535be1a9832503b6017c33d9039101635bc5b185a11e7a01fc0408253188a44be3bf86bb1f0d35be81c805f03b619ec1a98325225e3e1c87b85a727e21f543188d6f0de944be81c805f03b619ec1a983250236194435d81131a92344c2ce83a707520bf412c807d225d40e602f81db0cf6202c489c3530d7e076c7c390f7122e245435e89390882046c4a581ed1e4e24645e0808100fe00ec01e8325266617847a6833b00d2019c02f89130f8e1f3c1a4912e9d7743dc9f84dc7a19a16740c24d5d8f9e16746ae49139226491233dc2fb1b8d0d4e33d83530d8d30be3a98d4e96df0bf41cb86c380fe44d21a9c65b0ca21b0c1a9832503b6046c02f868f16de3aec61782fb04b637440ef4c2f8bc240e42ce83a707520bf412c807d185d40e687b8f4d0dde47944aa894b0e964baa75dc35316de0c9432881130d86178433d81db0236017c34793f50b3a0e9c0c287cb20712dbe32886c306a60c940ed811b00be1a3c3d284c50b3a4c0c0c285e116de0bf417a839712aa2c649e386f096df1e942ce83ad04a624de75d806a8f4b169c1cd86f4830b0bec0c246c3926e046c1a981db064a3cf412985a302961684252867b00be110434786c316de0e9462292230f4a0a4a5b7cb6316e60a345b786391ca2391c0084b6f92aa252c48b8939122a49540f68b6e926f076c1a983251e7a094c32886f10cb61684252867b126e0a4c3d282b10efd24de1a981db064a168425285a302963cf412986510de2437432d811b1332099c5b1867b0d1e2dcca06895512ae49544ae895b17c22f0449c88c3005e046c4a586510de21d2c31e86cd0d921e0c9b683f319162cdc408819109821c6c49b8851169a259a9fcc3a504aa))) (q (q (ReplayFast.packedGroup 6 0x52c2d4411b8176170c1a9811b1f7602ea08dc0bb0b7e017c35c8651023602ec26885ab0d1e4c0c22b852b0b5205b4132868d26990996035937708224d347fc895d17c23f1c6948fb280bf0d4c05d84d100be117a0e1c3c51521017e05d85c30176134408d83530cb6017c0e1852b085e13fc3d78019002e19442d5868f0b5205b48af814f00d6021404193f5044e099416a829307be2e945a282731a1a25c44b58ce5178234d49894e378fc2472a27fc0bb0b8613fa6f5ca6d15ca2b9c54d821125311a36346841089ff1b2402f81c3085e14ac08d85a9002e02ec0b6814f03260d4c32d868f09fe37ac59587a30c1d1e9e9ca8aba89ff16ac208868d27150cde3e885951ff9017e19b865b0ca20d4c08d80bb09a2017c3d38f772606005c295842d1a9216a40b6814b00d64ddc3d085c302da01ac347923d09fd244e6868796906f2b9c3d6c56115b11e8686482ef279513fe3bc80190452005c2d580e9106e13fc009824b057e0b0414483a505b24b242fc87a112ea20fc8b183c51226105c68687ad1b7120de02385ab0a02180c092937124da1e844b9896b12922f0468688130f1e1eb61f886fd15451e9e19b86c88f431fec1e29354866f1afc32d8353023602ec268930308ae005c295842d0b5205b40a5806b066e20dc1ea8ef70f5a1e8471b87a6866f196c86482ef269e0cda8c2ca6b04222a627dfcc8b151920de1a98651260602ec268811b08ae14ac2d4816d00d64ddc32d85ab0d1e10448c2874b106e3efc584856315ad20de5758e59106d3efe7df892912c649549a58adc906f2bac54287df106e25727dfd25919fe3efc5665259a4ba2c3a92bd2990cea11a456451858176134408d852b0b5205b4035814b085a16ac02f868f230a4934009824b057e0a4c10383af0ff625c46728c0924aa4ebc584524d8a164d6a8c2c7b105a24dca4ccd32b05de0a044cc503994e61a048314fd18c2a312271bc24b26e5336635d845e8f5f1afc22f453394ee2c1c552821124fd143e5358ad915aa3f34541411b8176170c08d87af0175046e08d86bb0ca2336405d858f0b1a178426885ab00be16fc2e285ef0be2115c9fa801325fe25f44bd8ce517c2143c2994cd98176046c35f87af89a216fc22f4263955629a45638d91152d046e05d85c30235076e176934e82370d4c13185e1017616ac220868f03b6046c92b92b50ac62b9c5748fd115c5046e34780bb0b560d4c208934d02361a368c29348823702ec0ed826306a6046c9a684d10b8a01ac91185f10b22178402f868f1ffa092c1d483cf0d1a0bd49bf93d083b70d4c05d84d108be046c91180bb0bee17d426885c500d60b443dc8773056e098c1a985e10b56196c14981db08221ebc4b58cd883b702ec26885c500d6046c91182d10bee17d43dc82b70cb60a4c3b9874b04c6178434783cf03b50d4e2df80ba84c7046c21980bb0b1e0e44911411ba70202ee08d80170a5610bc21980bb06a6098c2d04c3586ea4b2a1a9c80b100a169c7a692d907323d72131cc3506a6046c2178433022602ec02f924d244610bc2958263010640e216bd27325d9098e9118433085e14ac00c80170d1e1aec2f092ff12fa33943bc85a71c6e019413182d7057e081c114927f279a1f5c6aa81cb24d128363eb8a0ca49b14ac22992e8a48b13f43be52238bde17c400951e985de1f4a8f2cadb226b2ba42b28a5c986b046c21784330226017c05d83530a5610bc7a685ef0026169c0a285e108661104347850f0bc2352461a87d50fa60bbc19e92a712fa25ec48e8be1216e2c0c89a8afea16f42dc7168a8ca26b2bf49528a88986b30d4954924b27de11bc712450f8866006434786bb08a235243bc822900d60cf4686824b12fa25fc15f8ce512920b04144933f074a0bbc99687910dfa2c1453a8aa30422143a897c2b1055a3bfa85bce2d1d7229d27eacae71c662b621a9c0bb1046201408d80bb06a617c435f842f0a563f5481cd2b30b4d3f5621793969e93371c719c5610aca293a6e3cac10ade294a679cac515aa15bc52b4a3194da2b946b18a9a86a7046c2f885ef002602ec411842f0a56169c0a2835300be10cc1c886bd0d7e1784220868f1b8e17f4679845f00d228c41778c1b074a0ebc92592ab22de15845648cb5159d28c61f283a524e60b6417a841324964a0c955916f14622462679c823086611042278d4900d60b443dc874b0372438c209928b19e538be3e583a49b8f10bc29585a7028a17c42f7801310461afc6e392b10c2137f6408875b0f49371e41186bd086600642278d490c2201ac11487b10f4637f2192c8a91ee902ee05d811b085e14ac2d040bb823610bc2958017064a02ec2d38f4d25991ebe5e087ae9b7b17bc90d40bb82360c94295842f0866044c2d380171c6e02ec03392e908bd2e6e3ec8f488177005c217852b0b4e3d347ae84330d1e196c2298b9b0d923d349d58c7301764f6a5cdc4530d1e1ae498a47afa53a2042192c325023610bc29585a7028a1ebc5cd86ca9adf0fc453e4c3b950607b45354a419016113c5204b9ba1620c923d7c4511482202a19dc3c519c50c9608d842f0866044c29585a71e9a0c943d7833a933343241d247af828a1b2c346c4330a56017c347845126f201ac34682ef219226641d2468d8bc21a345488b17161e29e45538b131e56331a346c5e124ee) (ReplayFast.packedGroup 6 0x18542b08ce394da2a141af82dd19c552a64d38a2313ce29ac54189d506be0faca0a52c7a6921b1c4118c1b0c2a1a3c9638abf1582098c54b851328ca22ca963c615295229b451389eb15a22a6c22482e328de3644963846311661c5c6098be1130e2e54899800ca95318542b0948ea94f217448c8b94a94b171407452f58ac24bd2a51c1cd00791b6636c8a6ca9430dcc71382ed27c61f4c8678637270d4a262249288867314942df8bd123f60ce42a550eda7062ab26b1ca6915922afc5558a970a2643b46b1549f8eb62b9aa4ecad7293715845635499a4e6303462454978eb62b22a4ac75b15b1524645a8ce52921524e55e8acf14f651c455454919892098aa47cabf153251c453545cd8e761732923c35b0655400607b80c52001164e3e68593248e27f27ccc2e3076a444c1f48f98a91b1cf40fc8664a91707f4332548995723324533548789ee12aaa42cb0729072a946c88a76a7a32c145518d9114e940de55a8ab915562adc81b8aae897b12f49e8548195121854545547f87622a3a9d3cd95274d51f627d84f7087e0202a3dcfb3053e1682a34c62b28d21bc271cc61d1c7151e625289c8a8ef2d4c14183e2a8eb065c0d0812aa2c31fdc3fd83b522c140ae00780112056245a95fd29728ca2a92923c49f248d419695f9064a8e7019c26a8cc4a8cf519c584547188d251be6c88b6923550ce60c98338a8db131c2d4546b955a461472b8a98a0cb320419c9064a8d3367c33254679b222a9a79bc3b517c222f488983870df23cdaa32c2e311d927a61b389e8a8c703e480a54618022004c48b49798e0e25e2a2fcabf15822a04289943aa8bb2b5c5688fd1157d516e1299458822718dc25381129ad71f340a68d6b21f9516637887cf0759272e29589caa8af06040d75455996e26f22e7cb3d0b9e2d5440452cd8a964b347a29230a8a7094c87e45cd8b9a2012a28c49f1f85513e06e8fe0a7b334d49ec544d967a202a8e2d1c523b5512e12d81dea6332c5498c8abca89305bc0b8831aa88f2b6c2378adea88b2ba42378aeca88735e440254418e46464a0e9c20103a6073ca0f540d85f6503242bc46b10ad50fe17d83aaa8431ea4a108c108a6f0b6c30a81ed069e358c29b8924a87b0ad41d3543b85ba2172662c5a1198a1692a1cc5c918fe01744028c111af205aca1bd23120c950d62898a98944328844ae4e559bea1dbc72a45379826305429b88ec99b7336c9905433912a3fdaa18c85f0a262baaa17d0f712c150b655782dd1509017e02f84fea8574c3c9a653db8a1a4f6aa14cfb30c0d509e46a88449f1f18e47c780110ede4e622b6ca810ada2a0aa12c7251bea508e0a28fb325da50860b8860ca327127c866515f85fa457c8c9800ea83f466c24f86f4a83b18dc2538f8f1f7609928cdc2ef233601aaa0dc7cd0b264dda898c50d2261394631c82fb1ca1506617e915ea82f25c413a89a187e62682a0ac8a904e911b63b2846d0cdd3cce20384051e3933667998b2d211d1b1e66c86c6a14b476c85252bb84a24aeaa09c2ef21924fcaa08c08d011e1072827d04f0c913c7e0078f1ea4a74fcc5f69252a7f3404c40553f3874e0e940a293cea7b71c8c05d9130939718dc4e54a11841e1d9c50853d1898219129e7c25300d544c6391849f0b82135a02dc965107e25745f083c900b61fea837cbe118261c5c83791dca2230b1c8884cef879a44c202fc68f088233bc02f510f8502443a4d0d1331341112e22587170c894176270905c9d073a0c82e53cd98262f8448253c783264f0e0b381b8a75f07b487c525992622f846b992591709413e29e830e870b25ec1c2904ea75734d41669029a05225fa9c8cb0719222c32838c06920e10dbe1b6836f148d4e2e55a875b156d4e069c081fd125e3cfa9c0c28d0e4e18ac0fd9013093e46c29bfc5250b9215229bacaa5245229929b9c0850be2360a9b6c93512fd4cce2dc85b71089336666c8acd26264ccc57552758c56129c93a83f90b5205b480e438397c224c41c18ddca4170ed4905536781fe00ea2f6ca2713d617b29abc2ed0cca0c743e3862d0c5e4f0a9aac6590e52431a9a7c61f0cdd2c8e2928b2289bb1374272894719ca2f12998c769266208749b34d3f8df234fa9a5caad2677158c55753338ac213fc56e4d3f917e25f41c38813047a34fa998c1d50ed13e061dd82dd070d3b261078f80877b06b44234383877a0efc1c18ec91ccd33669898cd8a62b29d4534875b19fe29b2989c65700bd4bce1b381e2a5db3cf42d287d10dd20eaa975c815102238943a98680a5d3343440952d5850a0e92966c5250a914b264be897b19ca2f8499f92c3966e4d0295ad1db19014ace25590f6a55710fc03f52a985b62a049db8a62a53b2b3c2348aeca5330f54497528d880e101400852858422358c16d8b69196143f617e90fca50714ac93ac4a7087e1bbc27d93f4a4d3433412d81df094a1bc415d877e972f2e5c409525d8a56168c2d08145093601aa92cc5ab090e16828afc14d16c63ff47d9504f97c2377278ec00f1e392656008801313293fe63e883ac9f771dbc8274fb38b824d5a7c7c4a50eda1bba66cd30f09ff149427f4b4587963e3a346c525017613fe2df85488823128400943539a220eac15a825e85ab0a341f2411b8c5a18bc01d40bb80be046c05d84d10b7e3362132c52b0026)) (q (ReplayFast.packedGroup 6 0x26ac51389eb150a3604529432f8c561c7c32f866126063d7a0a7c0d51046459c6628951156a26dc4fb8a3315ae2a2c55083b507d252cc289834d04ea0cbc52c885f115203b430983090fd203043e4814f2705331655789ab144e27ac54d8a8507d20d3413a88b51f1525465d087c70f9233149c18dd3247a25440a7c047024a06dc0da8741029e197c00b930318de16829c1c7c90f8e168c2d48fb326061cd432f5123a52a523a4a8c9511a7e2a644cd8a1713b62a5453e8a4b1b030fac6c04cc58f921f1c38f8cc50cbe198422b89b1169534fe1a68357149125468b38951155a29fc54a9123149925461da938312a2266c50b89db14fa530c525495187d2144c69f8ca5116630544a88c89151934fe524898f139e282c52d8d3f04e94e0e4d38a2313ce2a0c54c938314a203d419754c9971e1d0414387bca95318ac38f865f0cc24c0c0fe81fb23615086449894ca82b22d442f861d27a13e860fd8b8c9b3f0e446cf86f49a7f187442f433b86764c32651c3770fdd0cbe171834d1945061e45a82e31b62217c1c381871e2e0854197452f916a14ba19dcd3f20ca0cec7d04dc78fae0dcc3f54d81876a0b74a594ca585c60d5c6524d3f86761b025b0cae50aca296219dc33b0fae208c06a87e886775084a54834b16c22ad4559861519c60ddc53f916714ce0cec5554ce3955e15945264b61a84252a41a58ce315f62a8457283e905c6144c69f8b6114b20ddca0a4d3f876a22cc45a8be111da184c6c08d3f0ff1338ea1094a90696338c4d989f3145e2a7c1f48dc706ee2a245388d91298b22d413a4dc795c6159452b4ce3a84252a430a94c5076a371c1bb8ce31581531e2b78ac0a98b1854a5485131c660ddc8b388ed116653062b08262a9532ab456a94c5155a530456a8aad06ee52a2a62c373295153062bb94c0a843208ca1054c387d652caa60cad7134e288c56a8a5127062a6455f8ad10c2a0ed417183570d2a2d844598c1317c222f46548bf1076f3cd41db8388a97f0e1456b5447a88e2b52a5ac85f04e9328e13a88b5194552ce1b080c91ef73dec13a549d85c623b44598e34a9370a340354d9785da14b4295907d2946365aa48c0af02d20392a44c7d7188551ce3eb912ca8d32a5c2b08a9aa8bf2ab456a8ad10c2a523a29bc6970a6d508606a87f0a7af1a8c53853a795064d469a88a84a5a32b8c5428a6d1f9a2b9a363ca891b66298a06ac6c701aa4b4440f85c319761734402872717d24e760b581711b061694275860ca6af3bdc2e69012a5a31b1c06a92d1103e170c65d880528420a446cc83dd0e864d4e0b581710b4a183425282d2a5a303543639283903e170c65d88052026132426793d728e549e616686fb1b9d01e637d80788c9f2074636892f191d035632780d4a1a70b346f840d581aa2b9406a949ca0cb526c5724ffb869e0d9452549858db229a4536906514e90ce64c2909481ab3fec98984ff067203549a950658c3a3c167828c48a007343467f4ffba96a14942df84ff273a41927e7d44508de511c565927922d13e86a3d846f28bd3b6e3a98b1488bb021422e4d539aa62a226b1c4d50e91239e67294911bd5035606a864fa9664c4c27f44dd8ca6193c9ab43859ff62ab21c1c01125a1035698680d50d8e0ce4347857707060e145608ac90c3a358a1c2cd0d070a137455b8a6721a61bf4672894729111f863e387c90f961f943f090711f66168441bc60709d6130c16944dd9a1a0e1441b88e715ce37ac67384dc91cf3f3c9d348378dfa4e9a3d6c56914b50e1655c8b0d0c3a400a1c1c2ed0fae3434a3d87ad1346278c50f8abf15562b0456485130c3a1bf41c28813169a0f9c1c18fa1124a3b6a3d6d47b1a1a20dc3d68aaf135627ac5688a6d15ce187426e897d12f625fc1c28ce51262252428c8517178a082c71c8f53105e119c473848e89bb20444098fc509ba0ffc2f647ad8f5a49d62b08aac8f5b1eb47e7c61d21de24944948be1126225fc6ee8fcf0db920de37e883696a32e945f9820707ce4c945a840d58d8e52d4989833901aa49d469b8aed159e40742b4810714c149d619c94b50d8e03549898d37203a041c9b887530df249d48c38aaaa4eb041c94892398ea6461a8a6c2f12299041e1bb80db036e48e206ac6c7266218ac02393130f921f2c3f2927520e24d5433281fb2362129424f946900d6020c03f944901aa050c8738107017d34de3158665250607f40fd91b1094a51a49628d3700fd51a63bf9468a66318ac98987d706e60bb46aa93550a5a14ac332933103f652f601d8ba4a70f4e1c4ee54bb850e0a2418f54b5a61a52d4a2f54b995c652de2b08ac4a96b0ce4237947b95d22b6c2b08aca998b019c034849f0b8251ec66254b386721b127c2c2ed0fae4cc45d28fa103423e12801ca77154a4afc8015461801e5182a58ca77154a4afc4598d909ff72b6c5358ffb15314fb60f080c125dd4b1e9f68ab886730ce49635415951628cc4fb89b714e62ad494d93e506be5052963d2c7294f2b1c56b856115c94b1e19c92c715be1b1c35f8b030c2a2b3c55e868f10462bb428994a71836524aa53ca9316860b74a5352c786724b1a82bc0df06ee415aa57ccfb124952b62b48a46a9571f5ca5052c78d8e1afc963945f958a2b542b08ae2a58f4b1c9a48615295629a4a2f8a81114a2752a55d4a9076a) (ReplayFast.packedGroup 6 0x40e472f8aa908de2a7a9c3c977029e17844118c1b1b87144c72f93e292ef053c2f08ad115aa0fac9c3864f15b6370c4bb5387a88e208c60d945e9cbf0b8c72f4e2185da0d0c7a39387258a38827b0c62b1ec1399655a8aa11cca4ea2a49ce65152d523e49291aaa07340e4975534da9262bb228bc20714190ede9a68517076e4d22a41c5c3103e1c9c4024ee98c2a52e21dbc5ef06020edc2e1881f197620141488d9907ba05c490d8ee900ba49ca1dbc7c10bde17c42f08577076e520c4db8a3322a62c2c14a929b22e245cc40a85b70b7225ec5f088bd1e6a3e04a46c84d11363c5aa41c5770bc20edc18086150c3a072ca5c86bf065e4c22a38c56115913d762ff90e69a7b0fb46584517a69a178428b8ad715ca3d7455a45178a2e4d2228cc7531a79145e9a685ef0bc2145c40f85c3100a202414883011b320f740b88519243550ee3f487f10fae0de228cc81f0b86201437c82dd1dd21c8428c943b15822b8ca4f83eb08921a5440d82d712f950ee28988ed12f61584a4b88168a332b544b78a6a8a2f4d342f082dd0aee0edc7ae8a27135627ac576917107d60ec42db85b91c7a25f44bd88a910be2f8445e85190a2e14d479a8387061a21240df882e9ebb144c16e88ed12f638f21dbc2dd1446269c56f83b122e20fac8b98e3d098225ec5f088bd076d33d62d38cf51eb94fa6007801327d1508e4ea8bdb1b21505600780130022253a9f4c01112c120c61a691490612079c41853e38ac22a5a9e2c2890f713ba635f8ee8a78725ec69a53bf908a2124414887d018a0c24186835f03e54d360a7934c830f0fec0c353bd878a52ca85dcf9321754eae3a793aa9c9b1f547264cf18e4e33c29b7c7d727c5350640f8d4081930b6c06444dd8ca213728acc2fd22b1016617d80589fa31a547e852d78d3a4b5a982c63726dd48be3c19304997f1f6465f4c77a45e31da636c82118da366c6474b67865203e407b8b6691e3428c4784fad81223eb28afc14d22bd0fb601a83ec9c9b18d472653b18d5a334a6dad0a31b690ce61a68338a5531f04954539d80ca508a26ec62909b94a161af9284a07f008c81f51598f9e45621a9c2ef06a540b6009902ca3ef096c8fb520382ee480a8bbc6e922ed474e03491d280b3096c02c539b8d2628f27fac2ef1fe900061808000a057004c8154a118d2e28424ccc06913314d862a3936094130694504536f8f9a4dba9c0c52b27794d4e17b93e8a4b70bec92d52358c3a48d28dfc019237d39560328e54a60b19a468652bf85ba4e6a65fc635197d46d629291b49c8718e472152838c5e523282ec4b120b949ee3e693b09daf1f7476b519f85e2467a8d3c087234d3b163148ec4a4e30e649e24d8b885e362a85ac29121694006046808f083d3bc63938ef09b07027c123414f829e360c800881f0b864a0c65d88051b324d4c59e52518c561c9c9c08660a4730fac69a8eab24c1448e3e6852b171940e695f897aa003400440f814ea04b2b445288ca51531401e2648742a003053c7bac5c3250632ec40282911b324e741ee4d83829e20746c185c300b9360e0a7864f103a170c65d88051b3230440b8816b0c1a142c6c14ee9903a3bdc3988ee9100a18b4497828d0512362492887bc99c7338c5564f37861250ec4524ee98b9a1cc46114ca796d219d25eacbd50d461a6c53b4bd595961a745344b5d97aa2aa2413c51f194d0cee3158d54819303241a88b5c829f03540a78abd16160cec4138edb1a6a25f445a8bd529122aa25eacd9114f5209e576882312a249ec567433b829e2c2c5768adf157a035454982dd07620cec413947314c232244528bc12631209e55e8a9307620b7456f85131616281c55483e9069a400498c800112fa260c454885f107e35d413888268677053c55e8a9307620b7456f8aed0a262c2c19d80d517aa51cc53d8a611eea0cbc4528b110c3a21725eac14f15da2c2c19d80d5065e2c4430e9492829f03540a794890676053c8038bd5156a2ae454a875307e2204c4be88b519ca299c34e8d2d84220d546968cec97ab035419d814f200e40e431594bf07d63ba45508b0714e60b8c89f88c7118a3cdc5e08bd49dd30fac315902506961fbc3e48ee90f820b8c17482eb2962266c50b89db14ca1d4c34e9187272a369c38987150b722114414846b153540961f5862b076a48e4774852d0a56448c1f583b51a6a461c4be89830df222d441f86612906105c0fd9024a4730fac3e082e3296229943a982cd21a234d2774c3eb1dd2448e3a587531e6e22cca414ee9876a3ba281cd3c31f1640e494b9305247140e67c58d0d1a6a461c4be936305c65052803c0d5104652a44a8929311cf371c70c9007116a4ed4891851311ce2a84171903891cf38649389007116a505465293d104c61f04532875b0d46239a803c3eb076a23244b8897d082e444c40982c10df2401a938ca5b1496293c523861d28e1448e8918ad692a30ddc3f8414f81aa49c4a398951029e29342b28aac829f0354938947312a2053c0e58a830aca2922938c14f22ce4efc4cf8a1b156a277c9388a7f152a0fc4a474ee99a6a4e544bd85ab117a3ba2a47c34d04ea22d442f83ed21293e2e5828b071a1a3e2a9e1cad715b62b64a4a8f8b8dfa461a7afc60d27861692662ca4914ba296c9138a46829f0cec06a88231ce6053a4a8cad1155e)))) (q (q (ReplayFast.packedGroup 6 0x41fa901c08501061dfc0a5903f29c606cc0cb901d28b601aa8d7c085036a538c02391af28ea06841bb8125240603a45b185c1197146be04281b52396052c6e19419034e1d34a7287d11ffa3ecc8d794e78c12130c9b954e5808e168c2d487d3228e171498182ef01d23a343f3812ca9c70214041877f029618ac81f82d30c1217147d9901d04a64da4a2c52cb8296020c17a840711ce0eb47fe9419074e04047d9925d259601f419d81d526e62834a70c06707c9370e40f85c31976370c7e184cf0c0d537e03380650e9149be5858a7b1552084493754dda92a2b5aa6dc6bf0fd153664dd89fb146e211aa6bc9b313e628bc4235359a6b225aa9c4c40d27112d765ae8abca9ab0bbc9e581452879451e3179146a87b50f41d554d38f7a1ecc1588096a9a353445625325961629ec56792e116222aa43518ced07e24c92a68cac7292e29a403d8a96a97f2c2c53d8acf0d4652fa209cadf16062b3c22484129e9f0bec7a754cf8fee322c7df8703151137f66fe868110294ef616d93bca99b204c4de8fbf25c15216a428ab8a9972a7c6c88a70a987299c559807b15295306528835715312f565ea8b0714e61ad456354bf96222a4c5858a7b250a2aa2a5ecb1115262c547e68a7aa9730bd456d942f0a1e0f9c1e9936f29220e9aa5ac3f122b552ce2878adaa2b74c945e2402b9a1a4e94a5594b1274a3434a55881912fe2524a59802b296a01ec8ad54b5960e29cc766c6fb1b6500ae9d28d0d295649cc40c897b2966261c4c1883f07e250444bf894912fa22a448e85330df61b1c6d986471c5a0b6c76689d3005552ce582807b14e952c61a6835514c552ae53e8aa3154a3f345324c93869a324a40cc8190d0220646e48e90a2ab2a8c552915514c952a620284072059527e1468204a933342c975549385220f925bcc29116f1173e2e78dc2a91b00ec01e8344a8bf18ac689945f0b4d3da67b487faa88f443c1d2503fa88e40faa2fc145203940fe3158729093e40fc96993f4a88f1ca48c94d1b92fa22d46728d1b064d51169e6897aa8830b9c417542f95aa2b6c56c93a980f229aa9d2cafb15fe29c434e924a9033343440c524385de18e412d938724861db4008814b07565104864535d829a1f346b5935d0b514e1e3b7825924854d7624f90c896f31d246b18b78a14f1f5c7ad8519007a52f23a6c62f0c5a429c00d895312ae24543a689389247019c491534f8cc2198c26987a1124701943a2474d8e9a1bf4491534d8c560bbc0fd944aa66301940fe8b8ea5330bbc86490cb063607f4a48835288a3131422884d1285d462e3eb837305de35247ad90cf0a5600ea8aac2cd1b9d248e34e92d712463322892c377207140fe3158729093e0e449fa8d1326ba12542d4814d27ed40e617790c921960c6c0fe80db00d53e9e31582ef03f6096c934872b0e52466a7c7c665017619827c5cffd04bd3e163eb82f5068111ae235934e9ec31afc7b04d3d85b60d3469e864e9ccb0b6c42f4cb394d60d7c54c9185196517362e68fc29cbf20fc20e4e2185b60fc41a68b66858b0b143c84dc3900a4a644034d3795162a248c58a9299eb129c1324b93894e1bda4bbcd0719151d5667288b505b6421c42f851d0a3e4054417866f0eaa2152473c7d705ea45541a44691902a20441f3874b1ca1193e16d83f1069a52d228cc63722490e165688ad715aa2a64a4a8abf07e21a54a4c433b894e096c03e4187a88a2b8a0a7d3a51551026e9a4814f0bc24e9c04d833b030e2c2c1f59173102a1be44c1883f070a2c1c7c5862b14e63e1489f8aa0870b0cec0c38b0b10461afc28c89510d9a239a19dc81f26ad061e0a785ef0bc20cec30e85191c7a25ec5f083850fae0dcc32789770ac2061c573464f95a22afc94a933128e64bd21c2c33b0c3a14640a785e11c7a25ec45e8be10f8217bc2f883eb070a193c51389ab15da48245f89113076a44cc79a82950b6e52341c3464f8bc238f44be88b52981146641186bf12a252a44738b108677053c2f785e1067638f44be897b19ca2f8432787d70a3225dc2b08aed15d20ed48898ddd0df21a44573497795962b3c1da91131bba1be456486919a6e18ac98193f48a332b4456d8519157d193e19d814f0bc238f44be88b5070a370c7104385870a2b7a19dc8230d7e25446e394a911ce4d320c3d331067651cc6cb409ba74e053c2f0818715ae2b94289809b1616170c40f8cf5215a2a849398e5e81372b5c57d814f15ca144c2f885ef22a628cc4db89f70bc245c48b985ab0b6e16e437c870d0e061c644228b07160a208c7c7811300fe306c04d903d1cc9061e9d3814f0bc225dc0c3864f0b86207c40290ad0df249cc6868cf507d640e440d89eb15c62ba45738a9b12fa1a447d382e3123a33945d88dcf1726084c165903e99eb207c2e1880920262dd4856814f0be21f5c1b98e631b2e33d281cc5130ac20faca49881a830f053c2f0818715c638f4a22897d104622d460d8e2194da364454d4187829e25dc2f085770a26388430987c10c2a49cc5818a2f13660ed48b8917307d638f42db85b90df225f44bd8be1117a3cd41c38845047a21b444a86f5030e1664a558a9e9c4325dc289814f0bde17c42f09387207215845678e3d12f62f841b987d7205a0ed48b89173258216ac37c8e2102260ae415e8ba527324fc407f8e32a073) (q (ReplayFast.packedGroup 6 0x3ecc79e403ba07e50649f994130076076c0c28145203a0b547bb41db929625844ab8959129e006c044802f1272259c461869b0ea611a428983f10c9e0fb46d2403b894e0fe47d990b526ed00b62c98dc300761b04016920303b64a9c1f892e912fa53445ea93a508920b5a0edd2030d824c2c0ed87cd0fa214ac29693f104b6077431f840f0dee47dc2cf943c83bb14b429587cd030a394433d859f0e960ebc9fb86f90ff225ac5e08bfe83b71b049858f4f01260bf40a6941916c61f4c1f385ab1ad64d741d7945b018202fc07687fb12e2247445a8c931aa5024e9f88637094e0fe42e0845f13fa272ca3e8476805b370c01d86c12616164c0ed8779254e024c295852d27e200b41f38d771b4d00b6296802d0b3e16540ee402d85ea0eb412a81d511ce00b47c241dd8a5611d429687cd1a1a0bd42d28145270a4d6c280850900d6093c1d283af051a4b04a06897112e6081c672894917aa1e3c9c8409383b6370c01d8d0d254e1b0498585931a9207741f384051b4e204c1b9897b17c24b043fb83af0b56024c2d084110c7507766a481db0076336c6e182f50d824c2c6cb93f103ba07641d6834929da3e126cbcd0d254e10f42d085ab28f61fdc4b8897319ca25245ea8cc9250e3f3c53941db85ea370c01d86c1261614640ed87cd0a5a4fc412d8d9707ce52a425293f70dee1be43a58d77102625f44bd891d17c22cdc6a94d978a5a4fc43e681850cf605142cf93f7292635de1b98d970d871b14a3941db85ea14647a793f1029a50642d484a5295100ee2c9803b1f663f646bb840f03b61f3496281f92559076e01d85c10d86164c7ec8d77081e021c65c83e70b56370c8a381db29cd35de3618fd907ce00ec7d985c105ea489c3e6852b0a5a16546bb824f03f20eac85a8f76a44f3f641f3803b0b8216ac6e186c3228e489c974922f92fa25ec6728be1267e322c9a0522786e6449494c4fd980763ecc2d586c31b86506419b9147176a506c0edc62d0fa60b6417781da8e8b25c4a3a8ce5153617e68778a9683b72f5468694bf0bf2076c3408e251d22489c4c241dba97e34346d3881326c64cb4a3a86fd1f7d00ee6e186c30b262d8ca5a87cd0a2200ec1f38d7703b6103c95681fb1a1a52fc6d38813265a4d8c4be86fd116a2c144dd89fb146e34f454641db9b862d8c1f38d770a5611d43e887cd0ef24a343a281450b3e0e549ad850900d607e40ed8f770df2369e68692c910251d165b18dc30b4a4c0c27584970e8a019412781f907563ddc3d094928e8b01ac3a286650c12073c0b883aa9aef14ac2888fd912a6253c00d8967245e2f24234869b1b4d00eea5a852b08ea1f445b186c30ef2164c6e1803b28364ecc0a2859f1aee0e94127825500d60044284935a9aef14ac3e683af1aee0f9416a949300d23dda6bbc1fb22464c4c85c86f9264a35dc5838aa1160a51d46ee4d77a64a2f546bb94750ff135de5528d7714c94c965858b110c3a4c929d9c5a51ffa0eb49818255039e004485c84970e8900ee29584750fa22d8ca7581450b3e00ec9c2935b0a1201ac22b824f03f20e9414890b8a70b1f449c293b329db0dd4846403b8a564b4c01d54eb8fa22d8c2d28ffd075a4ffc12a81d50022239c7c284eb0206047e08f8608a96b2d8c3619147296a35245da862d29d30f9ca73c953129e006c49c896708d2539634d915aa96b1b0c8a393230b4605142d08b630b260424a0d862d0942126c92e87d305a61d3417786091ba6011c0dc81290fce181aa0dc953129e006c49c896712b24896234869b29692ed68a382f51a9218b408d92248d8718ac36185c51f664074a0d937704a64da48a384a50b2e129ca2c941900fe1dfa361c62b16c60fe43618bb5028a167c80e93f6976b1b0c3e8903f07f2115c5b1862b0b26370c2d284a505a60c9449f840f253e50f480e81710c11018e0318418927f18ac0c294131ffa0eb43748b58864b1f44a7283e7251a10145da90a7129e006c01789611272259c4ab88c3291a264479784690d360d2c1ba83c504ea369c78f8325127d53960c2803b80764eca361c3f916c618ac93185a31e7a451c62383a30e561b0a2c9cdc3010a052c96585930f8e1f243e585a30b5216ac2e08fb313024c0c0cb8e370e9a1b04901930b29c64a9ca3a87f6a9c74da412990b507551d36331828f0cbd164e6e192cb02961d3436092032616164c70b92731a1a51d496087f7075e16ac5b18d1d0b464dcc24d85110fa2019c03e83a70756073c1f393cb102625f448e885f05b6354aa3ac96b178234345ff4e0b8296539c68e45938e9a0214041877f1b8633d46f494751c16164c2e085c51f663d3c12993f121fa457c86480ea9c1733d40a58b631c16168c504833b0fa247dc1d554759b8637a467a874d0d824c2c9659203010a020c3bf8f9d0b56164c7d98f4f04a64fc487e915f01a20ebc060945a9f3b065c0428e0b1f3a1822a2dc7fb12e224748d78d52a407053c55051af85b60d347b44de999ea052ca0c818500f933d6041808519e91d366e192cb235e052c04292031a1a1d341f38197102625f44bd8ce517c24cfc6f494e71c1537a62d585c10b8a3ecc64587fb197203949a083af05de07f418f474d9b864b2c0a594190e9a04140d381b328b61f4429583ad1ffa01f47d9806b039e34742648de8a8b7168c3e9860505de) (ReplayFast.packedGroup 6 0x168a192c7c91302168a013c02b10461afc19280270bde17c4197802d0a12163431f82af056a30c43da8735233516362c6814529221d044cc806b0a1a3164618458d85de34441d690c9055630c2197c0270be217bc192802b0d7e208c4a887e9065e1f1c3e484110b1a18fc15787bb18621ed42fa8741028a169c98184ab0b1f0064746458d8f961f1c858858d028a2e3c16a91408b1b1f2c3e487c71ffe0eb42e282550b4e4c0c7464411a41250542b093e8866729242b28a84804f0c9401586bf10460ccc01380870a16103ca0c8411076e17042e28fb30e821d14704837904fe0a2471787ea876f18349e381b90b4605c46ef402780560ccc1db83250822163401680270b8217147d98cb90e89009e4118b63004e53540fd81fd0b1d16465b182550496163e92e807e804f43241e8850d004d163620885098d7e208ca1d4411808e1afc858882312a21fa43e387c90f964e0c0a2923d1ba61d045c781250cbe0b544d89303074a168431f840f055e180c3dd43b790463d8438f941d18de2db422b43338d7e208c0a593830fd10c9601586bf104639ca0edd099270100ae3ee802b01370edc04d40eb8dfa373a016d209282a15a484b402b805a17c42f785e1005616ac2c885c31f6603ac81686c12616076ca4c85cd075e0bbca1e41db85ea52a47fe40eb8056170c7d9802d0bee17142e0858f0b2216342f885ef0bc218f4075811b0a121de417790c9287a003a08dc62b04a6407437a40eb8fae0bd47318c1b0fda311c7fe80eb066602fc329402b805a178408d832503b600ac36092a70822024c40c85ff12f60bbc2b2895900760ddc5ea93cd274900ae01685e103b60c9408d881f10120f4c01592a08b9f1b143f441db864a046c01685f10bde1784299902d0d82096498580930b9a0bbc2b2803b06ee173c3e381db2192466c865828f2179076e1778069093e507c37b86f90c7e37540ed45cf805a178408d83250a661b0498585cd0126159401d83770d8a1fba2e6d2030d824bac049897d12f6144c48e8be11aa60b6c42f8ee915f62ce45834325823600b42f082f5064a173436092a701264c2c97f85ff12fa25ec1b9891d19ca2f845ea8959120a4a1a2e6c325005a046c40f8809100a398c7e184c921ee387c2f08d0d05ea1f5c2f885ef0cce169c1ca8349040e2f54a5c8fd50d9e2d82192c2f50fae046c01685ef0a3214cca5483251aba18e475d4533903e173a08dc02d0bc2173408d87d7127e104468692eb12fa25fc672894917aa14cc6f589590dfa33244b0ca6b0ac229a24acd47115b1142620892eb0a1217fc4be898326c613048d087f5115222d441f82db07e23cac84a834d229206f420c94111122356c0f9815f241924fe08d87d70f961f243e385cd005a17c42f0903f28be4c0c2ce893f081e4a7ca1e86f9075e076a228c8a52291076e975897b17c21fe4986411b8b9a00b42f885e1023611440ed92f91a1a4bfc4be8ce517aa38cc6f545ffa5fe25f44bd8ce517c24b0a0edd03f03b60bbc7d39413188e4b1420744518236173401685f10bde17fc22886678a5614b484c938107ce4a34a734451805a17bc2e6811b0bfe114417a87d30c5a194c87b84ab0986019c0cc465385ea1f4c31691470ccd114608d845106e6453487f87ef0ca6462a228c02d0b9a17fc2f08bd525fe25f4672933f12f62f84686811b0be217bc9a08cc5166e1be44ac87e712c21f3429590990cbe4e0422b928d08a1258601682f50bde451c3e9862d08a212ac87b8667a9d22ed2228c06903fe199c981845121ee41824acc2f50fde4c4c4ac87cd0a5614b483e8665039a52324acc2f5228e1f4c867862d211a3c4c2d38405287a12ac7fe94e08bff18ac192411b8b9a00b42f885e112b2011c5ea811b0822206429985ff17ba0ddc7ae45ff92f62f844be8ce526822cdc95293631e5629d22e6c81f0b9a202208dc5f10bde398c1ba85ff025603fc08d8f131a9210147a392c492b300b42f894830c5640fc892832503b725646238f4f28be0bf425381da92b314ac296859b0b32076c5c5863f03090c9601685f10bde0bd46a48f5b0a32166c192494f8e9a197c264806a929750d454d493995ca38cc56b49339502239e524856915091f8654d8593952e12862b48a4a830f1be43a58b968127061c572403b94b229742378a56805b370c2c9802d0f921f5c01d86c124064c2c04992a724e634341f892e928ea25ec3fb89310b56168424386db160a2c342378afc81271f2c3e487c7012617047d98253094218fc207936929c645dc4fe44a18f961f1c9f98981216a165c37a409396c616849318f3d0126004402c90c1051a49a201dc02d0fae1f2c3e487c70b26370c01d84a1002e0534a0c8b630b52103c2e08087095512866e18593005a1f1c3e487cb0fae00ec3bc85a12606128447380190f8e07ec3f08b8c91cf4c0c24384110a12239c6d392e90df24d8c3fa897d0cca22a467281e122924d02473cd0d0d023894748861d0dfa1b6c499893519ca25cc96144a19b8600b43eb85930f8e1f243e5803b0ef20424250941a8ef316ac2e085c51f6614243a2c1fd0f411426208922f25d21a047128e910e8a34a2250c7c90f8e168c2d0932324ba0514250874d1c6e1f843f280470372374c094441195da2c2c58a8acf16224894554403b8076103c94f872b03bb))) (q (q (ReplayFast.packedGroup 6 0xac85880271046163434783b704fe165e20994d1070a37f440c897c84ff020c04390b110461f5c17a8e6303b6336c70f834905660ab41d283ad04fe1ee21dbc25927b614bc3d79459029a0eda2c6c7bb0f660aac168852f202e1d1ca4984c909a60e9487e87cf0fa20bec955452f8e4637d422f8145220e0eda19dc7d705ea398c1a48325a11a0eb215fc02d005642c40138823064a1a3c15f83e7080a0ad4209833b25621ea43a2852f29a20e1492588190f4223244be87190e061c5ca589411180226ec4fd9417151914be043847701064e644e586f1258a01fc30987c70f9e05345b190fd0b560ebc3f6834b0b1a2b5c541852f1965163623a8597018202fc0768d690b190cee20283e724321be4a1294d1070a20643bc42bf864a1a3c016808708ee00ac858802728320cec3d8850d25620edc2ff841329a20e149258819251225c448c916f057e16aca6742bf973249cc0438591057e08a400c8dd109560ebc2d0851110ba1fe464e8e4f25522c122ffc02b2162009ca0c802d0106021c41187d705ea398c936810327020d246a482070566087431d843d074a16841d785ab0bfe1fec4b88ce510324a1c56b949528b9206648e8ce525124a1a2ffcac71582525c5648ac524ae4964492433b9046181c7d9824b05a21ee415f90b51ba20e9417a8228864b00b40438477008e00ac858802710460c94209833b0a1a117c2ff83e7055e0ae43da86f90e8a2064a6887a1070920666fa87250ca617142968f3c8f4349cc21c8c6708924a2c3bcc97d12e22cdc8be88128ca7020c04389cb0e4a01fc102863924b517fe19d850d064a020c8588823283204242ff85c50c0603a4092943a8bff1644197814500d60b443da82bf2926374411443b79ca2272c03f433b90461eec1689428864b020c85888230fae0bd473184052832040c1a482b3055a0e941d687b504ff0514a49402d804e00ac4118325005a09fc1778c1b06761e8c1db840f2832181c2e085c52192511c3d043b78f3602ec3d180850bfe11dc3c0819724864f6c4e58609219201f4a298fb2867700ac411802704fe306c192802d0d1e0edc286850b0f520cec207800f00260044904941522a62864a0983f125fa254a19dd0c905de052c19d83ab0b8a3ecc887825319724f2a1dbc2ef10460edc20794190cce181c3dc85c10b8a3ecc2e6c28f0f410ede411865302960bbc3338d111ffa0eb43dc83d11f662dec68e427f80560c940168823076e09fc3d185cd081e194e0cb860e8b9b00ac8588325005a09fc3d188231cc64b2c2e684f71ebe17140dc860e84ff0edc0158027064a208c13f840f032e183c013802b21620c94016827f08260edc20781970342052c04283e70d1e011c28687a9067616ac2e28fb30ca632e4a688385249603a4224812525162d844b8897d2999194e20982530de2184c3e79305075603041d787450b2e46bc541459788ea46bc2c6c561150910e657189b313e628bc21c8a8888eb2b044f18a1f13462a0421cc5130c9d0cee0a58b631a3a4dcc2d1833b0f9a1bc213fd0b110460bd473192cb0b9a142c23a87b9012e0a24032827f087111d628590b12596208c73182f5284a405c3bc9493087306e41d586090b2e16549268d49087211d21dbc02b2162009c192802d0d1e208ca0c83b70e961e8c2ff86071f660cdc2c684130ca61db4a6883850db3492c9448919173215846f5458d8fae0bd47318d4902060d240ec8226876f00ac8588027064a5064016868f10460edc209858d1032025c14587b10512199c13f82d905f631141d494d1070a181c2d586d924961124381928b12e23efa482c3f11c9d17de2fb8f2e9033206428584109033104c192941910461ee437c942529a20e1480b94930ef20e941d482d905f6181c36cd2730b56165c9d385f7249a118440c890524d64a242248919195a2e6436c894b0a2646ac5724905878a28a240cc6811d221d6c4c29169250a2a7a2fbcf1f0026454c2fb8a188ef337b45bd8019002211d4926458d804e00ac8588325076e50640168823029637a4a6883850b1a0de408281a703663ffc3f6458da16237a40a584130d1e208c0da91fb034e16ac2e08fb3130203b419b8ffd0fda16a416c834b090e163440c874525721de419448198b1a1d14514832924d61de64598c132511163693986811d221d6c2c685131e090ede858941910461f5c17a8e632596199c2e681030a160d241db87b9044e42d46e843258bde17c4208402d804e00ac8588823064a371c016840f010a052c3bc878119ea490c22d8a0900fa44c47d990c928a51de6177920f0a1a43241d59189050a3ecc9768746805b00ac411832512a20bbc01390b12832199c3bc85ff005a142c704876d076e405c7d980e513311de61778ddb0f6a4324a098747202e0a3c9e543258056208ca1d8047005642c401388231cc61fa420987c9064a0f9c2078085029606d40d085a3024a16ac2e085c51f6603a465c94531bea0ebc14487b50e9628a23a2ca9b27c62a62192c7cb064a199e04b827f05120e92192d4190f960c943a585ff0ca6142c70486071f6642d496a46539e3e51849c991528bff02146f48780864b483c6ed87b50a160c940a581451e3e004c008946122a628647978df50d2e17de94289528b9b482471993e88b1b2b9c5428ae317062bb2197c5911ff2) (ReplayFast.packedGroup 6 0x25245e0878f1c4a0992491cbff0749206601387d5049600640648bb48733256484a8b9884cb50bc4098edf21f2252a125c0c9004e1f5462c8dc3004e1f540648cb3220a099435d898504061cfc953868f073226d417a81d30496052c1d19311103216ac7d987f7052625d4160883f082638945478a77154a0d5484444138fee25ac5e08973129225c448e87911dbe42dc0ee942f0892104a40cd25d0b420a4c21a912e84971f5465991050d7626141018dc30e7e16a42d184351f6620641258bad07510e666e18027130a032435d92a70d1e0ebc4da82f507322dcc2d485ab090e074c3fd897112e625ac48e8949126a2f044918b35995a38943c893ad170a3a420e9c1d3155126d65c3802684cb03246e180270faa31042c88cb3007e2cd421684351f6609942d48cf50e9a370c39f80270faa1a141588fb3049631044c292db004e1f5404189b499eb092c04189850faa0ab4746873f04060a4c4dad2710fa5248e76f90b703ba50bc224863b9596104e3a78ac883bb203c19e41d387e2165a064c0270faa077400a801908e6032400887771c89032601381dd1246259c35d8dc30c764a3412d82fb002a052c1d583af23ee1d2c33e80c903be104c1e781d29247009c6e181dd0c76096c17d87d516fa101c0a583ab075e248c3a589b519ea104c8c990c899eb009c3ea8b7d002a0322656ccad19ea2a22656ccad19eb204c4bd932d17c236fa656ca9f1ad229c2064c19703420f9c02380c91f3a529409240c9a4da204c4bd932d17c21fe43868ad515c62a2454f80c914ad26d6656802692471f5400c88a188e61a0a31dcde9124507760ee852b0a5a26d215fc52b0a5a01f448a8917258a1c3483c82cd1e5e34541d7829483bb009c45086bb0d1e370c3ea863b03ba261416982bf19ea2d8ca29800f216a424a67accf50e961ddc797910900263c7c8159079003533d650084a713f90afe67a82bf00fa065c17e92d90c1d22866e180270faa310431d81dd1aee2df4a0c88a116c21cac25380130eee27f26bbc0270faa310467a932100f932ce0a68cb316c535ae0338e0c9ad33cac4094d538faa1a1c19887ee998b12946624d1d85f64a040134cdb8c2e1d3c5bd4cc58eea2e2a65cc4f709e632fa659d46d197132b63ea8019002a194a62cc52b0a5a4412620c52b0a5a2d825bec7a1183e2df43424c35a87a457a5ffc2bd0ef92ed6239859097334bc4a55495992b22a8a5bdc6db26da204a5b6c52d26412d8601e803f0d112cd62d085a302961e8421a803e939711c459a498585de2e1a4c0cb03162a2aa453d94071525259e17d928092b32a345868e9114ea0b3419c494b9dc62b2249fca8905b62a7a49cc7d5044232fc483834109ee30d2450d4191bd2424c0098011007e22822c8c6890d060aec3be432f804e1f548ac910508b61f4c3d7877d065e164493d81450b3e0e9426b949a924739443bb80109143487472248198efa41ca3d8cadb0e9e2b623d7c7d51dfe39140ea924e80c31f541108cbf120e0d043be837500c11e8634490dd0d051de635d86290faa4d3c0fd91048e8f14ac00c83f92645194e31484730ca62e3236cc4f709e61a0a27dc68509f61a22329d4a30d1118ee03485c11e7917fe01d8a608bfb11bc03d8a768beb187436e45cd8d3a33222cbcb03162a29ec03c8b108a5f2c2c5548a9314f63b6ca5882db08ef084464b44758be2065c705445fa87a43f417d807e876f1a7483c438585b6397219dc92329250afe2f88de8805b3ecc255802c845b0bf462041db8422026e3a98c96804f1f74013809a81d3319c0ed8ac4805b09541cd93ff0b4d00ae5718ac515f62a7c9db8a70804f00ac8588823004e00b407482ef183608b43b782b7057a0e941d790c907a214342e0833b0d1e0afa19dc82312a20662116c02b1046009c0748c1b005a42c411682af056a0cec34783b7249653441c2856122dd10e616b897d1bf9104e8648395216a13242d243b7a70e490c9ed8637219243f403f433b9bb61ed4864919b21fa01942e6422d810e11dc14a83af045a1a3c1db82bfa61a492ca688385089245bc65a8958845b0a54864850d10462544116429585de34441d28145029a443c9e5422d810e11dc41187bb0f660aac168852f202e3ecc0cc41dba7ae2bea074c02d005642c4013882301d21d2c3b782b7057a0aec939833b082653441c286d918ce10e454f40e9805a00ac858802710461e0c15f85e103b60f9c20282af05720ad420980e90d1e20544be897b123a22d45f08c5308be1d1423a822d10325342116c2950106021c9cc86f11696184c3e3807f0fda43f41a58379075e042c116447595ae32cc541422d84fe20544bd8be10ff613044c1883f12fa22d448e847508722e542dc87192822105c20c882d10ee22840d782cf030208b4196445f8d1e021c23b86f90ff20ebc95c90fd08be5344944838488bf4f6c22f865281d342c420985e1008e208c3dd87b50bfa1be4a1d87e90f9603a487e858d875e09fe6e6881483b70afc2f0802d010e11dc023802b2162009c411827f0bfa14342fa858d0d1e0edc2cb80270bc200b404180870056208c3eb82f51cc6076c66d8e1f0692081c7ea86cf12711636043943b0fd2398c3e5858d01d2005c95940e99c3a04946e980e902ea50f22c6c7cb0f8e09646db427f857e1784016808708ee)) (q (ReplayFast.packedGroup 6 0x1f25bace5913d92dce58a8cc914f52db632b80ba96c32a5c8208a68966b18a422991470fa60bf45b04b23961e2c043818b1694031aac3568a6893970bbc99583cf05020eaa4dac4351c35264631987d292b30bdc940494b94f62c0c55e8a93059a07b41d882dd1be124e61af8a469247339481b4819878a46ba3ddc61505b646ac0f694ae8f5f1aa4643477981a6153233fc52521c6037c1bb91c506ee2c8c05d87ee8cab3e1c3798f870caa1bda2ced3e51569166e32a80ba801300249bf453388d208441ad80f520b646aa276c2f3170d135e23987a0892f2e3474681ff00d2115a23ac74f2611117e40f8f7488271b6421a87a0873747fc4ee43378eee1bda01ec03f007a01fc5b086870c621df20eed3ad082d00b6013806103ba18cc31a8631005a052c0d2839a805b009c7b2802c845b22d4649402d804e077420986790d1e18a431886330f9e01842f085ef066e117c0a6800f287a053400791b908ea10146b5822d1ffa00b219bc0610bde009c209868f03ba1f3c2f0845f029a003ca1e8061004e077431486310bc20ebc23a92a7066d11d640f85c31f862dd487b445f8c5218d43198f712386006c93c89168827009c0ee86310c6a18cc03085ef08e6104c60f8bff0d0d104e20991df0d0e01fc159822c8827491415b822d00fd0e6e041807d05fa0ab21ccc50700210a2e685881083bb018401387d503ba1af4132828b0a0e17c400842bf8df23b02149c3f115510a2e01381dd00c217c43ea86bd04ca2df41458b61001e092c116428b8faa1af413280130ee60a54411828b0f75099627c84fd0d05077603080270faa07745b6826500320bec940859b057e020c0d281850efa11cc3d74265804e1f541328b6d052614ac29991048527099403085f10a66009c3ea8b6d0fa6441440f85c319763f0c938849b0b4d09960ee8061004e1f5413287d10a56166c14982bf010606941d6818503aa1df481742bf8faa004412a83ad057a4aba149c2650a5a14ac3e881dd00c2009c3ea92c518824414500895700fa006c34786bb0e960e6415f90a7081d09960138967004e0a4c35d868f130a077403087d504ca0e64849877704b21bdc2ce84a716f2117a1ccc5f12446003c797915122123c7c00d874b205641e2132c061004e0a4c35d89850bc235240e9826525824ae41cc8a8f151a29f453183f100f10e660e98265254e2cda19bc1d304ca1fe2158c7f70ff61c3495c42ad9f160eb2149c027130a077403087d50be21e845be82ad0562092c149822d007e0cbe2168e8c85631ddc12c86f7045a129c01f42ad8be2488c0078b608527009c3ea81dd00c217c45be87a1130a4c44125822d007e10b421a82950406352439f92a700c2178401387d504ca074c3fb92c10b560ebc2d38293028a01ac14584d6852b0ac41568684851717ec3f442658cfe25aa125c2b3056e1a120eec061004e1f54043940f03ba1f4c6a4912083bb021c04287d125a6166c110912680c3009c3ea8ba3004e018431886291b864a9c31a86330f9a1f540ee8cb31ee201fc03e801b12ae245c3be899123be4964347894519923c7a0eecdc3004e01843188629254e18d431987cd010a021c040814d28322d8c2d483e7081e16ac27b84f31aa61a3c33c91b904ca07745d487f718a9077623a8ef880c3009c03081dd0d7a208c3b8850b0f761ecc145942883bb20641cc82fb0032009c030824b010e02146e1832f0d76502439f833703ba0e6c8648295081e32e41b985a506320c6c0fb868a8737125c62541dd804e018404280870732206419b832f0d761a3c17d824b1b8607741108cb90b4a05141cd83e70742077c0f082658b2e13b477c92a708262cdc4b8891d04c913b62768595a97a2c0a276c81312fa25ec48e8be125824ae420990f91519116e9688ae888274a9c4ce897a8737088417d80151f0a24e4276938e83bb009c0308085010e0e6440c83371b86092c19786bb0e7e0064a0482fb09b2103c0ee8413293e077c1cd85a509e613dc77f441385f60e941d3824f028a167c625806a83bb0bec2bb820703aa37441d6814503b90cde17d8fb30b2a093c19b83ab081e0a34110940c865f20641cc82fb0032005401380610496021c0428dc30faa15dc27d86d9040e08840e681d5081e0eb46e881450b2a0cbc3bc833b0cc10cbe26c873f08b6077462590c883bb31a41d792a703a61fe44b58bc112e222d41f28267065e389420981dd0ff225cc49a894912e22474a598b351b723f242dc85b7275a428c74190b688271fe44b58bc103ba31a46568e2508264eb41f894aa903334741ccc02700c24b4c1258dc30faa0e6435d873f0176272c8ac87d288eb3b7ca1792a70b2e1fdc4b8896b123a2f0485b8265089207b45344399804e018496980870faa13ec6a4822484973314252877528f24b4c7d985a080c3009c3ea8ba300c1032612987250de1018612582fb00320324013847300c20e64a05808302961df41d581d51dfd0e6617d81cd039e248c77f406184960064013881908e603246e186bb254e0bec00a83af00c2502c041877d0f5e3bfc65f83e7040e074c3fc8971116a0cbc86485c108e90cbe6568ef907323b7a030c3af04960064013881908e6370c06486bb0e7e4a9c34782fb002a07840e6828d1dfe3ecc3a58bff065e018428081d30ff225c44b9896b123a) (ReplayFast.packedGroup 6 0x1a2a040c81f07a620241a980810b9200b21a9c3d3100e202426a835305de00544278df300d63fd405791d2909f01940bb890a81030f4c403880909aa0d4c17789c5050a36740358e2f02ee073c485407fa22a443a03ec08100fe01f4007435385de0f4c403880917662fa439e816d268607ec1a945f79cde10dc34444e5958a1bec56444118d5a4eba1c1c5b70e121fda19fce5d1059063661e876509ca19d200ec7c105be0b844178e95003a215200fc95b168208441ae896312521a8433887c106560c9c0c6861f0cea082c5f7856701ea03dc80a8829003e3b2201fc03f1f9d03c62c484b50fed02261b1827480ef366c406403f96aa405a01ec2111026325c01cc97d0f8201da017c2dd0a3604d407880c31e76213c456401385ba2302008c2db1e09003e789801300223b2c0078995007e425c01787d706ea523419f82f5081900be50c8995007200fc84b83771e5e0b6c78f834b07e2003c0088013082200f41c18955118602240178823183a454c2fb8211064e22d413a8957122b174c02e4039943200fc84b803d0706265420889550026004400780391e263e5409480df122e255c41085d300ba17da01fd2090ad2505201ec9952412505401e803f0ad2425c40f9109122a286448bc4110026004400788c3007202240178f130252037c06089111e5d24560098011001e1f5ca4682f5271124461f8834d05b63dea01fc03d282a26544aa80130022003c3f687d70faa28648a9920908d21d4c1f88da50422245201ed4150f062654208803d007e1f243eb87d51432454c90487530ad2425c1bb8dbf1e5e3c7c4889108807f00f4a0a89950822004c008800f00723c4c9048569212e398c811837714323cbc78f82db007e255c00485d3145a146c4028be9167a245c69989529b7f174c78e8549024248cc90d403f807a2654a0a800f0022004c9048569212e3c7c1bb8f2f06961e0c4aa803f078a43dc8a98dbf122e40ac0f68b78a1ef3cbc4ca9415241215a484b83c51e3e0b347318a1904220fc419c403da82a48242b49097132a1f8c3f3801100261e0c007803d22a6207c884947306ee286479793c11e3d408e06e81b702493c762e9854a932b265478e4955a82a25548a980130022003c351891492ab1a3c0088013001e26544aa87d50fd2208c3ea868f0026003c008803c9f57019412991c099d71cac8cc460d8a3a188c47644cb899613443064b4f86be0b340f683f118ba0b6c675897d1be2082448e88a910be0f041e18fab061618645a7451787ce145a729d0231ca543663ea86291cda46f43444c7d98fa250a855c7cb0f92038485550c5852e152a3aec48b0eba1b6a5f2cbe50fbd402e29384530a9e42d43324b6d96da13fa596c7f7165a3ae25bccfeb201522864da839b0db222821cdc63516f232cc04091de815b2774056839aa187436455450bd87560e940ce863e9b770f9c1d290a6993b36ec64e8ad0a1771d2c9ec50b992f64f62853c3eb273d393e7278aa8a1332bbc57c870315e5385670a8ae0a0fb0fc454e4dbb993a36ea830ce1100d5417e9ec897d116a0fc4196505b8faa2e8281fd32f0a9940de1e28a04a05f3ff48ab83a6a05b174c5c2422d98ba0fc4116897c8ef338945478c9315491c3e2948778812b1c3c04a501790121cbc6cd501183fa01aa7ffc1cd1cdd3fe60f0830e9fc707b4354870d1fd5119e231846716653f6640f8fcf900e20141ea8d9a9f4f20a41e188449ef70f147bd4839a16a20e27d2ccc91a2e34d27ced0ed285d12ae36c84aa877b105c20c82c3077910fe3e787d1087d35ce2378af4993b14542898ae08ef7005c0844303982643e40f3877b17c2185c6b98c9d097a0c0c1e688ed10923a947904f8b900a133c3084f7789e213f43074f7581c20dcc62192ef0636196c0bc85509ee303841bb91d902593d7e04b82ab055e0e927aec81f100e20147a5c5d720253cf63ea86290d7613ec6e14941878a0b344a084169dc30f141f88c8b04ea3b844ba4f0586c20fc4a628e3483af075c3e587d10f9e13ec34287770dca3d340084eff82ea2fa25d5c3f117564c7a0c0c18303020ca2774c2450dc13b0e4ad8bc104992f0e98f8bc323653af630b86fb24be331a75dd113241625c453a8a7114d224746464d8d8e4a36343da4e8383fa19821c1c013070505fe0bf81551e9539ce384870b109139c62b18b2915c9254e009800f0022254a72ec71320bd39660fd8f8e9c8b0b341068f4b08392fee4768bfb064d38de1da8a7e9c5f4d0c9e54e1f886a11ca066ce710199387639a87b69c3718a435c86829c1b3e4c99990ba9c1707541124e0982720e326f5c63513b90a060fd8c4084bf0a0412f4de985961c043c84c5585da040462a4ddf8e020b243c8426b84d60e1a6eacdd5156d376e35886b314d121a61da88689bab2aac6468ab29ba335ec4a74dc38c5240ba6dfc6bb0c521e826d7c3b11d792e664048b991009369e6d790c49b2f478c3ef4d7794263f045074d53a9962aca68ed0b523a1342e5818c2b16152c667d28b19152133d60fd90b897972f2c3ef4cc59622185c5814cb38c6618d403f4cad83fa3b0a413c82711d931663508a6898ab0dc41a14c4b86c62a025ffc62f03f219825d6c69921852e8e5f4806b10160a343304b999b5a3f8a5c2d01110112df65818a93208a29ea5bcc6330c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22dc4948bef1166304c30a8211235607b491b847b1e4d017663f85370d7a1334647878122ce01745628ac115862b1c131851b0c2a402202ecc8f0f0214dc35e84cd103a01745388ab315c62a7c57d846928de2454939405d991e1e0429b86bd00ba2abc5428a9b14da508c572405d991e1e048b385370d7a31fc266881d10b22a2c55a8af10b3a4f8428d83b1114a22ec467885d070e184c939823d00ba1c8437a85ab242d2166647878118fe216453e8a65152a2a7428d801290b3133429b86bd18fe31d4647878110b211a430a91670a62042c8d58993141e29bc5338a630a360fa4a5883b112a621743e288bf114a22e493089d1060e174c0998f79018207bc4338a39095e20ca42cc925182a216428d8a87132a2ac242cc9290c2a459c42c4c8fa16231fc64e85370d7a13346478e3320eb158477ecae3155e2a14536801315c938ce5628a81155629a40098ac6991f2b545568a6b15ae004c5414c7f8a6e1af440e9439004d31d61bc881d0fda1f2463a8c7b98fe174ca218f1c98eb3b2c403ce3325f11e0640e919b18fd1ce604280830f0114de40e85370fd1175e1f58ab08a6f175c40e8739101235e464790af0e421be426687c90a961f5c8b387d524e6009c29b8c9d0f8a23b442c88b9124a247c07482630056191c2b08c3a817f02fc03e4537950a2b445368ae315ca2a6c29b8ae68f7b3bf454447398bae1ce4266872118e9175e40e88050bae1ef43eb87d5103a20144038179099a01ac8098fc30512429c8b387b50e96174c2e18c9d0fe20d2c4a9897d1036348c61186150f8a23b445c892504c63f449da4c2395ca178c5784953a2ce22a44a9859c93a3459c2ce89d116be0c2453149d194fa2a7c4e88a648f7b20743f444cd903a1afc39887bd100a201c0bc828900d61334a694a2d945a20123dec7310d7e20743de8c230d7e207483a4c2398f6308a82ec6a90df633244a38c0901323f345488a7f241e2a1c82e84411fdd483e7e6807907e60fd44eb8a130d521bec664894512622e2486a848b1662225c90781eb03ca091282ec4ff005923a62708245113623a403a85e720b9483e30b86fb24293ee67dc8946a31f472c0338173231d482653a870314e13e9e22986648017002c8338fa7061d481655c8af515d2178c71e4ca18ba63282872c63121c947fe3a58b52a3f742b44e290b51eb93e8600c862f1f4123464688584a3ef367c36c8d8aa3bf0a1c04b4d2b8c5234aa8ecc2f105e601f203bc1fd00ed036e06d837106351cf640388090e7a366a8e9c73d1d0543663148e8d21b2125c23892e2a3a334c48a3501186ee445262bd011063120ee35a836b059a0ed41f5883b18ad44de1bb91369cf318ac38f8e7885fb0bf403e51c5803218d473751c38c56197c3308d9f136246f66c584f70de142063158f4f188e3a3417e845300f92cd659a8e8c8b1f13ec3448e6f25c6163a33ec019002a528c33e86608edb1db43b7800e9e9b0a7c7a64fe5903e398a6e3c197032a0d22461cfe50fed0cfe46489711eb244cc19f48b1810a230a3ceca8714fa2a1454185e30b5e46321a3c71f0e421be41f3876f0dce1db43b5800f033a46f43ce8dc716062c2c554834715260d3453d82db18be22c45af4347868e395e17783aa9b8f1dbc3b68dc7001d25be17190091cad1e761f386f90e961e6c3ce840712de371e0cb81a50e961be41f38b970b5642024b7cb0316162af48e18dc7152625bc53d51c3962e204c4be8c09013229ea8dec197034a42d484051b98f9a1bc427b86f4a35f1bc437b84c909510e161c28c5ca23f0f1488f43138f9a4324189854b09a2153276cc4051db108ce16686a90465466e7e1881d0bb642ba8ccc37701be04a28c9c085010e10327a5d0ad1e9627128c5cacb159e2b142378ac6860b247447c885f172a0c1429f518987560e940ce840ea2d31d4c7db515f898e46a28acc2fb1a624a02788d12f0a963c4406bc0d700f92d8e1fc8b6300f90d0e41192ff05ea1f5c40a88110d220f9c3a58341068603fc03e86371b6e0acc11351579ba640ba8a9c2ed266a0c6c4ee81f707c545463eb82ed06e6433c04181a1044e28328a6c62918d6198426990c697a714ac5e9514184b650fa74bc76707fa204a30fc61f1d2d1e9e3d38b16a2633b5c98b512fa3764812893c6610cbe07f422a806aa2130384883c5d50a9544163a78a5aa1ff003c112940ea1fb484437790930932003a824c7d120913e5e31884c923523e5a851d0a3136543de3e58318a12f1dd43bb800ea0571a1427d877ca02f14b4295807c9feb1d3c5894fcf8fa215227cbc6e50d053cbe26186ee9e3f1c8c28687b29e2703842a74f0d95ba16bc57b47738ee61dc40074f058c623c32765ca53158215bc5684ec985162c5a6ebcaef0d5229ba1fbc0e100d503ce171878f0f22140c6eb83f701e62cc274ac1cd044938be06f8f1c975f00cc01a8baf13b536fe40882a910292f1e35e81ca8bb307b42e98f1d0a9203042208bc687af3f3c5f485d907ae20226a9c56f149530767db8a9a85ff1f244a890e301be0bfc8dd4bb3900a197c516c4d1184528663c4841e938b20242ec8df2932b3e5c5374957a1d62a124aac6f316a61ee421e850b0951254e45a885f0c2a354a48bc4d30a91230e043840e91830dcc18d48ad8cba1542427d0430aa10d4e2a4854b09a6) (q (ReplayFast.packedGroup 6 0x1f5c1ba87ef01fe1c3c1a18a8f01be37cc2a68527003607ec362434395d22b2c2288b0708d20c0407f870f0fae0dd43f7868f1cc63f9427f8b1515ea178c1a1897d12f633945f08bc5166e2c3437c877926510d0e1ba84510686481207fc7d706ea1fbc361865b1be62a3c0e580ff157137ce06f933481ff398c22887d706ea1fbc361931315ea2ba42f18657160e1a3c56582f5068603fc4be877919ca400c58646c388a21b0a6eacf6d12f936b67c38d7d20861bba6acc2db0c2a0d3c34b8e9c9a7f08441a786971f9532cea6290949883185401490eb12fa0b9417388b519ca0cb4a318c2893230d5416d8990986f409c187477985ea0dd43eb84511cc6388c3bc4b498b0e16140ab8425169127865838aa51c4a4bac4dacce916bd03fe00a80ff219d1de617a87d71c2601f496c825b23721bc43bf928d1e8d0f562a983d516aa36744024553901217746f9445188a2104c40f8b14882751ec22887f3008e154c54783772022037c4f0905723323dc46878aff18d24cd420982ed0202454c30281e1203627742a88a39075e0064220904321fa4a9c1cd455395d20c043bc932915fe154c35d8af528e6178c4da477994ee0d7c0f6830126522ba41e2855315ea178c3bc89b5954a4cb462e47798c7a1f541ba947305ea1a3c5bc86f91c2e18c47118d490a5201f4110825b068246e49464553947627fc4df85251fc2030406989110826352455244519cc62ba451d89ff137e2a941f888e115fe26d41a5837714ee2a3c16d81ed08be2c54565804718d230dc55c947f13aa22ac4528561123e2f045a088bb15b626943bc91ed1b1e421c1c380ed01ee155c2a9882f041a08f4811881b08a221543a587610c2647045864c379be23f6401f8af50df22c343bec51b0c2e1df24dac7d50fd926460f6845e88a30b6c0f6885d08a11df616d81ed1dd91d0e27a8b8a8ca7436473f858e89db181468744c9986e0c1a22fc275078a3802204c3f1078a09fa1cdcf1b0c990a0669f8a4b06c229f2126cbc127b103962e180131c6e009c3ea802d01ca207c4708bdd1731039640f80e51c6e009c3ea824d0d7618a49ab87eb1eb60de2126c0131c6e009c072802d173214b440288090522401c9c684ed0b4e04bc9b786130812178437c83af05023e74634824d22aa25f44bd891d117a36c46ea428195722ba452e8aa5252e5272072ce37004e104c1cd87d5005a039435d845f17d235645d1880b0cc21f4c1408d9888bf38dc01380e50d76104c3ea802d0992099422f44c9873638dc01380e50992006435d87d50ca5132635d84130faa31042d3816b103e3bda072c0131c6e00b4072881f1731104e319863500f9039600980e500ce36b49fc40e5873638dc01387d5005a3564072807d0a562642072ce3701ca009c1cd802d1ab24a048fa806b1eba207c757439b99c2004c71b80270faa13241cd86bb0e860a4483d439b882626d41cd84aa882713dc3be9487010632cc2094ee182ea0a3418b83dc9c6f387c9bf93611efd38ce29292cc8b37166c3f74e1f903e37c6004802c9a83207c1eb4c99857208aa63fc25b0fa21f340ef8659237131d616d834d17b31d4c64c403d8cd2298c77d83f10079274635a844913a12f3616d8b9b86be3b82596c2db07e237c2512c35f16720f147f1897093a31c345964953951a2a3c03c8a88837306e40cb91ca9273231c7b1481d951e38dc53193df15111f1638a83c718151e0639b893914911cde1b0836b14c5156e2d789ac8a6f40141d641b9a396463c0dc44cd827a0eb2245cadb14d62b6456b8bd915310d9624590b2858718c415a8b9b1c3e0cda02ecd41002742c402e881d0e6e004c017caaf1cc64a3a009c55b18fe14dc35e84cd0f0200bc5778a6f15e2004c543402f8e6e1e0440e805d1cc60c8c2ad85370d7a1a3c2668efd12a626dc57d89f714e629649f28a8b008607b41b288ab179a0ec416e8bef0f8a00bc91b91430c363bcc1618a2492a7133429b86bd0ab61cdc3c08efd103a0174731856914ae291c0098a488f03207460d805c8e6f01742ad85370d7a133440e8c1b1c6501762ad8537008e1af4266873718ea1e0482b8e3318ea14dc26680470e6e415c02e86bd0f0231fc347881d12a6178c4e84c8f8bc629ba63acc75191e133456a8abf14d62a6430a8ad108d251bc8588aac98eb323c29b86bd15ae1cdc63f8047099a415c8cd47378a6e1af439b896f958e29642b48ae48e6f31d440e873718ea0204647855b099a2b545358a9914a22ab48c2861506b643b44b7519b98460172857c4a1153541d653494ad14d93de67bc8a68a0130fa44b74c8f8a6e323c35e855b099a42c46368e32991f31b46474f798ade291a647d0b10a6e1af42ad84cd20e927465778a6f153a2bc454382db042227422adcc7f0ab632724e8c35508f632c245ccaf10a2a2b5a3ddcac30a2a2afa2ecca6f0a2a29aa2adc81d0ab6306c40e855b1cc61f5c63f85370d7a13343f6834b11721f0c2888ae314da2b942ec8a848ab71e042888c7f0a6e011c35e868f099a20744e8895320ae146c02e8aef158629bc5438a9d15e2156c1a787ba93a31e0463f85370d7a1a3c266881d0a66254e5718ac1153629b45728aaf1b2211ec39b8a848a671f0c3df851b158629bc52a8a9d0a662bc245fca9b0a362a7245cc51b10b32b0c2b48a5488f7) (ReplayFast.packedGroup 6 0xd8c5938be31671221e17080c506150866443821896e740748934b619e3a174c06e90e917d244bc5ff80d296bb152c87480d28cf319e41108b4982a21f4a596c3551c8927860108b48877b0dac1de4941869a32ca456c32320bd0dfe06c837e820b054408248a1869a2cb241dc30116e911ee357847a8ef30544788475d86be25023a1c69d26bd11460a884508e1f0d8488f46c38c3a1d72296d017264514a669382fc82f30bc40bc40db85da036a17cc2f51db1054629382f881b30bdc0a8407d81b201f20a0c14100f904ee09d807c828f051c03e40d381a601f2068c0d100f905360a6807c816302c403e40bd817a01f2059c0b300f90be6294807c815f02bc03e415185f201f205cc0b900f9005e00b8150802b00540a84103802a040a084c015021112de5948da30fbd0ede393809b1f350b4e5e09168843f0bf4623409b8e3e1c9c394901d043e0edc07386f90c562f54169809b16163b6c98c8d1716e5026e315871f0e524074073821f076e0b4c04d86f9096e14b42f1859f950e072c558452d9a9a3734275c8111c7a4c02169c5d50fae0bd46a48e230a5201f40b3852d0c120b4c27584f1171514b612d82f50a5a05ac09e83a50be6484c3a1452d830a0d0c27a928c82cf05c40b39140876f1c9c073871f0df20edc58a8b0b15f229ec76d869d16e6250c5e08fb715d90ede073809b0e3e1be41db8a8f150e2a2c77d8a63150643cc4b989490b990ede38f86f917aa0edc56d8ad71b2629aa1dbc71f17aa039c37c83b70a5a43cc4b58bc120ca16343a98d930b333edc536458d80362972296caf514de364c57843b78df21c7c5ea856f15962b1c6c98a6883b729bc0ed8af0843f1c9c37c871f01ce026c5ea821f052635bc71283b70d01087e297821f137e27fc51d8b0700362a3c53b8aa50f020844659421f843e29f45328d931541087ea58821f007a2a2a10fcb37078a25ac13f8bc1043e204a1dbc75307e20edc532452b937e27fc51d8b1500362a3c52e8aa507e24ef456d424d8ea60932082c49708623a3205bc0b7020911462ea8f10882b2d84555417983f6077a083ce0f1c4601f204dc09b05de041c1b993552911041e04d8729224a039c80e87270e3e1be4083841520fa05e4125c5e323f105e620a8e2502f21d4c12592ea882b47940bc87531026092e4bd897f17c225242e68a7b14d643cc537417996162a8456b923b18464632083c0e10baa22b4995409b813605e4073901d0e4e1c7c08382ed1ee9041e85380e10df217542a8910917aa075c32b865d0fde47ac1a583af0ff209fc4b8896b184622d45e0841500524ed204dc1790e4e039c80e871f0df214ac17690a708a21a3c0eb824b07f2041c20a85af2982026a228c4510fdd14ae0bc872701ce1c7c37c845126aa1fba24acaf514de2954558883b158511461a58373214e075c12583f9013616bc57a8a6f0d3a105204dd1850135105657a8a6f15621d4c7d243f9a4762b5a125c7f7172e25c44ba88b5107e52143a98ab5154244fc53941798e4e039c80e871f0df21f243e587d702f216ac9a1865d214e384414f81d704962e5c10fc753184505e63e587c901ce407439487270e3e1be410f90c70cba3c4c3e594490fae429c0eb824b0bc2308c3048501053e05e43a993d912f625fc5f089490ff210543ca429f80364792125c7d70f963a4c13f897b075e2f8489b911319c5087e3eb87c90e4e039c80e871f0df218ac1a583770fca1f8c853910923ca075c0bc85010c0e18447d08e3f036617ca0ebcb0b16ba33a49bd417982f22ad4611917282f31d4c9ec897d12f625fc45a8be1129251ac3c790f30d3a29ba073d01d00c2039ca27913082db3ecc7a64143828601f204dcaad15b643b454c8ad705c6026a073d42b00c31cac7d9901d0c56018400a80170a5a050c2d192631e2217c401387d50d76135a030c72b1f6618ac030807d0a560fe425392231e22009c3ea86bb04960cda030d01d00c2039c0b6802701c23f820b6c1fb05e218ac5c386bb0a4a448a030c72b1f66018480e87290c561a2c09f8fe1004e1f5435d81d70fa6167c0b687751fce13ea073c72b1f6618ac07387c90a4a009c35d81790b4a1b9445041798be217bc2cc816d801e095c19b40e78e563ecc80e85a70b46498c14f86e50bc2003c0bc816d004e513c0738fe082db006410f8f3c81cf03043958fb324c60184393871f0df2039c27f92e31cda05b48ba8a9282f31f5c5b8416d9d263614853828112fa40dc45a936a80c301840b6802c80c301842f885ef203a05143958fb3001e114425382fd04b2492439385e102f22c5c57685631fc22b7a228c343258a169a1a1c18524262e2a0bcc6f9094e1ba417e83ad07560f9c2c6416da03a0514395852523b6169c25386e905fa0eac9248bf480c340740a2816d228205e42d284a50e4e1c7c39592b500c21ca441282d3273905b680e814517a60bf43958b6302da01f485a81770a5a30d20b6cb6325a612942d4816d029a01ac24a807c85fb0bec17e42f3875e3fe20cace8914ed006ea3d801b154a065454782f315ea28ec4ff89bf1fc203044888b15103e0022179c195003611445528a8f069a0b6c57485e313c229da0cac01b01ff037c1bb80471ee2343c8cc819501fe042482b82f308aa4064a4d831c81ff46641bb8d0f032a1c3c084401b88a2))) (q (ReplayFast.packedGroup 6 0x36745f481fd1db20c7c3e78fa723b13b666ce81fd0bba2fa42a38665250620e275ec6350fa52da65b48b5e807b2a2c5318a8f0d3a00f2757c6970422284462048b788de289453947439d7a29d2299cbc7005d00f65458a7d296200f2297c2930a5d148e37e87428a430af49b24237876a0fa430a866905c60844831881d116622dc2998c13117a2fbc5708ac1144e27ac5298ca9071214842918043026608da74ec70d222532be1da897112ea22d441f9485082e0b345328caf148d04860908f8a81672e1c4ee9049016647f47a04c6ba5c631aa743c36b1d0d3a062d78bf09c9f519454b4e459ff629241ad8a7c9c7f3a042c7481d8422402239bc56f15050e2e994802f260e4fac3869113005e4ca49f581cb150a298c3548a1313ae25ac4ba8bc1117620fc7e28d4d103a0fac1668c350eae105c20d885116621cdc0bf93ab10ea225c1c4838b035e014c8bd4e378c620bd46a4909302a2433412d8cb9251a003c92089069c4f332468bcd171f6d145e17693cd124a25ec6488517137937366e687e09c2f208c3f84dcd9c1e2a7c08584d1152e37341bb8a6513ea1abc6694dcd9c1e2a7c54b8f9515421a5426880ff14ca334c53e4905958a29a46698a8089a3134471b4129817202cc094406387ea018a268c7f309a23914591470386e24062268c7031c7d08de00682368333019c28684d103311c0e3818e2724e61fcc2348dcd1c9e385c84c89051d3a25f467291ab24113a7671380270a4a20542f084ff0b7e46b270bc7f31b9a393c38184691c4e49cc90491ab125225fc48280289b9b385c2b48e0f1b99379e2da8de68e07389c3814e898346408a466c3c9102628a44c1815f1199389e71f87f31c6e389c7b28e16983f1dcc60f86868e072bec3818b048da31b442c24e7f8e161c0ca6b4e458ace38fe573870315c538de56487031589389e2b38b229c274d1456f4e0f9046398a6e6ca5b0e06295a05ac0b50336005205ac0b50336005a6c9cad921e62bca64dc7c90a9130f661e876519352456410891494ff0fc40444a158bce2852321c3c52061102e321904a83ef207c7a5402fa6924a4c0fb802f08160dd47318f95222a29fc5598ab914ce207c5128abc83ef07dc6c94da99a2e33226d1c31503fa19748dd85509a7f1984893854583fa07ec2284187808618a435d87d5222e33540f082070cc2061c66743ef87de06ac20e41f7805e07dc69f854512b134fe01789df06e64bbc176831b051a445454a820093bf0bb47318df32036011c1468f7100d6207c61c41f786e6277c73180df0aa207dc2a64a9586e60bb43ea82211a7d277e01783731836277c0fb854d12b30bb43ea89590fa618cc03e41f785da05442a1831b25de200c0fb91c693bf52241b982ed0faa15246d181508aa700bc3ea85ab268e2ab42a989df29120bb41b98a950a9215440a880df1b4719e469fc341174a2ac60d08102952b2a540179347155a3d9455c855313be306c40f8abd29121aec559870d15561a3c1768a670882116461c8cab2036078452691171842193254acaaf268e2ab44ef8aab0b56149c871928e93bf2abc53f92fb0aa600bc7b28ab928e63f9453386bb157a28945594553a68e2ab4205c99f1436277c54a840b103e2af4853855314fe24440608fe115622abc0148f2b14cd34ce713807c8aa72abc9a38d3f1559102e9a38aad1556102c07f929088172abc9a38aad005e23845598a7f0faa45948b38a670fda0d2c7b28ab91b462af42058ab10a3634cc55b8553214e0ebc8694da3805e299c4708ab31eca289455c4ced885e15225fec6b51ae1248e0e681fe890717a45fe424d8d3a2d7c3e08cec805f2aac5579275090609343eb8893157200bc40f8abd156a1d4c533869d1b4629fc83c8713059a1f141af8d4d124618ac04d899f14362aac55784691b5237347c78ab10a36178c8b48569051625f44c185b511fa20fc416855f083e21dca2b4dcd8cb651cc9474da9955e2aac5338da314fe0d7c017881f157a353424189230c56026c55a824d0fae224c55c87530d3a13fc3328ab103c245a44be88a919ca3f746244da3890609343eb889315722ad4a448aab008e2db45588aaf08d2146c2f191690ad225f452688fd233203b42af4923956a120c12687d711262ae40178753103e2af453382cd0d3a2adc71d8923128d00be126802f1555224e35f8ba0849b224c55c8a67152a0d546d18ab50d3a084455580ff149a010c66a824d1111368e55a8a67152a224c55c8a7f1b0b1d4c6c24893912629fc6c9caaf1a7f2aac07f928e9127004c55e8ab514ce2a541088a95133e286c4ef90a7128120e6316807c8cdb154c41c90ac89072ad45598a670d2e4d243368a95155e185455584690ad246ac5268925125a03fc609889314fe459469f84830c9119b6557866d156a4d2441180130fae2af4559899f1436277c60d8e630fd229fc8b28a4d0f02299c3478cd319b22aac38b8703018e2adc4b8897d04ea322c5a68c3507e62cc441685b51f522ac2336cab5258e2af455a8ab90ea64d2402e8ab51fca530a195c7c10cda0caa6c2c35f05b60fc423b4d2782ea2cf267ec4e7053a2142674d1d9063d338e7178cb399fa07ec0a84383a2660e0c42289a10ec6204a423d06f2736211a59fc711078207bc7ee8b3e986b0fd46d44be38eb22f4e1f9881296eb) (q (ReplayFast.packedGroup 6 0x289a690cbe11a4214c42d78a2b1eb628fc01387d51eba28bc44981ca9ebb30544ea8a0e9eb7158c51341c18c82070279ecf3d19153d662da8be48bbf01a403285de9e9b062c29f4f4b876a2f927a3d093001d3d0680b852d1d6a169a5decbbd0f313cf62d585509e3732cc2ee8fde9df303845f442e98c360ba442e4ef390fe07ca370c617109a212444d882f084a4354370875104893b7e38693b0990316fc0a585f119013b66069854c9cbf006431c8b849cb30a340ba806a9ae7036498e4c85a02e05342d3945116c930369ac916094232044125881291cb28443b383f31819112e38b8c8508951ebe6918c230bc635cc57c44b18b0e1c343fb896b178225c447c8811102a36fc3ab8189166223943d784b1088a12423d7c7af0a7e027c779491b923643ca4bbc5e312ed391e2d785e322e1092e125907c9c6718ac0738e59170d37fe6ff8ad09b2718ac77887271362197c8de86f4970f009c80b8b86986f07b41af83c51916334c26489710e320b8416f88a9186e42a268bc2fd0fa533de0fc806a999f114c10f4caf8a4e152c2a480dd167a2902651c0df06412d669bb8b5898c7034c2a54b6f8fae352417a8e2302a2096c5c291b916dd02ce1b982ed152a02ca5d4c19d00292e66177810704b62d4c8a04b858de21bd427b84a896df35ac3d84a199c8e1dfa4e4c5af0517178c14549b59a2e1e5a15cc3a5217a462415c86848013002401341d78df21cfc3a4809300ca0a3c1428291063e36ec0eb83a5217a46241d592ad1392020c0579177002d075e01781d7195e444a3d8c3a5080e1014007477d839600ba3a3c02f039600f2282c06909aa534a230c087010617ca1f7c32315162a145438d6f14c626d4014429f87e22ea495241eb8ba6207c64d8b851731061e2e9881f19363ebc7ae84d3202504463e786350c6601f46f540059dee1d3c0f58b11000a29d40c38a2502223b7a0c3cd0d0faa04c46518ef882230014098874f03d62c4451b89bb13f634343ea874b0c52404466794731df2081c5518e91128100163a79105000a14143d840058e9e29d43ab87590e9e27ec51b81eb162244140988d0d0faa1fbc1a581111df200147df8975107e20f44258873078a25c44548f3b12d6233c1668a250eba3d8c1bc8fed1dbe4a8c40781370c520bd4776877d0b0e146c5734111800a34343a781eb162229d408886130f9a18a431986351dbe01f43548cf7190d04460988d0d0faa1d3c3f78a75059a0dcc5518e91000a0d2c88281eb16221d2c3428207030e4a9c76f87f70d5225c44ba888d116a20fc66a832d022210720c3c74f026234343ea87ef06e629d47488005069644140f58b111a7e18ec37c86b5030e318c3fb4005826234343ea874f0fde0d2c298910503d62c443ab8759000a0dcc5518e9114ea0b3414f88c7118a2f845e087a50bc20fbc3a38461078e3e423a3c15307921fe496086f90c52449a230ca3713763cf479043ef8e2616cc3fc8af30e8e365214fcf59082e3fb41f794d91b2a16cc1778af304fb3bb47f082498c6618d403e40058b5604c468687d50e9e1fbc1a5910503d62c4451b89bb13f61d5c3ac8ef9078a0a7c4b88975115220fc79d84611c661df42d9883d0b6a5364807807516623d6444d83eb14ea473c0f48005049209f241ec3f503564882230c7890e261c5450c8fed0356536214fc74f03d62c441e28d0d02621d2c59b92c10df21e1c3c28e6d0c5239a423086610c7611040f08a75222e010c41e41eb826234343ea8d38826318ec098874f03d504c66868a7516de0a7c09880e50efa1aec76f87d5103e1fb4573834b0bc604840178ba71c7a3be44be8377183622d452d92671545048640f87ed0ba640b47d7805d0aa204847e14b6f826203943be851b15ce04c4072877d0a361d3c574477d95ea1d3c579429f8f620a7c77c877d16de1ec43a786448efb04c440f8d0d0faa2f72322c01b22690a7e14f87b11a1a1aec76f813101ca1d3c4fd89bb146e2bcc5738a750bc62d3c7ea8fe51545154e5658ac3159229a45628ac109ca2a5c3be8a80826304c43a78ae902621d3c23ac58d0ad22b2a098cd0d0d7604c439f8b0d0d1a11d43d845058ade2b22098c1311ded07ae76c858c8263343435d868f0e9e3b7c9538b0d162229d45798a25059a1d5c3ac8a8d02621fdc74e87f9211e364c2da85b30aa60ebca6c82ef15ce0fd480d8c35220a260c1b581ab1cbd04c65868ac912e225cc4b5891d12922f044678d710a0a3c6c322864d03d604c42da8f3d942a5362098c6190f7e28dc4dd89fb142a536441a8b3111d63bcc24881310b113c6e23f8ac89e27056c74f4d5d8d1a1fba4acc95926dd145e1b986970a2d28263eb82f50a322822519c9f7146626dc55086811321282629287d71a923d445b1814d05f2169c810800f1412357201fc81f007d34065528aa31a022a82734c6bb1cd13c463b586f096cb2d94a1e85a30b4e13d40074b6582962d9277ec74f21a93ace50a88510ec63aca77bc58d15963b662b48ae897eb3d148174321864207f45fa854d0636114c8ec4321863a3b641904d83819e000c6c14eed805a1f5429287d29db700a42f190a70d220cf25e8c7570bca353a3a3c2ef005a3f8429285bf09fe2f449408747015d230617688c09db31f3c80591d88bbb36741ec85dc907318bc41c45dd8bba) (ReplayFast.packedGroup 6 0x23c04680911eda28fc35e8a3b10c207dc521870d0f32251c4a2894d111a2f8441f8eeb0ff210740f089e9875e0fc46558a1690c33db451f86bd1476012c026806d00de01c4024864129ae1a3c3188d77111a251c4308a431276023c0488fc90f321d2c37c86f119c20a0c6cd493b903e2712430c08f01223b1a427cb27180a400240bc5bb01be282c2b9c573143d1fae3ea86d59eda28fa320ca1f0d763d7451f45bb9eb6288a197c32f237d15fe4f78fb713d50ff69708d0a829305242f885a287733b540b68256871318ac741436981460d9c1dc430d84a60eaa137c637094e044c9bb8fb283c7078c2da85b31099078e3fd87f707921c5c4264189903e1faa0acc4a705f9030e3a0873527a502a622085508147030c5f083f9227a0eec3fd84c1014609e401180a91a4222f416e8a0307d63e045bb81bf02b221344198845127624340c488ed1d5216ea0c4c2790c821b5438d40c383c6028c5f0913d04f20eec3fd84c1004602a469088bd182a0b744f483eb06ce2ddc1848de3214209bc29a80c2827305448d241178032213a061c57f1e41028e60a82dd07760c340108d750152348445e8be1227a1fec2608163018618f4051811710664284439886707120da447686d5070e0e340c4809f07fa04e21c4c3f9077630546ba835f14f109be5f0913d117a0b7447683eb0daa3e0208bc2dd117a2f841f58f348147305416e83bb061a2f843fd81630b5644f40608d7507f2348445e85350146045c1378f35071a06242bf813910e2219406783691e2a2bda08bc0a30a6a14440b185ab09820304010883310ce033c1b4854b15b9030e60a82dd07760c345f087fb02c600846ba80c30a6a028c1c48117019d0e265f083bb0ff644f42608d21117a0b74430886710da20cc1378f35071a0ffc2bf81388187305416e83bb061a2f843fd8163227a13040108d7507f23484476838906d2030c5018b01207a509a1c4c2dd17c244f426886cd182a0eec1868d7507f20e249798b0087fb40c4067438997c20eec3fd8163227a13040108d21117a0b7446a84791066213443988671136360c12385af102d02a669088bd182a2f841dd82dd227a1fec6ee906b098202a429883fd0b6a0e246ba830d004220cc42688671136045c6c1438987fa22f45f083bb0f06377483587fb227a130469085b50046213444d83890afe21fc16e88ed000207021fec0a90a622f841dd87fb227a13048358d21182a0ff45ce802317920d9c9e44bc987fa2e745f0913d0e1a0eec3fd906b1bba22f45e449958c563e3a1fec38106020fe43c1926481532f8469083f9185a270c3c18add1c1a22544368cef132a0eec3fd913d117a305416e800101520ff41864c2d932a2f843c1913d0e1a41ac1dd8ddd0ff622f45ce8001179302a40ac92bf071206fc6d588988153008c5f0913d0e1a0eec3fd84c120d6377469088bd05ba20cc42688db10e621fc44d88ed03e60e2405481bf2775205e5f08cef07761fec89e88bd05ba14d406288ed0272062440b4b9d97c20eec3fd913d098241ac6ee8d21117a305416e8d75061a0da401081631066213443988671136360c1fec535018a23b440b83fd07fe3c5c70448179f022ddc40b8f16932b2f841dd83f90f061fec89e84c120d6377469088bd182a0b742bb90310b6a3c344d389e7106621344248867113600044ca8d75061a0da46c1499597c20eec3fd85b5227a130469088bd05ba26545ce438987760b741c492bf054230b25cec8db11d92ce656d870d15a92cce56a85af15dd276650189c3166526562bf8ea5037e4afa46dc279241a0702434cb5f0422329a1a8c3011c8a29941a88a46902f01cc09c457b8c5635ca1fcc8bd17c20b7459b83eb19161be47c08b77047a15ec1fc863d09a2205c46d886915ae009c30a8f7f15a521a61f588bd17c22cdc1fc863d09a2265416e852510d22ddc0978c8b0b56169c31e89d8932b2f846458b370df222f41f58f81047a15ec1fc863d09a2236c5bb863d182a0b741808381132a3e2c2ce48db8faa1af4318876b11b61bcc36cc4350db211ca40bcbe1077614c48188817004e209e3188f10902f30544ca43f98af61e0c5f08c8b117a0fac5bb8159166e130437c82dd1e6a348460a83bb0fe6205c4488b9d061221340f0893b0e361b342688ec1104e14c429a802717920fe2413cbe1166e15ec3c182dd117a0fac79a8c8b098234845bb8159182a205c448884d12761c6c7c086d500ae243c2ddcbe1191622f41f58b7702b22cdc26082dd11da15fc2dd48178af60d2c1af916314e21f5c6b3457b97c2322c45e83eb16ee056459b84c11f020b7479a8d21182a0eec7798021013e2134424884510fe226c432886d104e205c59c857b1aea0d840678e810a6a04e40398f1711d915ee0df857b03e5205e56d8c890b1915ee645815907d60c041c09329254a39dc61688c500e61d645e081390af6205a413cbe1166e322c26088bd07d62ddc0ac82dd1e6a34841dd8c151f023bcc010884910ca213443f8845013e14c40678361173a06fc00081f303821c344ff882715d13bce184830d06be0d8401181bf0b1a213459c8ef29a4330541dd82dd011a023c6908a2307d6106c4628bc11f220304184835f141d3e4651380291fc228aa6f0cde111913e2e30a8f7f8afe23b27bac9b5144d3db650f8f5d8ace)))) (q (q (ReplayFast.packedGroup 6 0x258c4a4882683130ee4509835d04061ae41f481891d82290c37c83c50c810fa61dc8a1306ba026416c81e107d2290c1e28c1920010fa61dc809903a2080c35c87cf1d1a19744108a2c84070ee45098099009601c4026806f009201b403f94d929ae104452187eb03a2080a1dcc35d013201fc17782ed1436285c1dc8435147e0ddc7ca8a1f1476001435a808f011a0fa47e48d4b083910d604c82ed142e0bbc50d835d011e023421a83e91bc210721dcc3b909e6290c40f913089e702641768a1705de286c0258071009a01bc024806d00fe5364047809109e63d9451d80050dfa31f43ca43b9877213ce5058573147d0ee629b80990f9e012c038804d00de0124036807f29b2023c0488783000a0ee4279857b0f2513ce04c82ef14360bb450b8a0b128e22d46528a2687731be437d86fd145e290c35d8bb286bb02641af8a1305da0d5450b40998daa01fc025804d00da01bc038804906ba535c04c81e1077213cc0258071009a01bc024806d29b2023c0488eeb11162234609894721f2290c0098a3b000a1bec3c943b9809601c4026806f009201b403f94d906ba535c30b809903c2023c04883b90d1e1af451d80050df63ee43c943b9869637ea1aec09903c201fc50f835d147e1f5435d83b91476001435a884f13123baa1dcc35d147e1aec82d435d943e1adc04c862903c20ee41b3835d1426285c0fd87d91aaa05442dd484fa8423f22413c74f0f2d205e5e08fb688230d9c0f686ad08223084775409981321b520c4c18914761fae1b3804b00e20134037804900da3d5ca6b81ed0d5a0ee20c4c367009601c4026806f009201b403f94d90d660624038806f00da0134024804b29ae3f04610885a831318a40c440998132290c0098a3b00fe0394515804b00e20134037804900da536427d89431782421451340998132284c0258071009a01bc024806d00fe53641188781878a0d7c320d059200108c6038806f00da013402486f91cfe18a47c6409980fe026451f8231063a0c7c1a583af2002232c4a48f6509f628ea118c099147e08c4505807f1eca28ec27d894d107e0dac80089e9282114de7b28a3a89f7012c038804d00de012403694d90f06001404780910f2a3f2437c86fb0d1e3bd4517423180fe026451f804b00e20134037804900da5364047809106ee037c7ca8a1f144628ec00286b50f2e251c48e8c8d145e1aec8a6409981320d2c40b831c8133205c21a831f075e3784800407f80fe18c41188a3f06da0264517818914761c7c76081e1077210d635b8a1e86fb0fc450b4189811e0244359837d13f207844b18661129230fa04cc231147e0624521808f012202643568963129210d47638a3a886b1904118c7d500fe3d9451d89890af608c47b28a3b0faa01fc0c48a430c6210d48009411075e0ed41f383f1143619ec50b90db020e2304a3994911a2108c60c48a43011e01c4037806d009a0124048804b0a6e28ec11894d70e1a1aa43cc81891486284c29b8a3b00960134036806f00e2012411894d70d521c3427d42318f0214dc51d8231142601fc318808f01221f543308a3f0df20d9c3598bbd13f11e0629b8a3b14260624521808f011a0f141af841f086a15ee35a8a1e8a6f08c429b8ebf145d14de509863d0a6e1f5451f86ad06ce15ec5dc8d768a6f0624521807f1e0a081c29b83c517de232c1af90008af70d9c791453783da023c045823509e71abc50f4231942618c4038806f00da0134024804b03c226c411894d7040608140e6828f09e63c4451d44f38312290c03f8631011e024438686a909e628fc3ea86850e961e4c27dcff1128d08c64d881e10312290c509807f0c62023c045808d078a0d7c2948a3b09e6107c51f88c9118e1f5444688a907f208c48a583071436081c50b82d90d0a13ec34487b11aae14da294c71f104d13ce1b3837d8d660df44fc43b98fbe0df65dc8eea83130624517863100fe1c9c1be8a3f077213cc88685dd0b7513ce77891d30e4e197c6cf84c5260636749fc43b980fe062451786310e4e197c7788a131b2626c470386f10dea1dac3bb84c50002003c50d85c30be214a4678925286fb0df43ea86310e4e197c778808124a247da1bec7271de218c46c989b10de22d2c3bb837d039a3a5480b857a86fb1f54318858e831301fc1be8a3f0faa0ee41a5818887730df451f87d50f0228ec354808f011a0ee40408a1b086a0fac20e443580fe18c4047808b1192232c446894904722f5c7e443b980fe0df451f87d50f0228ec354863d0c62023c0488a131aee222c5f7888d182a232c4a389d520021e647e48a1b075e1be43a58fab10161a0c377892f22bd0df63ee878114761aa431e807f0c62023c045809106da2c9c4278963075e25245f787991f9235dc77582390df21d2c0f082070dde1bc440586850d0e131c3e487cb0fb243dc21a91a909e60c7c1be83b901a11e060098641947e1ab41b6807f011e022c04687df12c625945f7883f0472107410383f11e0a1f6450b407f90c201fc3208a3f103e07dc3c08e6322c6284a320c36d10c101fe52186d500960134036806f00e2012432094d710c21fac347808f01221af451d870d0f3225145f0807f06be284a03fc7f9075e0d2c318836b06aa444c5058a1721b6286c65580db1dda01fc666486180960134036806f00e2012432094d70d1e) (q (ReplayFast.packedGroup 6 0x1a6c23487d50f8e15dc2f1851b22d215a44be897b1496339446983f9009a340401780690e564ddc1298487170a16142d590e88a0b1f5c54b87d71536158454c44fb99022842279c6a3189111de8b390a7005e13cc23b8a7d07f242e2279ca6309cf0fe49e1447788ee2a2c7958d3487d329ec5548b0b07d22b3a1fbcf770be6182a0b9c8230d7e50ec13181731eee17cc1fb41738f8e180c0b98505299201aa1fbc8230d7e50ec13187f100261f1c7bb860f001e1e7c15b865f0cc20fdc2ef914f18dd0fde0f085ab086a042c1a5874b0f9646ec14690bd1b76459c01783b914f62aa458583e9a53a1a8c43443b9869626b41f789f484c7011c41180130e961f1c0428739036a0fa41dc834b0fca098c307860b0f3e12c41fb8e790cbe26c46c586f4896316fc01343f78026208c30585ab0822121421a874b07ed1216024803113562a145368aed179a2a6a21ac04900622a0456789a314d22f3454b4411809200c45448a9f127e26cc5388b9b16050fde1fb840d951629cc5198b0a87ef3f44494897f1421098e3ed8047036a1f2c2f085f1034a068c0cf8125205e429c017881b12fa22a445a8ce5276a098c1fb809b23850fde2ce8fd129950ee60da882302560ee43f843e9836a208c1bb895102560ee63d181a30c1d0df640a83f114c90d765008e9b14e10cbe86684c71cbd0c763dc9219012d0b0e1a28ab1068109b68dd83f7206506662a4819908b108d69d18aba84631bdc27a91ae814f012401888bd05c62cec71583fb1e62414420184e701f601d405380a5113623b46d8838f04da3c2a10ac20d042a29ca09dcaf50b5e2b6a02fc05f14da27e4574405f8ac61f7c53586b315b500de02480310b5e145438688c30fee25ac5e088cf198e12c201ac1a50be500ce06b813b02f500c64f180311406159c4f5403193c627ac01a803104620b0c2b489cf063a274c16680331112335411a835f06aa07844eb8df313b500ce4f58569139e08c402f89f70faa00d45a080330bc627bc33f89d72276276c1ba8fe51aba4454197403391f62f0416189eb00be27dc0198037198e38f42af89fb005e14443188c5d1a92276a197c9f30462017c4fb804713a60b0c3c187d5140e1cfc512863113ae19fc07f8f712332277c08080b524222e6218ec2c30d6a274a161c05f13ee3d944ff423193d615844f3405f80be27aa101c45301b106265a9825b28ed017e0c48231006e080c4f7851b0066178c2af88fd12fa15fc01b8035040627bc28d80330bc6157c47f89290cee27ec0c4805f0cd21d2c3a989ff058627cc34a89e28587208c315809b1ec21ecc2858d8b0ddd062610189ef0a36017c3348035006200cc01b81891406178c2af88ff11be24a461486730cea27cc309861d0e9627ec04d865f08821d4c4ff88230f66140424289e2847337548b4423194061a7c4f1420384060624501420380be19a401385250b7e08c44ff82390405002640f80088473017c01a90e328e6275c63a89da8463009c7f080c10b7e14940098e171046281c1a587e90fae276c10190e313ae2ebc5ed8b2e8407273c2b489e280bf19a401a80370d1e08c44f986151852249460989e30ac2279c101805f13dd080e01b80350d1e08c44f98c291256227401982028463062450189e30d7e27fc3478035006600dc3a98675125622742b089e716da27bc101c51b1a3d06262b389e2828f0b94a20413da326103415e82c28133096c1298147027a12740354091810602143d89188811f2bd40098af6811b46a44fe408b942200b49ec40498092283a03fc7cd0bed01c62ee854f08aa114c8098ce880df20e42a7406d828201aa026c7c9234a0374897404b850a0d4a024c6d50116290c40f807f001228ac036806f009601c4024804d1d3e004c51d87530d3a023c0488f748117289c0468a3b00da01bc02580710092013403f8e9f0d3a287c036806f009601c4024804d1d3e11a4047808b01221d4c7e489b5128e28ac46e802709fe1104242408d811a0dac1aa8a0b1c1e285a046c099142601fc046900128220ebc1da83e714360df408cc2ef195628340e68227010e0acc3d8408d813201b4037804b00e20124026807f1d3e23240c4888d10d6284c036806f009601c4024804d00fe3a7c047808b011a3bac11c81e1040e084450b82ed06e62e9418e80ed0182046450580df143e288c2b08a26813301b4037804b00e20124026807f1d3e0c041af83c520022324446809929ae1a5c6bb4099813228dc1e2835f20022324446806d00de012c0388049009a01fc74f8e7903c23bac0c4c6a3143d02661e2835f2002232446e888d00da01bc02580710092013403f8e9f011602443c086f91cfe287c3518eeb03c23624220848508d2289a03fc07100de01b40268049009601fca6c809905b20d741dc8a13031228fc101801314860f143c09001046223240f08e00840701fc0c48a3f0772284c04c87cf009601c4026806f009201b4a6c8a3b000a3f341018a2f03a21aec746865d065e290c40f8a2c865f01fc1dc8a13009601c4026806f009201b4a6c86fd0f01080e0c48a3f00fe001451d83b914260d7404c87d10f9e012c038804d00de012403694d91f9a13ec517894d0d7620fc80083b11436259c9bc832f05f906261dc804b00e20134037804900da01fca6c808f0122062451d86b324aa) (ReplayFast.packedGroup 6 0x4c478e881f0ba61cf477f8804826300240a787d70faa2f540988ae515d229b43a983f106aa084468d8a1083c725f43e0892682631f545ea8009029e1f5c0f18131007a14bc42c825d00361d4c508897d116a3394109913b042a08444c983ed0ea909763ea8bd5001241d41ad832a826300240a787d70f961f243e3910901fe0c848978e1900d241c40fe845304ba432c18c807d224e00bc853828302f20b8c5c282070262325a0f1c7d517aa00240a787c90f8e1f8c3f288af221225445b99075000a25bc1ad81e2915f1f943f1834b0faa00240a787d7007a50ec29782db003621643a98a1112fa22a444883f10ea60b6c0ed8c9707da43aa42cc68114e62bc479580288f5f291c2b48a688ab315a452c435b8bc62162195c14f03c61d4c9b841e3842220444be88b519ca19c410986750f82078c4d58ac114a60d6c64b906906561004077846683c708442348a4f0ab2491a0a3c7af012500c60188146809301240f1489d80922762435c04911b521a602490a08dc3012401886e090c300c40248a7e90ab00c4024908290a30124757484f80620124759484d809200c461b4365809200c41b2484b809200c467e4847809200c44234849806201244f04845809200c44c84835806201244a0445f809200c422f4833809231021c1c03100920e0a418c031009223a204ac04901290cfe024833e80170124018800a88cf00c4024846681e7012401880f2803f00c4024801e803b0124018801c811301240188088905f00c40248910905b00c40248f7a877b00c402483bc860701240188302802301240188010905701240188b4e82ff00c4024817e905301240188b2c904f0124706481b809239ca3f5c04916cd1f860188049277d1ece01888308f470124751479f809238823aac03100921d52327c0490062193a3c9c031009234f23c0c031009236023b1c0310092505a39cc031009226821f6c04907d91b96024803119051b5601880491cc109d6024803104e91ade018903c8d1700c402487628c83012401888ae8c1f00c40248e5a8c0700c4752400d8062012400645f9806226e2063c0310092031a2d6c031009216b22fbc049202917ce0248f7c8bbf01240188e668b77012479040fb8062012407d40078062001a2cec0311055164e018882e8aff00c4414457b8062012459845378062012442a4505809200c442844fb8062012441a44a18062012442540758062012403a4439809220ca16bc0491099015e0248056850b01244244263809220b20a4c049108900263ea80270fae1f2c3e487c709623f8427f814924624d840a580090df20d4c148828f050a0e9413190e9015e48fc0ef426389fe110464c940d0a5a1784074843880131f5401384ff0962052491884411fc200243eb87c90d1a098c7c380e90b4217846fe926f12fa134416b426382d21f24874912f17fe02ba0a4c7d5004e13fc25887c90f8e052413184a11f0e344a250c26302921f5425887c924c6009c27f80090f96134c3a4829109421dfc37282bd27e64e5a250c1490faa0024131802709fe1f1c6d641d78fae1f543e587c709a601ac148828f21ee0d2c0eb426382921f5425887c924c6009c27f8fe10fae1f2c3e3806116da11544ca8d3f13623964378877f21821d1a0a4c7d5004e13fc25887c704c601845b690e908aa39e469f89b10291098e3ea802709fe1284a278263245912863ea802709fe12c43e487c71f523e1c884937d0eda39021fbca7314e211bc53b425d8f96115432e90c6829f1f5c3ea814f155200243eb8a9b153a178c12e8f67029e2aa40098aa50ea61f54749897d19ca207c54b84690d363f442b08d01153e31dc54c425d8fae053c554803f0fae053c5548f6700262a943a98a9b01ca2a8c508897d19ca17e20a7c7d7029e2a942828a9b0f920fdc12e80c30b2509761fb85370fae053c55288230a0a1f2c3e48dcd1bea1c942ea8e110a9603740ba816f0f561844285879f20863ea42f98655003211846fc825c87ef15ec3eb853714fa053c55288230a0a2a6c7b387c7152e13ec32f866108aa114c4d88a650d460524551875b19fe24941fc802f07ee1ed4143804d09410fde3e3865f08aa114c0a4866110461f543e587c90e7205b48dd912f0a9649240b783f682db1f5c3e5828d217905263ea87c90f8e2e1437884b10eda05245ff816c89f71f5c54b857b029e2a9441185050f8e37342bf84fb1e3e363403544fb9ece1f5c54f86950a0a053c5528dcd153611a429b8a7d0e961db461589251252028c4bf84fb005d15fe3e587c90f8e019c03285d51c22152c22c8f8702ea05a40b7801902262cac8d883a707ee0694305457b8fae14dc53e814f154a141454d87c90f8e1afc3468a65153e373454b8a9d0bc612845d3802f04c603249e9857284c71f5c3ea82630ed915ce3e3922d019246ec64d45378fae053c552850510460bfc3f0424f8d7e1d04893414f8a0a1f5c54d8a97029e29f407f84a0829f14143eb8f670fe61e0c0a787530faa1f2c3e483010a6e2a742588fe109fe2db487484550ae6204c40885e10b4602bc3458169214e093c5ff94931b7515ce3eb87f31ece1e0c0a7850515362a5c29b8a9d09fe11547f087d509621a6c23487cb0f921f1c4be897b19ca0fe4680802f00c2265472c90be8a6f14143eb8a9b1ece1fcc3c1814f152e))) (q (q (ReplayFast.packedGroup 6 0xd5419187dd011e004c4b08d85005e020401e4989953a262456140b98172087a4c4cae10ad23cb24b0c2e307f6076a4acc43f05f9049629b8885042d03f60da80fd024925463148fff0cc12536425814889db13b4871494386e607f4864831885ef208c60d42c385ee0b0a192c32517e5250600482ef04b62d2249fc3b5139924be7138a8492570ddc428492791c6052248bcb6925ad244608e855091ff05442a748e98ea6389a073c0e71329237e1788ebc91bb0bb438148db80fa152a461c2071b1d214606f8851194522be06f8c7306e221468cf81509057256454a815089af021c04184d68fff1ffc9ea8b3c90131be4a014807870e08f437a47f18fae0c423f2c5510a9a367494181508fc71f8c35489e48fc729dc34b8b068faf1f640a8822100fd1f5600488928f8f2b0435a8ae88f3f2b043518ae48f3b298c54086b5151d1e4e0328e1d050e2e3a3bdc7d90d091d9e0bf84188eab038441c948b00d50ece3e683b302a11cf606c87d28e6b3b843324733951a4214547417b81ba05ea2ffc36d14e115ce31c86f48a1b05347a045098e963b941dcc005077111de8f580e100e10ab617a82ad001d118e864943c881b05942dd42ad880e0ab21f6cd0707d313443fb43b99fea2c3a1c2c52508a6087c918435ba02e05342d3425d8e161c240a441a38a4a2d920a7c5930a6d04c6542851b150d00d61a68275116a1e4a015c57f0291002601580090262201a015c00902623b2a004c1310012053c3ea803506ee08dc41187f1294e053c1f88013261a053c00481a304221afc3478c9d04ba1d9c3b2802b13562b845688ac115c616bc30a8cd908960d6c6148463070a28544be897b123a2f844c38b95226600321c2c5370af600c4131885f12e244ca1adc92512522f844bf9133142a0bfa015c14f0012068c1aa87d70faa00ac56183218ac22b4a17fc505029100ae35f802912fa247445a8ce518a62d7c42887c100550976409897d116a339412e8d2d12c10976536807b15c508de00d8bd5294e0fc401cc753046e29b4108835517b200e4409423792c205b63a9821106aa36948f791b312fa22d4672824c806b04c4004814f0fae1f5401a801b007a05b411b8ae515e22b5c3408a7316b600045858d41005d05b60b68237193a26dc6118ad7105629ca11bcd8503472584536416d95f629c46c28a88806b00240988c9d029e1f5c3ea8013006a03a4986810902e618540b68a811346193a0b6c16d150a15845414173966610420b6c2db193a185442e89191776193a084c40d15f500d64118013008e04c4004814f0fae1f543e386bf0fe20d2c0848b8d171e39e433084210df200d4853816d22ce05ca01ac1b7002604c400487d70f96068c092817722ae1eac4588034834700643eb87cb0ef6020c6f6924082db1e7416d802f1a9a0fe4459897b1802281413f93b500421e7c611410990461afc3f8834b0012004c09887d70faa1f2c4d8816d0df2026c39981091cb203046e98dbb0756459c0b98d4d140a1e720b6c6bf104604c43e3865f02da0a1ca6981ff0a1a006422b41099362078441186bf0fe20d2c0098047021600243eb87d50f96026c3a08735036e07fc092810903464904305802f22ce429c2d583b902e74b841f4416d90461afc61889b10fe20d2c00981310fae1f543e587c70cbe1ed422b874b003207fc146816d1b76459c23b83e8826300243eb87d50f921f1c0988823046e1afc12e82ff0186013432f866117fe114c14380d30f6a05cc2a542ff84ba04c4284823684bb08dc09887c90f8e442412742378faa04c412e823710460bfc4b742378262208c12e82ff20ea04c4411825d05fe4b7c0a782110faa04c407487d71046097417f8e19001208dc1958ac313460c8211bc7d5026203a43eb882304ba0bfc70c87c92212004c004814f15da01ec8b7874b0ae608dc017432b8c2a084470c8469235624946098bbb0ad22954190c3f111ca20ca12ec0090262004c0a787d70faa09742d58411090a03a421a840d06422a1c4cb83f114c652c4472821110650c8623486150012053c1908a6f191e146c1c243218c2a1f246ac948e84bb04c4004814f0faa1f242a580c1030f004c0eb81870b06178c4d7882f150d075e4d58aed105e2a120c3c3f1030e2054116897d150e2a2c47e851b1cf6157a0c3c7dd0aba0fc4009881512fa33940c3882f150e2a2ca4092a921d5061e5858b0315f22a4c30a851b1cc904c6004814f0fae1f543ee87c90262061c049814725d60fc44bd8be103ae34dc19082db045a0d342d5855d0a960304416825c83af061c3ea813101261f240eb90e30bfe15a48c541d78656075c0c387d50fae0024098814725d625ec5f085ab2376151c9f78009029e1f5c3e39161231a266426888b11b164dda195c1d7030e1f543eb80090262051c975897b17c225f445a8093029e1f2c3e487c7193615342d591bb0642037c2ff8ca5005e0f3c9f7918d09a2094c860918886430fc469b82db191609765858b0315f2085630a90ea83af061c3ea87d7001204c40a3814f0df2075c2d5918d27dd075e098818729be1be43ea8009028e024c0a787d70f921524220821521c6075a10ad2eb12fa22d448e83f11a6e28d4204858d161635b458141eb8f9246ec48b806a830f04c43e48f1d103e061c2e988051012349c0f541318f92) (ReplayFast.packedGroup 6 0x1f9406087cd0a86199440581e1075e28843ef41f5818202a20f2c5db1b3a17241288e5e83370d9c0cd41db8f9a152a0dcc3eb21d5066e35681ed179506261e2830f1fba030432484411e79054e1b1909d15cd02463a9824c811f18e40c4403d812200bc537803915de1f744d7803d011e2be42eb8153150e07b416e835f08bd054e01e8af5104600245ee82f703b500f601e81b914aa054c048802f14de00e457785d706d601e4579893b033506e63c180910642167a0cdcaf9076a0ae20a9c3af012200bc537803915de1f742eb8153153a066c047904100f2232457988a903ee2754543419b94de054c54e83550122175c1d7803915de002457c83df05722bd44118bdd03b5054e1d78091007206e41ef819b02a628341468840837302442eb802f14de00e457787dd011e004c40f8fe5059a29541b584171192232c454894913aa2a1c8fd8af3000a3b320cdc09123260ebc017803907be30e4176837302a6443c770828d13ba210400c8ba50952148417b803915de2be45378af50e92375c38686f3000a482a0a9c37315f202442eb8a6f00722bbc97782f715ea0ae41b58a5501be00f2048ca6f00722bbc0fa8af903ca0244543819b0a2e289457a88230cc6334c37c8153080e10143b6800f0a164f1418e415383ea2be401c8aef01222a1c5378a2515ea198c66986f91046145c17a819b1ad6079400481b90626054c03582531ffa255472f80b50ede3ce20a9c1f515f20794537803915de02445438a2515ea208c3318cd30df2066c28b81b906261c5c38c8ac303da26bc0a9816b030a0be41138f8506ea29540638971191615bc2dd41b985ea0a2433383e502d60be20cdc1f515f2024454385170372198c4118a6f00722bbc0488a8703da07940fa8af9135e0d7c1e28ac319a61be40cd83e7080e10143b6800f0a161ee416084171192398c0638a5483370bd441180090cf60e941d3825304b23d7c18982270692066c3b68bf9001d0c4e35e876b0f6906e60488a8703ea2be4537803915de289457a409181220ddc52a81b909290ae638682cd20ed06e6048837306ee00e40f28aef03ea2be453781db15ea06e46eb870d059a0c4c4a0816883b72b8454e8a6f00722bbc7b2866315e20cac56141b9812207941bb837306960bbc0048af503b618c44a082b923120e943f3808708c206e2048c03903ca0bbc57781f515f229bc004803d0fda1fbc411868f15ea1c3423782cd15e218c44a081690636395c048909a82d30ebc1e891ff1b71005e177831b0632443c72b8091292205a400a801701a107964478a8705de00e45778af30c2e07d484c8af9070229bc4d7845115e23d9457a80051bae0b347f78db31a2a251c4a283c7079224745f08931279a43e43fb837303ca12f454e840d130e1b82447c1f5007242645798af914de2bbc33193af123e25cc59b466394de00e43318aee83eb0e043ee808f010200fc0fa46638d5e2b0a28bc03915de29bc4d78a9d20fa2112228ca6f00722bbc3ad851700f62a72190c9df01fd083e3ab857a83eb1e0c537803915de2bcc002905c815735c47c18eb88087002469c403d83ea2b0a01cc039007a208c57a403d808629bc01e845115e21a74055835f150e2b0c49581f586422b8201ec03d0f06010c57c8009135e1d2c00287530c562bc435d90110d0a51cc5438207153a41f441a40ab808607d4672845115e2076c1ba8ac315c211a433a820701560f9c7c285d6815700f457c8a6f059a114457881f519ca010c0ed8ac315c213cc3e284690cea083c10387c10f7e11ac105810b135e204c4bf8983129220fc3cb8cc92112105c20e815d0976140c54383af02fe05245d288c10afe03b406080aa88a3010c537803d15f21aec8089473150e2a7483e8d6883eb00f453782cd00862be4464894712e225f43cb8cc91ee638ec25d8af303ea2bc435d901128e62a1c83e908883eb010c01e8af9135e19a40ed8d351026305c017873915a624ac1ab404394de00f457c8039135e29541b5882315ea0b342288af10d3a1d4c0fa8be3102620440218bef111a232c4a38fed0b9a1e5c7b9871304c617e2021ca5514de00e42288ac30086208c57a8af10ea600f40fa881307ce34d4017836b03b61a7457c911719aa07841038a0d1f0a2a1c3f3852320f2481c57941f5807200f45378a5506d6208c57a845115e21d4c34e82cd15f226bc4be897f130622346728949107e082c2e687971ee63fb4389814905ae21fc0fa883d21120fcc2828503158507d601c882315ea18f40fa91171585076e578875314de1a7454e907d0422076c0f1c1e31025114652a8451092b2b4c2b78ac288a31aec314803910462bd401e8af9222a11443308d3f03c20de424a888f16de1bf45794451a22a1aec3148a6f0072208c57a82cd14aa0dac01e8af900121be44478a9d20fa0de46d18ac30cc61ad422a896116e61cac88480e108a201fc9958e4d1c2a081c3a588ac92c32bd457980052052210a447d1150d7629bc01c882315ea00f457c8373150e2cdc4ba883f1ec600bc3eb86291a910d5e315809b16dd00f640f8039801200e4a6d8af4807323845788989007229541ab83f10ea6204c4be88b519ca0934537403980722384578403980122b0c537898907e20c8c4d786a3042200f457c8835150e223c07f86bf00722bd201ec66914de)) (q (ReplayFast.packedGroup 6 0xf2158c173066508ae115833f0a621fcc158802d07150ac619f8c6905622b2c562870d12090ac601e85af02e60cfc2988cf30ade292452389d10b1905ce0b98e631046006ca39833f0fe61b14158838a845714c47b2802682e708ac9a8833f0fe614c47b2802701d204240b9803d0c2a14542d783c50ff610d44b88449060908ae19f87f30a6214ac1be802d045600f21bec77d26a10d9e004882320fd0d3e6948fbe867f0d3c19f803d0b5e1fcc1b3856108690d9e01e85af0fe612121a7d35106fa1aec35f868f067e00f42988009039600bc17a83670b1a0d3c1ba864312d62f041c68ac122d239d21c6c64312e625244b88ce50b5e15845368ae50eba0b343a983e70f2e0d0423e8c4e86fb51cc7a443678aca531a1a7ca5325ea293a19fc5310012009c01686bb0c5200bc19f94730b1e08847458497085a39b43a584e706650cfe29880270c521aec0048652867323d447c8bc1067e30045f18a150af50ac617a8531005a00f42d785150fe60ac44b58bc1119e0cac2f180291f6e03bc2c2858707ce1d2c3188487025e1bbc1d394df29250cae5428ae3144a29b2115c5af0a2a0ac44b888f9063a25ac5e087f3090a10442f1803706f908a6114822b19320aec728431d804a008429f43158cf6096c120cba9075503ce04f8157026d03be00283ec80ef1da4506405d816a0c5418e834f0672017401783eb103e01dc54091fb01ca2b243dd80ef158e18744de897b1836393a077c81f23f62b2401783eb14d201e44708ac480ef0c5403b8737149101de40f8c1b103e00243f6831500ee354c54c40778696207c8fd80e5007a004c002802f07d60c543ee82e31676325c4be897b12fe260c48e88b5129220fc798855d00ee31a407980ef06563a646f48f5304824ea456a4241923a1454646885f275a071c0ae802a81e7296c5288c8d14ad01de3ee834b005e004c40f91fb000a2cec4be88b51e6215744bf894912f6234c45e83eb05c6325c072803d062a090442f81c701e6296c5288a471d321ad47d28ddf1ea601da079c02f0026207c8fd8005167625f445a80430d764f441a5802f0026207c8fd8005167625f445a8f3101de1f742ae80e5007a25ec1718e990482217c312859d12fe252446988bd0d1e1aec0798de91ea601dc245424181ca00f400980091a7609021a7c31d016a00bc00981ca867302d418a80130b1a2b2c02e856f15b50cae2b78ad8863b02d46a0803f01020e04195831d002600fc00280090242350404094b28657004c0028acb15922b1482e8a68863b02d46a0800902420c54679803f002611242b78a5b14ba3fbc52342418a2a2b6454c90ed0bb222e448b8ada80ef1be401786d500ee1b5c12085ad0b12179c2f285b105fd01de017881f071a0e3c1d790a700ee32aa18ac315103e00245ee80130b86039470f8cbb19c2366459e81b71b7a182a18ac01300360cac18e881f0012173c3f6834b1fca34e43478bdd007a0c5401f8fd9024200142a986f90a1e4b4471384490bc61d0a18ac03d103e004c01790a7178e298c18a8a85059a2a344e28029075e4342195c81f00123f940098bdd07ae23843a3431d903e00240098d390d1e006c5ee85cf275a2a24299881f007e3f646f88afd0df2348c6e743158e9e1b344a98a8907d64172189cb7f10ba160477e420d942a36fc2bd416d82da06ba05acacf016a384a0e9c759041a325a0c0c6b70c9105b62508878816b49f405a81811cc60024896816d280902d60c08e6306ea0024896816d0d7a011c0e9867f05da0c8406f8df323323dc468784ed13ba443c05a86050a4e0eb42a883e7251a410c8dc859683a705b4004838b06260bd471b863129be524c5a48eed04b633320c0c18101fe29ec5548b0b042205b45818a93227611ec567418183a62aa453d816d160603fc35e8a9316862c540c087cd0a221f4429281510a4e260458882cd260e228412d83af217a19ec104c8b1235d060655480ff15260b6c53d834f03a61af458a816d16062d0c0858293059a22841e18209111622cc463897b046610740c08aed20aa20a2104c6bd162a1a3c0b68b03138e304c60a88d319f60c2c3df80c10a9615342d584411d721be404a80bb0d6e00f42c1809f0b0d074e57680090fde0ddc3f4834b03a6208c58a41d395522a4c16d816d16062d0c1498a7b138e00243c182cd1296074c29788a107860c5401e858323c2146c84590eb045a25f44bd897f0412186407b88b517f625242bf874b012a36ca18ac631001213fc2df85251902498c68b842d0f4105b60048aed02da1aec314930d0faa2c5488a834b24fa4044a398a930b1e3a2c554829314f60b6c1038453059a422c19c84d715f20ec48908eed157905b60048b0b063a0a4c0b68b1111260caa0b6d30d013618ac00487d502da12c47f085250226039c6ae83150fa60bf4983416d959e2c2c3ea8b150d360c741498aa915da05b453d431d863a4c343ea9307125649f2195d29d159e539458a431d96162bb45678009063a00f42b0856911262b7c5308b15125645a41ab93fa863b002401384ff096214942298a0916e2143218dc4a90de50ace1598e0a862700142ca42f1963e017a160c2f1223909364b380090c521aec59a421982d602d20d1c0090fdd001e003821882b314942e4944d028a40340ac81a2844f2b248428aca83ef) (ReplayFast.packedGroup 6 0x6661d783c51e7e2c2a0c3c03900b904f65f480dd0fc904260798f6905c204da063c25b0cf635ac72f403b964a087a01cc3010fe600e401d8109007600e411b80c7066600f409e802f25360fe44bd802915c905ce4548274827b031c01c8237066600ec57d83010fe629cc45b80e919a62c1c37c81870f9a2dba01dc2370072031c18080090fe600ec41187e90fda0d2c09e833302e600bc17a8e23030e1f340a88b6f04b637d43cd87a9046217540b38608830f002417a8e230666208c7318d49033217442ea91bb21e237d4129854d1e8a0eb41d5840705121db44aa4173807a0fac1fc82dd12f638f40148d2314da26ac0f6845e827b031c11b803b06020d9c09e803d0012208c3f6834b007203a43f9817305b60fc40c385ab082208542424173878a2a7c532899b152e2a6c45f861519b2334c47281ed0bc6357c38b8173191616d40a4850504560fd44be845f123a2d1c17089a50afd061e18081290042061a09ec00910461fa4346944f1be900ee01c80c70fe600ec9019163027a16fc165403b80721fcc049918b0d8a51cc2b4803a866716fc27f8fe10a4a28249f342cb87e21fcc04987dd007a051c28d822d0aba00d211bc2370072134459b897119ca2474074928718be4c5211bc03909a22cdc4b88afb14e603a47f84039818e1f541e283010fe608dc16581cb005e09a401c8357000a0ccc19c89bb14ea0d7c166869d0116302c389833f12f625fc4c18be111a6252441f834f0f2e372c84485b507ea0fcc21c828529b221cc43c85e509b606bc4be88a919ca082c301858b23aa04da19fcfb715cd0ce6952852312d62f042cc43338faa3bda0d5c1ab07ea5152165c237018e1f5418087f3160e29cc182802f04d20d5c165430587f224e2165c005160a1bf45ea9078846f031c3ea81cb005e09a411b8aa110b22b92134c0090b7e13fc292838521d2451c0a64237818e1f541e283010fe600e411b85ab2932178c2424237839600bc8b1830100121fcc87482fd027a2a9453287530d3a148c83c8aa30df218ac5a4825b1cbe1bc46b590bc827b0f1416d83f10252008c4df90d3132504a61f8882f006a0304288854a818f01144d3802715ae04f406381291532461409dc3f1106904a60228a6b06020024134868f0d7e04ec99c80470ea6148c83c823705ea2b6437c8375188e18ac8e88129086210ec5ac4269a8e608de02292f8818f011456a802715a604f42d985b515ae0f144d3830114d630ec633835f11ca336455f84390292219c115897d1152031c8a2422b942a3c3c282417386be18544b8896b123a22a46728bc1134a0c1c61e8a15003904f60228ad7004e2b4c1e289a70602322c4b8896b123a33945e08a151e1e04f455f869514d630ec1af84c9134a007209ec04515aa322c4b58bc115ae009c569800911262b6c8b48ad081df224c56d407787e22a62022c00902e608ac0228f4906ee1fbc03b80ef0c621b1203bc0091e9205cc1bb87ef008a18a426e807681df08ac00281731e920ddc02287cf0a621344077813d004e034631a863301a237aa09ec0091e9205cc1bb87ef0d1e08ac00d80450c2600f42d790f319ba321c4b5847f17823edc56040ef89a208ac0028531230e00bc0168b331a4603ba045c2cb0f890116022822b02e614c40458373027a2ba45718ac1046e1c343538449007a327487985af12e2247447c8ee327da14fa09ec22b0c8a0114298813d04d200f4016856127b909a62f1856113462b1401b8a68827b011409e94b6846f022c022822b02e614c4013802d005e08dc63484d1000a3aea09ec5310e1a09a401e802d008a14c4013808b02e600bc11b813c84d3246c0144237808e0dcc08c812b016504f61158005230d0466176813d170e0884506408b808a05cc298800902323d2408583770fde1a3c11b802d005e429c18293e30a6200b401790a7060a009c115817306021f741348a71275a0d5489f893f1ca6231411e86f91782142404542698e1a0b8c28983b51d3a45cc8c38f9912e225ac4ba85e90bd61d640bf891d11760ba441f8505070e44fc20d841510f609a40f88ee2860b2b8c54d8a6d076a0d5415c4237801205cc1bb87ef0d1e14c401e8c9d0b5e08dc5718a9b158226ac1f8870d089229b48798b97231a321c1aa89710eb21d5c2f387c10c36186419c88b50a6e164c29f82b1813a0ca211bc03d0b5e05cc1bb822b0bc6303411b897b005215841f88a96846f14c45f09031075e005a08cc22b0c890116022807702e640447a440778a6208ac0138f49046e51a2022c1730a6208ac02383731e92404400d94730256009c5ea803d193a16bc08c85e322e200bc81c84af008a25ec01492ff0d220f9c04d8076808b16bc0b982ed11ee2f8418e90f3206234a489985610df21c541d7805714d239d456490c111e60b343a9800f136a1364022411982e63d24808822b003614c4013803d0b5e32745ea8ae5158229b43a982cd272a00bc15888f717c240c41d788c1023203041f3853f102611fc6a142b18a62009c01e85af15ca1d4c9ca802f14da0b341158bd502e625144bd85cd1c76204c37c8ae707ce35245068d310ed108ae004817310462f747a4412b836a040409541738a620cfc0b98cf3056208ac01e85af0a2a05cc182897111f222a47bc81ed06661c3c5274333863a1abc42643058c86))))) (q (q (q (ReplayFast.packedGroup 6 0x2405c8c4310561a3c3818df301be0ebc1e781e1073646ec05440b98f061fcc01e80ad05ea1f7419580b3077238dc87294df02a2524c18a40b39f6e25ec4bf8be112922cdc36340ad854e02d402280b3015a041454140ad816603a4004802d09b212e417a837322a20d148d180b90159041601c80b4816703a41538009005a136425c82f521ca18c47b280b5008a2b6c0598373020902ce05a804515b6068c35d80b3020903a615380b5001200b426c84b9008a2b446ff8c9d14d60bd41ba80e921ca18c455f8f9515b60b3435a810528e61aec56a80170e1a0ebc0b487f9072625c44b98bf311fa2524076855f08fa2ff2082c04514d62a0c5128ad50d760412074c375054e02d4004802d09b212e40228ad11bfe3274535803d05ea433c076810126ce18dc3e9843b0862136c3b680c91ec21bbc56a80e904021be43918cd3218e2a0a26dc0b5008a2b5c5358adb059a45a43a9869d12fa26d455f88fd08fa157a26cc02d054e02d40228ad11bfe2b6453584d915b60b3455f86fd0d6a373a26cc8231cc64bda156c08501060ab225dc02d22b108662028218897334c47a844b199e2197a24bcf0f041912560108023061d090612083a4837f185c66d8b890c8e15f424681bf23022e440188898892300bc55d4489907201c2015c48d091200aa1f6c3ed2189123e86086f50de2462427b87b089170d8c82942c58ea20b12242c1ed208a066c183816101290d1617683451996433a038c54f00e2115432e93f888ff18e470243ab8bee0b841d542b181420ac206dc37105da404c06d8c56814f300417180a7000603ea23dc7cd0bba115403744678d6608ea22ec62d1f4d114617085928893100488c41e58e4e07940fd93f908aa262a221c67b030a067c0b58014886b432422a866503f60c5c47f441b86e2214220ac4670ce5104603380dd0aa232bc22c440d858204e2205c2590c5636da1f6ccaf01a50f5e3da85fb0f6d0f561e2883505b64c6a1d5c51f11d90266034806723761824261912f219a0542036c25904a602640078499234e01b21c7c6dd0dbe188c25984e1124e123a1c6c4cf1e5d0e1638b826283d7174403487c903d61524262857286fb057c2dd434f82a22fac0ac42e59f8a141441342bb8c2a30f4423403d807a2bdc7de8ae0856f2914172832684330bd415b82bb05f20e9410c8348867f1e5c3c882790976098a167c89f059d0ce6310859285f70beca2542cb8dea1bc422e84f721b90a260e58a6282b3054446d40fd81a603f2021c3d50b92010c17e8c8482271a7c67f40f18b6603c201dca97007642ba021c5c902b22004089403b808600ec53e404381fe010a01dc28900761f9c1659115030d0b2e5328289153e0b2c5548a2510462a9201dc043001200ec3f742cb903e0a260048bdd14fa29943f4805d030e1af420986bb144a2a7a021ca99008a0a9c554403b94ca0ddc53e80090fd2010c554803b10462a945128a9f060a09a4017403b94ca0ddc53e804315520a245528a25153e0f1454e81870c520c14017803b21d200242c78a9b09ae089476d895112f61be44ce403b80121f742d591bb0ff61d344b585470a822f0401d83b918390aa6874854b0a92034c06e84550c5e2e8a153c7f300b90a260048ba084670b7c17088a92152233c424830e84630bb4872421b8c6247a210ac4551e3503c6484897101e1060e20b8183083d07d614281bd1b5506661e493a0830316d42d991690ea625f44bd897f19ca2f8445e88d3129211ac1058f9302921b5444a88e30afe162c1758bb1048e12443fa84db0f1d02ae0cc830123c602ac60a895d24a902ae8f181810df202ac57d81ed06be16ac791821512ba2c2c60981f515ae208440683af1fba413a0fac80b075e3f7418781f50c910856260835f1e46257460a8c1303da26dc1e28719060e3f7418782df05c219240b182850b26110c5634181815616ac57d81ed06be0c040c08feb12e2086c60a895d0ff2495410a421b83da0d7c7ee904519a6085658480131615060657d83af078a2c2c0098b09208a49cc390880a81572bec0f6835f136e2c1c3f182cd030202ac25c818716121f7c4ae896312ca304c60a8bef107e2cfc119823b0436059402b88d9042a411475c87c10c321204205844c842b0d7c0f684b90fbe257460a8965107e304c59f896317de08cc10d8edf0df2330c58540ab960e0b3457d87e303da0d7c2d58215015622ac4a48bef0f2e35c415386f90e1a13043888b0b1016337c1d793b90eae0fd40af8e9e815708540c08b07059a2bec3f181ed06be16ac11887990156251c220891d0c8e1f04205830b15ae08de0608550846307b41af85ab0df21c342608711161608c44a3888d0466202c1d7821b8532086a118c2cd03da0d7c2d587971ae213043888230843726dc9dc830f038a056c10d8885050908c637c880b19be0ebc15493b9061e1d5c1fa8f12842b2c1c57d835f119230245938199830e2c220c0c18705b60c8c1af83010b562c1c4db8b090d6649dc4ae8963182630544a48e8503322bec0f68edf0336452458583af0302327c6b8418182c612e402b8149121e16f4443853d030106661808b0716121acc191927712ca20fc2d5821503323a9a10ac301160e1acc191927712c62524166891306022c1c359832324ee258c4a482151a1a332210ac7871755) (q (ReplayFast.packedGroup 6 0x151c27f8176815b152437c80091c460bbc22980ad167a37d42a580c101c60bbc05a80091e9e026c3a580a90076075c0b48c8116c6498c00785e10eee0692056c0b70746010c05640b78012026c0218147016e1b9c1d48291216a15242278936816f0024021809b028e388c05b81970a9a113c088806a832f0024021809b028e02dc71182ef02f7030407180091c460bbc04d874b015200ec090826f02ef075c0b4c03d0bc62f9c17780a9007652c401e805d05de0b64054803b165e0fbc02e8f650826093463c80b2816f0024021809b028e388c17786370e9602a401d9107018205d40bb80dd02de0ea440580b704b202d40b3800f034e1784408828112fa22a4597893282cf13f42788608828f0bf43758d1682231f3c17e842f26ed02b6032903506a5026e056816705fa1f3c0218e5104a6054404d86ef16561274830409b82ce0bf404d842d008639440a881970a91026e05682590136003c374816707460e5c17e82ef0f9e094c0548e6b087e113c03581691b5a46ec1b381b102f5026e04d80ad0086394412981388137002409080ad0dd21be40b382fd05de00240218e51022202a401d80b5034235f44ac84710136051c0d2c4091a6d06863e78e4101ba0d9a0b3c009008639440a88e231692311c0b383a7032e05642a490f102d235aa0cbc0ad04a646ea0b3c0ad04a646ec00480431ca22d247118141815e076a088c25904a6320485291db001e13d4810835b07461462056c0431ca2002405681110f9e2e4c17e41119c4605341d640ad8086394400480ad0222388c05783ac822304440218e5102a21f3c17e8ced0ded044605680c1008602a401d85ab206a0504035811105222cf41d280b50f9e0bbc37b83f1034104467288c450de243247e187cf0c6e02bc81740ad822202b40a0c4d5098e1bca056c043022240d40564111808639440a880090a9e333c32a40ad808639440a8800900d602b468b91c1019235f42a640ad808601ac4cc8e5101521f3c31b86310c562fb4072404381520024021839f0742067471180ad02a205340578141188e18fc0b38111167a176c458831a822302a4458811082cf19542a741118152010c1d08009073e388c0568151029a02bc0a0819d0c7e2d243188c47072a044437991cd00d60a3c18f80e4822312a46c584c70a9d02b602183a100123d3c292839f1c4618e40ce80a90c7e0822021c009008604447a7863904b645040d180ad1cbe433423f929f2372130c909800f032e1822056c11122822d54056949302ce35ac02181a304b618e400c80a9116212a48d78343068e48020d1c25b216a0cba088c009024200240888e23073a18dc0a883e7015202d40d186f70dea1d2c31f86f9068e02140cb81a5172e16ac2a4844f2401068e05a80090222388c0a880ad00860f9c054803b085e3f3c2a685ab01820686243803d10322a1409885e311a200a2088c11102d300240904111815200240a88d170c62087c05680e5816a054401c8d3706ce04147eb8ed8815b010c040800907ce02a405687cd02a225048a083af21920f445cc874b242618fc0cb881312f62f84072832f219a130c30440e5986602d2056c00905de388c0548f4f23d2340c69980bf034202b431f80e504a60e4c48540e59cae1bcc8e690c8815b1bb472b90c9098e13142a74043815232042078043056a395c864849f2369010e00485251e9e010c05a80a90b7e169c253821f1a2e0414318803906ce34da054c0ad015203942df8a0881cb02a405682f501ca04441b9837502d22fd40d18ffd23b650da0d1c0a901ca0bd405680090a4a1f4c088837506e605a45fa908d069207640a684330a9905a6088837301520dd40568c81080a003c0b48f451fc105a62df9020822302b405482f5001214943e980090b3613fa063d493018d04160a88c62815302a402e40e98c720bea06bc69125fd02e617a90e481531fcc01e80ad05ea0c8c00487dd015203a47b280d7020a29c457f80b906e604447b78ae31c4e1d2c1dc8e3712822d24a6f8b53048102e657f81050171035e05687f31eca002435d8629222a44b4a4487d7210200142c7822304420cc4745845301ae152c2d58103151e25dc57441038346040c35a87c702d22b2206bcf450432035c0ea8660843337b419d83a883ab26c416a83a88207068c08186fd234225dc57341a394ea29b40b4c5e31bb1040e83c892e81d302b43f9803d001200e4074889317aa040c77d8a8f14c60d5c8d0892e820702b4004889317aa00f417a83731256310c26e8169000a068c8dd877903f6467c18c84350df235940819075040e178c713927e8207040c57441a385ea01a44a14103815a24ac1b982f500122d241618ae515ce07545a89241020505a605682f50012026c4a08b49059605e2074c03901521fcc01e800915122bec17b8c4315fe1a3c53880e911d2024a074c0ad00121be426894a10f9a05444a0847f237208643bf40a98c7a02b405480e91eca104c53b882b151e04146348cd2820b02b437c8e3709a103a63f9863d030e03a469b88231cc624ca074c7f3015218f417a837305ee006c58387e3028e03a4586944525fd03a63f183730c7a02b417a800929421f340a8894105860c9410382cb039a0f9c8db94df23fe0c62054c7830c7a1fcc00480a9030e34dc3628c4281531c3431e80ad05ea) (ReplayFast.packedGroup 6 0xb401e804314da0ae45714043876a0fac2f1802922e6260c386883f03b900b600285251fc216fc9f384fe8037006c004834b0fde1b14002802f005a0a24190882b1c3100b6002802f00ba0ed41f58c690fe61f741aa836b059a00ec1c589df14ae294c3868d1504fe0ee42f183330079006e2c6836b14ed005e26083bc8027073c12f4005800a004c05a8043005a18f400d8017015200ec004803910462d5ca6883f122de11a48ad8a8d17ba1eb2002c017000a010c01680a9007617f402e4043805a005c00d8b0500862c1c054803b07e201e4539404380362b94016863d002e02a40048013016a00e44118a8b17ba1564a68402d80ba02a401d83f1013625f44bd898311522f8441f802d0086024405682db19160d3444883d50b5604a2056c01709a21f548d04091815200ec1f8809b12fa00b4021801709a2006c048800517aa02b2048c017005a1f542684043802e1344022800915b21bf4077402d815200ec1f8809b12f62f844be8ce5008a006c00b8043012202cc0168ad3134e2b6456b8ad1252a1fdc3fc90eb04262dec2da83c705ce00aa059c017015200ec1f8809b008625f4672801b250e02a401d83f1013625ec00b8be1166e0244021897d19ca006c3ea9341015b339445a80a900760fc400d8017125625bc69693148123006c00b87dd01220ee204dc01b002e4ba440980918faa49aa040cafd1256296a021c97b17c20114054803b07e2006c00b87f70ff205941e38043005a537456989a715b22b4494a8b7b0b66123487580310509010e4bd8be10ff20f1c3fb8165075e16ac59b893112fa3394054803b07e2010c040408d8f3e29b2021c68f0012010c3f440818036005c1c0917d15162a3454289970c3a17d45bd8a81096611a40a494330ced010e00d804321d22f540ac862f0582038412740438036005c05488232749006e05480090086020400d86f9011a1aec73484530c5225442c784d70449023600d801709a2017201fc2db0f65006e00d8629007d006e046803d0152005c0218f65000a0024090805d010200fc35d911506f2006c2c7810305663a2c2d5845305fa041426b89510676462201fc08d002e010c7b2800500ba0204054803b01361a3c2a98091007e02b47228a628123005c040805d1eca023401e8005012102b61a8803f91ce00f416d80ad10223edc6918edd15ce29b4574803f10b502b616d853112fa25ec48e88a917c2428c3fb85ab25ba42dc181844114ea35442a8409b811a00f405480171eca001402e808100121fbc1bc809188b602cc00d408d80863d940048121002e14942df84ff04d2259c296850d0e7e17bc319842d01761642040c043002e020417780b50122023413e803c81231be426886290d7634fa046c577015200ec02180ff001238640408f65002e001405a808d067a25f44bf8983116a252441f8d090b5602b404880b70c521aec8748e6f040e0fc419680f50b1a291c166809a816f005c7b280a9011a0cf44bf8949012211d4054803b0702005c04080b500863d94002808d067a25ec4bf89491a120fc44be891d18d2428c2bb85ab015a260c41f893101fe386404d8cc9275a06fc53a40ad802e02047b280a9067a25ec5f080b5015a00240218f65002e43a431486bb04ca2ed2056cdc1008602b412481da815b02a4004804308c2300c688819f21fe426c00a80671471026e3ca841d0a0206a4304408d8aee178c046897f129202467b28017000a29b457487c7199102360548f65002e001450840438086011402e404380ba3d94054803b07e2010c00b8ad9000a2b6c40986fd12fe25246648a6a808729ac7b28adb0d6a2afa01fc3131231005e00b803f015200ec021802d007a44541a583f100ba002435d809b0cd218f402289a715a212ec014897d130622a441f83d51506023410d403f802e02a401d805d008a010c016800915ae29ac6ff83f106aa31744be88b519ca0244077401780ba01140218ad5005a02a401d800914d602dc56b80ad15b600fc1f88a2506aa0ae454183af0436005c3f384bb01360236112807e807f02a4021802d00ba011405b8ad7015a00fc3a58ad514d62b6c354870d007a389c568403f8152010c016805d008a02dc56b80ad0c622b5401f80bd04b6094c12c9073011a0e3406386ef1ac6038c21b847309f2181a071c0a9008600b4056805d008a29ac56d8631130a289454140c78932127423940bd80ba01140218ad514d602a401680b715ae02b456d8631007e1bc437b94df16a6289402e8045008600b40048a8305de086c72b8241087602f2056c63100121dac41186bd1e3e1a0c0568684816f0174022804314d62b544d380a9007600b401e91850d2e0fc4472835510662b42056c2b323521bda04dc63104b2424c7cb83368087010c04d8151030a149433d816b002a064c0d184430012048430480ad2192133c26190cc815b061433d816b018d026e02180a900123d3c05b809b043e345c0578631015a04848dd899901c902b60048f4f016e026c0a08d16813702dc02180091c4618dc1d1809b0dea10bc05690351e8502b605b80091c460e8c31b809b0dea10bc177817b0a99026e05b80091c460e8c04d874b008602a437c80ad206a2cf407180b50b563f84684824b172d038e02180b70012388c1d180ad206a0bbc59e809b0e9602a401d80c101c6))) (q (q (ReplayFast.packedGroup 6 0x68c06382db0e1618f407186f907e204ec417845f04ea07840de88b51d820244a2a8b5f02b607cc43e881a81eb0dec06380d50df20cc405e80bb0ba60504421897d116a03d4659910d21c612440568ca5016903d61bd86f9066202ec2e980d5017a0504421897d1152031c45a82f308aa260c41f897b117a25fc1dc86ff0e0218f405b80b1034644ec64980f51e3a030440580b101c60ebc7e18419082e04a418782cd02aa07d207ac0d50df2174c380827d02a2202c0dd80b5075e3f0c07a85e30832105c14c81290f1a05fc016846509d10bce2a8854901821f346598665101602c40d182f2871302d42b480b686ff178c05a437b8df205dc783833286f306fc18284c709550dde27980b686eb18b4229865e86e70ebc1e2880b01750d9e13e9378842b1ce44de40db842a036a1b0c7010dfe05221adc48706250d5e22e814c86ab233c368435184fa0d4c1a8854886a70c4c973803c86a33ad46bd92e506090d3631a863301a50d1e04880051fa202da1a2c2f507a61c0a1a1c0b1067f0d7c072433b82f60cde20d930e832b376c0ca433381aa02f437d8080802f0dc400b433181aa1bf405e432f8c3a0a643af432d8b5e14545f088d322550cae58f80c706aa0392192c2dd1e6d005e3148016849f09f4127432192d2339c8b4411b8d3a23a2017c47f005d01c6659807080cb019408d40158aee005218dc57709510c562bb84ac807b169c01e43138b4200f2182c5a3007905360a6803c8287050c01e42fd8b8e00f217dc5cb007904fe09f803c828b051401e414b829600f217bc5c900790b4e24d803c859717c401e42c38bde00f215ac5c500790a9e2e0803c854716fc01e4291894a00f2147c4a700790a2624f803c8503405c01e427d8a4a00f201ac3f1006909e6314858e84df008c19f41d38802074a134c01912a109961b0883c84bf1f6433c424f904231ea126cb7d0175092e9ba80c680e3177403842418c6a19f211ac069139508961ed847684470d34597421f804621aa03fc7c900fd086617a87b084271f648c142098c620cda0e0c27903810776395838882f318bc0bc41d9a7fa02420ebc8530175075658d80c683a32c7405941cf964202c20e1c5a5007906fe2d4803c83632a4c1b180ba834b1a643384005800a3c620d1c005163106860028234832f001444e4193800a3d520c3c0050f4d06060028ec882f700148984177800a2c8a0b6c0051e6505a60029466828f0014a184141800a2482098c005038504ae0029046825300148cb4127800a049a090c005264d04660028cf8822300141bf4105800a4992081c005245503fe0028c9481df001472440e7800a2092072c00514f1038e00289c281ab001458740d1800a0dea063c005154d02f60028b128177001458b40b7800a2b3205ac00515d502ce0028adc8163001454840ad800a297a054c0050fb5026e00286c8812300145844081800a2c02036c0050d9501860a8807d207e056202ec005162e2af45818daf14f5011636c86828087001458b8b0f1602070c65a403b800a2c5c5878b81160100e60029337161d00be378806d0ddd00b600289c315762c3c09a81330055009e0028ee68037139456540178f9e0342004c8c912fa057420e8c01142a05b2002c05d008a006c002802f14d6002454183f9118e3d8c56d8f65030d002600d805d008a29ac4d38005005e2b44004834b06aa0dac01d8a5128e6398c347882315b64eac0238ad90256005c0138ad7007a37fc64e8080802f0174022801b1cc6208c56d8005005e0ed41f590110c62046456a8dff2251002602e804500362b44535800900764bdc176805d008a2b44002802f076a0faca398e630d1e208c56d82b9059a4eac56a841715b2404471988c515ae0b4c01e4009803601740228005005e0ed41f58009002e2f744118adb0572263456a901115ad005e171832315a20ed41f589a7204a294445988b517c222f4464897d22262fc479a8c01186a005a00dc005005e0174004801b1eca1f5441187e90fda1a3c1a5802d05ee0ddc8538039116622d46098be1119225f471e8c010bc2035401e8d231846178c2f385550c2a29b44d58ac114a632a41da83bc80730014017803b05c6418c7988ed1276900b6004801b10461fb402e8f65007200140178a63151600b48898971116a36444f88932805b0014017805d00363d9401c8a8b0012208c54087d52902298c3f6834b0fd21be43468a85026220742b489f480370174002802f0012006c01681cb00864ca4144879d27562a3431580610a4a3f842df80e721d21f4c0e880b080c30b344cb8005005e01741da83eb007a04c42f18029130620fc20b834b222a3bec0308a8a808700b400d8091008611d2048c92b0f5d010e4958005005e01741da83eb00120b340218c430d1e1aec5b6803d0bc6146c0148983107e105c1b5898f14b202063a9806183024e52021c92b000a00bc02e83b507d618f401d8e1905c6410446488c5116a2f048318ca51d5a00a435d8629010200f40308d3e805b00b4002932914da0014017805d060a2a12016c005005e01741da83eb00360024495802d188629b45748a530d760b341b58ae5082e1d4c8f3402d95d229b4002802f00760a8c884801b00ba0ed43ee9041131a23145728bc10d7618a469a8b730771006e77b801b000a00bc02e83eb076a) (ReplayFast.packedGroup 6 0x115423d87350a9d08961128081017a035417b849103cb0fac0f242f781020ee406a80bd01ca3b3403c894507ce24c46e290d6844b0ee405e801301ca02dc35a8cc9128e223488b81e1044a27020fac4312085019e06d806701020bdc05e85d3028207d406f8e2f0aa21f4413e80e518d202d42208029059a25f44c1891d107e105c1d7880b1012349218bce231a660c7a17bc91501aa019c04080c707e231b405e81e580f20392090c6af016d019e2ee80671e7e07941a7901280cf035403380bd0bba32cc06383f1108625f445a8ce519c602dc05680b51c6a43bc16c81a101220f4c88686290fa642ac5f440678e62177465993f900e21224405806700d20c5c72540db85ee01a406d832b05da0d2c2e98c6d02420f4c1cf8df301be106c71781e1108231a486281db0aa21f2413e8341088213142698d9f07ce01b43eb92730bfe19248368918873f0dbc06d412181b6048419542f781b60cac809812191ba0dba06dc32b0242036c1cf4121816a020419582ed06960bdc2f1817b0ba637cc06f834511ba15444ee80e5221e12448098f871c7a134c636897d12fe15cc05e8c09129204841dc8ecc85ef0bdc06f839f815a0dac07242f784fa0bdc2a54397800a3f44048439184fa152a00dcac7158a006c8ee438d80d636742a5817510150e2e13e8f8906250dde21c890c86c30a2437a4355828a0ccc721814c86670a3c31b86ee862b028c8c8420983660a248d8803d0626067c10442918996115a001c003026d095e1c890cd001e0a04165831282ef0a4403290cd02ed083e3ac820e836718c43ba81b28413003c12b820881f303e407b81968623140c3ab8d190905091617d854a8473178c28d84690471085601480b483670a4437741ad8e26098a0bbc389050203d614882c30625025e0a2803c80df1a7434c80e4806702ec5858b150362301a009c6f900de004c1998331017603d405980d5017a025c04885d310160ebc1dc80b502ee09f40198fb682ef02f407282cd01221a7407180b7013633fc2348b61125a24a4a7280ad107e25fc1f983f506d6107c2418505035a0d8204bc5d3077202f405a80e5016e202c35a82cd012e0544659827d0fae006405885e3136a3e8c2808491233a3f0c7928cb90629025e31487d9062231cc5b88eb108b900ce4be8ce521de02da009c013012e02d404880b70bc2035430e80051b9225f46728032812f004c06a86f900de025c0d981771e0602ec384870b01220014072835509220bd412282150165091624880b5016e11a4351915b048a0f9c0bd85490a9643a422a80dd1a5e034a10ac0e5016a02ec384870b012218740718377125233944bf8b4d04290d5605a80910c3a34d4169c97d19ca0dda15fcc6302f50af60a68304848b124430e80e30cde456c492892919ca0fcc1fa893112fe2d347db82150af60c4c18280b3112e121c0b586e3048a06ec0a682d3293611720bbc6f9071605da157c0b51f6e339c27941b38df2025c06a8f0301761c243858013000a06cc048428b855e0af41eb41b3816e187407180b5006624a4672897f1f6e2d3413e8215016500ce27980e4802703541c68177017618a435c82bf00664cc40fc8131002614440a88281016602d42d7828a80270e340bb82bf0c521ae437c806f073a021405d81b30166004c1aa82ca80271be40378097071a05dc35c82bf0c520e74019933101760e5c0418013010a34ac6bd81b301660394058835f03c20864189855b092106ce31487d906ea1cf2019c2bf0df201bc1c681770c521ae41ce8397012e34ac1d08ec50fae01ac1cf81b3197a00ca1d0c6f9071a05dc03786290d720afc1ce8d2b010a0e8497180b30df201bc1c681770c521ae415f839d010a02ec65e835505010e8637c806f071a05dc31486b9057e34ac3ec839f0d1231cc491439f8fb210b439e403386ea00ca1cec7730426003c28591df0f6d0afe1c682bf02ed0d561aa80b4872f0e340bb86f91d820e340bb806f0df20a341cb839d1a550e5e37c806f071a05dc05a828d072e02cc05d80850106004c1cf8c7303f60a041aac5af06a90e7e04283df07ca0bd40b684cc873b1ae431487d90ee6386c10992e308e236821cbc6b90c521f641ba87d70e790e3637c838b81ea3c1c0594097812e174c0ac40978716142c37c8177071a021c3b886290d721edc3c98096871b01bc0bb800507190e561b89038871b02ec1c68158842b25c44be8214871b16ac151838d01690d5606a80b300de0d5405d438b8716056209cc13901650d5628980e30bc645c4248816d072a02c414583af079209741aa897b11a6161c0978d1086ab36fc427428b8bc60a2c1aa87fa872b178c1e28c8b05160d561aa896a872718043da438b8b5601bc37c82a30ba605dc05d80b507160e360bd841b02620a2a1c5c74b000a1f6469592e31c350e2615382b500d50dee2b080b283eb0e2405641f3a606253a0dec14b05960e9c3e8830482b302cc07ac0f5016d04e62b080b680df02dc0378129816603d62b080b480df1be41bd80f5025201bc31486b91d820dd499881fb00fa04e2037c12901ea0dec37c81bd05b2068403781fd03f646ec874815880df046486483cf07a2174422a8e4b076601ba0dec091016e031c072832b0d46084404880c701aa05040028b6a8253035437c837b01ea3c1c05d80b10262)) (q (ReplayFast.packedGroup 6 0x3941af86b5059a03dc048809b0ea611a411c90ef023619d407680d50df2081c258834881ef05443e887c90fae088408e8373233a105c32d83e71221035e13e80b5017a02dc04080d7012211a419040d780da1f5a053c5e31f6e1a441dc404b80ce001c05880010ba6012c24882dd07620fac053817b21d23c74154854901b2034c06e865101de196c89781df047a09441c383511d560e7a053c49107d6019c05883b105ba02d42e9817b1e3a152406e8f8706a600a4875897b0c26064c45e8b3d100d012e2e9804b016a02f405b85d3010205ec78e854901ba03dc22080910ea645ac23486f900260c844058a41039a3f0a003c00100ce001c07f87cd04fa054414b80d7014e25f46048102814f029c2f1839f0e9613ac39386ef1fb632fa06bc17b01fe0a5c00380010ba6019c081895b1782035a08ec6570279040e0ca925481af09f42f1815100321f443e480d700523edc3eb825f07ce1d2c08189070682370c8f984f9023d03fe00380010ba605ec8748f1d0552152406c80d301ba195c32d865101de44bc0ef82831015012e0b3817a803718a49bc400780ce31a40bd800704fa0a5c00d895b1782012c014856727b9012e0ed829704fa159c113400782f6174c0338f1d0a9203742208f87000e0d4c0258b3d289a36641ee82830259012e025897d073d012e634891d181203fc00dc7df0ace312a003c5d302f615247c384411e3a0004033902d009603dc00387ff195e05d2003cd0d000e25f448e80ff0ace006a003c0071f6e2ba40a98ae281ef0d349bc404b8ba605ec2a4902d00020bd47c38f1d00ce0e2c01e85e105960b0c007840500963f0c400844f01a6087408e87d9039a31a468692ff1a9e25f467283632681012e405804b0431029e7db8f6b102500fe20381a6805b0ecc0148c0f15c9001e3998a84800305ec08580670346174c0008915104242c41279167214e001c07180c7016e02c406a8491016a0ec401485e312fa25ec4bf8983045a22d445e883f01ee32c4930838708320a64099817f048608fc0d4802b0ec2119478484e8800f000485890a702f620842e980070e622012003c0672162459c12789150ba6001c016854b0aa207d4781402da162019c8b388210346030406e8c1119420ebc6c389ed06121a3c45287b5178242ea003c7bd12ad000605380b500ce029c058817b0282174c0d180c7005a00fc24880bd0002001c13e85e301f33e8c072400780ce174c79f8d990e4e18ac87483b105b6068c78e838d0182034c12886f10e9643ec9ec4001816212441d882db017a038c6348081000203e4288827d02a200a484585e321d606ec4be897f045a351430c88a9116a252407b8007213e379207cc5d31e3a15240608f8706120d4c83688a4807f02d406380670346174c01f8f3f0e4e059c7e1827d08aa00a45ef82f2807f174c65780b105b6038c085853101021044a268b3d075e3f0c0e680290bc643ac4be8983045a1864454883f01ee00fc184815b083100b616d80bd01c6035400983b91086325c4be897b130622a4498883f04e203e41a884911d320ec491c8001038a0a6401681351c72001a07cc0bd01aa210c4be88b5065225fc4a48ce50772325c103897b002602dc05a860d21de024407c816700fe1a3c66480e481f302f4421897f129225f445a891d016e31a40408311058a0adc07c412d9f0e43c437a40a78ba605ec09680a703d6429c03391671e7e0ebc31e81a303ee09f414b802912fa25ec4c188a9116a302445e883f03aa159c1938a8115962aac914830723ae09aa0fbc0670ba63cfc8b383af03463c7415480c10d1e27b48ca41eb8e4e3cfc03381a302ce3f0c13e8151052e115423f874b032a07dc53e85e31785029e634806703461f7c4ad8b4117822574096817b0216174c0ed90a71c62204c2f0838b0052179c54d80a7155d076e2e98411195e513459e8fc3039a076c2f1869102a2034c78e41db8ba651347e1829707da096c0f58f4e839b0a241c88175a19a034a096c17b0ba604b403381a302ea0aa40b3868f06a2351c0f24175834609f414b81e512fa22d42b381d515022b2c31d83f12276303c5d58207158e1a3c03f41678a920aa422a8657227104b603381a318d21f7c4ad8bc10ba6079413e85491f0e0c4c2f0833c81b709f40ba816b00e308042a7406780e2404c2ed806702f6037c17b83d907a60ebc06d8e2f075208941a78551218a076c3e487d11e06011c7c381671be60dc40e68d9f025a0d040d483e7196e0e7a0b3c06d214e0ef437785730e963bbc8e293f502ce4f640d48cb6877b178c2b38ec3158a2c9c56543b380522ba21a8c27d06a2152a1d4c5db07210e8e632864c840300f475a830483cb08040f243a18f861622038c5d300e10e7e1cf8ae715d2442c557439f8bc600a471e92a3210a2ae21a2d0e302f501c6405807102f6089606f8e2f03ea1542100c5e3067907965738a9b15d20fc442140719df201c2033c06703ca19b410083d310060bdc400817b1be6037c2a881db1f0e367a100c06711ba02b40f282ed016e245405e85d31016513479f872f0e5a038418f80b503c203940368201222e006431c888920661fc45e0827d22d202420f2c5d300ce08941a2841b0922020463681e4844b02b4636822505ee02041e9849103cb02f40f280d485ef404c1e98cb30e76) (ReplayFast.packedGroup 6 0x4cfa11dc001254d049e0008126846f0004967422f800230e2116c001260d039e00080e6844f0004588422580022aa205dc001017508760008ade841b000458a420b80022c2a102c00107c9080600083e283d300043a441d780022c0a0dcc00114f506260008abc822b3724367897b1fee5002055c7190709028613e82a30625014e5f08c8b166e13044ad8965178220fc5a68c35223615ec282890110ea1c6c0298a1d0ad606ba005c00b179d012e17e87230095019e38c87f904ee191a00ec6930fbe256c5e089631252257400e83bf1eb100765f085550d26185461e906f108e177c638400b800203dc00591e3003a46546cb895d014202ac2378a7712b623ec5e089631252024c30a8c3d18263144033827d054607b476740ab96ea2c1a050c00b1b2e25745f091e3182631444b2883f12b62f044b1892901ee028430a8c3d147a1e0c0558be111aa29b461a8c8b108e14141678198815730545f08c1303da0622050ca730156322a033c6150a3623b417081b880ab1f7c4ad8bc1045605241e48f588057052401588951dd10076000800b161618545a18a7b1526271c8f180f70a62365c126895d12c6256c4b28c13182a2fbc4948bc1107e3c9c51e8c3d0142015458a8d7f22ba303c6128bf71a9e108c0c8801d00cd015600086cd161629ec5a18f27097e185461e8a3d152614c43c18055186a2bb202ac4fb127a1c741e082c7143a419c02a8115047502860008b0b18263c9c25f8615187a28f44e392e107fa2c446a78813041625e437d8191075602842f641d580022bb20d6c001159d002e10b800b232a2dd45e7419b8e2616cc682418f80024ada0b0c5e312ba256c5f08bc11bce41ac3fc8483035a083207dc11b01e706cc7a3405d83aa05ec16d810b078a2cdc6b08a0512e225ac04e88b5004b2f041f88c5d102630040c7855701f5002e0008025232a03dc0058b0315fe0174079415b87e20f5202ec0011606134437c8a710546056c1ae83691565002e000919501ee002c6348b1514ee1f7c0f6895d18262f8460a8188801700948ca800b01e603dc151827d0a621be426887190e2e18c43b5815b0666353402e916706ba2f9441d81a7004216ea02ec7d90e79002e00080f7054646540eb8a7b1686002c12683a30f82110411b819a801700048ca805d01ee0a8c37c800b02b71dac0d98333212611fc07c80d6801700045a181d70fbe25746098acf134a30544e380f7198a2c44324870508821544060830b05c2002a0abc28f0ded053e2b38ac4804b00945e7405580a607a41638e85061e107c17081af10c6033a012d195004a0154079c35d01e5044650a821c81e71f7c4ce895c80ab0004012919501ee14c44e381d714f62d0c12687df07461f044ae819b18263054668816100aa122c14288d7256e36d202ac001088e2b3a012d19500aa0d7438b87190fbe25744ad89651812304c5f08c1511a6028c5e0883f1bce009416b82630292228c43b886d078a09d450a83f30af617946a784e301e60a6c0d78f3b026e162c28d8a6c81e707b466b830701e61f0c2c540558002465407b8531138e2c540eb8a7b16861f7c02e895d12c625941c08c13182a234c5f7883f00aa02840008d5b02220a4a02ac055097e130425a864921c21efc30d861903161624438809f0b25044600087d914f6075c37c82670e0e356c714820516220f9c10380e90c621dac4d490df0221028600087df12b62f0450a8965107e25744698c151826271c10082250786427c66b83070c9202840ab815b0f860b7c1d084190b0e10941f985e5029d08960008a15138e1e8c0a4821d8d162f4c42742018002271c0b28200842f00047cf416582c60594187420186ee16f2018c6dd0db63fdc2468031196104761fd8403023907de4af870d164e25745f087f902ca256c5e086a517a216cc0fb814917c6285428241f7964e258c5f7894912ba304c3528277059219343cc8467090223c20fac1650c8e12f413b85ba831b1ce41318c3d182e063444186211fe6085a0f5c0012619076e2db844a81970f342dc80cb1ed107361e581ef16f106ee5e28c91137a0a942fb41b988f24e6c5f088d520de028c46985e31bce00a40a488470c1e15fc2139178834f0f345f2816313d9001e0a28df5000d05fe00092bc82eb000406380bb01c6050442240d983660ccc23980d9197e0a04872416786260a3c06b4153a2da02da09ec5151bed04d630f833911d900960128021004643844cb41338d3602da096c1411025047e1b68f00823b4144372411b82960b2c182411795ca0fc46074103835e2872033cb2712ba30546098505090a04945228067038903fe17c800e81f30b2c0074001800203de987815881af0a0415e40a785be114204acfdb1715019e1e1809480970a2401e800786aa052c3b640018002001c3988f06800f019c00089152162093c02585d3014e05447818007022d029e000817b1e3a03746088ca1075e03048588067232a0d8c053942d15c62b0435589ec814f00040bd824f0a36019c8588915232a3c7406e8c1119420ebc060856715922b1455586170649012e05880b50922064c16e81b8800f174c1178d791e0d00060338007017a02c405a804b04fa178c00080f9092100060a8827d0fa21f243e680b500ce02c405e80b70002174c053897d1306339441f80d702f6)))) (q (q (ReplayFast.packedGroup 6 0x193c1f888a918ba071c73e88808023004407b4083846e00a40ea404381562a0a008c0830066004402380d102f602140da8042810b3b1435c86290ee6439c0db8741171e01ac5ff82870f2605441c98b5c810700cc008806582f61ae43eb87d90c52030c1ba8ec104d24d9c1ce80d3036a487a021c0830d72011c0218e9500fe09e4061804d06ea2ffc07e40438d7218a45c78e890085011631487d90fae2dc43e982031d19010e35c86291d82010c3d54011802200cc02280cb017602c40488131020618ac38f80b50bc6146c03280b30b5e2724321874b12d61bbc467921680cb038c05d80b1016a146c01a80c70bc61c7c060817b080e021417a862b017604c40da8101243e0374154819f005e02643a5806b030201942d590e906350306315871f1f7603043b6800f237611fc377815109460afa081c09101c602ec06a8013000a187459b897312d624d45e085f50d861b6c50a8dc9137a0a8424685790a6e029c3fe40db92362042067c61d12ba256c5f0893117821fdc36d85791b91032e0088217232a07640bd810b02ea0f144ae895b12ca2f8460a8bc1107e379c6458b37092a285488d822b0b6621d40818148818318ac3b680c8812f01542bd84bf096a21bc7a64087934e218454c4045802201148ca86d3042e028c4ae8174808b02ec0588491014625ec1f58214808717545c740118066010c31486b9037602ec07180b1008a07cc04380b5015a0b2c00880c702da03040674045808606ec05d80b10922028c4598097015a011405a9267018e1f64019808512f60b7407186b90c520fac69a845f0e9607846358682808b06ec05d80b10922028c4bd88c707760b7407180450b560a8c059818701960fac03190891c7a1e04910884b220501160218773037602ec05880a3116600cc35c8629012e02b406d80c70426011400740dba4ce02d2022c0bb0162028c45980330d7218a428582c3016a499c06387d90ef601143418221038611c40a1879303fe2e3a04bc1bb016e010c01981850251021e35c87730182025c15182b507121d040438205001d030635c87c9050209f428381e6812f1dcc35c8629039a003c0f780c103f207b40a2809701b601143e5943c83f30c1418981451ba1073635c86290a160b0c0e683051d8a05143c9806a83e71ae4314818503f2020c165814b03ce046c0df82b503e507e60c286b90ee6021c00781f903de0ad41c48741040b0b443da86010f6d07e63e48399050107be3b986290d72003c10981cd03da051404b80451fb61f2c3438c1f05660eb20f6c6b90c521d041eb828b052a0b4415587cb040a0e92043c6b90c52021c28582c303ce07343c9838883cf18a43e4828100fe088471f41cd8c520c14189814503e506ee021803302f64c3c0c2cec504fa0a8c061854b1d822d7406e8cf682db0bd4315871f000e05dc7dd816d001e3ff40c283890502046a0bfcbe112621fdc36d85ab06b5057e1e2895d12c6256c4b28be1182a24a45e0883f166e322c5a28b4d223630d426080750b76228c0b1815f06120a6c16f82e10d4206ea0b9c185050100fe17c800f059606d4080803e80a7014c4ae404380860564021930e823f2ad408f8a66822705fc10e40438066044c05d80b1012202dc0988173008602d406a8013000a11a430e87f912e225ac4ba88a919ca2f0441f867709e6018c4098b4d053207141f8812482e702ec05880e3054609f424882dd07d63adc4164113806605cc0ba89631252010c0f381cd15162a14540917d02262a320f3c20b035a07541218113044d073602182a304fa05ec0ba863d0f06030c5ae862f228e01345ff81f90d1e50341038963125225740ec8c9100a62b9a021c2a304fa046c021862b0e3e1db405483331a2d05ce019863d0f0605d48ca821702e61b344ae80a3156a014c55741758fbe023604681d90ace31620b9c95d12c6028c4948ab515562abc9c58113156d048612e90f50291033e3ec814b055a00641bc40c18a5226c475f40ab843a028c5564089951a3a44044403b85f601aa019c03b001600cc040403b8076002c05d80b1017a020451280e48077002c0588081007605d4072403b8076002c07180bb010202c4098878303de124407b82f501ca334c37c80130c621dac37780c9005e3e1c8dd855101820aa466b83e702e500ee00580b1010202ec07180910c2a02d401d80c702820b6c01a82750a3a22d4672846d0fd500ee00580e30176020405881310f0607bc01d80b50122185424880f70a62010c2f1851b01ca07b466988e519b21c5c09085b501560a1424b886512fa260c4548ce510be20fc66b846d05c2033c132857a82431fec2648971046625aa07fc6370635010e13e82a301fd00ee0058091017604c4058808101c603dc298801301aa001402181cd16f20c0c5c1803b03ce231c492897b065e048207fc11b000e03d407f41ef85ba028c1f588c712f62054844881308be018c425829d03da07bc167412190623722019c12101c900060008032836300040d840438002010a01dc0010075023e000808e858b00048e442bd800235fa15bc0011b590a4e0008292830f00040c3418180020602154c001205d0a9600090c284ef000466240938002024a138c0011ad509ae00091c684cf0004360424f800251da126c00105a9090e00092e082570004095423f8002) (q (ReplayFast.packedGroup 6 0x41ac2418be300490086019801101ce002c05e80bb026202c4071800101ca008408282cd007202cc011897b12fe260c5f08949107e2cdc64586430196060c20f86f90b56083c0d480f30f2e0b2c6264023801602ec0988033004200440828039016602f407282cd0162072c05a80e3186a120c5f1857b019625cc4b589751292233c41f9089083e0f9c01f85e30b5e008c0aa8bb6807f0bd40008629008a1dd484b814b007e3d22022cceb081639441c480438502030201cc2f500021f6431480d3008a1f4c711825f02a203a412d8c7f0cb2086404c86f4805f039435a80b6804b1c4c0b182fe8047004400580bb026240c44b588cf12e222a42d78515017a02c4250857b10e621e40118587101e06bc137870e8047002c05d8131021202c2010c00b017600441dc8038801746540108113002200841068363035a1ac43ef895b1782002c0ea822500220fc462e80e7005200ba005c36300220084106800b035a1ac43ef895b17820754008820d0002008c0698fb7005242143a583e7044e39440a880b88047004411640218042021c1b180dd004a008c463897b0e8a0fc4409878b2111008e012802101ba021c1b1800b0c7a00043348be1182a322c59b906b0e261e1401185af0109008e011874507e2088c466853b0b75009601080dd013a010a010c363001600040438629004a008434786b1152e268c16d83f108be078433086f900b900860108025010e0f141b180010fbe2f9404e895d181216ac13e8be1182a2cdc95280230df203ec0444021804a0d8c04380210d622a5c555805d0f0a0c52012c087078a0d8c005863d000219a400889bf1c4a2a9413a82db105e04ec45488b5038a220464982b1118a043c0124021810e459c85383c506c61f7c4f68c09004209d204cc2710635021e04380110132065404ec3c506c61f7c5f2895d12b625942da8be1182a2f0441f906b092a018c5f180d0810f021c987404380860d8c3ef895d17c20374952906b078a2f9459b84c10df2305424a8965107e256c5e08963129216ac604800104ea018c1f3809d01961d8c1078563182e3fcc536409d95b203cc07d814b02e5010e1b187df12ba028c99d8042810f004413e819500020d8c00580d30a620f1400887df17ca25746048c15014625b424a8ab90e261c5437e8275254643942dd82d9034d00d62d985b502921b5408140018022000405d80e3016204c405e809102561d4c04381a3018e050416d8035105e04ec14f8315102628a422f8535040e0354248810d0b56078405980ad01d2036a043c00101620cfc0008011017a024404380b30266000405a8011017a02443a980bb026202c4071809d12e225ac4548ce5178211ac5f188ef090614dc0538147061218840628592813b000405d8091002202f404580b50ea611bc09880b101c644cc72e80cb050a02744be88a919ca11ac05381470c421f8204ecbe311de120c2bd40878002004405e80910ea604ac07380b501fa02744bd8133010d027600888111f6e00ba043c531016202ec0088be1182a2cdc64586f9066216ac31580871bce059413e81770182078408d935306ae0be2043c0bb002202f40588be1166e1c4c6458c1501161d4c09880e30b76098c142851b22d2240c4be8ce508d6029c184813523aa027411c85748003035c06180010346021c0b6800b0c7a03d44db8ad715421a0416d8861105e15c445488b5018a056c6498025118903d61e281a30ea61a648eb808b181e03d46a78be512ba258c1f883f30b6e16e45f08c15129224a44cd828504c617cc59b887d0bf219bc7f981c11fb9030e06b85310002068c043816d01ea26dc55088611812030a07ac3c503461a648eb808b181e2f944ae896312b625941f88be112522f0441f899b024a1c4c59b40d78002068c043816d002226fc09e8c0900a7369c3ef402f8bc20a8c41b80a0800300040f58001005e0d8c2b6402f80020c8c00880dd005e1f7c73881d0805f014c06e83e112ba2f848358965107e256c5e089631252252460a8c090ea61a646078811078a322c59b911b092a1304092913301961d8c2fc802e80a700444cb81cf15162a3c77d8a830fbe022c60783f312ba258c4ad8be1129224a45e08e5d22660632017cc3d1fe6087c7ee40018022014c0d8820b041a0af40058b29181e00044b182370bc224a417a81d50bc609f4151823f06260c1431583b701ea03041478145005e430406b824d1431014e8ca853106460d8c1e28053018625744b1895b12ca2f8460a8929178220fc8358c8b166e1254260812515ca4ee40b0837c824b0f140318be30ea61a6402a81250b760b340cc405386c6002c31e8011160e26fc5748a77096e014c350875b1a9e178c0af412580aa16ec0d387c105be069461e8124810f0044149808682db00445458d6f181e2a3a09ec0111c4a09d2081c895048d036e0a88b5c80071b342d785150cd2036c40887130e2a25f44bd82d70872217c469832d10e62edc2c29097085205f4001862682030a9c3158729051205dc12b40fd8022041207bc3ff18e103760088fe881a718a41b340d197a2066c17f40238042008c63040cba0d63974677826281872eb43ef40c1823603d400740ab8bd63a8204cc011184d021e1058c0f041900460088343232a4bcc0084085827a2a0c56889a71532021c16d85e30276) (ReplayFast.packedGroup 6 0x2046c1fb000101de1b8800080c3085c008806100ee027c04640778022018403b809fa61e027600086290d724cc406f8ec52192103203bc0970022018431e8783013a2c7c3ef896312b624a45e080770152022c7da8dfd0bc628c2045c00105de18ac114934d020d01de58f87df12b62d045e089631252022c4d38a6b157e2a6456b8077142a112410891ed16be1f041738414813b000419b8060812f0264987408b80161f7c4ad8bc112ba234c5f088f71812042c00883810a2a16bc18e90f3206209ec50a9133011630041c1886901e212fc25a853f0316027c066408b8fbe25745f0913312b62f0450a90f3206209ec28a85af11ee0c74469801107020fcc3408f0f012d00761c4801c80c3085c987800106ba022c58f87df12b62f044ae8be11826004406f809d00020bbc2d591bb07d20f3c68e94bb04a64aec8c4848f00c210f472a409d8002026406f801121c61544862815108823e1c21890430bc6433433587a509a238b204cc001054609f4871408ba61e00f6000837106ba004417780df1be623744ee81e1221e0a341d790c92376154486284411f0e134c2b984d10736053a00ec00105de001c00e8281007a03041448462803b0004003825b228218e4864872306c10046008801d1fa5011e1b68a768047018c1b683f6803b00040088b1f06de0d2c06f8df311ba0a34162820102e2008c8cf804702a20072011c00100220dbc58f8df300462372044c5630125021e2b18266810b0d64112408386da29aa033c00111ba37cc20d8023858a008a031c36d0371007600e812280bb0b0c07c405584fa0112008c011035a00440c7403b8d720094762827d00d60bec01d405382d6070a019c0530001006600087d9008a0084140901d00320884160817902de1b9c308860b09de370a010c0010fb20bb402280d90502425c120801919ea0b2c6e3829080234c3c0198011004206543ef895b17820e7a029c0df0582036a010c6cd004200440ca87df12ba2f8488986d2809f285406840218002004401081950fbe259441f895b16822f04604803302f6042c4288371214e015402793d91c061e240044011800200cc01080110d720094762806b01c20174031896b178205ec45790a700520a5c029406380021fe41d7840c80bb000400880211d8a1ae4012806b0df215147604053a2120002019c063006625c460481950fbd00ce019806304fa09cc2d5803b868a0002019c00104fa00840088045214e00cc02e901c80670004008827d004201140318629006606cc0ca803b0fbe114c4ad91d91782204c71884730e96178437882b30d0e196c08c8053050609ac1824063800209f400880210d720094762806b00bb0384122403b800209f465687550076153a028c0010fb23552010d30f06ba00bc01084d10fbe34144ae895b0b6a304c5f08bc121461fe46ca8111078e0482010c051004231a43ef895d17c245842d78c13184e018c320805d14cd0146987802106ba1f7c4ad87830d9a1b4c7a58067214e0142033c5ab004605ea028c0110cd22f045a0802900a22aba031cbbf214501764cf81f715650156008866900aa2ae2028c05115350086008802118d21f7c4ae895b17c22f048b085ab261e09f40228e310bc20e2a02ac05115490086010930e80a7000419991d90dde0a24378805300d6093c12880af063d014e199813f2732050a010c35d0fbe256c5e080110ed609f4022904d00410146171811c809f0a9412540458462000201fcc691a0900ce13e863100d20bf41044025800218a499840238002037c46e90e30aa208bc2188458803b153c2299366802300740088023024d00760128033003a26dc55a8b070c82014a00ec0250066004431e803f07d6303c4df8da7003900fe4cf8ab90d32303c0cd808b07e60152012c033004a2ad4539808d21222b92012c03f006601140128e8f0fbd00961f5895d12b625940128be1178220fc8898bf11e1e26f407b8e971ab61304a6c40458066267c9c58ab7023e299c4b180cf0d4224a43858709246a015201fc0110d9a1e0c019863d1d1e1f7c4ae895b17c22f047878a15223613ec49e86d3003a444c02780510e3500e6000841b02f500ce987802f800209f41518344803b0fac00e402386760002008c011041606240eb82370d26303c3ef820d12b62f0471e8d35010617843a5824303d60086000827d05460284147828904da40cc3928d331da601f2008c01115f62acc4d9933d23c6007660787df1e9625744ad8965004a2f845e0883f222626f46ad84c110d1004600e89b7156a4a6c57291e30fbe3d2c008895d12b600945f08bc10aaa444c01487170b75007630a86930fbe25744b1895b12ca304c5f08929178220fc62880672736008400e934a80431a4c3ef895b178218544b18929273625746098be100ce31444b2883f0042007600e802301560aec012c3eb00b5008e1da83eb00c62152010c0010d261f7c4ad8bc10c2a258c494939b12ba304c5f0806718a241bc5578c3500aa0aec13e83c917ca16ac871856b149900461da87df1e9625744ad896500b616dc5f08bc1107e155471e8d3500c6253420b400b8602000600580b1067e004400580bd000200bc0104001806618f400580b5002202f405880e30176000433480c7028220bc13a88a9116a0f5484388c7118a2f845e08b371916))) (q (q (ReplayFast.packedGroup 6 0x2c0638141065602d481d897d12f622d45f0893123da423c024889b000e0354009819307d243ac2da85b305ce0a140a4802b006201cc3454007800a0264000876b000d002e0048023015e00043ec80f701e2037405b83af019607843b986af0ba2003c2a8801308820e6a002c009004600b404c808109220ed41f58067018e068405a85e321d640ec8b891730c2e186430d897b0e3222f401a400180120564004800b0122039400080d5000a187415780b68003002400680010c561c7c05b80b50ad2005c056400d801202d409c80090922002c00080e507d602d4014897d02f622d40828168801700240178158800300240ac8009004600b405a80010bc6146c00683810122020430a8531007a03540098005006637245d885b50b6625f44bd891d19ca2f844988397211e012436e86db00ae21fc44d81c9091a236408a844d0d2e002c325403d801202d4040861501ca00f41698fb6807b1d2c0bd8007814e02bc00391bb0ba2028c06d80c904a6034c07b803c800f02bc068855102a2096c32a4001801202440068001000e004c05a8081016600140a9400180460024016800d016a0e0404880810c2a14c404c80ad01ca000434b8cd911ca0dac06a8013000a01042f08dc9007e25f40d5891d03ea00ca020c0230012001400980d504fa024430a817f124a0d1a01fcdc9022a25f444d8ce5173e01d201ec6f3116203fa006c17b0012008c07284910102042c01f80b500ce02cc7238023005a002405a851301221a5c30a81db11ca124401e86cd001a061c8b88bf10eca17ac4b8897312d613ec0a382e911d60bac2fb819709261114215400d8012008c01680910d2e18540ed80b511ca33642dc8263001a17ac2f4857a801b00b4011800901221a5c30a81db19b216e40a488e3016a144c01e86cd1c7a25f44bd8539123a33940a38f2708da0bac006849310ad00fe01180090122039447283eb076a031c195816900f622cc45a8765117a23243b38db0807b00240118013000a461a019c00900460354002917e805b00240714023801202ea00fc0b101f21d04070401d81860a0411080d6802b032c05380b9074a05149e74007803a028c0538007061a0072008c27d0fb2014407e81030c660534038400f814e18c43ec8107012a32fa000c0a704fa012c00380cb01be0e9c88780cd01520cd400040099dae0184007820d00121acc0dc4009812e003c008808500c2083408587df12b630245e081b9059a0a4c5f180088023003c00881050225004600781eb00c2003c0eb8015041a03c400881e104ee018c6604015801e005408281ea802b018411d8011001e044a008c01100ee003c05380af01ee028404c8063018a1f7c047895b0e96205c0ea400f801e01840ca400f801e007c00a80890046158c62d8a99263e25744b18be1129229ac8808d7109be159c7d64015803e003c04b80610022029c0578b1f0fbe34144ae89630b562f845f780d10aa21fe40a88441075e044401981e1221e0e8c06f83a515fe4eb4538923d033a119c00a80412045008e00f800f012e2a6c56883590b5e341200fc02d261d005e057801700d2027c0674017821a46ec087400f801e00f438a809700c2005c00f8c5b0bc62c7c1788d4f12ba008c3ac8be12266013a00fc00f007a025c0858a9b06b24c7c4ad8c09178200fa00bc00f007a1c3404b801f00c2042c00880af163e1f7c4ad8c09178207943188017007e178c7db86910e96054467591a4807f29b454d8be3059a0fc4004401795c6178c335400f805a004400f87d901ba005c01e86fd0df200fc08c8fc72126425c6f7800e807f00b401e870d00c23ec459c403d812e01845748089008e1f7c4ad8bc1005a40ec552402d820a00f2011c7150e26229c4ad8bc115a22a641f88be3090630d402d82fe803f008c01680970106025c011801f0b5e158c8f88d04805b008c00f8011015e00b40828b1f1a0a16ac019855108aa032a016c0af0046007c0308011014e00f401f8b1f0b56365c2a8895d12c611045f08bef0ff20ebc08881e107462bfc57d93ad153e407c538402380c2369a00fc08700c2008c1788b1f01120984030801f0ac6045c54d401f914e2a645688ad71e52007a011c0870046004408c84af012e022438a8fd301060224030805f17a225744ad8be11782229c39c802c810702240418ad115ae178c617408980c23fa2043c02300c20044082809b010e1bf47da808b01f60132043c061184d008e043806104761be400880a7012602242f180230fbe02bc6a7895b0e962f0423f92eb00ee0312043c0610132021c049408980c2022459c404f8fbe256c5e0804e807f018458f803e81bb101c06e411b814e09f43e94001862e000208cc3950001005e00b8000820f041c00041119a4a0002087c4350001043620680008213086c000410588360002081c249000103f646f800081f7077400040f99072000207bc8dd000101f603e800081eb05e400040f19be60002074d1d900010386893800081bf395c00040dd98aa000206dcd1d0001036611a800081af4d3400040d393320002068d0e30001033e9958000819b046400040cba1920002062c9dd0001030e63980008173344400040b181c20002057c0df000102ae176800081530c64000400b801607c2053c2ef0001028e1e7800081430f44000409f83fa) (ReplayFast.packedGroup 5 0x2041dc80e518d20b3476680791a2a25141f983f5078e0f24498836521a9001e001800d00120004007800b004600b40c9808100220ee400380b3016a039463482cd00f2076c68a80eb07e606441e383c90bd20bfa008c003000a008c004800109220ee48c3400f8006002406a40058006008c00080090661000e0048023001a00b4005800f0702005c31e80e50c620b3405a80110bc6004c0638141065640ec4bd898317c2234c41f815d2222005405980050b5e39743a59097176e10e4001817d10e60b9c09b4015801a0024005801302820cac07282cd016a0044063903b130620fc20b83af001e029c00b8631019a02dc04f808d004e041c02680ac802700240ac800d00021f6400780a7002e18c4012810701de035a008c00d001e029c00b801d00221ca480e80cb002a0514a1e914101be300c14086e9037d00460068017001e007405380f32126052c080805d019646248a08253050200a2007c00b004600b40048491002e039400780c703420fec19583b5059a44fc0e989cd1192231c462823d116a2f8445e8bc123da3cc46588db11802100c0768207025e029417280f5032e02cc0a8842101d201f405f400f8002008c004849101ce0fac1da8019001e02cc0098e80801f008c00480010922039c1f583b50032039400b8105015a003c00888c48033008c00680ab002e18c402a804500420a0437c901d011a088413f82b503be178400c86e900a5005e01680090046002c04080e5003e005c059837f006d005e00680090016008c0008017018e007c040870d18d2039431880b50bc6389c8c6874b0b560adc0bd80af0aa1005e004800100da02dc00b8129004b00343ec87d70211007e00480b7002e02d41bd8009001a002c011801f07ce0204072800704fa0a8c19580c105720ebc01240298712059a012c00d0eee003400080a70c62424c12c943d02ae1bdc0a6828900b207a200fc00100120034005802301ca0b346348081002a0a9c00f874b212e34541d781bc803f003400a82a7014e18c46db8e5104b2010a00bc00902b2008c00580090922020401783eb1d3a004e4b5801197820852006c0090016024400680c701ca0844195806f02821d4c0f18bd8801b002405b812900720032007ce870015003600080090255002e000800901790006004800102b10016004802301663174196897a8003002400280010d72009405a800d016e007c00580c7207625f445a8027015a469404e832b00fe230c248400d800200ec002400b800a01940004005800a05ea003c7d904fa015408d80fd0022040c31982fd05f6053406c806a800b0024011802d0102039404c80050702)) (q (ReplayFast.packedGroup 2 0x2dc07286b51b5204b2003c00300120004002800b000e03941dc80b70d6a389c05a40078006003400080090046002c016800f000a001c072862900221f6405583b900360a04046822103be08f412a902b0d1e0b346648db901d625141e383c917c224c41c78d28800f001c00180090002008c016800f0016) (ReplayFast.packedGroup 0 0x180010012001400580070772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473894 : (runProg 6 (evenMask 217) (s2473894,get4 s2473894 0) p2473894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h63 h64 h84 h100 h107 h112 h122 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473894 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3199,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z894 u84 84),Z3972,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u63 Z1552 63),(R u112 Z2475 112)⟩,⟨⟨(R u71 Z310 71),Z3498,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),(R Z4051 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1812,Z2630⟩,⟨⟨Z506,Z3722,Z506,Z506⟩,⟨Z1269,Z4150,Z1269,Z1269⟩,Z2011,Z2757⟩,⟨⟨(R u7 Z691 7),Z3885,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2287,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3304 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,(R Z3992 u100 100),Z939,Z939⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4071,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1889,Z2656⟩,⟨⟨Z565,Z3783,Z565,Z565⟩,(R Z1321 u122 122),(R u57 Z2081 57),Z2781⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R Z2323 u125 125),Z2890⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨Z1019,Z4010,Z1019,Z1019⟩,Z1693,Z2548⟩,⟨⟨Z421,Z3596,Z421,Z421⟩,⟨Z1163,(R (R Z4103 u100 100) u107 107),Z1163,Z1163⟩,(R u6 Z1925 6),(R Z2694 u100 100)⟩,⟨⟨Z612,Z3824,Z612,Z612⟩,Z1370,Z2148,Z2801⟩,⟨⟨(R u1 Z802 1),Z3932,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1492 32),(R u112 Z2357 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4030,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨Z466,Z3658,Z466,Z466⟩,⟨(R u57 Z1226 57),(R Z4123 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3861,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1387 32),(R u44 Z2225 44),(R u63 Z2820 63)⟩,⟨⟨Z845,Z3952,Z845,Z845⟩,(R Z1530 u96 96),Z2382,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3207 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3976,Z900,Z900⟩,(R (R Z1582 u96 96) u127 127),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2644⟩,⟨⟨(R Z526 u107 107),Z3737,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1292 u58 58),Z4155,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u112 Z2039 112),Z2761⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R Z2301 u61 61),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3318,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u84 84),(R Z3996 u107 107),(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1659 1),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z386 1),Z3566,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),Z2660⟩,⟨⟨(R Z577 u108 108),Z3789,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1345 u59 59),(R u121 Z2100 121),Z2785⟩,⟨⟨Z739,Z3918,Z739,Z739⟩,(R Z1478 u125 125),(R Z2328 u125 125),Z2897⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1030 u5 5),Z4016,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1707,(R Z2565 u58 58)⟩,⟨⟨Z437,Z3616,Z437,Z437⟩,⟨Z1176,(R Z4108 u100 100),Z1176,Z1176⟩,(R u70 Z1941 70),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z619,Z3829,Z619,Z619⟩,Z1374,(R (R Z2164 u108 108) u122 122),Z2805⟩,⟨⟨(R u1 Z809 1),Z3936,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1497 32),Z2361,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),(R (R Z4036 u84 84) u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1754,Z2594⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,⟨(R u57 Z1234 57),(R Z4128 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1979,Z2736⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u44 Z2232 44),Z2829⟩,⟨⟨Z856,Z3958,Z856,Z856⟩,(R u32 Z1535 32),(R u63 Z2399 63),(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z3982 u84 84),Z907,Z907⟩,(R Z1586 u127 127),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3514,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4060,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2648⟩,⟨⟨Z532,Z3756,Z532,Z532⟩,⟨Z1301,Z4160,Z1301,Z1301⟩,Z2064,Z2766⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,Z2306,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z4002,Z972,Z972⟩,(R u65 Z1675 65),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z402 65),Z3572,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2664⟩,⟨⟨Z587,Z3803,Z587,Z587⟩,Z1353,Z2117,Z2790⟩,⟨⟨Z766,Z3922,Z766,Z766⟩,(R u32 Z1482 32),Z2336,Z2904⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3382,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1037,Z4021,Z1037,Z1037⟩,Z1725,Z2570⟩,⟨⟨Z450,Z3623,Z450,Z450⟩,⟨Z1193,(R Z4113 u107 107),Z1193,Z1193⟩,(R u70 Z1949 70),Z2703⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,(R (R Z2169 u108 108) u122 122),Z2810⟩,⟨⟨(R u65 Z826 65),Z3944,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,(R u112 Z2366 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3445,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),(R Z4041 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R Z2616 u59 59)⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,⟨(R u121 Z1251 121),Z4134,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1994 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,(R u44 Z2239 44),Z2838⟩,⟨⟨Z866,Z3962,Z866,Z866⟩,(R u63 (R u32 Z1541 32) 63),(R u112 Z2412 112),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3986,Z921,Z921⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4066,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1881,Z2652⟩,⟨⟨Z548,Z3775,Z548,Z548⟩,(R Z1317 u122 122),(R u57 Z2074 57),Z2771⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2313,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4006,Z976,Z976⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z409 65),Z3579,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2674⟩,⟨⟨(R Z602 u5 5),Z3811,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1366,(R u44 Z2128 44),Z2794⟩,⟨⟨(R Z786 u96 96),Z3928,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2348,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,(R Z1742 u100 100),Z2580⟩,⟨⟨Z457,Z3641,Z457,Z457⟩,⟨Z1216,Z4118,Z1216,Z1216⟩,Z1958,Z2713⟩,⟨⟨(R u6 Z642 6),Z3854,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1382 32),(R u44 Z2179 44),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z834 65),Z3948,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,(R u112 Z2371 112),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3472,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),(R Z4045 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2624⟩,⟨⟨Z493,Z3710,Z493,Z493⟩,⟨(R u121 Z1258 121),Z4138,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2002 71),Z2753⟩,⟨⟨(R u70 Z679 70),Z3881,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1422 u84 84) u96 96),Z2278,(R Z2853 u127 127)⟩,⟨⟨Z878,Z3968,Z878,Z878⟩,Z1546,(R u112 Z2465 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3200,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z895 u84 84),Z3973,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u63 Z1553 63),(R u112 Z2476 112)⟩,⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1814 44),Z2641⟩,⟨⟨(R Z522 u107 107),Z3726,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,Z2017,Z2758⟩,⟨⟨(R u7 Z694 7),Z3886,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2289,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3307 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3993,Z942,Z942⟩,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4072,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1890,Z2657⟩,⟨⟨Z574,Z3784,Z574,Z574⟩,Z1322,(R u57 Z2083 57),Z2782⟩,⟨⟨(R u71 Z730 71),(R Z3915 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R Z2325 u125 125),Z2891⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,⟨Z1022,Z4011,Z1022,Z1022⟩,Z1696,Z2551⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R u32 Z1168 32),(R Z4104 u100 100),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1935 70),(R Z2695 u84 84)⟩,⟨⟨Z613,Z3826,Z613,Z613⟩,Z1371,Z2150,Z2802⟩,⟨⟨(R u1 Z804 1),Z3933,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),(R u112 Z2358 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1055 u69 69),(R Z4032 u84 84),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1749,(R Z2591 u122 122)⟩,⟨⟨Z468,Z3661,Z468,Z468⟩,⟨(R u57 Z1229 57),(R Z4125 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3862,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1388 32),(R u44 Z2226 44),(R u63 Z2821 63)⟩,⟨⟨Z847,(R Z3955 u100 100),Z847,Z847⟩,(R Z1531 u96 96),(R u63 Z2394 63),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3209 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3979,Z902,Z902⟩,(R (R Z1583 u96 96) u127 127),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2645⟩,⟨⟨Z527,Z3739,Z527,Z527⟩,⟨(R Z1293 u58 58),Z4156,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u112 Z2045 112),Z2762⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),(R Z2302 u61 61),Z2866⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3319,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u84 84),Z3997,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1661,(R u121 Z2519 121)⟩,⟨⟨Z391,Z3568,Z391,Z391⟩,⟨(R u71 Z1139 71),(R Z4078 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1901 u69 69),Z2661⟩,⟨⟨(R Z578 u108 108),Z3791,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1346 u59 59),(R u121 Z2107 121),Z2786⟩,⟨⟨(R u32 Z745 32),(R Z3919 u107 107),(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1479 u125 125),Z2329,Z2899⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z4017,Z1032,Z1032⟩,Z1710,(R Z2566 u58 58)⟩,⟨⟨Z440,Z3617,Z440,Z440⟩,⟨(R u32 Z1178 32),(R Z4109 u100 100),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1944 70),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,Z1375,(R (R Z2166 u108 108) u122 122),Z2806⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2362,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),(R Z4037 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,Z2607⟩,⟨⟨Z473,Z3670,Z473,Z473⟩,⟨(R u57 Z1235 57),(R Z4129 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1988 71),Z2739⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1392 32),(R u44 Z2233 44),Z2833⟩,⟨⟨Z858,(R Z3959 u107 107),Z858,Z858⟩,(R u63 (R u32 Z1538 32) 63),(R u63 Z2401 63),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3983,Z913,Z913⟩,(R u32 Z1589 32),Z2488⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4061,Z1105,Z1105⟩,(R Z1876 u5 5),Z2649⟩,⟨⟨(R u44 Z534 44),Z3757,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1307,Z4162,Z1307,Z1307⟩,(R u57 Z2067 57),Z2767⟩,⟨⟨(R u71 Z714 71),(R Z3905 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2307,Z2882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z4003,Z973,Z973⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z403 65),Z3574,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1914 6),Z2665⟩,⟨⟨Z590,Z3805,Z590,Z590⟩,Z1354,(R u44 Z2118 44),Z2791⟩,⟨⟨(R u112 Z769 112),Z3925,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1483 32),Z2337,Z2906⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,(R Z4022 u107 107),Z1039,Z1039⟩,Z1727,Z2571⟩,⟨⟨Z451,Z3627,Z451,Z451⟩,⟨(R (R Z1210 u84 84) u96 96),Z4114,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u70 Z1950 70),Z2704⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,Z1379,(R u44 Z2174 44),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z828 65),(R Z3945 u84 84),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R u112 Z2367 112),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),(R Z4042 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1794 u100 100) u107 107),(R Z2618 u59 59)⟩,⟨⟨Z480,Z3696,Z480,Z480⟩,⟨(R u121 Z1252 121),Z4135,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3877,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R u44 Z2243 44),Z2839⟩,⟨⟨Z868,Z3965,Z868,Z868⟩,(R u63 (R u32 Z1543 32) 63),(R (R Z2434 u107 107) u127 127),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3987,Z924,Z924⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u7 Z1118 7),(R Z4067 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1883,Z2653⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,(R Z1318 u122 122),(R u57 Z2076 57),Z2776⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2315,Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4007,Z977,Z977⟩,(R u65 Z1684 65),Z2537⟩,⟨⟨(R u65 Z411 65),Z3589,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨Z607,Z3816,Z607,Z607⟩,Z1367,(R u44 Z2130 44),Z2796⟩,⟨⟨Z792,Z3929,Z792,Z792⟩,Z1488,(R Z2351 u48 48),Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,(R Z1743 u100 100),Z2583⟩,⟨⟨Z459,Z3644,Z459,Z459⟩,⟨(R u57 Z1220 57),Z4119,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3858,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,Z2181,(R u63 Z2817 63)⟩,⟨⟨(R u65 Z835 65),Z3949,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2372,(R (R Z3050 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),(R Z4046 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1803,Z2625⟩,⟨⟨Z496,Z3716,Z496,Z496⟩,⟨(R u121 Z1260 121),Z4147,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2003 71),Z2754⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,(R (R Z1423 u84 84) u96 96),Z2280,(R Z2854 u127 127)⟩,⟨⟨Z880,Z3969,Z880,Z880⟩,(R u63 Z1547 63),(R u112 Z2469 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3205 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u84 84),Z3974,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1571,(R u112 Z2477 112)⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),(R Z4053 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1822,Z2642⟩,⟨⟨(R Z524 u107 107),Z3733,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1277,Z4153,Z1277,Z1277⟩,Z2023,Z2759⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1433,(R Z2297 u61 61),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3312 u96 96) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z945 u84 84),Z3994,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4073,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1892,Z2658⟩,⟨⟨(R Z575 u108 108),Z3786,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1333,(R u121 Z2096 121),Z2783⟩,⟨⟨(R u71 Z732 71),(R Z3916 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R Z2326 u125 125),Z2892⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,⟨(R Z1025 u5 5),Z4012,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R Z2562 u58 58)⟩,⟨⟨Z431,Z3614,Z431,Z431⟩,⟨(R u32 Z1172 32),(R Z4106 u100 100),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1938 70),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z616,Z3827,Z616,Z616⟩,Z1372,Z2152,Z2803⟩,⟨⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R u112 Z2359 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),(R Z4033 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1751,(R Z2592 u122 122)⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨(R u57 Z1231 57),(R Z4126 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u6 Z653 6),Z3864,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R u44 Z2227 44),(R u63 Z2823 63)⟩,⟨⟨Z849,(R Z3956 u100 100),Z849,Z849⟩,(R Z1533 u96 96),(R u63 Z2396 63),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3210 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3980,Z903,Z903⟩,(R (R Z1584 u96 96) u127 127),(R u112 Z2485 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2646⟩,⟨⟨Z528,Z3746,Z528,Z528⟩,⟨(R Z1294 u58 58),Z4158,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u112 Z2051 112),Z2764⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),Z2303,Z2875⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3320,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3998,Z952,Z952⟩,(R u65 Z1670 65),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z396 65),Z3569,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1904 u69 69),Z2662⟩,⟨⟨(R Z579 u108 108),Z3792,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1347 u59 59),(R u121 Z2109 121),Z2787⟩,⟨⟨(R u32 Z751 32),(R Z3920 u107 107),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1480 u125 125),Z2334,Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z4018,Z1034,Z1034⟩,Z1715,(R Z2567 u58 58)⟩,⟨⟨Z442,Z3619,Z442,Z442⟩,⟨(R u32 Z1181 32),(R Z4110 u100 100),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨Z625,Z3832,Z625,Z625⟩,(R u32 Z1376 32),(R (R Z2167 u108 108) u122 122),Z2807⟩,⟨⟨(R u65 Z821 65),Z3942,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2363,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3441,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),(R (R Z4038 u84 84) u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1763,Z2610⟩,⟨⟨Z474,Z3684,Z474,Z474⟩,⟨(R u121 Z1246 121),(R Z4130 u107 107),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1991 71),Z2745⟩,⟨⟨(R u70 Z668 70),Z3874,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1393 32),(R u44 Z2237 44),Z2835⟩,⟨⟨Z860,(R Z3960 u107 107),Z860,Z860⟩,(R u32 Z1539 32),(R Z2404 u48 48),(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3984,Z916,Z916⟩,(R u32 Z1598 32),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,Z1879,Z2650⟩,⟨⟨Z538,Z3763,Z538,Z538⟩,⟨Z1309,Z4163,Z1309,Z1309⟩,(R u57 Z2070 57),Z2768⟩,⟨⟨(R u71 Z717 71),(R Z3906 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2309,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z4004,Z974,Z974⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),Z2666⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,Z1355,Z2124,Z2792⟩,⟨⟨(R u112 Z772 112),Z3926,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1485 32),Z2339,Z2907⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,Z1736,Z2573⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,⟨(R (R Z1214 u84 84) u96 96),Z4116,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u70 Z1951 70),Z2707⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1380 32),(R u44 Z2175 44),Z2812⟩,⟨⟨(R u65 Z830 65),(R Z3946 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u112 Z2368 112),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3469,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),(R Z4043 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1796 u100 100) u107 107),(R Z2619 u59 59)⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨(R u121 Z1255 121),Z4136,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1999 71),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3879,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R (R u44 Z2249 44) u48 48),Z2844⟩,⟨⟨Z870,Z3966,Z870,Z870⟩,(R u63 (R u32 Z1544 32) 63),(R u112 Z2463 112),Z3178⟩⟩⟩,⟨⟨⟨⟨Z35,Z3301,Z35,Z35⟩,⟨Z935,Z3988,Z935,Z935⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4068,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1884,Z2654⟩,⟨⟨Z556,Z3778,Z556,Z556⟩,(R Z1319 u122 122),(R u57 Z2078 57),Z2777⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2317,Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4008,Z1004,Z1004⟩,(R u65 Z1685 65),Z2541⟩,⟨⟨(R u65 Z412 65),Z3591,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2678⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,Z1368,Z2135,Z2797⟩,⟨⟨(R u1 Z795 1),Z3930,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2355 u48 48),Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3405,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2586⟩,⟨⟨Z460,Z3654,Z460,Z460⟩,⟨(R u57 Z1223 57),Z4120,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3859,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1384,Z2183,Z2818⟩,⟨⟨(R u65 Z837 65),Z3950,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1528 u96 96),Z2374,Z3052⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,Z4048,Z1079,Z1079⟩,(R u44 Z1804 44),Z2627⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨(R u121 Z1261 121),Z4148,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2004 71),Z2755⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,(R (R Z1426 u84 84) u96 96),Z2281,(R Z2856 u127 127)⟩,⟨⟨Z889,Z3970,Z889,Z889⟩,(R u63 Z1549 63),(R u112 Z2470 112),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3206 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3975,Z898,Z898⟩,Z1572,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4054,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2643⟩,⟨⟨(R Z525 u107 107),Z3735,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1291 u58 58),Z4154,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z2033 u48 48),Z2760⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R Z2299 u61 61),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u84 84),(R Z3995 u107 107),(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1653 1),Z2511⟩,⟨⟨(R u1 Z383 1),Z3564,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1895,Z2659⟩,⟨⟨(R Z576 u108 108),Z3787,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1344 u59 59),(R u121 Z2098 121),Z2784⟩,⟨⟨Z735,Z3917,Z735,Z735⟩,(R Z1477 u125 125),(R Z2327 u125 125),Z2896⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3373,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1027 u5 5),(R Z4015 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,(R Z2563 u58 58)⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨(R u32 Z1174 32),(R Z4107 u100 100),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z618,Z3828,Z618,Z618⟩,Z1373,Z2161,Z2804⟩,⟨⟨(R u1 Z808 1),Z3935,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1496 32),Z2360,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,(R Z4034 u84 84),Z1057,Z1057⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z471,Z3665,Z471,Z471⟩,⟨(R u57 Z1232 57),(R Z4127 u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u44 Z2231 44),(R u63 Z2824 63)⟩,⟨⟨Z854,Z3957,Z854,Z854⟩,Z1534,(R u63 Z2398 63),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3231 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z3981 u84 84),Z905,Z905⟩,(R (R Z1585 u96 96) u127 127),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4059,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨(R u44 Z531 44),Z3749,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1295 u58 58),Z4159,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2060 u100 100),Z2765⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2304,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z88,Z3321,Z88,Z88⟩,⟨Z964,Z4001,Z964,Z964⟩,(R u65 Z1673 65),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z399 65),Z3570,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4080 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2663⟩,⟨⟨Z580,Z3801,Z580,Z580⟩,(R Z1348 u59 59),(R Z2112 u107 107),Z2788⟩,⟨⟨(R Z761 u48 48),Z3921,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1481,Z2335,Z2903⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,(R Z4020 u100 100),Z1035,Z1035⟩,Z1724,Z2568⟩,⟨⟨Z443,Z3620,Z443,Z443⟩,⟨Z1186,(R Z4111 u100 100),Z1186,Z1186⟩,(R u70 Z1947 70),Z2701⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,(R Z2168 u122 122),(R u63 Z2808 63)⟩,⟨⟨(R u65 Z824 65),Z3943,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2365,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3443,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),(R Z4039 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1768,(R Z2615 u59 59)⟩,⟨⟨Z477,Z3689,Z477,Z477⟩,⟨(R u121 Z1249 121),Z4133,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1993 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1394 32),(R u44 Z2238 44),Z2836⟩,⟨⟨Z863,Z3961,Z863,Z863⟩,(R u32 Z1540 32),(R u112 Z2410 112),(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3985,Z919,Z919⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),(R Z4065 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1880,Z2651⟩,⟨⟨(R u44 Z543 44),Z3773,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,(R u57 Z2072 57),Z2770⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2311,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z4005,Z975,Z975⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z408 65),Z3577,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2667⟩,⟨⟨(R Z601 u5 5),Z3810,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1357,Z2126,Z2793⟩,⟨⟨(R u112 Z778 112),Z3927,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,Z2346,Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,(R Z1741 u100 100),Z2579⟩,⟨⟨Z454,Z3635,Z454,Z454⟩,⟨(R (R Z1215 u84 84) u96 96),Z4117,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,Z1952,Z2710⟩,⟨⟨(R u6 Z638 6),Z3841,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1381 32),(R u44 Z2177 44),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z832 65),Z3947,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R u112 Z2369 112),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3470,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),(R Z4044 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1797 u100 100) u107 107),(R Z2620 u59 59)⟩,⟨⟨Z490,Z3708,Z490,Z490⟩,⟨(R u121 Z1257 121),Z4137,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z2000 71),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3880,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2276,Z2845⟩,⟨⟨Z876,Z3967,Z876,Z876⟩,Z1545,(R u112 Z2464 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u112 Z3302 112),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,(R Z3991 u100 100),Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4070,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1886,Z2655⟩,⟨⟨Z559,Z3780,Z559,Z559⟩,(R Z1320 u122 122),(R u57 Z2080 57),Z2780⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2320,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z4009,Z1013,Z1013⟩,Z1687,Z2545⟩,⟨⟨Z417,Z3593,Z417,Z417⟩,⟨Z1158,(R Z4102 u100 100),Z1158,Z1158⟩,(R u6 Z1924 6),Z2684⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,Z1369,(R Z2142 u58 58),Z2800⟩,⟨⟨(R u1 Z798 1),Z3931,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u112 Z2356 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3408,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4029,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1745 u100 100),(R Z2588 u122 122)⟩,⟨⟨Z463,Z3656,Z463,Z463⟩,⟨(R u57 Z1225 57),Z4121,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3860,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1386 32),(R Z2196 u59 59),Z2819⟩,⟨⟨Z840,Z3951,Z840,Z840⟩,(R Z1529 u96 96),Z2380,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1810 44),Z2629⟩,⟨⟨Z503,Z3721,Z503,Z503⟩,⟨Z1263,Z4149,Z1263,Z1263⟩,Z2005,Z2756⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1427 u84 84) u96 96),Z2283,(R Z2857 u127 127)⟩,⟨⟨(R Z892 u84 84),Z3971,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u63 Z1550 63),(R u112 Z2471 112),Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473894 ok2473894)
